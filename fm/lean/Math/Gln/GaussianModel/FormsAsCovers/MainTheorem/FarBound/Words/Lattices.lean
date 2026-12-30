import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.FiniteSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.GenericRanks

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology
open RamanujanBound (moduleLength)
open scoped ENNReal

variable {K Φ N : Type} [OpField K] [OpField Φ] [Consts K Φ] {V : Values} [AddCommGroup N] [Module V.R N] {Λ B : Degrees K Φ} {A A' : Subring Φ} {S : Set Site} {η : ℝ}

theorem mlen_range {M : Type} [AddCommGroup M] [Module V.R M] (f : N →ₗ[V.R] M) (X : Submodule V.R N) {Y} (e : f.ker = Y) :
    moduleLength V.R (X.map f) = moduleLength V.R (X ⧸ Y.comap X.subtype) := by
  rw [← e, ← LinearMap.ker_comp, RamanujanBound.moduleLength_congr (f ∘ₗ X.subtype).quotKerEquivRange, LinearMap.range_comp, X.range_subtype]

theorem moduleLength_map_add_ker {M : Type} [AddCommGroup M] [Module V.R M] (f : N →ₗ[V.R] M) (X : Submodule V.R N) : moduleLength V.R (X.map f) + moduleLength V.R ↥(X ⊓ f.ker) = moduleLength V.R X := by
  rw [mlen_range f X rfl, ← X.map_comap_subtype, ← RamanujanBound.moduleLength_congr (X.equivSubtypeMap _), add_comm]
  exact (RamanujanBound.elength_add _ (LinearMap.shortExact_shortComplexKer (f.ker.comap X.subtype).mkQ_surjective) |>.trans
    (congrArg (fun K : Submodule V.R X => moduleLength V.R K + _) (Submodule.ker_mkQ _))).symm

variable (V) in
def length : Gauge V.R where
  of X Y := moduleLength V.R (X ⧸ Y.comap X.subtype)
  map_left f X Y := by rw [← mlen_range Y.mkQ _ Y.ker_mkQ, ← Submodule.map_comp, mlen_range _ _ (LinearMap.ker_comp ..), Y.ker_mkQ]
  sup_left X X' Y := by
    have l : Y ≤ X ⊔ Y := le_sup_right
    have k : (Submodule.factor l).ker = X.map Y.mkQ := by simp [Submodule.ker_mapQ]
    rw [← mlen_range _ _ Y.ker_mkQ, ← mlen_range _ _ Y.ker_mkQ, ← mlen_range _ _ (X ⊔ Y).ker_mkQ, ← moduleLength_map_add_ker (Submodule.factor l), add_comm, k,
      inf_eq_right.2 (Submodule.map_mono le_sup_left), ← Submodule.map_comp, Submodule.factor_comp_mk, Submodule.map_sup,
      show X.map (X ⊔ Y).mkQ = ⊥ from LinearMap.le_ker_iff_map.1 (by simp), bot_sup_eq]
  eq_zero {_ _ _ X Y} l := have := Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 l); RamanujanBound.elength_zero (ModuleCat.isZero_of_subsingleton _)
  le_of_fg {M _ _ X Y r} h := by
    classical
    refine (RamanujanBound.elength_le_iSup_fg _).trans (iSup₂_le ?_)
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, -, rfl⟩ := (Finset.subset_set_image_iff (t := s)).1 fun x _ => Set.image_univ.ge ((Y.comap X.subtype).mkQ_surjective x)
    refine le_of_eq_of_le ?_ (h _ (X.map_subtype_le (.span V.R t)) (.map _ ⟨t, rfl⟩))
    rw [Finset.coe_image, Submodule.span_image, ← mlen_range Y.mkQ _ Y.ker_mkQ, ← Submodule.map_comp, mlen_range _ _ (LinearMap.ker_comp ..), Y.ker_mkQ]
    exact mlen_range _ _ (Submodule.ker_mkQ _)

theorem length_bot (X : Submodule V.R N) : length V X ⊥ = moduleLength V.R X := by
  have := mlen_range .id X LinearMap.ker_id
  rw [X.map_id] at this
  exact this.symm

namespace Pair

variable (P : Pair N V) {Q : Pair N V} {Z : Submodule V.R N}

def image (Z : Submodule V.R N) : Submodule V.R P.space.M := (Z.comap P.hi.subtype).map P.cls

def preimage (U : Submodule V.R P.space.M) : Submodule V.R N := (U.comap P.cls).map P.hi.subtype

@[simp] theorem image_preimage (U) : P.image (P.preimage U) = U := by
  rw [image, preimage, Submodule.comap_map_eq_of_injective P.hi.injective_subtype, Submodule.map_comap_eq_of_surjective P.cls_surjective]

theorem len_eq : P.space.len = (length V).real P.hi P.lo := rfl

theorem dim_image (l : Z ≤ P.hi) : P.space.dim (P.image Z) = (length V).real Z P.lo := by
  rw [Mod.dim, ← length_bot, image, Gauge.map_bot, show P.cls.ker = P.lo.comap P.hi.subtype from Submodule.ker_mkQ _, ← Gauge.map_left, Submodule.map_comap_subtype,
    inf_eq_right.2 l, Gauge.real]

variable {P}

theorem map_image (h : P ≤ Q) (l : Z ≤ P.hi) : (P.image Z).map (incl h) = Q.image Z :=
  le_antisymm (by rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨⟨v, h.1 v.2⟩, m, rfl⟩) (by rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨⟨v, l m⟩, m, rfl⟩, rfl⟩)

theorem dim_ker (h : P ≤ Q) : P.space.dim (incl h).ker = (length V).real (P.hi ⊓ Q.lo) P.lo := by
  rw [← P.dim_image inf_le_left, ← Submodule.map_comap_eq_of_surjective P.cls_surjective (incl h).ker, image]
  congr 2; ext; simp

theorem codim_incl (h : P ≤ Q) : codim (incl h) = (length V).real Q.hi (P.hi ⊔ Q.lo) := by
  have e := (length V).sup_left P.hi Q.hi Q.lo
  rw [sup_eq_right.2 h.1] at e
  obtain ⟨a, b⟩ := ENNReal.add_ne_top.1 (e.symm.trans_ne Q.finite)
  rw [codim, ← Submodule.map_top, show ⊤ = P.image P.hi by simp [image, LinearMap.range_eq_top.2 P.cls_surjective], map_image h le_rfl, Q.dim_image h.1, len_eq,
    Gauge.real, e, ENNReal.toReal_add a b]
  exact add_sub_cancel_left ..

end Pair

theorem _root_.FormsAsCovers.Summit.Far.Degrees.IsTame.localise {L} (h : B.IsTame L) (k : ∀ c, ∃ (d : ℕ) (s : Φˣ), ∀ x ∈ B.sec c, s * x ∈ Λ.sec d) : Λ.IsTame L := fun e p => by
  obtain ⟨c, h⟩ := h e p
  obtain ⟨d, s, k⟩ := k c
  refine ⟨d, fun R N _ _ _ G φ Z => (h G φ Z).trans (mul_le_mul' le_rfl ?_)⟩
  rw [← G.map_eq (f := φ s) ((Module.End.isUnit_iff _).1 (s.isUnit.map φ)).1 _ ⊥, Submodule.map_bot]
  exact G.mono_left (Submodule.map_le_iff_le_comap.2 (times_le.2 fun x m v i => by simpa using mem_times (φ := φ) (k x m) i))

theorem isRing_bot : Λ.IsRing ∅ (⊥ : Subring Φ) where
  countable := by simp
  subset := by simp
  lies := bot_le (a := lying Φ _)
  copy g := bot_le (a := (⊥ : Subring Φ).comap (MulSemiringAction.toRingHom 𝔖 Φ (onEven g)))
  tame e p := ⟨0, fun R N _ _ _ G φ Z => (G.mono_left ((times_le.2 fun _ m => bot_le (a := subspaceStabilizer₂ φ Z) m).trans (le_times (by simpa using Λ.const 0 1)))).trans
    (le_mul_of_one_le_left' p.le)⟩

variable (Λ) in
structure Lat : Type 1 where
  V : Values
  N : Type
  [group : AddCommGroup N]
  [module : Module V.R N]
  φ : Φ →+* Module.End V.R N
  row : ℕ → Submodule V.R N
  finite (n : ℕ) : length V (row n) ⊥ ≠ ∞
  keeps {c n : ℕ} {x : Φ} {v : N} : x ∈ Λ.sec c → v ∈ row n → φ x v ∈ row (n + c)
  lo : Submodule V.R N
  stable {c : ℕ} {x : Φ} : x ∈ Λ.sec c → x ∈ subspaceStabilizer₂ φ lo
  le : lo ≤ ⨆ n, row n
  onto (n : ℕ) : length V (row n) (row 0 ⊔ lo) = 0

attribute [instance] Lat.group Lat.module

namespace Lat

variable (P : Lat Λ) {Z : Submodule P.V.R P.N}

def hi : Submodule P.V.R P.N := ⨆ n, P.row n

abbrev span (A : Subring Φ) := word (length P.V) P.φ A

theorem mono : Monotone P.row := monotone_nat_of_le_succ fun _ _ m => by simpa using P.keeps (Λ.const 1 1) m
theorem row_le (n) : P.row n ≤ P.hi := le_iSup ..
theorem hi_null : length P.V P.hi (P.row 0 ⊔ P.lo) = 0 := (Gauge.iSup_eq_zero _).2 P.onto

theorem length_hi (l : P.lo ≤ Z) : length P.V P.hi Z = length P.V (P.row 0) Z := le_antisymm
  (by grw [Gauge.triangle _ _ (P.row 0 ⊔ P.lo), hi_null, zero_add, l, Gauge.sup_self]) (Gauge.mono_left _ (P.row_le 0))

theorem span_eq_of_null {Y} (l : Y ≤ Z) (z : length P.V Z Y = 0) (A) : P.span A Z = P.span A Y := (word_mono le_rfl l).antisymm' <|
  (Gauge.closure_mono _ (times_le.2 fun _ m _ i => mem_word m (Gauge.closure_mono _ (le_times A.one_mem) ((Gauge.le_closure_iff _).2 z i)))).trans (Gauge.closed_closure ..).closure_eq.le

theorem span_hi (A) : P.span A P.hi = P.span A (P.row 0 ⊔ P.lo) := P.span_eq_of_null (sup_le (P.row_le 0) P.le) P.hi_null A

variable (Z) in
structure Between : Prop where
  lo : P.lo ≤ Z
  hi : Z ≤ P.hi
  stable {c : ℕ} {x : Φ} : x ∈ Λ.sec c → x ∈ subspaceStabilizer₂ P.φ Z

theorem between_lo : P.Between P.lo := ⟨le_rfl, P.le, P.stable⟩

theorem between_hi : P.Between P.hi := ⟨P.le, le_rfl, fun {_ x} m => iSup_le (a := P.hi.comap (P.φ x)) fun _ _ i => P.row_le _ (P.keeps m i)⟩

abbrev move (J : Site ↪ Site) : Lat Λ := { P with φ := P.φ.comp (moveHom J), keeps := fun m => P.keeps (Λ.copy _ m), stable := fun m => P.stable (Λ.copy _ m) }

theorem span_ne (t : Λ.IsTame A) {n} (l : Z ≤ P.row n) : length P.V (P.span A Z) ⊥ ≠ ∞ := by
  obtain ⟨c, h⟩ := t 2 (by norm_num)
  rw [span, word, Gauge.closure_left]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (P.finite (n + c)) (Gauge.mono_left _ (times_le.2 fun _ m _ i => P.keeps m (l i)))))
    (h (length P.V) P.φ Z)

theorem span_sup (A Z Z') : length P.V (P.span A (Z ⊔ Z')) (P.span A Z ⊔ P.span A Z') = 0 := by
  rw [span, word, Gauge.closure_left, times_sup]
  exact Gauge.eq_zero _ (sup_le_sup (Gauge.le_closure ..) (Gauge.le_closure ..))

def pair (t : Λ.IsTame A) : Pair P.N P.V := ⟨P.span A P.hi, P.span A P.lo, ne_top_of_le_ne_top (P.span_ne t (le_refl (P.row 0))) <|
  ((length P.V).triangle _ (P.span A (P.row 0) ⊔ P.span A P.lo) _).trans (by rw [span_hi, span_sup, zero_add, Gauge.sup_self]; exact Gauge.anti_right _ bot_le)⟩

theorem pair_mono (t : Λ.IsTame A) (u : Λ.IsTame A') (l : A ≤ A') : P.pair t ≤ P.pair u := ⟨word_mono l le_rfl, word_mono l le_rfl⟩

namespace Between

variable {P} (h : P.Between Z)
include h

abbrev quot : Lat Λ := { P with lo := Z, stable := h.stable, le := h.hi, onto n := nonpos_iff_eq_zero.1 ((Gauge.anti_right _ (sup_le_sup_left h.lo _)).trans (P.onto n).le) }

theorem iSup_eq : ⨆ n, P.row n ⊓ Z = Z := P.mono.directed_le.iSup_inf_eq.symm.trans (inf_eq_right.2 h.hi)

theorem null : length P.V Z (P.row 0 ⊓ Z ⊔ P.lo) = 0 := by
  rw [sup_comm, ← sup_inf_assoc_of_le _ h.lo, sup_comm, inf_comm, Gauge.self_inf]; exact nonpos_iff_eq_zero.1 ((Gauge.mono_left _ h.hi).trans P.hi_null.le)

abbrev sub : Lat Λ := { P with
  row n := P.row n ⊓ Z
  finite n := ne_top_of_le_ne_top (P.finite n) (Gauge.mono_left _ inf_le_left)
  keeps m i := ⟨P.keeps m i.1, h.stable m _ i.2⟩
  le := h.lo.trans h.iSup_eq.ge
  onto _ := nonpos_iff_eq_zero.1 ((Gauge.mono_left _ inf_le_right).trans h.null.le) }

theorem isFull (n) : IsFull K P.φ ∅ (P.row n ⊓ Z) := fun a _ _ => h.sub.keeps (Λ.const 0 a)

theorem natural [Serves K Φ] (r : Λ.IsRing S A) {f : Module.End P.V.R P.N} {Q} (c : Q.Countable) (d : Disjoint S Q) (comm : ∀ x ∈ A, Lies Qᶜ x → Commute f (P.φ x))
    {Y} (l : ∀ v ∈ Z, f v ∈ Y) : P.span A Z ≤ (P.span A Y).comap f := by
  refine (Gauge.closure_mono _ (times_le.2 fun x m v i => ?_)).trans ((Gauge.closed_closure ..).comap f).closure_eq.le
  obtain ⟨n, k⟩ := (Submodule.mem_iSup_of_directed _ P.mono.directed_le).1 (h.hi i)
  exact r.natural f c d (fun x m o => LinearMap.congr_fun (comm x m o)) Set.countable_empty (Set.empty_subset _) (h.isFull n) (P.span_ne r.tame inf_le_left)
    (fun v i => l v i.2) (mem_word m (le_word ⟨k, i⟩))

end Between

variable (A η) in
structure Tight : Prop where
  nonneg : 0 ≤ η
  ker : length P.V (P.hi ⊓ P.span A P.lo) P.lo ≤ .ofReal η
  coker ⦃Z : Submodule P.V.R P.N⦄ : P.Between Z → length P.V (P.span A Z) (Z ⊔ P.span A P.lo) ≤ .ofReal η

variable {I : Type*} {l : Filter I} {P : I → Lat Λ} {𝓐 : Set (Subring Φ)}

variable (l P 𝓐) in
structure IsDeep : Prop where
  bounded : ∃ m : NNReal, ∀ᶠ i in l, length _ ((P i).row 0) ⊥ ≤ m
  narrow (c : ℕ) : Tendsto (fun i => length _ ((P i).row c) ((P i).row 0)) l (𝓝 0)
  tame : ∀ A ∈ 𝓐, Λ.IsTame A
  pure : ∀ A ∈ 𝓐, Tendsto (fun i => length _ ((P i).hi ⊓ (P i).span A (P i).lo) (P i).lo) l (𝓝 0)

namespace IsDeep

theorem squeeze {f g : I → ℝ≥0∞} (h : Tendsto g l (𝓝 0)) (le : ∀ i, f i ≤ g i) : Tendsto f l (𝓝 0) := tendsto_nhds_bot_mono' h le

variable (h : IsDeep l P 𝓐) {Z : ∀ i, Submodule (P i).V.R (P i).N} (z : ∀ i, (P i).Between (Z i))
include h

theorem comp {J : Type*} {k : Filter J} {f : J → I} (t : Tendsto f k l) : IsDeep k (P <| f ·) 𝓐 :=
  ⟨h.bounded.imp fun _ => t.eventually, fun c => (h.narrow c).comp t, h.tame, fun A m => (h.pure A m).comp t⟩

theorem move (J) {𝓑} (k : ∀ B ∈ 𝓑, Λ.IsTame (B : Subring Φ) ∧ ∃ A ∈ 𝓐, ∀ x ∈ B, QuaternionForms.move J x ∈ A) : IsDeep l (P · |>.move J) 𝓑 :=
  ⟨h.bounded, h.narrow, fun B m => (k B m).1, fun B m => let ⟨A, m, sub⟩ := (k B m).2; squeeze (h.pure A m) fun i =>
    Gauge.mono_left _ (inf_le_inf_left _ (Gauge.closure_mono _ (times_le.2 fun x m _ => mem_times (φ := (P i).φ) (L := A) (sub x m))))⟩

include z

theorem sub : IsDeep l (z · |>.sub) 𝓐 := ⟨h.bounded.imp fun _ k => k.mono fun _ => (Gauge.mono_left _ inf_le_left).trans,
  fun c => squeeze (h.narrow c) fun _ => (Gauge.inf_inf ..).trans (by simp), h.tame,
  fun A m => squeeze (h.pure A m) fun i => Gauge.mono_left _ (inf_le_inf_right _ ((z i).iSup_eq.trans_le (z i).hi))⟩

theorem tendsto (t : Λ.IsTame A) : Tendsto (fun i => length _ ((P i).span A (Z i)) (Z i ⊔ (P i).span A (P i).lo)) l (𝓝 0) := by
  have : Λ.IsDeep l (fun i => length (P i).V) (P · |>.φ) fun i => (P i).row 0 ⊓ Z i := ⟨fun i => (z i).isFull 0, (h.sub z).bounded,
    fun c => squeeze ((h.sub z).narrow (0 + c)) fun i => Gauge.mono_left _ (times_le.2 fun _ m _ => (z i).sub.keeps m)⟩
  refine squeeze (this.tendsto t) fun i => ?_
  have zero := (P i).span_sup A ((P i).row 0 ⊓ Z i) (P i).lo
  rw [← (P i).span_eq_of_null (sup_le inf_le_right (z i).lo) (z i).null] at zero
  grw [Gauge.triangle _ _ ((P i).span A ((P i).row 0 ⊓ Z i) ⊔ (P i).span A (P i).lo), zero, zero_add, Gauge.sup_sup, Gauge.self, add_zero]
  exact Gauge.anti_right _ inf_le_right

theorem quot : IsDeep l (z · |>.quot) 𝓐 := ⟨h.bounded, h.narrow, h.tame, fun A m => squeeze (by simpa using (h.tendsto z (h.tame A m)).add (h.pure A m)) fun i =>
  ((length _).triangle ((P i).hi ⊓ (P i).span A (Z i)) ((P i).hi ⊓ (Z i ⊔ (P i).span A (P i).lo)) (Z i)).trans <| add_le_add ((Gauge.inf_inf ..).trans (by simp)) <| by
    rw [inf_comm, sup_inf_assoc_of_le _ (z i).hi, Gauge.self_sup, inf_comm]; exact Gauge.anti_right _ (z i).lo⟩

omit z in
theorem tight (m : A ∈ 𝓐) (p : 0 < η) : ∀ᶠ i in l, (P i).Tight A η := by
  have q := ENNReal.ofReal_pos.2 p
  have := ((h.comp (tendsto_comap (f := Sigma.fst (β := fun i => {Z // (P i).Between Z})))).tendsto (·.2.2) (h.tame A m)).eventually_le_const q
  filter_upwards [eventually_comap.1 this, (h.pure A m).eventually_le_const q] with i a b using ⟨p.le, b, fun Z z => a ⟨i, Z, z⟩ rfl⟩

end IsDeep

end Lat

end FormsAsCovers.Summit.Far.Words
