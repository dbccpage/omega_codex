import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.DefiningSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SingleLiftBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Orders Filter Topology FormsAsCovers.Bound.Flat
open FreeRing (of)

variable {A B G J I E L : Type} {V : Values}

structure IsImage (C : ℝ) (Z : Ops G V) {V'} (W : Mod ℤ V') (φ : FreeRing G →+* Module.End V'.R W.M) : Prop where
  zero {a : FreeRing G} : Z.act a = 0 → φ a = 0
  image {ι : Type} (a : ι → FreeRing G) : W.dim (⨆ i, (φ (a i)).range) ≤ C * Z.space.dim (⨆ i, (Z.act (a i)).range)
  coker (a b : FreeRing G) : W.len - W.dim ((φ a).range ⊔ (φ b).range) ≤ C * (Z.space.len - Z.space.dim ((Z.act a).range ⊔ (Z.act b).range))

theorem len_of_onto {W W' : Mod ℤ V} {f : W.M →ₗ[V.R] W'.M} (h : Function.Surjective f) : W'.len = W.len - W.dim f.ker := by
  simpa [LinearMap.range_eq_top.2 h, Mod.dim_top] using Mod.dim_map f ⊤

theorem dim_le_source {W W' : Mod ℤ V} (f : W'.M →ₗ[V.R] W.M) {U} (h : U ≤ f.range) : W.dim U ≤ W'.len := by
  grw [W.dim_mono h, ← Submodule.map_top, Mod.dim_map, Mod.dim_top]; exact sub_le_self _ (W'.dim_nonneg _)

theorem Stage.len_coker {ι : Type} {X : ι → Ops A V} (s : Stage .univ B X) (i j k) {a b p q} (ha : (X i).IsHom (X i) .univ a) (hb : (X i).IsHom (X i) .univ b)
    (hp : (X i).IsHom (X j) .univ p) (hq : (X j).IsHom (X k) .univ q) (x : p.ker = a.range) (y : q.ker = b.range.map p) (u : Function.Surjective p) (v : Function.Surjective q) :
    (s.obj k).space.len = (s.obj i).space.len - (s.obj i).space.dim ((s.map i i a).range ⊔ (s.map i i b).range) := by
  rw [len_of_onto (f := s.map j k q ∘ₗ s.map i j p) ((s.onto hq v).comp (s.onto hp u)), LinearMap.ker_comp,
    (s.exact (hp.comp hb) hq (LinearMap.exact_iff.2 (by rw [y, LinearMap.range_comp])) v).linearMap_ker_eq, s.map_comp hb hp, LinearMap.range_comp, Submodule.comap_map_eq,
    (s.exact ha hp (LinearMap.exact_iff.2 x) u).linearMap_ker_eq, sup_comm]

theorem Rule.exists_image (R : Rule A B) (X : Ops A V) (ω : G → Module.End V.R X.M) (comm : ∀ g, X.IsHom X .univ (ω g)) :
    ∃ (V' : _) (Y : Ops B V') (φ : _), IsImage R.C ⟨X.space, ω⟩ Y.space φ ∧ (∀ a t, Commute (φ a) (Y.act t)) ∧
      ∀ tag, ((R.nonempty fun _ : Unit => X).choose.word () ω tag).type = Ops.type ⟨Y.space, fun g => φ (of g) * Y.act (tag g)⟩ := by
  let Z : Ops G V := ⟨X.space, ω⟩
  obtain ⟨s, lift⟩ := R.nonempty fun i : Option ({U // X.Stable U} ⊕ {U // X.Stable U}) => i.elim X (Sum.elim (·.2.sub) (·.2.quot))
  have hom (a) : X.IsHom X .univ (Z.act a) := (s.act_eq (i := none) (ω := ω) (tag := 1) (T := .univ) (fun g _ => ⟨comm g, map_one _⟩) (mem_polys a)).1
  let φ : FreeRing G →+* Module.End s.values.R (s.obj none).M := .mk' ⟨⟨fun a => s.map none none (Z.act a), (congrArg _ Z.act.map_one).trans (s.map_id none)⟩,
    fun a b => (congrArg _ (Z.act.map_mul a b)).trans (s.map_mul (i := none) (hom a) (hom b))⟩ fun a b => (congrArg _ (Z.act.map_add a b)).trans (s.map_add (i := none) (j := none) (hom a) (hom b))
  have range (a) : X.Stable (Z.act a).range := LinearMap.range_eq_map (Z.act a) ▸ Ops.Stable.top.map (hom a)
  refine ⟨_, s.obj none, φ, ⟨fun e => (congrArg (s.map none none) (e.trans Z.act.map_zero.symm)).trans φ.map_zero, fun a => ?_, fun a b => ?_⟩,
    fun a => s.commute (i := none) (hom a), fun tag => ?_⟩
  · have u : X.Stable (⨆ i, (Z.act (a i)).range) := fun g => show ⨆ i, (Z.act (a i)).range ≤ (⨆ i, (Z.act (a i)).range).comap (X.op g) from
      iSup_le fun i v m => Submodule.mem_iSup_of_mem i (range _ g v m)
    refine (dim_le_source (s.map (some (.inl ⟨_, u⟩)) none (Submodule.subtype _)) (iSup_le fun i => ?_)).trans (R.len_le lift (some (.inl ⟨_, u⟩)))
    rintro _ ⟨v, rfl⟩
    use s.map none (some (.inl ⟨_, u⟩)) ((Z.act (a i)).codRestrict (⨆ i, (Z.act (a i)).range) fun v => Submodule.mem_iSup_of_mem i ⟨v, rfl⟩) v
    exact (LinearMap.congr_fun (s.map_comp (i := none) (j := some (.inl ⟨_, u⟩)) (k := none) (fun g m v => Subtype.ext (hom (a i) g m v)) u.subtype) v).symm
  · have u := (range a).sup (range b)
    exact (s.len_coker none (some (.inr ⟨_, range a⟩)) (some (.inr ⟨_, u⟩)) (hom a) (hom b) (range a).mkQ ((Ops.IsHom.one (X := X) (S := .univ)).quot (range a) u le_sup_left)
      (Submodule.ker_mkQ _) (show (Submodule.factor (le_sup_left (b := (Z.act b).range))).ker = (Z.act b).range.map (Z.act a).range.mkQ by simp [Submodule.ker_mapQ])
      (Submodule.mkQ_surjective _) (Submodule.factor_surjective (le_sup_left (b := (Z.act b).range)))).ge.trans ((R.len_le lift _).trans_eq (congrArg _ u.len_quot))
  simp only [show ∀ g, φ (of g) = s.map none none (ω g) from fun g => congrArg (s.map none none) (FreeRing.lift_of ω g)]
  have valid : Ops.Commutes ⟨X.space, Sum.elim X.op ω⟩ .inl (Sum.elim 0 tag) := Sum.forall.2 ⟨fun _ n => (n rfl).elim, fun g _ a => Ops.isHom_iff.1 (comm g) a trivial⟩
  exact Ops.type_comap_eq ((R.unique (R.nonempty fun _ : Unit => X).choose_spec lift (G := A ⊕ G) .inl (Sum.elim 0 tag) (i := ()) (i' := none)
    (Sum.elim X.op ω) (Sum.elim X.op ω) rfl rfl valid valid one_pos
    (one_smul ..).symm).trans (one_smul ..)) .inr

variable (J I E) in
structure LetterIndexData : Type 1 where
  {ι κ : Type}
  [unknowns : Fintype ι]
  [equations : Fintype κ]
  s : E
  (o v : I)
  (α β : ι → I)
  (a b : κ → ι → I)
  w : κ → J
  x : ι → E
  y : κ → E

namespace LetterIndexData

attribute [instance] unknowns equations

abbrev own (i : I) : FreeRing (J ⊕ I ⊕ E) := of (.inr (.inl i))

abbrev shared (e : E) : FreeRing (J ⊕ I ⊕ E) := of (.inr (.inr e))

variable (n : LetterIndexData J I E)

def c (k : n.κ) (i : n.ι) : FreeRing (J ⊕ I ⊕ E) := of (.inl (n.w k)) * own (n.a k i) - own (n.b k i)

def error (i) := shared n.s * own (n.α i) - own n.o * own (n.β i) - ∑ k, shared (n.y k) * n.c k i

def den : FreeRing (J ⊕ I ⊕ E) := ∑ i, own (n.α i) * shared (n.x i)

def equation (k) := ∑ i, n.c k i * shared (n.x i)

structure Holds (Z : Ops (J ⊕ I ⊕ E) V) (η : ℝ) : Prop where
  one : Z.act (own n.o - 1) = 0
  source : Z.act (shared n.s * (1 - own n.v)) = 0
  solves (k : n.κ) : Z.act (n.equation k) = 0
  small : Z.space.dim (⨆ i, (Z.act (n.error i)).range) ≤ η
  large : Z.space.len - Z.space.dim ((Z.act n.den).range ⊔ (Z.act (1 - own n.v)).range) ≤ η

def bad : Formula (J ⊕ I ⊕ E) := (⨆ i, .map ⊤ (n.error i)) ⊔ .map ⊤ (shared n.s * (1 - own n.v))

def good : Formula (J ⊕ I ⊕ E) := .map (⨅ k, .comap ⊥ (n.equation k)) n.den ⊔ .map ⊤ (1 - own n.v)

theorem made_bad : Made .univ n.bad :=
  .sup (by rw [← Finset.sup_univ_eq_iSup]; exact Finset.sup_induction .bot (fun _ a _ => a.sup) fun _ _ => .map .top (mem_polys _)) (.map .top (mem_polys _))

theorem made_good : Made .univ n.good :=
  .sup (.map (by rw [← Finset.inf_univ_eq_iInf]; exact Finset.inf_induction .top (fun _ a _ => a.inf) fun _ _ => .comap .bot (mem_polys _)) (mem_polys _)) (.map .top (mem_polys _))

variable {n}

theorem Holds.tagged {Z : Ops _ V} {V'} {Y : Ops _ V'} {η C φ t} (h : n.Holds Z η) (k : IsImage C Z Y.space φ) (z : 0 ≤ C) (comm : ∀ a, Commute t (φ a))
    (wild : ∀ j, Y.act (of (.inl j)) = φ (of (.inl j))) (letter : ∀ l, Y.act (of (.inr l)) = φ (of (.inr l)) * t)
    (idem : Y.space.dim (Y.act (own n.o * own n.o - own n.o)).range = 0) : Y.space.dim (n.bad Y.tuple) ≤ C * η ∧ Y.space.dim ⊤ - Y.space.dim (n.good Y.tuple) ≤ C * η := by
  have one : φ (own n.o) = 1 := by simpa [sub_eq_zero] using k.zero h.one
  simp only [map_sub, map_mul, own, letter] at idem
  rw [one, one_mul] at idem
  have two {a b} (x : Y.act a = φ a * t) (y : Y.act b = φ b * t) : Y.act (a * b) = φ (a * b) * (t * t) := by rw [map_mul, map_mul, x, y, (comm b).mul_mul_mul_comm]
  have c (k i) : Y.act (n.c k i) = φ (n.c k i) * t := by simp only [c, map_sub, map_mul, own, wild, letter, sub_mul, mul_assoc]
  have error (i) : Y.act (n.error i) = φ (n.error i) * (t * t) := by simp only [error, map_sub, map_sum, two (letter _) (letter _), two (letter _) (c _ _), sub_mul, Finset.sum_mul]
  have den : Y.act n.den = φ n.den * (t * t) := by simp only [den, map_sum, two (letter _) (letter _), Finset.sum_mul]
  have solves (j) : Y.act (n.equation j) = 0 := by rw [← zero_mul (t * t), ← k.zero (h.solves j)]; simp only [equation, map_sum, two (c _ _) (letter _), Finset.sum_mul]
  have null (U) : Y.space.dim (U ⊔ (t * t - t).range) ≤ Y.space.dim U := by linarith [Y.space.dim_sup U (t * t - t).range, Y.space.dim_nonneg (U ⊓ (t * t - t).range)]
  have swap (a v) : φ a (t v) = t (φ a v) := (LinearMap.congr_fun (comm a) v).symm
  constructor
  · refine (Y.space.dim_mono (sup_le_sup ?_ ?_)).trans ((null _).trans ((k.image n.error).trans (mul_le_mul_of_nonneg_left h.small z)))
    · rw [iSup_apply]; exact iSup_mono fun i _ ⟨v, _, e⟩ => ⟨_, (LinearMap.congr_fun (error i) v).symm.trans e⟩
    rintro _ ⟨v, -, rfl⟩
    have := LinearMap.congr_fun (k.zero h.source) v
    simp only [mul_sub, mul_one, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, sub_eq_zero] at this
    exact ⟨-φ (shared n.s) v, show _ = Y.act _ v by simp [letter, swap, ← this, neg_add_eq_sub]⟩
  refine le_trans (sub_le_sub Y.space.dim_top.le ((Y.space.dim_mono ?_).trans (null _))) ((k.coker ..).trans (mul_le_mul_of_nonneg_left h.large z))
  have mem (a b c) : Y.act n.den a + Y.act (1 - own n.v) b + (t * t - t) c ∈ n.good Y.tuple ⊔ (t * t - t).range :=
    Submodule.add_mem_sup (Submodule.add_mem_sup ⟨a, by rw [iInf_apply]; exact (Submodule.mem_iInf _).2 fun j => LinearMap.congr_fun (solves j) a, rfl⟩ ⟨b, trivial, rfl⟩) ⟨c, rfl⟩
  refine sup_le ?_ ?_ <;> rintro _ ⟨v, rfl⟩
  · convert mem v (φ n.den v - t (φ n.den v)) (-φ n.den v - φ (own n.v) (φ n.den v)) using 1
    simp [den, letter, swap]; abel
  · convert mem 0 (v - φ (own n.v) v + t (φ (own n.v) v)) (φ (own n.v) (φ (own n.v) v)) using 1
    simp [letter, swap]; abel

end LetterIndexData

namespace Case

variable {α : Type*} {K Φ Arr : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Q : Set Site} {c : NNReal} {count : Q.Countable} {b : Blocks Q} {part : Fin 3 → Option B}
  {𝓘 : Ultrafilter α} {𝒰 : Ultrafilter (Tuple (Words.Sym (Name K Φ Arr J I E) Φ))} {n : LetterIndexData J I E} {η δ : ℝ}

abbrev unlifted (X : Case K Φ Arr B J I E Q) : Ops (J ⊕ I ⊕ E) X.P.V := X.single.comap (.inr <| onPart 0 ·)

theorem dim_lift (X : Case K Φ Arr B J I E Q) (h : n.Holds X.unlifted η) (p)
    (idem : letI e : FreeRing (Slot J I E) := .of (.inr (p, .inl n.o)); (X.lift part).type (.image (e * e - e)) = 0) : letI Y := (X.lift part).comap (onPart p)
    Y.space.dim (n.bad Y.tuple) ≤ X.R.C * η ∧ Y.space.dim ⊤ - Y.space.dim (n.good Y.tuple) ≤ X.R.C * η := by
  obtain ⟨_, W, φ, image, comm, eq⟩ := X.R.exists_image (X.single.comap .inl) X.unlifted.op fun g => Ops.isHom_iff.2 fun a _ => Pair.commute <| by
    obtain j | l := g
    exacts [X.comm j _ ((lies_move _ (Nominal.lies _)).mono (by simpa using X.F.aside.subset_compl_left)), (X.F.comm l a).map X.P.φ]
  let tag : J ⊕ I ⊕ E → FreeRing B := Sum.elim 1 fun _ => (part p).elim 0 .of
  let Y : Ops _ _ := ⟨W.space, fun g => φ (of g) * W.act (tag g)⟩
  replace eq : ((X.lift part).comap (onPart p)).type = Y.type := .trans (congrArg (fun ω => Ops.type ⟨_, ω⟩) (funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩))) (eq tag)
  have same {U} (m : Made .univ U) : (X.lift part).space.dim (U ((X.lift part).comap (onPart p)).tuple) = Y.space.dim (U Y.tuple) :=
    let ⟨s, e⟩ := Ops.exists_system m; by rw [e, e]; exact congrFun eq s
  have := h.tagged (Y := Y) image X.R.C.2 (comm · ((part p).elim 0 .of) |>.symm) (by simp [Ops.act, Y, tag]) (fun _ => FreeRing.lift_of ..) <| by
    rw [← Ops.type_image, ← eq]; simpa [Ops.type_image, Ops.act, onPart] using idem
  exact ⟨(same n.made_bad).trans_le this.1, (congrArg₂ _ (same .top) (same n.made_good)).trans_le this.2⟩

theorem IsLimit.definesAt {X : α → Case K Φ Arr B J I E Q} (h : IsLimit c count b part (map X 𝓘) 𝒰) (z : 0 ≤ δ)
    (idem : ∀ i p, letI e : FreeRing (Slot J I E) := .of (.inr (p, .inl n.o)); ((X i).lift part).type (.image (e * e - e)) = 0)
    (holds : ∀ᶠ i in 𝓘, ∃ η, n.Holds (X i).unlifted η ∧ (X i).R.C * η ≤ δ * (c * (X i).len)) : DefinesAt (views 𝒰 1) (views 𝒰 0) (.range .inl) (of (.inr n.s)) δ := by
  let j := FreeRing.map (inView K (J := J) (I := I) (E := E))
  have own (i) : j (LetterIndexData.own i) ∈ polys (.range .inl) := Subring.subset_closure ⟨_, ⟨.inl i, rfl⟩, (FreeRing.map_of (inView K) (.inr (.inl i))).symm⟩
  have wild (w) : j (of (.inl w)) ∈ polys (.range .inl) := Subring.subset_closure ⟨_, ⟨.inr (.inr w), rfl⟩, (FreeRing.map_of (inView K) (.inl w)).symm⟩
  have pos (i) : 0 ≤ c * (X i).len := mul_nonneg c.2 ((Mod.dim_nonneg _ ⊥).trans (Mod.dim_le ..))
  let R : Orders.Link _ := ⟨fun i : Option n.ι => j (i.elim (1 - LetterIndexData.own n.v) (LetterIndexData.own <| n.α ·)), fun i => j (i.elim 0 fun i => LetterIndexData.own n.o * LetterIndexData.own (n.β i)),
    fun k i => j (i.elim 0 (n.c k))⟩
  have bad (p l) : share (views 𝒰 p l) (R.error (of (.inr n.s))) ≤ δ := by
    refine (Orders.share_mono _ (Orders.Link.error_le ?_)).trans (le_of_tendsto (h.view p l n.made_bad)
      (holds.mono fun i ⟨_, h, le⟩ => div_le_of_le_mul₀ (pos i) z (((X i).dim_lift h p (idem i p)).1.trans le)))
    rintro Z _ _ ⟨x, c, rfl, rfl⟩
    have zero : ∑ i, ∑ k, Z.X.act (j (LetterIndexData.shared (n.y k))) (Z.X.act (j (n.c k i)) (x (some i))) = 0 :=
      Finset.sum_comm.trans (Finset.sum_eq_zero fun k _ => by rw [← map_sum]; exact (congrArg _ (by simpa [Tuple.row_apply, R] using c k)).trans (map_zero _))
    refine Submodule.mem_sup.2 ⟨∑ i, Z.X.act (j (n.error i)) (x (some i)), by rw [iSup_apply]; exact Submodule.sum_mem_iSup fun i => ⟨_, trivial, rfl⟩,
      Z.X.act (j _) (x none), ⟨_, trivial, rfl⟩, ?_⟩
    simp [Tuple.row_apply, R, LetterIndexData.error, zero, show j (LetterIndexData.shared n.s) = of (.inr n.s) from FreeRing.map_of ..]; abel
  refine ⟨R, ?_, fun l => ⟨bad 1 l, bad 0 l, ?_⟩⟩
  · rintro (_ | i) <;> simp only [R, Option.elim, LetterIndexData.c, map_sub, map_mul, map_one, map_zero]
    exacts [⟨sub_mem (one_mem _) (own _), zero_mem _, fun _ => zero_mem _⟩, ⟨own _, mul_mem (own _) (own _), fun _ => sub_mem (mul_mem (wild _) (own _)) (own _)⟩]
  rw [Orders.excess, top_sup_eq]
  refine (sub_le_sub_left (Orders.share_mono _ fun Z v m => ?_) _).trans (le_of_tendsto ((h.view 1 l (T := .univ) .top).sub (h.view 1 l n.made_good))
    (holds.mono fun i ⟨_, h, le⟩ => (sub_div ..).ge.trans (div_le_of_le_mul₀ (pos i) z (((X i).dim_lift h 1 (idem i 1)).2.trans le))))
  obtain ⟨_, ⟨a, k, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
  rw [iInf_apply] at k
  refine Orders.Link.mem_push.2 ⟨_, trivial, fun i => i.elim b fun i => Z.X.act (j (LetterIndexData.shared (n.x i))) a, fun e => ?_, rfl, ?_⟩
  · simpa [Tuple.row_apply, R, LetterIndexData.equation] using show Z.X.act (j (n.equation e)) a = 0 from (Submodule.mem_iInf _).1 k e
  · exact show _ = Z.X.act (j n.den) a + Z.X.act (j (1 - LetterIndexData.own n.v)) b by simp [Tuple.row_apply, R, LetterIndexData.den, add_comm]

end Case

end FormsAsCovers.Summit.Far.Words
