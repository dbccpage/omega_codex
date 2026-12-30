import Gln.GaussianModel.Arakelov.MatrixModules.MatrixRank
import Gln.GaussianModel.Arakelov.MatrixModules.KoszulExactness
import Gln.GaussianModel.Arakelov.MatrixModules.LocalSummands

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Legs
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal

namespace Graded
variable {G G' A A' K σ : Type} [AddCommGroup G] [AddCommGroup G'] [Ring A] [Ring A'] [Ring K] [LinearOrder σ] {𝒜 : Graded G A} {𝒜' : Graded G' A'}
  {S T U : 𝒜.Mod K} (μ : Gauge K) {φ : S.Hom T} {ψ : T.Hom U}

theorem Mod.homology_retract (φ : S.Hom T) (ψ : T.Hom S) (h : ∀ a m, ψ a (φ a m) = m) (s : σ → A) (d) : S.homology μ s d ≤ T.homology μ s d :=
  μ.le_of_map (.pi fun V => φ _ ∘ₗ .proj V) (fun m (z : _ = _) => funext fun V => (φ.koszul m V).symm.trans (by simp [z])) fun _ _ ⟨b, e⟩ =>
    ⟨_, funext fun V => (ψ.koszul b V).symm.trans (e ▸ h ..)⟩

theorem Mod.homology_comap (T : 𝒜.Mod K) (p : 𝒜'.Map 𝒜) (e h) {s : σ → A'} {d} (m : ∀ V, ∀ j ∈ V, s j ∈ 𝒜'.deg (d V - d (Finset.erase V j))) :
    (T.comap p e h).homology μ s d = T.homology μ (p.ring <| s ·) (e <| d ·) := by
  have : (T.comap p e h).koszul s d = T.koszul (p.ring <| s ·) (e <| d ·) := congrArg _ (funext fun V => Finset.sum_congr rfl fun j k => by simp [m V j k])
  rw [homology, this]; rfl

theorem Axes.form_mem {r} (x : 𝒜.Axes r) (a) (V : Finset _) (j) (h : j ∈ V) : x.form j ∈ 𝒜.deg (x.from a V - x.from a (V.erase j)) := by
  simpa [Axes.from, ← Finset.card_erase_add_one h, -Finset.card_erase_of_mem, add_smul] using x.mem j

namespace Rep
variable (ρ : 𝒜.Rep 𝒜') {a : G'}

@[simp] theorem coe_map (m) : Subtype.val (ρ.map φ a m) = φ _ ∘ m.1 := rfl

variable (T) in
def proj (a : G') : (ρ.κ a → T (ρ.deg a)) →ₗ[K] ρ.obj T a := .codRestrict _ _ (ρ.mat_mem T (one_mem a))
theorem proj_val (m : ρ.obj T a) : ρ.proj T a m.1 = m := Subtype.ext m.2
theorem map_proj (m) : ρ.map φ a (ρ.proj S a m) = ρ.proj T a (φ _ ∘ m) := Subtype.ext (φ.map_mat m)

theorem mem_range {m : ρ.obj T a} : m ∈ (ρ.map φ a).range ↔ ∀ k, m.1 k ∈ (φ _).range :=
  ⟨fun ⟨s, e⟩ k => ⟨s.1 k, e ▸ rfl⟩, fun h => ⟨ρ.proj S a (h · |>.choose), by rw [map_proj]; exact (congrArg _ (funext (h · |>.choose_spec))).trans (ρ.proj_val m)⟩⟩

theorem injective (h : Injective (φ (ρ.deg a))) : Injective (ρ.map φ a) := fun _ _ e => Subtype.ext (h.comp_left (congrArg Subtype.val e))
theorem surjective (h : Surjective (φ (ρ.deg a))) : Surjective (ρ.map φ a) := fun _ => ρ.mem_range.2 fun _ => h _
theorem exact (h : Exact (φ (ρ.deg a)) (ψ _)) : Exact (ρ.map φ a) (ρ.map ψ a) := fun _ =>
  Subtype.ext_iff.trans (funext_iff.trans ((forall_congr' fun _ => h _).trans ρ.mem_range.symm))
theorem short (h : Mod.Short φ ψ (ρ.deg a)) : Mod.Short (ρ.map φ) (ρ.map ψ) a := ⟨ρ.injective h.1, ρ.exact h.2, ρ.surjective h.3⟩

theorem length_le : (ρ.obj T).length μ a ≤ card (ρ.κ a) * T.length μ (ρ.deg a) := (μ.top_bot_subtype _).trans_le ((μ.mono_left le_top).trans (T.length_rows μ).le)

end Rep
end Graded

variable {τ : Scale} {A G K Λ σ : Type} [CommRing A] [AddCommGroup G] [Ring K] [Fintype Λ] {U V W : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)] {C : Forms τ A G} {a b c a' b' : G} {r n : ℕ}
  {f f' : ∀ i, Matrix (V i) (W i) A} {g : ∀ i, Matrix (U i) (V i) A}

variable (C) in
@[simps] def Forms.shift (e : Site ↪ Site) : C.graded.Map C.graded := ⟨Legs.shift e, .id G, (shift_mem · e)⟩

namespace Layout
variable (L : Layout Λ) (P : Place Λ V) (Q : Place Λ W)

theorem commute (x : Legs τ A) (k n) : Commute (shift L.spare x) (P.mat L.legs Q f k n) := x.ind fun x => mk_congr fun i =>
  show Commute (Rows.shift L.spare (x i)) (Place.stage ..) by
    rw [Place.stage_apply]
    refine .sum_right _ _ _ fun _ _ => .sum_right _ _ _ fun _ _ => ?_
    split_ifs; exacts [(Rows.commute_shift L.ne ..).symm.mul_right (Rows.commute_scalar ..).symm, .zero_right _]

theorem mul_smul {ι : Type} (x : Legs τ A) (m : Matrix Q.κ ι (Legs τ A)) : P.mat L.legs Q f * shift L.spare x • m = shift L.spare x • (P.mat L.legs Q f * m) := by
  ext; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, (L.commute P Q ..).left_comm]

variable (C) in
abbrev times : C.graded.Rep C.graded where
  κ _ := P.κ
  deg a := a
  mat _ _ := .mk' (shift L.spare · • P.mat L.legs P fun _ => 1) (by simp [add_smul])
  maps h _ _ := C.graded.mul_mem (shift_mem h _) (P.mat_mem P (.one C.one) ..)
  mul _ _ := by simp [L.mul_smul, Place.mat_mul, smul_smul]

end Layout

namespace Graded.Mod
variable (T : C.graded.Mod K) {S : C.graded.Mod K} (μ : Gauge K) (L : Layout Λ) (O : Place Λ U) (P : Place Λ V) (Q : Place Λ W) {x : Legs τ A}

def times : C.graded.Mod K := (L.times C P).obj T

theorem coe_times_act (h : x ∈ C.graded.deg (b - a)) (m) (k) : ((T.times L P).act a b x m).1 k = T.act a b (shift L.spare x) (m.1 k) := by
  conv_rhs => rw [← show _ = m.1 from m.2]
  refine (congrFun ((L.times C P).coe_act T h m) k).trans ?_
  simp only [mat_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T.act_act ((L.times C P).maps (Rep.one_mem a) j k) (shift_mem h _)]; simp [(L.commute P P ..).eq]

theorem homology_times [LinearOrder σ] {y : σ → τ → A} {d} (m : ∀ V, ∀ j ∈ V, const (y j) ∈ C.graded.deg (d V - d (Finset.erase V j))) :
    (T.times L P).homology μ (const <| y ·) d ≤ card P.κ * T.homology μ (const <| y ·) d := by
  refine (homology_retract μ (T := pi fun _ : P.κ => T.comap (C.shift L.spare) fun a => a) (.of (fun _ => Submodule.subtype _) fun _ _ _ h _ => funext fun _ => ?_)
    (.of ((L.times C P).proj T) fun a b x h m => Subtype.ext (funext fun k => ?_)) (fun _ => (L.times C P).proj_val) ..).trans ((homology_pi ..).trans ?_)
  · exact (T.coe_times_act L P h ..).trans (by simp [h])
  · refine (T.mat_apply ..).trans (.symm ((T.coe_times_act L P h ..).trans ((congrArg _ (T.mat_apply ..)).trans ((map_sum ..).trans (Finset.sum_congr rfl fun j _ => ?_)))))
    have u (a) := (L.times C P).maps (Rep.one_mem a) j k
    simp only [h, dite_true, LinearMap.pi_apply, LinearMap.comp_apply, Forms.shift_ring]
    rw [T.act_act (u a) (shift_mem h _), T.act_act (shift_mem h _) (u b)]; simp [(L.commute P P ..).eq]
  · simp [homology_comap _ _ _ _ _ m]

theorem koszulDefect_times_le (x : C.Axes r) : (T.times L P).koszulDefect μ x.graded a ≤ card P.κ * T.koszulDefect μ x.graded a := T.homology_times μ L P (x.graded.form_mem a)

open scoped Classical in
def arrow (a b : G) (f : ∀ i, Matrix (V i) (W i) A) : T.times L P a →ₗ[K] T.times L Q b :=
  if h : Entries (C.deg (b - a)) f then (T.mat a b (P.mat L.legs Q f)).restrict fun m _ =>
    (T.mat_mat (P.maps Q h) ((L.times C Q).maps (Rep.one_mem b)) m).trans (by simp [Place.mat_mul]) else 0

variable {T L O P Q}

theorem coe_arrow (h : Entries (C.deg (b - a)) f) (m) : (T.arrow L P Q a b f m).1 = T.mat a b (P.mat L.legs Q f) m.1 := by rw [arrow, dite_eq_left h]; rfl

theorem arrow_congr (h : Entries (C.deg (b - a)) f) (e : ∀ᶠ i in τ.𝒰, f i = f' i) (m) : T.arrow L P Q a b f m = T.arrow L P Q a b f' m :=
  Subtype.ext (by rw [coe_arrow h, coe_arrow (h.congr e), P.mat_congr Q e])

@[simp] theorem arrow_zero (m) : T.arrow L P Q a b (fun _ => 0) m = 0 := Subtype.ext ((coe_arrow .zero m).trans (by simp))

theorem arrow_add (h : Entries (C.deg (b - a)) f) (k : Entries (C.deg (b - a)) f') (m) : T.arrow L P Q a b (fun i => f i + f' i) m = T.arrow L P Q a b f m + T.arrow L P Q a b f' m :=
  Subtype.ext (by rw [coe_arrow (h.add k), P.mat_add, T.mat_add (P.maps Q h) (P.maps Q k), ← coe_arrow h, ← coe_arrow k]; rfl)

theorem arrow_arrow (h : Entries (C.deg (b - a)) g) (k : Entries (C.deg (c - b)) f) (m) :
    T.arrow L P Q b c f (T.arrow L O P a b g m) = T.arrow L O Q a c (fun i => g i * f i) m :=
  Subtype.ext (by rw [coe_arrow k, coe_arrow h, coe_arrow (h.comp P k), T.mat_mat (O.maps P h) (P.maps Q k), Place.mat_mul])

theorem arrow_smul {y} (h : C.deg (b - a) y) (m) : T.arrow L P P a b (fun i => y i • 1) m = (T.times L P).act a b (const y) m :=
  Subtype.ext ((coe_arrow (.smul (.one C.one) (C.mul_mem h ·)) m).trans (.trans (by simp [Place.mat_smul]) ((L.times C P).coe_act T (const_mem h) m).symm))

theorem arrow_act (h : Entries (C.deg (b - a)) f) (k : x ∈ C.graded.deg (a' - a)) (e : a' - a = b' - b) (m) :
    T.arrow L P Q a' b' f ((T.times L P).act a a' x m) = (T.times L Q).act b b' x (T.arrow L P Q a b f m) := Subtype.ext <| by
  have h' : Entries (C.deg (b' - a')) f := h.cast (by grind)
  rw [coe_arrow h']; erw [Rep.coe_act _ T k, Rep.coe_act _ T (cast k e)]
  rw [coe_arrow h, T.mat_mat ((L.times C P).maps k) (P.maps Q h'), T.mat_mat (P.maps Q h) ((L.times C Q).maps (cast k e))]
  simp [L.mul_smul, Place.mat_mul]

theorem map_arrow (φ : S.Hom T) (h : Entries (C.deg (b - a)) f) (m) : (L.times C Q).map φ b (S.arrow L P Q a b f m) = T.arrow L P Q a b f ((L.times C P).map φ a m) :=
  Subtype.ext (by rw [Rep.coe_map, coe_arrow h, coe_arrow h, φ.map_mat]; rfl)

theorem length_range (h : Entries (C.deg (b - a)) f) (e : card Λ = n := by simp) : μ (T.arrow L P Q a b f).range ⊥ = T.rank μ n a b f := by
  rw [T.rank_eq μ L.legs P Q h e]
  refine le_antisymm (μ.le_of_map (Submodule.subtype _) (by rintro _ ⟨m, rfl⟩; exact ⟨_, (coe_arrow h m).symm⟩) fun _ _ h => Subtype.ext h) (μ.le_of_onto (Submodule.subtype _) ?_ (by simp))
  rintro _ ⟨m, rfl⟩
  exact ⟨_, ⟨(L.times C P).proj T a m, rfl⟩, (coe_arrow h _).trans ((T.mat_mat ((L.times C P).maps (Rep.one_mem a)) (P.maps Q h) m).trans (by simp [Place.mat_mul]))⟩

theorem length_times (e : card Λ = n := by simp) : (T.times L P).length μ a = T.rank μ n a a fun i => (1 : Matrix (V i) (V i) A) := by
  rw [← length_range μ (L := L) (P := P) (Q := P) (Entries.one C.one).cast e, LinearMap.range_eq_top.2 fun m => ⟨m, ?_⟩]
  simpa [← Pi.one_def] using arrow_smul (y := fun _ => 1) (b := a) (by simpa using C.one) m

@[simp] theorem arrow_one (m) : T.arrow L P P a a (fun _ => 1) m = m := by simpa [← Pi.one_def] using arrow_smul (y := fun _ => 1) (b := a) (by simpa using C.one) m

variable (T L) in
open Matrix in
theorem exists_blocks (R : Place Λ fun i => V i ⊕ W i) (P : Place Λ V) (Q : Place Λ W) (b) :
    ∃ (u : T.times L Q b →ₗ[K] T.times L R b) (v : _ →ₗ[K] T.times L P b), Injective u ∧ Exact u v ∧
      (∀ {U : τ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (O : Place Λ U) {c f}, Entries (C.deg (c - b)) f →
        T.arrow L R O b c f ∘ₗ u = T.arrow L Q O b c fun i => (f i).toRows₂) ∧
      ∀ {U : τ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (O : Place Λ U) {a f}, Entries (C.deg (b - a)) f →
        v ∘ₗ T.arrow L O R a b f = T.arrow L O P a b fun i => (f i).toCols₁ := by
  have e {V : τ → Type} [∀ i, DecidableEq (V i)] : Entries (C.deg (b - b)) fun i => (1 : Matrix (V i) (V i) A) := (Entries.one C.one).cast
  have u := (Entries.zero (W := V)).fromCols (e (V := W)); have u' := (Entries.zero (V := V)).fromRows (e (V := W))
  have v := (e (V := V)).fromRows (.zero (V := W)); have v' := (e (V := V)).fromCols (.zero (W := W))
  refine ⟨T.arrow L Q R b b fun _ => fromCols 0 1, T.arrow L R P b b fun _ => fromRows 1 0,
    LeftInverse.injective fun m => (arrow_arrow (Q := Q) u u' m).trans (by simp [fromCols_mul_fromRows]), fun m => ⟨fun z => ?_, ?_⟩,
    fun O c f h => LinearMap.ext fun m => (arrow_arrow u h m).trans ?_, fun O a f h => LinearMap.ext fun m => (arrow_arrow h v m).trans ?_⟩
  · have := arrow_add (Q := R) (b := b) (v.comp P v') (u'.comp Q u) m
    rw [← arrow_arrow (P := P) v v', z, map_zero, zero_add, ← arrow_arrow (P := Q) u' u] at this
    exact ⟨_, this.symm.trans (by simp only [fromRows_mul_fromCols, fromBlocks_add]; simp)⟩
  · rintro ⟨m, rfl⟩; exact (arrow_arrow u v m).trans (by simp [fromCols_mul_fromRows])
  all_goals congr 2; ext; simp [mul_apply, one_apply]

variable (T L P Q) in
def arrowHom (h : Entries (C.deg (b - a)) f) : ((T.times L P).twist a).Hom ((T.times L Q).twist b) :=
  .of (fun _ => T.arrow L P Q _ _ f) fun _ _ _ k => arrow_act h.cast (cast k) (by simp)

end Graded.Mod

namespace Forms.Axes
open Graded.Mod
variable (x : C.Axes r) (n)

structure IsSplit (a b : G) (f : ∀ i, Matrix (V i) (W i) A) : Prop where
  entries : Entries (C.deg (b - a)) f
  out (j) : ∃ h : ∀ i, Matrix (W i) (V i) A, Entries (C.deg (n • x.unit - (b - a))) h ∧ ∀ᶠ i in τ.𝒰, f i * h i * f i = x.val j i ^ n • f i

structure IsExact (a b c : G) (g : ∀ i, Matrix (U i) (V i) A) (f : ∀ i, Matrix (V i) (W i) A) : Prop where
  left : Entries (C.deg (b - a)) g
  right : Entries (C.deg (c - b)) f
  zero : ∀ᶠ i in τ.𝒰, g i * f i = 0
  out (j) : ∃ (h : ∀ i, Matrix (V i) (U i) A) (k : ∀ i, Matrix (W i) (V i) A), Entries (C.deg (n • x.unit - (b - a))) h ∧ Entries (C.deg (n • x.unit - (c - b))) k ∧
    ∀ᶠ i in τ.𝒰, h i * g i + f i * k i = x.val j i ^ n • 1

variable {x n} (T : C.graded.Mod K) (L : Layout Λ) (O : Place Λ U) (P : Place Λ V) (Q : Place Λ W)

theorem splits (h : Entries (C.deg (b - a)) f) {J} (l : J ≤ (T.arrowHom L P Q h).ker) (k : ∀ j, ∃ (p : _) (k : ∀ i, Matrix (W i) (V i) A), Entries (C.deg (n • x.unit)) p ∧
    Entries (C.deg (n • x.unit - (b - a))) k ∧ (∀ᶠ i in τ.𝒰, p i + f i * k i = x.val j i ^ n • 1) ∧ ∀ e m, T.arrow L P P (a + (-(n • x.unit) + e)) _ p m ∈ J e) :
    Splits x.graded n (T.arrowHom L P Q h).ker J := ⟨l, fun j => by
  obtain ⟨p, k, u, v, e, mem⟩ := k j
  refine ⟨.of (fun _ => T.arrow L P P _ _ p) fun _ _ _ k => arrow_act u.cast (Graded.cast k) (by simp), fun d m => ⟨mem d m, fun z => ?_⟩⟩
  have w := arrow_smul (b := a + d) (y := (x.val j · ^ n)) (by simpa using C.pow_mem (x.mem j) n) m
  rw [← arrow_congr (u.cast.add (h.comp Q v)) e, arrow_add u.cast (h.comp Q v), ← arrow_arrow (P := Q) (b := b + (-(n • x.unit) + d)) h.cast v.cast,
    show T.arrow L P Q _ _ f m = 0 from z, map_zero, add_zero, ← Pi.pow_def, map_pow] at w
  exact w⟩

theorem IsSplit.splits (h : x.IsSplit n a b f) : Splits x.graded n (T.arrowHom L P Q h.1).ker (T.arrowHom L P Q h.1).ker := Axes.splits T L P Q _ le_rfl fun j => by
  obtain ⟨k, v, e⟩ := h.out j
  have u : Entries (C.deg (n • x.unit)) fun i => x.val j i ^ n • 1 - f i * k i := .sub (.smul (.one C.one) (C.mul_mem (C.pow_mem (x.mem j) n) ·)) (h.1.comp Q v)
  exact ⟨_, k, u, v, by simp, fun _ m => (arrow_arrow u.cast h.1.cast m).trans
    ((arrow_congr (u.comp P h.1) (e.mono (by simp +contextual [Matrix.sub_mul])) m).trans (arrow_zero m))⟩

theorem IsExact.splits (h : x.IsExact n a b c g f) : Splits x.graded n (T.arrowHom L P Q h.right).ker (T.arrowHom L O P h.left).range := by
  refine Axes.splits T L P Q _ ?_ fun j => ?_
  · rintro _ _ ⟨m, rfl⟩
    exact (arrow_arrow h.left.cast h.right.cast m).trans ((arrow_congr (h.left.comp P h.right) h.zero m).trans (arrow_zero m))
  obtain ⟨p, k, u, v, e⟩ := h.out j
  exact ⟨_, k, u.comp O h.left, v, e, fun _ m => ⟨_, arrow_arrow u.cast h.left.cast m⟩⟩

theorem IsExact.range_le (h : x.IsExact n a b c g f) : (T.arrow L O P a b g).range ≤ (T.arrow L P Q b c f).ker := by
  rintro _ ⟨m, rfl⟩; exact (arrow_arrow h.left h.right m).trans ((arrow_congr (h.left.comp P h.right) h.zero m).trans (arrow_zero m))

theorem IsExact.gap_le (μ : Gauge K) (h : x.IsExact n a b c g f) : μ (T.arrow L P Q b c f).ker (T.arrow L O P a b g).range ≤
    Graded.Axes.cost r n * (card P.κ * T.defect μ x.graded (x.graded.near (Graded.Axes.span r n) {b})) := by
  conv_lhs => rw [← add_zero a, ← add_zero b, ← add_zero c]
  refine ((h.splits T L O P Q).le μ 0).1.trans (mul_le_mul' le_rfl (iSup₂_le ?_))
  rintro _ ⟨_, rfl, q, l, rfl⟩
  exact (koszulDefect_twist ..).trans_le ((T.koszulDefect_times_le μ L P x).trans (mul_le_mul' le_rfl (koszulInexactness_le_defect μ ⟨b, rfl, q, l, by simp⟩)))

end Forms.Axes
end Arakelov
