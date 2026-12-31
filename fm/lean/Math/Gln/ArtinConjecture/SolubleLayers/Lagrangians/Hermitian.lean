import Mathlib
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module Submodule

class Quad (F : Type) [Field F] [StarRing F] : Prop where
  two : (2 : F) ≠ 0
  imag : ∃ δ : F, δ ≠ 0 ∧ star δ = -δ

class Herm (F : outParam Type) [Field F] [StarRing F] (V : Type) [AddCommGroup V] [Module F V] where
  form : V → V → F
  add_left : ∀ x y z, form (x + y) z = form x z + form y z
  smul_left : ∀ (c : F) x y, form (c • x) y = c * form x y
  conj : ∀ x y, star (form x y) = form y x
  nondeg : ∀ x, (∀ y, form x y = 0) → x = 0
attribute [simp] Herm.add_left Herm.smul_left Herm.conj
set_option hygiene false in
scoped notation "⟪" x ", " y "⟫" => Herm.form (F := F) x y

variable {F V : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [AddCommGroup V] [Module F V] [Herm F V]

lemma exists_norm {a : F} (ha : star a = a) : ∃ c : F, c * star c = a := by
  classical
  obtain ⟨δ, h0, hδ⟩ := Quad.imag (F := F)
  let d : selfAdjoint F := ⟨-(δ * δ), by simp [selfAdjoint.mem_iff, hδ]⟩
  have hd : d ≠ 0 := fun h => by simpa [d, h0] using congrArg Subtype.val h
  have h2 : ringChar (selfAdjoint F) ≠ 2 := fun h => Quad.two (F := F) (by
    have := ringChar.Nat.cast_ringChar (R := selfAdjoint F)
    rw [h] at this; exact congrArg Subtype.val this)
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (Polynomial.degree_X_pow_sub_C two_pos (⟨a, ha⟩ : selfAdjoint F))
    (Polynomial.degree_C_mul_X_pow 2 hd) (FiniteField.odd_card_of_char_ne_two h2)
  refine ⟨x + δ * y, ?_⟩
  have h := congrArg Subtype.val h
  simp [d, hδ] at h ⊢; linear_combination h

@[simps] def hermitianFormLinearLeft (y : V) : V →ₗ[F] F := ⟨⟨fun x => ⟪x, y⟫, by simp⟩, by simp⟩
@[simp] lemma add_right (x y z : V) : ⟪z, x + y⟫ = ⟪z, x⟫ + ⟪z, y⟫ := star_injective (by simp)
@[simp] lemma smul_right (c : F) (x y : V) : ⟪x, c • y⟫ = star c * ⟪x, y⟫ := star_injective (by simp)
@[simp] lemma zero_left (x : V) : ⟪0, x⟫ = 0 := map_zero (hermitianFormLinearLeft x)
@[simp] lemma zero_right (x : V) : ⟪x, 0⟫ = 0 := star_injective (by simp)
@[simp] lemma neg_left (x y : V) : ⟪-x, y⟫ = -⟪x, y⟫ := map_neg (hermitianFormLinearLeft y) x
@[simp] lemma neg_right (x y : V) : ⟪x, -y⟫ = -⟪x, y⟫ := star_injective (by simp)
@[simp] lemma sub_left (x y z : V) : ⟪x - y, z⟫ = ⟪x, z⟫ - ⟪y, z⟫ := map_sub (hermitianFormLinearLeft z) x y
@[simp] lemma sub_right (x y z : V) : ⟪z, x - y⟫ = ⟪z, x⟫ - ⟪z, y⟫ := star_injective (by simp)
@[simp] lemma sum_left {ι : Type} (s : Finset ι) (x : ι → V) (y : V) : ⟪∑ i ∈ s, x i, y⟫ = ∑ i ∈ s, ⟪x i, y⟫ :=
  map_sum (hermitianFormLinearLeft y) _ _
@[simp] lemma sum_right {ι : Type} (s : Finset ι) (x : ι → V) (y : V) : ⟪y, ∑ i ∈ s, x i⟫ = ∑ i ∈ s, ⟪y, x i⟫ :=
  star_injective (by simp)
lemma orth_symm {x y : V} (h : ⟪x, y⟫ = 0) : ⟪y, x⟫ = 0 := star_injective (by simpa using h)
variable (F) in
lemma ext_left {x x' : V} (h : ∀ y, ⟪x, y⟫ = ⟪x', y⟫) : x = x' := sub_eq_zero.1 (Herm.nondeg (F := F) _ fun y => by simp [h])

def perp (S : Submodule F V) : Submodule F V where
  carrier := {x | ∀ y ∈ S, ⟪x, y⟫ = 0}
  zero_mem' := by simp
  add_mem' a b y hy := by simp [a y hy, b y hy]
  smul_mem' c x a y hy := by simp [a y hy]
variable {S S' A B : Submodule F V}
lemma mem_perp {x : V} : x ∈ perp S ↔ ∀ y ∈ S, ⟪x, y⟫ = 0 := Iff.rfl
lemma mem_perp_iff_le {x : V} : x ∈ perp S ↔ S ≤ LinearMap.ker (hermitianFormLinearLeft x) :=
  ⟨fun h y hy => orth_symm (h y hy), fun h _ hy => orth_symm (h hy)⟩
lemma le_perp_symm (h : S ≤ perp S') : S' ≤ perp S := fun x hx _ hy => orth_symm (h hy x hx)
lemma perp_anti (h : S ≤ S') : perp S' ≤ perp S := fun _ hx y hy => hx y (h hy)
lemma perp_sup : perp (S ⊔ S') = perp S ⊓ perp S' := by ext; simp [mem_perp_iff_le]
lemma mem_perp_span {x : V} {s : Set V} : x ∈ perp (span F s) ↔ ∀ y ∈ s, ⟪x, y⟫ = 0 :=
  ⟨fun h y hy => h y (subset_span hy), fun h => mem_perp_iff_le.2 (span_le.2 fun y hy => orth_symm (h y hy))⟩

structure MaxIso (A : Submodule F V) : Prop where
  iso : A ≤ perp A
  max : ∀ x ∈ perp A, ⟪x, x⟫ = 0 → x ∈ A
lemma MaxIso.eq_of_le (hA : MaxIso A) (hB : B ≤ perp B) (h : A ≤ B) : A = B :=
  h.antisymm fun x hx => hA.max x (perp_anti h (hB hx)) (hB hx x hx)

variable [Fintype V]
lemma riesz (f : V →ₗ[F] F) : ∃ y, ∀ x, ⟪x, y⟫ = f x := by
  obtain ⟨y, rfl⟩ := (Finite.injective_iff_surjective_of_equiv (f := hermitianFormLinearLeft (F := F) (V := V))
    (finBasis F V).toDualEquiv.toEquiv).1
    (fun x y h => ext_left F fun z => star_injective (by simpa using congr($h z))) f
  exact ⟨y, fun _ => rfl⟩

structure Frame (S : Submodule F V) (k : ℕ) where
  a : Fin k → V
  d : Fin k → V
  mem : ∀ i, a i ∈ S
  dual : ∀ i j, ⟪d i, a j⟫ = if i = j then 1 else 0
  sum : ∀ x ∈ S, ∑ i, ⟪x, d i⟫ • a i = x
lemma exists_frame {k : ℕ} (h : finrank F S = k) : Nonempty (Frame S k) := by
  let b := finBasisOfFinrankEq F S h
  have H : ∀ i, ∃ y : V, ∀ x : S, ⟪(x : V), y⟫ = b.repr x i := by
    intro i
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.coord i)
    obtain ⟨y, hy⟩ := riesz g
    exact ⟨y, fun x => (hy x).trans congr($hg x)⟩
  choose d hd using H
  refine ⟨fun i => b i, d, fun i => (b i).2, fun i j => ?_, fun x hx => ?_⟩
  · rw [← Herm.conj, hd]; by_cases h : i = j <;> simp [h]
  · lift x to S using hx
    simpa [hd, -Basis.sum_repr] using congrArg Subtype.val (b.sum_repr x)
lemma Frame.mem_perp {k : ℕ} (f : Frame S k) {x : V} : x ∈ perp S ↔ ∀ i, ⟪x, f.a i⟫ = 0 :=
  ⟨fun h i => h _ (f.mem i), fun h y hy => by rw [← f.sum y hy]; simp [h]⟩
lemma finrank_perp (S : Submodule F V) : finrank F S + finrank F (perp S) = finrank F V := by
  obtain ⟨f⟩ := exists_frame (S := S) rfl
  let l := LinearMap.pi fun i => hermitianFormLinearLeft (F := F) (f.a i)
  have h1 : LinearMap.ker l = perp S := by ext; simp [f.mem_perp, l, funext_iff]
  have h2 : LinearMap.range l = ⊤ := LinearMap.range_eq_top.2 fun c => ⟨∑ i, c i • f.d i, by ext; simp [l, f.dual]⟩
  rw [← l.finrank_range_add_finrank_ker, h1, h2]; simp
@[simp] lemma perp_perp (S : Submodule F V) : perp (perp S) = S :=
  (eq_of_le_of_finrank_eq (le_perp_symm le_rfl) (by have := finrank_perp S; have := finrank_perp (perp S); omega)).symm
lemma perp_inf : perp (S ⊓ S') = perp S ⊔ perp S' := by rw [← perp_perp (_ ⊔ _), perp_sup, perp_perp, perp_perp]

def NoPlane (S : Submodule F V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ⟪x, x⟫ = 0 → ⟪y, y⟫ = 0 → ⟪x, y⟫ = 0
lemma NoPlane.exists_gen (h : NoPlane S) : ∃ y ∈ S, ∀ x ∈ S, ∃ c : F, x - c • y ∈ perp S := by
  by_cases! h0 : ∀ y ∈ S, ⟪y, y⟫ = 0
  · exact ⟨0, S.zero_mem, fun x hx => ⟨0, fun y hy => by simpa using h x hx y hy (h0 x hx) (h0 y hy)⟩⟩
  obtain ⟨y, hy, h0⟩ := h0
  have h1 (x) (hx : x ∈ S) (o : ⟪x, y⟫ = 0) : ⟪x, x⟫ = 0 := by
    obtain ⟨c, hc⟩ := exists_norm (a := -⟪x, x⟫ / ⟪y, y⟫) (by simp)
    rw [eq_div_iff h0] at hc
    have := h (x + c • y) (S.add_mem hx (S.smul_mem c hy)) (x - c • y) (S.sub_mem hx (S.smul_mem c hy))
      (by simp [o, orth_symm o]; linear_combination hc) (by simp [o, orth_symm o]; linear_combination hc)
    simp [o, orth_symm o] at this
    exact mul_left_cancel₀ (Quad.two (F := F)) (by linear_combination this + hc)
  have o (x : V) : ⟪x - (⟪x, y⟫ / ⟪y, y⟫) • y, y⟫ = 0 := by simp [h0]
  have m (x) (hx : x ∈ S) : x - (⟪x, y⟫ / ⟪y, y⟫) • y ∈ S := S.sub_mem hx (S.smul_mem _ hy)
  refine ⟨y, hy, fun x hx => ⟨⟪x, y⟫ / ⟪y, y⟫, fun z hz => ?_⟩⟩
  have := h _ (m x hx) _ (m z hz) (h1 _ (m x hx) (o x)) (h1 _ (m z hz) (o z))
  rwa [sub_right, smul_right, o, mul_zero, sub_zero] at this
lemma NoPlane.finrank_le (h : NoPlane S) : finrank F S ≤ finrank F ↥(S ⊓ perp S) + 1 := by
  obtain ⟨y, hy, h⟩ := h.exists_gen
  have : S ≤ (S ⊓ perp S) ⊔ F ∙ y := fun x hx => let ⟨c, hc⟩ := h x hx
    mem_sup.2 ⟨_, ⟨S.sub_mem hx (S.smul_mem c hy), hc⟩, c • y, mem_span_singleton.2 ⟨c, rfl⟩, by simp⟩
  refine (finrank_mono this).trans ((finrank_add_le_finrank_add_finrank _ _).trans ?_)
  simpa using finrank_span_le_card (R := F) ({y} : Set V)
lemma MaxIso.noPlane (h : MaxIso A) : NoPlane (perp A) := fun _ hx y hy _ k => hx y (h.max y hy k)
lemma MaxIso.exists_gen (h : MaxIso A) : ∃ y ∈ perp A, ∀ x ∈ perp A, ∃ c : F, x - c • y ∈ A := by
  simpa using h.noPlane.exists_gen
lemma MaxIso.finrank (h : MaxIso A) : finrank F A = finrank F V / 2 := by
  have h1 := h.noPlane.finrank_le
  rw [perp_perp, inf_eq_right.2 h.iso] at h1
  have := finrank_perp A; have := finrank_mono h.iso; omega
lemma iso_sup (hA : A ≤ perp A) (hB : B ≤ perp B) (h : B ≤ perp A) : A ⊔ B ≤ perp (A ⊔ B) := by
  simp [perp_sup, hA, hB, h, le_perp_symm h]
lemma exists_maxIso (h : A ≤ perp A) : ∃ B, A ≤ B ∧ MaxIso B := by
  obtain ⟨B, h1, h2⟩ := exists_maximal_ge_of_wellFoundedGT (fun B : Submodule F V => B ≤ perp B) A h
  refine ⟨B, h1, h2.1, fun x hx h0 => h2.2 (y := B ⊔ F ∙ x) (iso_sup h2.1 ?_ ?_) le_sup_left (mem_sup_right (mem_span_singleton_self x))⟩
  · simpa [mem_perp_span] using h0
  · simpa using hx
lemma maxIso_of_finrank (h : A ≤ perp A) (hd : finrank F V / 2 ≤ finrank F A) : MaxIso A := by
  obtain ⟨B, h1, h2⟩ := exists_maxIso h
  rwa [eq_of_le_of_finrank_le h1 (h2.finrank ▸ hd)]
lemma MaxIso.perp_eq (h : MaxIso A) (he : Even (Module.finrank F V)) : perp A = A :=
  (eq_of_le_of_finrank_le h.iso (by have := finrank_perp A; have := h.finrank; grind)).symm

lemma good_of_noPlane {b : ℕ} (z : Fin b → V) (hV : 2 * b < finrank F V) (h : NoPlane (perp (span F (Set.range z)))) :
    finrank F V = 2 * b + 1 ∧ LinearIndependent F z ∧ MaxIso (span F (Set.range z)) := by
  set Z := span F (Set.range z)
  have h1 := h.finrank_le
  rw [perp_perp] at h1
  have h2 := finrank_perp Z
  have h3 : finrank F Z ≤ b := (finrank_range_le_card z).trans (by simp)
  have h4 := finrank_mono (inf_le_right : perp Z ⊓ Z ≤ Z)
  refine ⟨by omega, linearIndependent_iff_card_eq_finrank_span.2 ?_,
    maxIso_of_finrank (inf_eq_right.1 (eq_of_le_of_finrank_le inf_le_right (by omega))) (by omega)⟩
  change _ = finrank F Z
  rw [Fintype.card_fin]; omega

variable (F V) in
def Uni : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫}
  one_mem' _ _ := rfl
  mul_mem' a b x y := (a _ _).trans (b x y)
  inv_mem' {g} a x y := by rw [← a]; simp
@[simp] lemma Uni.form (g : Uni F V) (x y : V) : ⟪g.1 x, g.1 y⟫ = ⟪x, y⟫ := g.2 x y
def Uni.of (g : V →ₗ[F] V) (h : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫) : Uni F V :=
  ⟨.ofInjectiveEndo g fun x y e => ext_left F fun z => by rw [← h, e, h], h⟩
@[simp] lemma Uni.of_apply (g : V →ₗ[F] V) (h) (x : V) : (Uni.of g h).1 x = g x := rfl
lemma Uni.ext {g g' : Uni F V} (h : ∀ x, g.1 x = g'.1 x) : g = g' := Subtype.ext (LinearEquiv.ext h)
lemma form_unit (t : unitary F) (x y : V) : ⟪t.1 • x, t.1 • y⟫ = ⟪x, y⟫ := by simp [← mul_assoc]
variable (V) in
def scal : unitary F →* Uni F V := .mk' (fun t => Uni.of (t.1 • LinearMap.id : V →ₗ[F] V) (form_unit t))
  fun s t => Uni.ext fun x => by exact (mul_smul s.1 t.1 x :)
@[simp] lemma scal_apply (t : unitary F) (x : V) : (scal V t).1 x = t.1 • x := rfl
end ArtinSoluble.T.Weil
