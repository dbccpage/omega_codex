import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.LGroup

open NumberField Filter RamanujanSelberg Topology Function
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms.ArtinTransfer
open GeneralLinearForms.Twisted Pre WreathCycleRepresentatives

theorem cycles {Γ X Y C : Type} [Group Γ] [Fintype X] [MulAction Γ X] [CommGroup C] (k : X → Γ → C) (hk : ∀ x w w', k x (w * w') = k (w' • x) w * k x w') (σ : Γ)
    (φ : Y → Y) (u : X → Y) (inj : Injective u) (h : ∀ x, u (σ • x) = φ (u x)) :
    ∃ T : Finset X, Reps φ (Set.range u) (T.image u) ∧ ∏ x, k x σ = ∏ y ∈ T, k y (σ ^ minimalPeriod φ (u y)) ∧ ∀ y, σ ^ minimalPeriod φ (u y) • y = y := by
  obtain ⟨T, hT⟩ := reps (X := X) σ
  have it : ∀ k x, φ^[k] (u x) = u ((σ • ·)^[k] x) := fun k x => ((Semiconj.iterate_right (f := u) (ga := (σ • ·)) (gb := φ) h k) x).symm
  have mp (y) : minimalPeriod φ (u y) = minimalPeriod (σ • ·) y := minimalPeriod_eq_minimalPeriod_iff.2 fun k => by simp only [IsPeriodicPt, IsFixedPt, it, inj.eq_iff]
  simp only [mp]
  refine ⟨T, ⟨by simp, ?_⟩, ?_, fix σ⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, ⟨hy, n, e⟩, uq⟩ := hT.2 x trivial
    refine ⟨u y, ⟨Finset.mem_image_of_mem _ hy, n, (it n y).trans (congrArg u e)⟩, fun z ⟨hz, m, e'⟩ => ?_⟩
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hz
    exact congrArg u (uq z ⟨hz', m, inj ((it m z).symm.trans e')⟩)
  obtain ⟨ρ, κ, h1, h2, -⟩ := maps hT
  have tel (n : ℕ) (y) : k y (σ ^ n) = ∏ m ∈ Finset.range n, k (σ ^ m • y) σ := by
    induction n with
    | zero => simpa using hk y 1 1
    | succ n a => rw [pow_succ', hk, a, Finset.prod_range_succ, mul_comm]
  rw [← Finset.prod_fiberwise_of_maps_to (g := ρ) fun x _ => (h1 x).1]
  refine Finset.prod_congr rfl fun y hy => ?_
  have e : (Finset.univ.filter fun x => ρ x = y) = (Finset.range (minimalPeriod (σ • ·) y)).image fun k => σ ^ k • y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro rfl
      exact ⟨_, Nat.mod_lt (κ x) (pos σ _), by rw [MulAction.pow_smul_mod_minimalPeriod, (h1 x).2]⟩
    · rintro ⟨k, -, rfl⟩
      exact h2 y hy k
  rw [e, Finset.prod_image, tel]
  intro k a l b c
  simpa [Nat.mod_eq_of_lt (Finset.mem_range.1 a), Nat.mod_eq_of_lt (Finset.mem_range.1 b)] using mod σ c

variable {F : Pre} {E N : Type} [Field E] [NumberField E] [Field N] [NumberField N] (f : E →+* N) (i : N →+* Qbar)

abbrev X : Type := {j : N →+* Qbar // j.comp f = i.comp f}
instance : MulAction (F.H (i.comp f)) (X f i) where
  smul w j := ⟨F.act w j.1, by rw [← act_comp, j.2]; exact mem_H_iff.1 w.2⟩
  one_smul _ := Subtype.ext act_one
  mul_smul _ _ _ := Subtype.ext act_mul

variable {f i} (B : F.Basic) {y : (N →+* Qbar) → F.W} (hy : ∀ j, F.act (y j) i = j)
variable (y) in
def k (j : X f i) (w : F.H (i.comp f)) : IC N := F.a i ((y (F.act w j))⁻¹ * w * y j)
include hy
theorem mem (j) (w : F.W) : (y (F.act w j))⁻¹ * w * y j ∈ F.H i := by rw [mul_assoc, ← act_eq_iff, act_mul, hy, hy]
include B
theorem k_mul (j : X f i) (w w') : k y j (w * w') = k y (w' • j) w * k y j w' := by
  rw [k, k, k, ← (B.2 N i).mul _ (mem hy _ _) _ (mem hy _ _), Subgroup.coe_mul, act_mul, show (w' • j).1 = F.act w' j from rfl]
  simp only [mul_assoc, mul_inv_cancel_left]
theorem k_fixed {j : X f i} {w : F.H (i.comp f)} (h : w • j = j) : w.1 ∈ F.H j.1 ∧ k y j w = F.a j.1 w := by
  have e : F.act w j.1 = j := congrArg Subtype.val h
  refine ⟨mem_H_iff.2 e, ?_⟩
  rw [k, ← (B.2 N i).conj (y j) _ (mem hy _ _), hy, e]
  simp [mul_assoc]
def ver : F.H (i.comp f) →ₜ* IC N :=
  ⟨.mk' (fun w => ∏ j, k y j w) fun w w' => by
    simp only [k_mul B hy, Finset.prod_mul_distrib]
    rw [← Equiv.prod_comp (MulAction.toPerm w') fun j => k y j w]; rfl,
  continuous_finsetProd _ fun j _ => (B.2 N i).proper.continuous.comp' (f := fun w : F.H (i.comp f) => (⟨(y (F.act w j))⁻¹ * w * y j, mem hy j w⟩ : F.H i)) <|
    Continuous.subtype_mk (((((isLocallyConstant_act.comp y).continuous.comp continuous_subtype_val).inv).mul continuous_subtype_val).mul continuous_const) _⟩
theorem ver_apply_eq_prod (w : F.H (i.comp f)) : ver B hy w = ∏ j, k y j w := rfl

omit B hy in
theorem isChar {Γ : Type} [Group Γ] [TopologicalSpace Γ] (χ : Γ →ₜ* Circle) : Automorphic.IsChar 1 fun g => (χ g : ℂ) := by
  refine ⟨(Matrix.scalar (Fin 1)).toMonoidHom.comp (Circle.coeHom.comp χ.toMonoidHom), ?_, fun g => Matrix.mem_unitaryGroup_iff.2 ?_, fun g => by simp; rfl⟩
  · exact (continuous_pi fun _ => continuous_subtype_val.comp χ.continuous).matrix_diagonal
  · ext a b
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    simp [Matrix.mul_apply, Complex.mul_conj', show ‖Circle.coeHom (χ g)‖ = 1 from (χ g).norm_coe]

end GeneralLinearForms.WeilForms.ArtinTransfer
