import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.ResidualEigenvector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}
variable {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}

def CongruenceLevelSubgroup₃ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (hS : ∀ w, w ∉ Z.SB) (w₁ : Pl k) : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :=
  PrescribedComponentSubgroup Z hS w₁ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2)

theorem level_iff_mem_congruenceLevelSubgroup (hS : ∀ w, w ∉ Z.SB) {w₁ : Pl k} {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} :
    IsInUnitaryLevel Z w₁ (hS w₁) u ↔ u ∈ CongruenceLevelSubgroup₃ Z hS w₁ := by
  refine ⟨fun hu => ⟨fun w => ?_, hu.2⟩, fun hu => ⟨fun w _ _ => hu.1 w, hu.2⟩⟩
  have h1 : prW w₁ u.1 ∈ Z.K w₁ := (cmp_mem_integralGLSubgroup Z hS w₁ u).1 (Km_le_integralGL hu.2)
  by_cases e1 : w = w₁
  · subst e1; exact h1
  by_cases e2 : w = cP w₁
  · subst e2; exact integral_conjPlace_of_integral Z h1
  exact hu.1 w e1 e2

structure Cls (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (hS : ∀ w, w ∉ Z.SB) (w₁ : Pl k) where
  R : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))
  γ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)
  x : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → R
  u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)
  u_mem : ∀ g, u g ∈ CongruenceLevelSubgroup₃ Z hS w₁
  eq : ∀ g, g = rationalUnitaryInclusion (γ g) * (x g).1 * u g
  uniq : ∀ g (γ' : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (x' : R), ∀ u' ∈ CongruenceLevelSubgroup₃ Z hS w₁, g = rationalUnitaryInclusion γ' * x'.1 * u' → x g = x' ∧ u g = u'

theorem cls_nonempty (hS : ∀ w, w ∉ Z.SB) (w₁ : Pl k) (hFin : HasFinitelyManyLevelClasses Z w₁ (hS w₁)) (hPicZeroTorsionFree : RationalPointsActFreely Z w₁ (hS w₁)) :
    Nonempty (Cls Z hS w₁) := by
  let Cv : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) → Prop := fun X =>
    ∀ g, ∃ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), ∃ x : X, ∃ u ∈ CongruenceLevelSubgroup₃ Z hS w₁, g = rationalUnitaryInclusion γ * x.1 * u
  have hex : ∃ m, ∃ X, Cv X ∧ X.card = m := by
    obtain ⟨X, hX⟩ := hFin
    refine ⟨_, X, fun g => ?_, rfl⟩
    obtain ⟨γ, x, hx, u, hu, e⟩ := hX g
    exact ⟨γ, ⟨x, hx⟩, u, (level_iff_mem_congruenceLevelSubgroup hS).1 hu, e⟩
  obtain ⟨R, hR, hc⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ R, ∀ x' ∈ R, ∀ (η : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), ∀ v ∈ CongruenceLevelSubgroup₃ Z hS w₁, x = rationalUnitaryInclusion η * x' * v → x = x' := by
    intro x hx x' hx' η v hv e
    by_contra hne
    refine Nat.find_min hex (m := (R.erase x).card) ?_ ⟨R.erase x, fun g => ?_, rfl⟩
    · rw [← hc]; exact Finset.card_erase_lt_of_mem hx
    obtain ⟨γ, ⟨y, hy⟩, u, hu, eg⟩ := hR g
    by_cases hyx : y = x
    · refine ⟨γ * η, ⟨x', Finset.mem_erase.2 ⟨Ne.symm hne, hx'⟩⟩, v * u, mul_mem hv hu, ?_⟩
      rw [eg]
      show rationalUnitaryInclusion γ * y * u = rationalUnitaryInclusion (γ * η) * x' * (v * u)
      rw [hyx, e, map_mul]; group
    · exact ⟨γ, ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩⟩, u, hu, eg⟩
  choose γ x u hu he using hR
  refine ⟨⟨R, γ, x, u, hu, he, fun g γ' x' u' hu' e => ?_⟩⟩
  have e2 : (x g).1 = rationalUnitaryInclusion ((γ g)⁻¹ * γ') * x'.1 * (u' * (u g)⁻¹) := by
    calc (x g).1 = (rationalUnitaryInclusion (γ g))⁻¹ * (rationalUnitaryInclusion (γ g) * (x g).1 * u g) * (u g)⁻¹ := by group
      _ = (rationalUnitaryInclusion (γ g))⁻¹ * (rationalUnitaryInclusion γ' * x'.1 * u') * (u g)⁻¹ := by rw [← he g, ← e]
      _ = _ := by rw [map_mul, map_inv]; group
  have hm := mul_mem hu' (inv_mem (hu g))
  have hx : x g = x' := Subtype.ext (hmin _ (x g).2 _ x'.2 _ _ hm e2)
  refine ⟨hx, ?_⟩
  rw [hx] at e2
  exact (mul_inv_eq_one.1 (hPicZeroTorsionFree _ _ _ ((level_iff_mem_congruenceLevelSubgroup hS).2 hm) e2.symm).2).symm

variable {p : ℕ} [Fact p.Prime] {κ : ℕ} {W₀ : Finset (Pl k)} {w₁ : Pl k} {dξ : ℕ} {hS : ∀ w, w ∉ Z.SB}

namespace Cls

variable (C : Cls Z hS w₁) (η : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p))

def ext (v : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Fin dξ → AutomorphyLiftingStatement.Ql p :=
  η (C.u g)⁻¹ *ᵥ fun r => v (C.x g, r)

theorem ext_form (v : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p) : IsPadicFormOfLevel Z w₁ (hS w₁) η (C.ext η v) := by
  refine ⟨fun γ g => ?_, fun u hu g => ?_⟩
  · obtain ⟨h1, h2⟩ := C.uniq (rationalUnitaryInclusion γ * g) (γ * C.γ g) (C.x g) _ (C.u_mem g)
      (by conv_lhs => rw [C.eq g]
          rw [map_mul]; group)
    simp only [ext, h1, h2]
  · obtain ⟨h1, h2⟩ := C.uniq (g * u) (C.γ g) (C.x g) _ (mul_mem (C.u_mem g) ((level_iff_mem_congruenceLevelSubgroup hS).1 hu))
      (by conv_lhs => rw [C.eq g]
          group)
    simp only [ext, h1, h2, mul_inv_rev, map_mul, Matrix.mulVec_mulVec]

theorem ext_at (v : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p) (x : C.R) (r : Fin dξ) : C.ext η v x.1 r = v (x, r) := by
  obtain ⟨h1, h2⟩ := C.uniq x.1 1 x 1 (one_mem _) (by simp)
  rw [ext, h1, h2, inv_one, map_one, Matrix.one_mulVec]

theorem form_eq {f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p} (hf : IsPadicFormOfLevel Z w₁ (hS w₁) η f) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    f g = η (C.u g)⁻¹ *ᵥ f (C.x g).1 := by
  conv_lhs => rw [C.eq g, mul_assoc, hf.1]
  exact hf.2 _ ((level_iff_mem_congruenceLevelSubgroup hS).2 (C.u_mem g)) _

def mat (b : HeckeOperatorIndex₄ Z p W₀ w₁) (κ : ℕ) : Matrix (C.R × Fin dξ) (C.R × Fin dξ) (AutomorphyLiftingStatement.Ql p) :=
  fun i j => ∑ c ∈ b.J, if C.x (i.1.1 * unitaryElementAtSplitPlace Z b.w (hS b.w) c) = j.1 then
    ((sc (p := p) n κ W₀ b.w b.i • η (unitaryElementAtSplitPlace Z b.w (hS b.w) c)) *
      η (C.u (i.1.1 * unitaryElementAtSplitPlace Z b.w (hS b.w) c))⁻¹) i.2 j.2 else 0

theorem mat_spec (b : HeckeOperatorIndex₄ Z p W₀ w₁) (v : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p) (x : C.R) (r : Fin dξ) :
    (C.mat η b κ *ᵥ v) (x, r) = PadicHeckeOperator₂ Z κ W₀ η (b.w, b.i) (hS b.w) b.J (C.ext η v) x.1 r := by
  simp only [PadicHeckeOperator₂, ext, mat, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (C.x (x.1 * unitaryElementAtSplitPlace Z b.w (hS b.w) c))]
  · simp only [if_true, Pi.smul_apply, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, sc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem ext_coord {f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p} (hf : IsPadicFormOfLevel Z w₁ (hS w₁) η f) :
    C.ext η (fun i => f i.1.1 i.2) = f :=
  funext fun g => (C.form_eq η hf g).symm

end Cls
end ArtinAllFieldsProofs.ResidualEigenfunction
