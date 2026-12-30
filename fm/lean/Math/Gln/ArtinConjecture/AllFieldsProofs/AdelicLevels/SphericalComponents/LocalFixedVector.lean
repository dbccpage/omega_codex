import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SphericalFixedVector
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count

section gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅]

theorem exU (Z : Fr E n 𝔅) {w : Pl E} (hs : cP w ≠ w) (b : (LocalisedAlgebra 𝔅 w)ˣ) :
    ∃ g : FiniteAdelicUnitaryGroup₃ E 𝔅, prW w g.1 = b ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1 := by
  let A : FiniteAdelicUnits₃ E 𝔅 := Z.inc w b
  have hA : ∀ u, u ≠ w → prW u A = 1 := fun u hu => Z.inc_ne w b u hu
  have hS : ∀ u, u ≠ cP w → prW u (star A) = 1 := by
    intro u hu
    have h0 : prW (cP u) A = prW (cP u) (1 : FiniteAdelicUnits₃ E 𝔅) := by
      rw [map_one]; exact hA _ (fun e => hu (by rw [← e, UnitaryLift.conjPlace_conjPlace₆]))
    have h1 := Z.star_loc (cP u) A 1 h0
    rw [UnitaryLift.conjPlace_conjPlace₆, star_one, map_one] at h1
    exact h1
  have hcm : A * star A = star A * A := Z.ext _ _ fun u => by
    rw [map_mul, map_mul]
    by_cases hu : u = w
    · subst hu; rw [hS u (fun e => hs e.symm), mul_one, one_mul]
    · rw [hA u hu, mul_one, one_mul]
  refine ⟨⟨A * (star A)⁻¹, ?_⟩, ?_, ?_⟩
  · show star (A * (star A)⁻¹) * (A * (star A)⁻¹) = 1
    rw [star_mul, star_inv, star_star]
    calc A⁻¹ * star A * (A * (star A)⁻¹) = A⁻¹ * (star A * A) * (star A)⁻¹ := by simp only [mul_assoc]
      _ = A⁻¹ * (A * star A) * (star A)⁻¹ := by rw [hcm]
      _ = 1 := by simp only [inv_mul_cancel_left, mul_inv_cancel]
  · rw [map_mul, map_inv, hS w (fun e => hs e.symm), inv_one, mul_one]
    exact Z.inc_self w b
  · intro u h1 h2
    rw [map_mul, map_inv, hA u h1, hS u h2, inv_one, mul_one]

theorem gl_surjective₂ (Z : Fr E n 𝔅) {w : Pl E} (hw : w ∉ Z.SB) (x : GLv (Fin (2 * n + 1)) w) :
    ∃ b : (LocalisedAlgebra 𝔅 w)ˣ, Z.gl hw b = x := by
  refine ⟨(Units.mapEquiv (Z.ψ w hw).toRingEquiv.toMulEquiv).symm x, ?_⟩
  exact (Units.mapEquiv (Z.ψ w hw).toRingEquiv.toMulEquiv).apply_symm_apply x

end gen

section df
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem gl_unitaryElementAtSplitPlace_and_trivial_elsewhere (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {w : Pl k} (hw : w ∉ Z.SB) (hs : cP w ≠ w) (x : GLv (Fin (2 * n + 1)) w) :
    Z.gl hw (prW w (unitaryElementAtSplitPlace Z w hw x).1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u (unitaryElementAtSplitPlace Z w hw x).1 = 1 := by
  obtain ⟨b, hb⟩ := gl_surjective₂ Z hw x
  obtain ⟨g, h1, h2⟩ := exU Z hs b
  exact Classical.epsilon_spec (p := fun g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) =>
    Z.gl hw (prW w g.1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1) ⟨g, by rw [h1, hb], h2⟩

theorem unitaryElementAtSplitPlace_integral (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {w : Pl k} (hw : w ∉ Z.SB) (hs : cP w ≠ w) {x : GLv (Fin (2 * n + 1)) w}
    (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (v : Pl k) : prW v (unitaryElementAtSplitPlace Z w hw x).1 ∈ Z.K v := by
  obtain ⟨h1, h2⟩ := gl_unitaryElementAtSplitPlace_and_trivial_elsewhere Z hw hs x
  have hK : prW w (unitaryElementAtSplitPlace Z w hw x).1 ∈ Z.K w := (Z.K_spl w hw _).2 (h1.symm ▸ hx)
  by_cases e1 : v = w
  · subst e1; exact hK
  by_cases e2 : v = cP w
  · subst e2
    have h3 := Z.K_star w _ hK
    have h4 : star (unitaryElementAtSplitPlace Z w hw x).1 = (unitaryElementAtSplitPlace Z w hw x).1⁻¹ := eq_inv_of_mul_eq_one_left (unitaryElementAtSplitPlace Z w hw x).2
    rw [h4, map_inv] at h3
    exact (inv_mem_iff (H := Z.K (cP w))).1 h3
  rw [h2 v e1 e2]; exact one_mem _

theorem levelVector_fixed_at_split_place (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) {w₁ : Pl k} (h₁ : w₁ ∉ Z.SB) (m : ℕ)
    (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ) (hθ1 : θ 1 = 1) {N : Submodule ℂ M.Y} {y : M.Y}
    (hy : y ∈ LevelCharacterVectors Z M w₁ h₁ m θ N) {w : Pl k} (hw : w ∉ Z.SB) (hs : cP w ≠ w) (e1 : w ≠ w₁) (e2 : w ≠ cP w₁)
    {x : GLv (Fin (2 * n + 1)) w} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) : M.π (unitaryElementAtSplitPlace Z w hw x) y = y := by
  have h1 : prW w₁ (unitaryElementAtSplitPlace Z w hw x).1 = 1 :=
    (gl_unitaryElementAtSplitPlace_and_trivial_elsewhere Z hw hs x).2 w₁ (Ne.symm e1) (fun e => e2 (by rw [e, UnitaryLift.conjPlace_conjPlace₆]))
  have h2 : Z.gl h₁ (prW w₁ (unitaryElementAtSplitPlace Z w hw x).1) = 1 := by rw [h1, map_one]
  have h3 := hy.2 (unitaryElementAtSplitPlace Z w hw x) (fun v _ _ => unitaryElementAtSplitPlace_integral Z hw hs hx v) (h2.symm ▸ one_mem _)
  rw [h3, h2, hθ1, one_smul]

theorem loc_fix (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (N : Submodule ℂ M.Y) {w : Pl k} (hw : w ∉ Z.SB)
    (hs : cP w ≠ w) (σ : Rp (GLv (Fin (2 * n + 1)) w)) (hL : IsSplitLocalComponent₂ M N w (Z.pull hw σ)) (hS : σ.Sph) :
    ∃ y ∈ N, y ≠ 0 ∧ ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (unitaryElementAtSplitPlace Z w hw x) y = y := by
  obtain ⟨-, hI, j, hj0, hjN, hje⟩ := hL
  obtain ⟨v, hv0, hv⟩ := hS
  have hker : LinearMap.ker j = ⊥ := by
    rcases hI.2 (LinearMap.ker j) (fun b ξ hξ => by
      obtain ⟨g, hg, hgo⟩ := exU Z hs b
      have := hje g hgo ξ
      rw [hg] at this
      rw [LinearMap.mem_ker] at hξ ⊢
      rw [this, hξ, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.1 h) hj0
  refine ⟨j v, hjN v, fun h => hv0 ?_, fun x hx => ?_⟩
  · exact (LinearMap.ker_eq_bot'.1 hker) v h
  · obtain ⟨h1, h2⟩ := gl_unitaryElementAtSplitPlace_and_trivial_elsewhere Z hw hs x
    rw [← hje (unitaryElementAtSplitPlace Z w hw x) h2 v]
    show j (σ.π (Z.gl hw (prW w (unitaryElementAtSplitPlace Z w hw x).1)) v) = j v
    rw [h1, hv x hx]

end df
end ArtinAllFieldsProofs.SphericalFixedVector
