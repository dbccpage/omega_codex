import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LieTheory.CompactSymplecticTorus.SymplecticBasis
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate

namespace ArtinGaloisProofs.SymplecticDiagonalization
open ArtinGalois.AW

lemma mem_unitary_symplectic_iff {n : ℕ} (A : OddUnitaryGroup n) : A ∈ grp n False ↔
    (A.val)ᵀ * DegenerateAlternatingMatrix n * A.val = DegenerateAlternatingMatrix n ∧ A.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  exact iff_of_eq (if_neg not_false)

lemma finrank_orthogonalComplementFirstVector {n : ℕ} : Module.finrank ℂ (OrthogonalComplementFirstVector n) = 2 * n := by
  have : Fact (Module.finrank ℂ (OddEuclideanSpace n) = 2 * n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Submodule.finrank_orthogonal_span_singleton (fun h => ?_)
  have := e0_inner_e0 (n := n)
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

end ArtinGaloisProofs.SymplecticDiagonalization

open ArtinGaloisProofs.SymplecticDiagonalization ArtinGalois.AW in
theorem ArtinGalois.MeanValueTheory.torusSp_holds : ArtinGalois.MeanValueTheory.SymplecticTorusConjugacy := by
  intro n g
  set G := g.val.val with hGdef
  have hU : star G * G = 1 := Matrix.mem_unitaryGroup_iff'.mp g.val.2
  have hU' : G * star G = 1 := Matrix.mem_unitaryGroup_iff.mp g.val.2
  obtain ⟨hS, he⟩ := (mem_unitary_symplectic_iff g.val).mp g.2
  obtain ⟨m, u, hm, huV, hue, h1, ho, hj⟩ := pairs (dat G hU hU' hS) (2 * n) (OrthogonalComplementFirstVector n) finrank_orthogonalComplementFirstVector le_rfl
    (fun x hx => gl_mem_orthogonalComplementFirstVector G hU he x hx) (fun x _ => jv_mem_orthogonalComplementFirstVector x)
  obtain rfl : n = m := by omega
  have hj' : ∀ a b, ⟪u a, quaternionicStructureMap (u b)⟫_ℂ = 0 := hj
  have hue' : ∀ a, ∃ μ : ℂ, gl G (u a) = μ • u a := hue
  have hu0 : fam u 0 = e0 := by simp [fam]
  set P := cols (fam u) with hP
  have hPU : P ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [cols_star, fam_orth u huV h1 ho hj', one_apply]
  have hPS : Pᵀ * DegenerateAlternatingMatrix n * P = DegenerateAlternatingMatrix n := by
    ext a b
    rw [cols_form, fam_form u huV h1 ho hj']
  have hPe : P *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [hP, cols_single, hu0]; rfl
  let p : grp n False := ⟨⟨P, hPU⟩, (mem_unitary_symplectic_iff _).mpr ⟨hPS, hPe⟩⟩
  have heig : ∀ b, ∃ μ : ℂ, gl G (fam u b) = μ • fam u b := by
    intro b
    rcases fam_cases u b with ⟨_, eb⟩ | ⟨l, _, eb⟩ | ⟨l, _, eb⟩ <;> rw [eb]
    · exact ⟨1, by rw [gl_e0 G he, one_smul]⟩
    · exact hue' l
    · obtain ⟨μ, hμ⟩ := hue' l
      refine ⟨conj μ, ?_⟩
      rw [map_neg, action_quaternionicStructureMap_comm G hU' hS, hμ, jv_smul_eq_conj_smul, smul_neg]
  refine ⟨p⁻¹, ?_⟩
  rw [inv_inv]
  have hval : (p⁻¹ * g * p).val.val = star P * G * P := rfl
  rw [hval]
  intro a b hab
  rw [cols_conj]
  obtain ⟨μ, hμ⟩ := heig b
  rw [hμ, inner_smul_right, fam_orth u huV h1 ho hj', if_neg hab, mul_zero]
