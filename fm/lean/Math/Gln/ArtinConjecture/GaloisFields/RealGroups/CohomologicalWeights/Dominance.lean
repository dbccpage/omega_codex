import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.HighestLowestWeight
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Kronecker
noncomputable section
namespace ArtinGaloisProofs.pipar
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGaloisProofs.TorusLaurentCharacters UnitaryTraceFormula.WeylCharacterFormula₂
open scoped Classical

theorem rho_diagonal_apply_eq_sum {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {V : Type}
    [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
    (hW : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) :
    ∃ (l : ArtinGalois.RCt.WeightWithModels D.K D.N) (e : V ≃ₗ[ℂ] (l.δ → ℂ)), l.a = wt ∧ ∀ u v p, e (ρi (TwistedDiagonalPoint D j u) v) p =
      ∑ q, (∏ i, l.ξ i (dgU fun c => u (AutomorphicRepresentationsGL.coE i, c)) (p i).1 (q i).1 *
        l.ξ' i (dgU fun c => u (cj D (AutomorphicRepresentationsGL.coE i), c)) (p i).2 (q i).2) * e v q := by
  obtain ⟨l, e, hla, hσ⟩ := hW
  refine ⟨l, e, hla, fun u v p => ?_⟩
  have hR : ∀ q, IsLaurentPolynomialFunction fun u : (D.K →+* ℂ) × Fin D.N → ℂˣ => (∏ i, l.ξ i (dgU fun c => u (AutomorphicRepresentationsGL.coE i, c)) (p i).1 (q i).1 *
        l.ξ' i (dgU fun c => u (cj D (AutomorphicRepresentationsGL.coE i), c)) (p i).2 (q i).2) * e v q := fun q =>
    isLaurentPolynomialFunction_mul (laurent_finset_prod Finset.univ fun i _ => isLaurentPolynomialFunction_mul
      (laurent_apply_dgU_entry (l.hw i) (fun u c => u (AutomorphicRepresentationsGL.coE i, c)) (fun c => laurent_coord _) (fun c => laurent_coord_inv _) _ _)
      (laurent_apply_dgU_entry (l.hw' i) (fun u c => u (cj D (AutomorphicRepresentationsGL.coE i), c)) (fun c => laurent_coord _) (fun c => laurent_coord_inv _) _ _))
      (laurent_const _)
  have hL := isLaurentPolynomialFunction_add (laurent_matrixCoeff_Yu D j hE v ((LinearMap.proj p).comp e.toLinearMap))
    (isLaurentPolynomialFunction_mul (laurent_const (-1)) (laurent_finset_sum Finset.univ fun q _ => hR q))
  have := laurent_eq_zero_of_vanish_on_embeddings hL (fun x => ?_) u
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe] at this
    linear_combination this
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe]
    have hu : (fun p : (D.K →+* ℂ) × Fin D.N => Units.map p.1.toMonoidHom (x p.2)) = ux D x := rfl
    rw [hu, Yu_ux_eq_ite, ← hE.1 (dgF x), hσ]
    simp only [ArtinGalois.RCt.WeightWithModels.ent, map_diagonal_eq_diagonalUnit, map_conj_diagonalUnit]
    simp only [ux, RingHom.toMonoidHom_eq_coe]
    ring

theorem dom_anti {n : ℕ} (d : Fin n → ℤ) (h1 : ∀ c : Fin n, 0 ≤ ∑ a ∈ Finset.univ.filter (· ≤ c), d a)
    (h2 : ∀ c : Fin n, 0 ≤ ∑ a ∈ Finset.univ.filter (· ≤ c), -d a) : ∀ c, d c = 0 := by
  have hS : ∀ c : Fin n, ∑ a ∈ Finset.univ.filter (· ≤ c), d a = 0 := fun c => by
    have := h2 c; rw [Finset.sum_neg_distrib] at this; linarith [h1 c]
  suffices H : ∀ m : ℕ, ∀ c : Fin n, c.val = m → d c = 0 from fun c => H _ c rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc
    have hmem : c ∈ Finset.univ.filter (· ≤ c) := by simp
    have e : ∑ a ∈ Finset.univ.filter (· ≤ c), d a = d c + ∑ a ∈ (Finset.univ.filter (· ≤ c)).erase c, d a :=
      (Finset.add_sum_erase _ _ hmem).symm
    have e2 : ∑ a ∈ (Finset.univ.filter (· ≤ c)).erase c, d a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ih a.val ?_ a rfl
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have : a < c := lt_of_le_of_ne ha.2 ha.1
      rw [Fin.lt_def] at this; omega
    rw [e2, add_zero, hS c] at e; exact e.symm

theorem conj_eq {K : Type} [Field K] (φ : K →+* ℂ) :
    NumberField.ComplexEmbedding.conjugate φ = (starRingEnd ℂ).comp φ := by
  ext x; simp [NumberField.ComplexEmbedding.conjugate_coe_eq]

end ArtinGaloisProofs.pipar
