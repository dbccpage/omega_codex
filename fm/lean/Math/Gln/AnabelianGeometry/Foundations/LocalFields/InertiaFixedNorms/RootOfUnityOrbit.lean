import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.VandermondeNorm
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section IV
variable {l : ℕ} [Fact l.Prime]

def IsometricAutAlgHom (k : FinitePadicSubfield l) (σ : Au l) (hσ : IsIsometryFixingField k σ) : ℂ_[l] →ₐ[k.1] ℂ_[l] :=
  { (σ : ℂ_[l] →+* ℂ_[l]) with commutes' := fun a => hσ.2 a a.2 }

theorem isometricAut_map_aeval (k : FinitePadicSubfield l) (σ : Au l) (hσ : IsIsometryFixingField k σ) (r : k.1[X]) (z : ℂ_[l]) :
    σ (aeval z r) = aeval (σ z) r := by
  have := Polynomial.aeval_algHom_apply (IsometricAutAlgHom k σ hσ) z r
  exact this.symm

theorem exists_rootOfUnity_orbit_monic_aeval_eq_zero (hAx : AxLemma₄) (k : FinitePadicSubfield l) {N : ℕ} (hN : 0 < N) {ζ : ℂ_[l]} (hζ : ζ ^ N = 1) :
    ∃ O : Finset ℂ_[l], ζ ∈ O ∧ (∀ η ∈ O, η ^ N = 1 ∧ ∃ σ, IsIsometryFixingField k σ ∧ σ ζ = η) ∧
      ∃ Q : k.1[X], Q.Monic ∧ Q.degree = O.card ∧ aeval ζ Q = 0 := by
  set O : Finset ℂ_[l] := (nthRootsFinset N (1 : ℂ_[l])).filter (fun η => ∃ σ : Au l, IsIsometryFixingField k σ ∧ σ ζ = η) with hO
  have hmem : ∀ η, η ∈ O ↔ η ^ N = 1 ∧ ∃ σ : Au l, IsIsometryFixingField k σ ∧ σ ζ = η := fun η => by
    rw [hO, Finset.mem_filter, mem_nthRootsFinset hN]
  have hζO : ζ ∈ O := (hmem ζ).2 ⟨hζ, 1, ⟨fun z => rfl, fun a _ => rfl⟩, rfl⟩
  have hσO : ∀ σ : Au l, IsIsometryFixingField k σ → ∀ η ∈ O, σ η ∈ O := by
    intro σ hσ η hη
    obtain ⟨h1, σ', hσ', rfl⟩ := (hmem η).1 hη
    refine (hmem _).2 ⟨by rw [← map_pow, h1, map_one], σ * σ', Gk_mul₂ hσ hσ', rfl⟩
  set Q : ℂ_[l][X] := ∏ η ∈ O, (X - C η) with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun η _ => monic_X_sub_C η
  have hQd : Q.natDegree = O.card := by
    rw [hQ, natDegree_prod_of_monic _ _ (fun η _ => monic_X_sub_C η)]; simp
  have hQσ : ∀ σ : Au l, IsIsometryFixingField k σ → Q.map (σ : ℂ_[l] →+* ℂ_[l]) = Q := by
    intro σ hσ
    rw [hQ, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact Finset.prod_nbij' (fun η => σ η) (fun η => σ.symm η) (fun η hη => hσO σ hσ η hη)
      (fun η hη => hσO σ⁻¹ (Gk_inv₂ hσ) η hη) (fun η _ => σ.symm_apply_apply η)
      (fun η _ => σ.apply_symm_apply η) (fun η _ => rfl)
  have hQk : ∀ i, Q.coeff i ∈ k.1 := by
    intro i
    refine FixedCoefficientsMem.mem_of_fixed hAx k _ fun σ hσ => ?_
    have := congrArg (fun q => q.coeff i) (hQσ σ hσ)
    simpa [Polynomial.coeff_map] using this
  have hl : Q ∈ lifts (algebraMap k.1 ℂ_[l]) := (lifts_iff_coeff_lifts Q).2 fun i => ⟨⟨Q.coeff i, hQk i⟩, rfl⟩
  obtain ⟨Q', hQ'map, hQ'deg, hQ'm⟩ := lifts_and_degree_eq_and_monic hl hQm
  refine ⟨O, hζO, fun η hη => (hmem η).1 hη, Q', hQ'm, ?_, ?_⟩
  · rw [hQ'deg, degree_eq_natDegree hQm.ne_zero, hQd]
  · rw [← Polynomial.eval_map_algebraMap, hQ'map, hQ, eval_prod]
    exact Finset.prod_eq_zero hζO (by simp)
end IV
end PadicSections.G.LocalCurveModels
