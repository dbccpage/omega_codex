import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.FrobeniusResidue
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem push_single_place {K L : Type} [Field K] [Field L] [Algebra K L] (s : ConstantPreservingAut₃ K L) (Q : HPlace K L) :
    HDiv.push s (Finsupp.single Q 1) = Finsupp.single (HPlace.push s Q) 1 := by
  simp [HDiv.push, Finsupp.mapDomain_single]
section RDbT2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F) {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {σ : Au l}

theorem push_mem_divisorsOverGoodDiscs (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) : ∀ D ∈ DivisorsOverGoodDiscs M, HDiv.push (τ σ) D ∈ DivisorsOverGoodDiscs M := by
  have he := preservesIntegralConstants_of_ra_of_gk M hR hσ
  have hle : DivisorsOverGoodDiscs M ≤ (DivisorsOverGoodDiscs M).comap (HDiv.push (τ σ)) := by
    refine (AddSubgroup.closure_le (K := (DivisorsOverGoodDiscs M).comap (HDiv.push (τ σ)))).2 ?_
    rintro _ ⟨Q, w, hw, hQ, rfl⟩
    show HDiv.push (τ σ) (Finsupp.single Q 1) ∈ DivisorsOverGoodDiscs M
    rw [push_single_place]
    exact AddSubgroup.subset_closure ⟨_, _, gd_discTransport M he w w.1 (mem_part_iff_galois_symm_mem M hR hσ w.1) hw,
      ov_push_discTransport M (τ σ) he w w.1 (mem_part_iff_galois_symm_mem M hR hσ w.1) Q hQ, rfl⟩
  exact fun D hD => hle hD

theorem divisorReductionHom_push (hM : M2) (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) : ∀ D ∈ DivisorsOverGoodDiscs M, ∀ i,
    DivisorReductionHom M (HDiv.push (τ σ) D) i = HDiv.push (GaloisPartAutomorphism M hR hσ i) (DivisorReductionHom M D i) := by
  have he := preservesIntegralConstants_of_ra_of_gk M hR hσ
  intro D hD
  refine AddSubgroup.closure_induction (p := fun D _ => ∀ i, DivisorReductionHom M (HDiv.push (τ σ) D) i =
    HDiv.push (GaloisPartAutomorphism M hR hσ i) (DivisorReductionHom M D i)) ?_ ?_ ?_ ?_ hD
  · rintro _ ⟨Q, w, hw, hQ, rfl⟩ i
    rw [push_single_place, divisorReductionHom_single_of_good hM M _ _ (gd_discTransport M he w w.1 (mem_part_iff_galois_symm_mem M hR hσ w.1) hw)
      (ov_push_discTransport M (τ σ) he w w.1 (mem_part_iff_galois_symm_mem M hR hσ w.1) Q hQ), divisorReductionHom_single_of_good hM M Q w hw hQ, discTransport_eq_push_galoisPartAutomorphism]
    obtain ⟨i0, W0⟩ := w
    dsimp only
    by_cases hi : i = i0
    · subst hi
      simp only [Pi.single_eq_same]
      exact (push_single_place _ W0).symm
    · simp only [Pi.single_eq_of_ne hi, map_zero]
  · intro i; simp
  · intro x y _ _ hx hy i
    simp only [map_add, Pi.add_apply, hx, hy]
  · intro x _ hx i
    simp only [map_neg, Pi.neg_apply, hx]

theorem divisorReductionHom_eq_zero_at_bad_place (D : HDiv Ω F) (i : Fin M.n) (W : HPlace κ (M.Fb i)) (hW : ¬ M.Gd ⟨i, W⟩) :
    DivisorReductionHom M D i W = 0 := by
  have hpt : ∀ Q, PlaceReduction M Q i W = 0 := by
    intro Q
    unfold PlaceReduction
    split_ifs with h
    · have e := single_place_apply_eq_ite M h.choose ⟨i, W⟩
      have hne : (⟨i, W⟩ : M.SpecialFibrePlace) ≠ h.choose := fun e' => hW (by rw [e']; exact h.choose_spec.1)
      rw [if_neg hne] at e
      exact e
    · rfl
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy, add_zero]
  | single Q n =>
    rw [DivisorReductionHom, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, Pi.smul_apply, Finsupp.smul_apply,
      hpt, smul_zero]
end RDbT2
end PadicSections.G.LocalCurveModels
