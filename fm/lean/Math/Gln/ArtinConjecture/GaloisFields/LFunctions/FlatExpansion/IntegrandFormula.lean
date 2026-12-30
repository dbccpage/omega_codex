import Gln.ArtinConjecture.GaloisFields.LFunctions.FlatExpansion.PointwiseBound
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FlatExpansion
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnnestingProof
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly ArtinGaloisProofs.LoneResidue
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem blk_inj {r : ℕ} (s : Finset (Fin r)) {j j' : Fin (s.card + 1)} (h : blk s j = blk s j') : j = j' := by
  unfold blk at h
  split_ifs at h with h0 h1 h1
  · exact Fin.ext (h0.trans h1.symm)
  · simp only [Option.some.injEq] at h
    have hn := Finset.sort_nodup (r := (· ≤ ·)) s
    have := (List.Nodup.getElem_inj_iff hn).1 h
    exact Fin.ext (by omega)

theorem canon_eq_iff {r : ℕ} (s : Finset (Fin r)) (ms : Fin (s.card + 1) → ℕ) (a b : Fin (∑ j, ms j)) :
    canon s ms a = canon s ms b ↔ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 :=
  ⟨fun h => blk_inj s h, fun h => by simp only [canon, h]⟩

theorem Psi_eq {n r : ℕ} (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (s : Finset (Fin r))
    (ms : Fin (s.card + 1) → ℕ) (θ : s → ℝ) (ξ : Fin (∑ j, ms j) → KindPoint B) :
    Psi W c i a₀ med lg s (canon s ms) ξ (alv W i s (canon s ms) θ) =
      innerPairFactors W ms ξ * (∏ a, wt W c i (ξ a)) * PointwiseExpansionRightSide W c i a₀ med lg s (canon s ms) θ ξ := by
  have hp : (∏ a, ∏ b, if a < b then pfG W (if canon s ms a = canon s ms b then 0 else
      alv W i s (canon s ms) θ a + alv W i s (canon s ms) θ b) (ξ a) (ξ b) else 1) =
      innerPairFactors W ms ξ * ∏ a, ∏ b, if a < b ∧ canon s ms a ≠ canon s ms b then
        pfG W (alv W i s (canon s ms) θ a + alv W i s (canon s ms) θ b) (ξ a) (ξ b) else 1 := by
    unfold innerPairFactors
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases hab : a < b <;> by_cases hg : canon s ms a = canon s ms b
    · simp [hab, hg, (canon_eq_iff s ms a b).1 hg]
    · have : ¬ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 := fun h => hg ((canon_eq_iff s ms a b).2 h)
      simp [hab, hg, this]
    · simp [hab]
    · simp [hab]
  unfold Psi PointwiseExpansionRightSide
  rw [hp]
  ring

end ArtinGaloisProofs.UnnestingProof
