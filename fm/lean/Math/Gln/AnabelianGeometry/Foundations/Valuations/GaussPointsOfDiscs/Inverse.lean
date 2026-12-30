import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.ConstantValues
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.InverseCoordinateModel
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gaussValuation_monic_eq_one {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) : ∀ (n : ℕ) (Q : Polynomial b.O), Q.Monic →
    Q.natDegree = n → V.valuation (Q.eval₂ (ArtinSchreierPicard.up b.O) y) = 1 := by
  have hΩ : IsAlgClosed Ω := LtL_algClosed b
  intro n
  induction n with
  | zero =>
    intro Q hQ hd
    rw [Polynomial.eq_one_of_monic_natDegree_zero hQ hd, eval₂_one, map_one]
  | succ n ih =>
    intro Q hQ hd
    have hdeg : (Q.map b.O.subtype).degree ≠ 0 := by
      have : 0 < (Q.map b.O.subtype).natDegree := by rw [hQ.natDegree_map]; omega
      exact ne_of_gt (natDegree_pos_iff_degree_pos.1 this)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Q.map b.O.subtype) hdeg
    have haO : a ∈ b.O := by
      have hint : IsIntegral b.O a := ⟨Q, hQ, by rw [IsRoot, eval_map] at ha; exact ha⟩
      obtain ⟨a', ha'⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
      rw [← ha']; exact a'.2
    have hroot : Q.IsRoot ⟨a, haO⟩ := Polynomial.IsRoot.of_map (f := b.O.subtype) ha Subtype.val_injective
    have hfac := (Polynomial.mul_divByMonic_eq_iff_isRoot (p := Q)).2 hroot
    have hQ' : (Q /ₘ (X - C ⟨a, haO⟩)).Monic := (monic_X_sub_C _).of_mul_monic_left (by rw [hfac]; exact hQ)
    have hd' : (Q /ₘ (X - C ⟨a, haO⟩)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C _), hd, natDegree_X_sub_C]; omega
    rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, map_mul, ih _ hQ' hd', mul_one]
    exact h.2 a haO

theorem liesOverGaussPoint_eval_monic {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) (Q : Polynomial b.O) (hQ : Q.Monic)
    (hd : 0 < Q.natDegree) : LiesOverGaussPoint₂ b (Q.eval₂ (ArtinSchreierPicard.up b.O) y) V := by
  refine ⟨h.1, fun c hc => ?_⟩
  have hQc : (Q - C (⟨c, hc⟩ : b.O)).Monic :=
    hQ.sub_of_left (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 hd))
  have e : Q.eval₂ (ArtinSchreierPicard.up b.O) y - algebraMap Ω F c = (Q - C (⟨c, hc⟩ : b.O)).eval₂ (ArtinSchreierPicard.up b.O) y := by
    rw [eval₂_sub, eval₂_C]; rfl
  rw [e]; exact gaussValuation_monic_eq_one h _ _ hQc rfl

theorem liesOverGaussPoint_pow {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) {N : ℕ} (hN : 0 < N) : LiesOverGaussPoint₂ b (y ^ N) V := by
  have := liesOverGaussPoint_eval_monic h (X ^ N) (monic_X_pow N) (by rw [natDegree_X_pow]; exact hN)
  simpa using this

theorem Gs_mul_of_valuation_sub_one_lt {y e : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) (he : V.valuation (e - 1) < 1) :
    LiesOverGaussPoint₂ b (y * e) V := by
  refine pert h ?_
  have : y * e - y = y * (e - 1) := by ring
  rw [this, map_mul, val1 h, one_mul]; exact he

theorem liesOverGaussPoint_inv₃ {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) : LiesOverGaussPoint₂ b y⁻¹ V := liesOverGaussPoint_inv_coordinate (b := b) h

end GaussValuationMembership
end PadicSections.G.LocalCurveModels
