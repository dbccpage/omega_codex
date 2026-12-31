import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicFormsProperties
import Mathlib.RingTheory.Polynomial.Vieta
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open scoped NNReal
namespace ArtinGaloisProofs.UnitarySatakeUniqueness
open ArtinGalois.UGrp ArtinGalois.UGrpF

theorem multiset_eq_of_esymm_eq₁₀ {a b : Multiset ℂ} (hc : a.card = b.card)
    (h : ∀ i ≤ a.card, a.esymm i = b.esymm i) : a = b := by
  rw [← Polynomial.roots_multiset_prod_X_sub_C a, ← Polynomial.roots_multiset_prod_X_sub_C b]
  congr 1
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (by simpa [Nat.lt_succ_iff] using hj)]

theorem exists_unif {Kp : Type} [Field Kp] [NumberField Kp] (v : RamanujanSelberg.Pl Kp) :
    ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer Kp
  have e : Valued.v ((π : v.adicCompletion Kp)) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have h0 : (π : v.adicCompletion Kp) ≠ 0 := by
    intro h
    rw [h, map_zero] at e
    exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ h0, e⟩

theorem sq_ne {Kp : Type} [Field Kp] [NumberField Kp] (v : RamanujanSelberg.Pl Kp) :
    ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ≠ 0 := by
  have : 0 < RamanujanSelberg.q v := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  exact_mod_cast (Real.sqrt_pos.mpr this).ne'

theorem sat_unique {Kp : Type} [Field Kp] [NumberField Kp] (D : AdelicGroupData Kp) (v : RamanujanSelberg.Pl Kp)
    (φ : D.H → ℂ) (a a' : Multiset ℂ) (hφ : φ ≠ 0) (h : D.Sat v φ a) (h' : D.Sat v φ a') :
    a = a' := by
  obtain ⟨aB, rfl, hc, -, hT⟩ := h
  obtain ⟨bB, rfl, hc', -, hT'⟩ := h'
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hφ
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  refine Finset.sum_congr rfl fun B _ => multiset_eq_of_esymm_eq₁₀ (by rw [hc, hc']) fun i hi => ?_
  have e : (aB B).card = (bB B).card := by rw [hc, hc']
  have e1 := hT ϖ hϖ B i hi g
  have e2 := hT' ϖ hϖ B i (e ▸ hi) g
  rw [e1, e] at e2
  exact mul_left_cancel₀ (pow_ne_zero _ (sq_ne v)) (mul_right_cancel₀ hg e2)

end ArtinGaloisProofs.UnitarySatakeUniqueness

theorem ArtinGalois.UGrpF.N.satUnique_holds : ArtinGalois.UGrpF.N.SatUnique := by
  unfold ArtinGalois.UGrpF.N.SatUnique
  intro Kp _ _ D v φ a a' hφ h h'
  exact ArtinGaloisProofs.UnitarySatakeUniqueness.sat_unique D v φ a a' hφ h h'
