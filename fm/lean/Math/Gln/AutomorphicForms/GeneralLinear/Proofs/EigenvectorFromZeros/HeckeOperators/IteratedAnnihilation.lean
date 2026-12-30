import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.PairingStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AnnihilationStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem sq_pow {p f : ℕ} {x : ℝ} (h : x = (p : ℝ) ^ f) (n : ℕ) : ((√x : ℝ) : ℂ) ^ n = ((√(p : ℝ) : ℝ) : ℂ) ^ (n * f) := by
  rw [h, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast ((p : ℝ)) f, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ (n * f), ← Real.rpow_mul (by positivity)]
  congr 2; push_cast; ring

theorem main : AdelicBasicFactsHold → HeckeSumsFiniteRepresentatives → HeckeSumPairingEigenvalue → IsobaricHeckePolynomialTwoPlaces := by
  intro K epR pairE k _ _ _ _ m u u' ϖ ϖ' p f f' P d F g h0 φ hφ β β' hϖ hϖ' huu hq hq' hP hB hK hK' hg hg' _ hS hS' n0 n0' a b
  have hgU : ∀ w ∈ ({u, u'} : Set (Pl k)), gv w g = 1 := by
    rintro w (rfl | rfl)
    · exact hg
    · exact hg'
  have hl : ∀ {w : Pl k} {e : ℕ}, q w = (p : ℝ) ^ e → Real.log (q w) = e * Real.log p := fun h => by rw [h, Real.log_pow]
  have st : PairingShiftProperty (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) (IsBoundedAndFixed g {u, u'})
      (fun G a b => bd (fun h => G (uh h * g) * φ h) a b) (Sum.elim (fun i : Fin m => (i.val + 1) * f) fun i : Fin m => (i.val + 1) * f')
      (Sum.elim (fun i : Fin m => β.esymm (i.val + 1)) fun i : Fin m => β'.esymm (i.val + 1)) ((√(p : ℝ) : ℝ) : ℂ)⁻¹ (Real.log p) := by
    rintro (i | i) G hG
    · have := step K epR pairE h0 g {u, u'} hgU (Or.inl rfl) hϖ (Nat.succ_le_of_lt i.isLt) hφ hS n0 G hG
      refine ⟨this.1, fun a b => ?_⟩
      have e := this.2 a b
      rw [sq_pow hq, hl hq] at e
      simp only [Sum.elim_inl, inv_pow]
      rw [e]; push_cast; simp only [mul_assoc]
    · have := step K epR pairE h0 g {u, u'} hgU (Or.inr rfl) hϖ' (Nat.succ_le_of_lt i.isLt) hφ hS' n0' G hG
      refine ⟨this.1, fun a b => ?_⟩
      have e := this.2 a b
      rw [sq_pow hq', hl hq'] at e
      simp only [Sum.elim_inr, inv_pow]
      rw [e]; push_cast; simp only [mul_assoc]
  have := abs st (L2 m) (l2_prod m) (l2_sum m) (fun s c Gs hG a b => lin K h0 g hφ s c Gs (fun n hn => (hG n hn).1) a b) P d hP F
    ⟨hB, by rintro w (rfl | rfl); exacts [hK, hK']⟩ a b
  rw [inv_pow] at this
  exact this

end GeneralLinearForms.Proofs₂.AnnihilationStep
