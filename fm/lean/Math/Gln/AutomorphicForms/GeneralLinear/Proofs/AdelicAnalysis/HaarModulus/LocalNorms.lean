import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.HaarModulus.MixedSpaceVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology nonZeroDivisors

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicHaarModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem gen_val : ∃ h : ℕ, 0 < h ∧ ∀ v : Pl k, ∃ π : kˣ, v.valuation k π.val = WithZero.exp (-(h : ℤ)) ∧
    ∀ w : Pl k, w ≠ v → w.valuation k π.val = 1 := by
  refine ⟨Fintype.card (ClassGroup (𝓞 k)), Fintype.card_pos, fun v => ?_⟩
  set h := Fintype.card (ClassGroup (𝓞 k)) with hh
  have hI : v.asIdeal ∈ (Ideal (𝓞 k))⁰ := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hIh : v.asIdeal ^ h ∈ (Ideal (𝓞 k))⁰ := pow_mem hI h
  have h1 : ClassGroup.mk0 (⟨v.asIdeal ^ h, hIh⟩ : (Ideal (𝓞 k))⁰) = 1 := by
    have : (⟨v.asIdeal ^ h, hIh⟩ : (Ideal (𝓞 k))⁰) = ⟨v.asIdeal, hI⟩ ^ h := rfl
    rw [this, map_pow, hh, pow_card_eq_one]
  obtain ⟨π, hπ⟩ := ((ClassGroup.mk0_eq_one_iff hIh).1 h1).principal
  rw [Ideal.submodule_span_eq] at hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [Set.singleton_zero, Ideal.span_zero] at hπ
    exact pow_ne_zero h v.ne_bot hπ
  have hπk : algebraMap (𝓞 k) k π ≠ 0 := by
    simpa using hπ0
  refine ⟨Units.mk0 _ hπk, ?_, fun w hw => ?_⟩
  · rw [Units.val_mk0, HeightOneSpectrum.valuation_of_algebraMap]
    have a1 : v.intValuation π ≤ WithZero.exp (-(h : ℤ)) := by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd, hπ]
    have a2 : ¬ v.intValuation π ≤ WithZero.exp (-((h + 1 : ℕ) : ℤ)) := by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← hπ, Ideal.dvd_iff_le]
      exact not_le_of_gt (Ideal.pow_right_strictAnti _ v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self h))
    have a3 : v.intValuation π ≠ 0 := v.intValuation_ne_zero π hπ0
    rw [← WithZero.exp_log a3] at a1 a2 ⊢
    rw [WithZero.exp_le_exp] at a1 a2
    congr 1
    push_cast at a2
    omega
  · rw [Units.val_mk0, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    have l1 : v.asIdeal ^ h ≤ w.asIdeal := by
      rw [hπ, Ideal.span_singleton_le_iff_mem]; exact hm
    have l2 : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le l1
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top l2)).symm

theorem gen_norm (B : AdeleComponentProperties k) : ∃ h : ℕ, 0 < h ∧ ∀ v : Pl k, ∃ π : kˣ,
    ‖pv v (algebraMap k (Ad k) π.val)‖ = q v ^ (-(h : ℤ)) ∧ ∀ w : Pl k, w ≠ v → ‖pv w (algebraMap k (Ad k) π.val)‖ = 1 := by
  obtain ⟨h, h0, H⟩ := gen_val (k := k)
  refine ⟨h, h0, fun v => ?_⟩
  obtain ⟨π, p1, p2⟩ := H v
  refine ⟨π, ?_, fun w hw => ?_⟩
  · rw [(B.alg π.val).2.1 v, ← (B.nrm v _).2.1]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π.val).trans p1
  · have := ((B.nrm w (algebraMap k _ π.val)).2.1 0).1
      ((HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w π.val).trans (by rw [p2 w hw]; simp))
    rw [(B.alg π.val).2.1 w, this]; simp

theorem norm_pow (B : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) (hx : x ≠ 0) : ∃ j : ℤ, ‖x‖ = q v ^ (-j) := by
  have a3 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.log (Valued.v x)), ((B.nrm v x).2.1 _).1 ?_⟩
  rw [neg_neg, WithZero.exp_log a3]

end GeneralLinearForms.Proofs₂.AdelicHaarModulus
