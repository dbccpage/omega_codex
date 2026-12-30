import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.UnramifiedTwist
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LF} {n : ℕ}

theorem vle {k : Type} [Field k] [NumberField k] {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)}
    (a : v.adicCompletion k) (m : ℤ) (h : ‖a‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ m) : Valued.v a ≤ WithZero.exp m := by
  rw [NumberField.FinitePlace.norm_def] at h
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have e : ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) ^ m =
      ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (WithZero.exp m) : NNReal) : ℝ) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero)]
    push_cast
    congr 1
  rw [show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) = ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) by simp, e] at h
  exact (WithZeroMulInt.toNNReal_strictMono he).le_iff_le.1 (by exact_mod_cast h)

theorem v_unit {y : WeilDeligneTheory.Pt} {u : y.K} (h : Valued.v (u - 1) < 1) : Valued.v u = 1 := by
  have e : u = (u - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]

theorem cond_ge (M : LocalFieldModel x) (χ : x.Kˣ →* ℂˣ) (hχ : Continuous χ) {m : ℕ} (hm : 1 ≤ m)
    (h : ∃ u : x.Kˣ, ‖(u : x.K) - 1‖ ≤ (x.q : ℝ) ^ (-(m : ℤ)) ∧ χ u ≠ 1) : m ≤ WeilDeligneTheory.cond M.pt (αM M χ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, hu, hχu⟩ := h
  set u' : M.pt.Kˣ := Units.map (M.c.symm : x.K →* M.pt.K) u with hu'
  have hn : ‖(u' : M.pt.K) - 1‖ ≤ (Ideal.absNorm M.pt.v.asIdeal : ℝ) ^ (-(m : ℤ)) := by
    have e1 : (u' : M.pt.K) - 1 = M.c.symm ((u : x.K) - 1) := by
      rw [map_sub, map_one]
      rfl
    have e2 : (Ideal.absNorm M.pt.v.asIdeal : ℝ) = x.q := by
      have := M.tp.q
      simp only [SymplecticTransfer.qv] at this
      rw [this]
      rfl
    rw [e1, M.tp.symm.nrm, e2]
    exact hu
  have hv := vle _ _ hn
  have hlt1 : WithZero.exp (-(m : ℤ)) < 1 := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.2 (by omega)
  have hmem : u' ∈ WeilDeligneTheory.F.PrincipalUnits₅ M.pt.v (-(WeilDeligneTheory.cond M.pt (αM M χ) : ℤ)) :=
    ⟨v_unit (lt_of_le_of_lt hv hlt1), hv.trans (WithZero.exp_le_exp.2 (by omega))⟩
  have := ClassFieldsTheory.D.cond_spec (αM_cont M χ hχ) u' hmem
  apply hχu
  rw [← this, αM, MonoidHom.comp_apply]
  congr 1
  ext
  simp [hu']

end ArtinGaloisProofs.e_st
