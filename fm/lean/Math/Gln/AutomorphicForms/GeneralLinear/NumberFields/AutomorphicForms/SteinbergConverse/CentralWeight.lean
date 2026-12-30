import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
open scoped Matrix.Norms.Operator
namespace Zeta

theorem abs {H : Type} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [Countable Γ] (hΓ : ∀ K : Set H, IsCompact K → {γ : Γ | γ.1 ∈ K}.Finite)
    (l : H → ℝ) (lc : Continuous l) (lm : ∀ a b, l (a * b) = l a + l b) (l0 : ∀ γ : Γ, l γ = 0) {ε : ℝ} (hε : 0 < ε) {C : Set H} (hC : IsCompact C)
    (cov : ∀ z, |l z| ≤ ε → ∃ γ : Γ, γ.1 * z ∈ C) :
    ∃ ζ : H → ℝ, Continuous ζ ∧ HasCompactSupport ζ ∧ ζ 1 ≠ 0 ∧ (∀ z, 0 ≤ ζ z ∧ (ζ z ≠ 0 → |l z| ≤ ε)) ∧
      ∀ (F : H → ℂ) w, Continuous F → (∀ (c : Γ) z, F (c * z) = F z) → l w = 0 → ∫ z, ζ z * F (w * z) ∂.haar = ∫ z, ζ z * F z ∂.haar := by
  obtain ⟨h, h1, -, hs, h0⟩ := exists_continuous_one_zero_of_isCompact (hC.insert 1) isClosed_empty (Set.disjoint_empty _)
  have lf : LocallyFinite fun γ : Γ => Function.support fun z => h (γ.1 * z) := fun z => by
    obtain ⟨V, hV, hz⟩ := exists_compact_mem_nhds z
    refine ⟨V, hz, (hΓ _ (hs.isCompact.mul hV.inv)).subset ?_⟩
    rintro γ ⟨x, hx, xV⟩
    exact ⟨γ * x, subset_tsupport _ hx, x⁻¹, by simpa using xV, by simp⟩
  have fs z : (Function.support fun γ : Γ => h (γ.1 * z)).Finite := lf.point_finite z
  let A (z : H) : ℝ := ∑' γ : Γ, h (γ.1 * z)
  have Ac : Continuous A := (continuous_finsum (fun γ : Γ => h.continuous.comp (continuous_const_mul γ.1)) lf).congr fun z => (tsum_eq_finsum (fs z)).symm
  have Ai (c : Γ) z : A (c * z) = A z := by
    simp only [A, ← mul_assoc]; exact (Equiv.mulRight c).tsum_eq fun γ : Γ => h (γ.1 * z)
  have A0 z : 0 ≤ A z := tsum_nonneg fun _ => (h0 _).1
  have Ap z (e : |l z| ≤ ε) : 0 < A z := by
    obtain ⟨γ, hγ⟩ := cov z e
    exact (summable_of_hasFiniteSupport (fs z)).tsum_pos (fun _ => (h0 _).1) γ (by rw [h1 (Or.inr hγ)]; exact one_pos)
  have li (c : Γ) z : l (c * z) = l z := by rw [lm, l0, zero_add]
  let ρ (z : H) : ℝ := max 0 (ε - |l z|)
  let P (z : H) : ℝ := A z + max 0 (|l z| - ε)
  have Pp z : 0 < P z := by
    rcases le_or_gt |l z| ε with e | e
    exacts [add_pos_of_pos_of_nonneg (Ap z e) (le_max_left _ _), add_pos_of_nonneg_of_pos (A0 z) (lt_max_of_lt_right (sub_pos.2 e))]
  let ζ (z : H) : ℝ := ρ z / P z * h z
  have ζc : Continuous ζ := (Continuous.div (by fun_prop) (by fun_prop) fun z => (Pp z).ne').mul h.continuous
  have ζs : HasCompactSupport ζ := hs.mul_left
  have sum z : ∑' γ : Γ, ζ (γ.1 * z) = ρ z := by
    simp only [ζ, ρ, P, li, Ai, tsum_mul_left]
    rcases le_or_gt |l z| ε with e | e
    · rw [max_eq_left (sub_nonpos.2 e), add_zero]; exact div_mul_cancel₀ _ (Ap z e).ne'
    · simp [max_eq_left (sub_nonpos.2 e.le)]
  have l1 : l 1 = 0 := l0 1
  refine ⟨ζ, ζc, ζs, ?_, fun z => ⟨mul_nonneg (div_nonneg (le_max_left _ _) (Pp z).le) (h0 z).1, fun e => ?_⟩, fun F w Fc Fi lw => ?_⟩
  · exact mul_ne_zero (div_ne_zero (by simp [ρ, l1, hε.le, hε.ne']) (Pp 1).ne') (by rw [h1 (Or.inl rfl)]; exact one_ne_zero)
  · by_contra c
    exact e (by simp [ζ, ρ, max_eq_left (sub_nonpos.2 (not_le.1 c).le)])
  obtain ⟨mD, hD⟩ := reduction_theory_fundamental_domain H Γ (by
    obtain ⟨V, hV, hz⟩ := exists_compact_mem_nhds (1 : H)
    have c := ((((hΓ V hV).image Subtype.val).sdiff (t := {1})).isClosed.isOpen_compl).mem_nhds (x := 1) (by simp)
    refine ⟨_, inter_mem hz c, fun γ m e => by_contra fun d => e.2 ⟨⟨⟨γ, m⟩, e.1, rfl⟩, d⟩⟩)
  have FD : IsFundamentalDomain Γ (fd Γ) (Measure.haar : Measure H) := .mk' mD.nullMeasurableSet hD
  have unf (w : H) : ∫ z, ζ (w * z) * F z ∂.haar = ∫ z in fd Γ, ρ (w * z) * F z ∂.haar := by
    have c : Continuous fun z => ζ (w * z) * F z := by fun_prop
    have i : Integrable (fun z => ζ (w * z) * F z) .haar := c.integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right ((ζs.comp_homeomorph (.mulLeft w)).comp_left (g := ((↑) : ℝ → ℂ)) rfl))
    rw [FD.integral_eq_tsum'' _ i, ← integral_tsum]
    · congr 1; ext z
      simp only [Subgroup.smul_def, smul_eq_mul, Fi, tsum_mul_right, mul_left_comm w, ← ofReal_tsum, sum]
    · exact fun γ => (c.comp (continuous_const_smul γ)).aestronglyMeasurable
    · rw [← FD.lintegral_eq_tsum'' fun z => ‖ζ (w * z) * F z‖ₑ]; exact i.2.ne
  have lw' : l w⁻¹ = 0 := by have := lm w w⁻¹; rw [mul_inv_cancel, l1, lw] at this; linarith
  have u1 := unf 1
  simp only [one_mul] at u1
  rw [← integral_mul_left_eq_self _ w⁻¹, u1]
  simp only [mul_inv_cancel_left, unf, ρ, lm, lw', zero_add]

end Zeta

theorem s_zeta (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_zeta k := by
  intro ε hε
  have L := adelic_analysis_logarithm_statement k
  obtain ⟨C, cC, hC⟩ := Proofs₂.Round.cov adelic_analysis_logarithm_statement k
  let ι : kˣ →* (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom
  have : Countable k := Countable.of_equiv _ (Module.finBasis ℚ k).equivFun.toEquiv.symm
  have : Countable kˣ := Units.val_injective.countable
  have : Countable ι.range := ι.rangeRestrict_surjective.countable
  obtain ⟨ζ, c, s, o, p, i⟩ := Zeta.abs ι.range (fun K hK => by
      have f := ((adelic_analysis_strong_approximation k).2.2.2.2.2 _ (hK.image Units.continuous_val)).preimage Units.val_injective.injOn
      refine (f.image ι.rangeRestrict).subset ?_
      rintro ⟨_, x, rfl⟩ h
      exact ⟨x, ⟨_, h, rfl⟩, rfl⟩)
    ln L.cont L.mul (by rintro ⟨_, x, rfl⟩; exact L.rat x) hε (((isCompact_Icc (a := -ε) (b := ε)).image L.zr'.1).mul cC) (fun z e => by
      obtain ⟨a, h⟩ := hC z
      have z0 : zr k 0 = 1 := by have := L.zr'.2 0 0; rw [add_zero] at this; simpa using this
      refine ⟨⟨_, a, rfl⟩, zr k (ln z), ⟨_, abs_le.1 e, rfl⟩, zr k (-ln z) * (ι a * z), h, ?_⟩
      simp only [← mul_assoc, ← L.zr'.2, add_neg_cancel, z0, one_mul])
  refine ⟨fun z => ζ z, by fun_prop, s.comp_left (g := ((↑) : ℝ → ℂ)) rfl, by simpa using o, fun z => ⟨by simp [abs_of_nonneg (p z).1], fun e => (p z).2 (by simpa using e)⟩,
    fun F w Fc Fi => i F w Fc ?_⟩
  rintro ⟨_, x, rfl⟩ z
  exact Fi x z

end GeneralLinearForms.Steinberg
