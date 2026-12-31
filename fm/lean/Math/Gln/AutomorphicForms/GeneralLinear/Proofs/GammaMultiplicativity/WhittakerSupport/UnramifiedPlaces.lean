import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdentityCharacterSums

open NumberField IsDedekindDomain RamanujanSelberg Filter
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.UnramifiedPlaceSet

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → ExistsUnramifiedOutsideSuperset := by
  intro _ hbas hdif k _ _ S₀
  have B := hbas k
  have hmul : ∀ (v : Pl k) (a : Ad k) (x : v.adicCompletion k), a * ev v x = ev v (pv v a * x) := by
    intro v a x
    apply B.ext
    · rw [map_mul, (B.ev v x).1, (B.ev v _).1, mul_zero]
    · intro u
      by_cases hu : u = v
      · subst hu; rw [map_mul, (B.ev u x).2.1, (B.ev u _).2.1]
      · rw [map_mul, (B.ev v x).2.2 u hu, (B.ev v _).2.2 u hu, mul_zero]
  obtain ⟨D₀, hD₀⟩ := hdif k
  have hle : ∀ (D D' : (Ad k)ˣ), IsDif D → IsDif D' → ∀ v, ‖pv v D'.val‖ ≤ ‖pv v D.val‖ := by
    intro D D' hD hD' v
    have hDv : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
    have h1 : ‖pv v D'.val / pv v D.val‖ ≤ 1 := by
      apply (hD.2.2 v _).mp
      intro x hx
      have := (hD'.2.2 v 1).mpr (by simp) x hx
      rw [one_mul, hmul] at this
      rw [hmul, ← this]; congr 2; field_simp
    rwa [norm_div, div_le_one (norm_pos_iff.mpr hDv)] at h1
  have hfin : {u : Pl k | ¬ (‖pv u D₀.val‖ ≤ 1 ∧ ‖pv u (D₀⁻¹).val‖ ≤ 1)}.Finite :=
    Filter.eventually_cofinite.mp ((B.ae D₀.val).and (B.ae (D₀⁻¹).val))
  have hun : ∀ u ∉ S₀ ∪ hfin.toFinset, ∀ D, IsDif D → ‖pv u D.val‖ = 1 := by
    intro u hu D hD
    have hu' : ‖pv u D₀.val‖ ≤ 1 ∧ ‖pv u (D₀⁻¹).val‖ ≤ 1 := by
      by_contra h
      exact hu (Finset.mem_union_right _ (hfin.mem_toFinset.mpr h))
    have hprod : ‖pv u D₀.val‖ * ‖pv u (D₀⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    have h0 : ‖pv u D₀.val‖ = 1 := by
      apply le_antisymm hu'.1
      by_contra h
      push_neg at h
      have : ‖pv u D₀.val‖ * ‖pv u (D₀⁻¹).val‖ < 1 := by
        calc ‖pv u D₀.val‖ * ‖pv u (D₀⁻¹).val‖ ≤ ‖pv u D₀.val‖ * 1 := by gcongr; exact hu'.2
          _ < 1 := by linarith
      linarith
    exact le_antisymm (h0 ▸ hle D₀ D hD₀ hD u) (h0 ▸ hle D D₀ hD hD₀ u)
  refine ⟨S₀ ∪ hfin.toFinset, 1, Finset.subset_union_left, ⟨one_ne_zero, fun D hD u hu => ?_⟩, ⟨neg_ne_zero.mpr one_ne_zero, fun D hD u hu => ?_⟩⟩
  · rw [hun u (by simpa using hu) D hD, map_one, map_one, norm_one]
  · rw [hun u (by simpa using hu) D hD, map_neg, map_neg, norm_neg, map_one, map_one, norm_one]

end GeneralLinearForms.Proofs₂.UnramifiedPlaceSet
