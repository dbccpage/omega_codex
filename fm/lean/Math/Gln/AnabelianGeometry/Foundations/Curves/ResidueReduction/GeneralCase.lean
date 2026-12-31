import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.UnitCase
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.Fibre

noncomputable section

open Classical

namespace PadicSections.G.GeneralCase

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FunctionReductionAdditive PadicSections.G.ReductionLinearCombination PadicSections.G.PlaceValuationUnits PadicSections.G.SumOfResidues PadicSections.G.SpecializationRingOperations
  PadicSections.G.ReductionUnitCase PadicSections.G.ResidueReductionFibre

theorem core_of : Core := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s u rd rp hs hR y t ht0 hty htu hne ψ
  have hFib := PadicSections.G.PlaceValueFibre.fib_of p K k Ω hp hU C hC s u rd rp hs hR y t ht0 hty htu
  obtain ⟨hcomap, hloc, hc, hfix, hval, -, -, hV, -⟩ := hR
  have : IsLocalHom rd := hloc
  have hF : ∀ x, rp x = y → t ∈ x.1 ∧ B.IsUnif x (t - algebraMap Ω C.F (C.vl x t)) ∧
      ∀ x', rp x' = y → C.vl x' t = C.vl x t → x' = x := fun x hx => by
    obtain ⟨-, -, h1, h2, h3⟩ := hFib x hx
    exact ⟨h1, h2, h3⟩
  have hw : ∀ x, rp x = y → ∃ h : C.vl x t ∈ s.w, s.ρ ⟨_, h⟩ = C.vl y t := fun x hx => by
    obtain ⟨h, h1, -⟩ := hFib x hx
    exact ⟨h, h1⟩
  have htK : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    unfold Cv.FunctionSubfieldOver; exact Subfield.subset_closure (Or.inl ht0)
  have htr : Red rd t t := hfix t htK
  have hL : (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), C.cf x (t - algebraMap Ω C.F (C.vl x t)) 1 (ψ : C.F)) =
      ∑ᶠ x, ResiduesOverPlace rp y t ψ x := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    rfl
  rw [hL]
  have hunit := core_unit p k hp hU hC hF hloc hc hV hw htu htr
  by_cases hψ : rd ψ = 0
  · by_cases hψ0 : (ψ : C.F) = 0
    · have e : ψ = 0 := Subtype.ext hψ0
      subst e
      rw [map_zero, laurentCoeff_zero₃ p K k Ω hp hU C hC htu]
      have : ResiduesOverPlace rp y t ((0 : u) : C.F) = 0 := by
        funext x
        simp only [ResiduesOverPlace, Pi.zero_apply]
        split_ifs with hx
        · exact laurentCoeff_zero₃ p K k Ω hp hU C hC (hF x hx).2.1 1
        · rfl
      rw [this]
      simp only [Pi.zero_apply, finsum_zero]
      exact ⟨s.w.zero_mem, map_zero _⟩
    · obtain ⟨a, ha⟩ := hval (ψ : C.F)
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero, map_zero, Valuation.zero_iff] at ha
        exact hψ0 ha
      have hau : algebraMap Ω C.F a ∈ u := by
        rw [← u.valuation_le_one_iff, ← ha, u.valuation_le_one_iff]; exact ψ.2
      have haw : a ∈ s.w := by
        rw [← hcomap]; exact hau
      have hA0 : algebraMap Ω C.F a ≠ 0 := (map_ne_zero _).2 ha0
      set ψ' := (ψ : C.F) * (algebraMap Ω C.F a)⁻¹ with hψ'
      have hv1 : u.valuation ψ' = 1 := by
        rw [hψ', map_mul, map_inv₀, ha, mul_inv_cancel₀]
        rw [Valuation.ne_zero_iff]; exact hA0
      have hψ'u : ψ' ∈ u := by rw [← u.valuation_le_one_iff, hv1]
      have hunitψ' : IsUnit (⟨ψ', hψ'u⟩ : u) := (u.valuation_eq_one_iff _).2 hv1
      have hrd' : rd ⟨ψ', hψ'u⟩ ≠ 0 := (hunitψ'.map rd).ne_zero
      have hdec : (ψ : C.F) = a • ψ' := by
        rw [hψ', Algebra.smul_def]; field_simp
      have hred := red_mul (red_const hc a haw) (⟨hψ'u, rfl⟩ : Red rd ψ' (rd ⟨ψ', hψ'u⟩))
      rw [← Algebra.smul_def, ← hdec] at hred
      have hρa : s.ρ ⟨a, haw⟩ = 0 := by
        have h1 := red_unique hred (⟨ψ.2, rfl⟩ : Red rd (ψ : C.F) (rd ψ))
        rw [hψ] at h1
        rcases mul_eq_zero.1 h1 with h | h
        · exact (map_eq_zero_iff _ (algebraMap Ω C.F).injective).1 h
        · exact absurd h hrd'
      have h' := hunit ⟨ψ', hψ'u⟩ hrd'
      rw [show ((ψ : u) : C.F) = a • ψ' from hdec, fiberResidueSum_smul p k hp hU hC hF]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_finsum _ _, hψ, laurentCoeff_zero₃ p K k Ω hp hU C hC htu]
      have := to_mul (⟨haw, hρa⟩ : s.SpecializesTo₂ a 0) h'
      rwa [zero_mul] at this
  · exact hunit ψ hψ

end PadicSections.G.GeneralCase
