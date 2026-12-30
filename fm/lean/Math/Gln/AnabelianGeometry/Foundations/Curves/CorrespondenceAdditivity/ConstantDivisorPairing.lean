import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem rationalDivisorPairsToZero_of_premises (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) (hRs : ResidueStatement) : RationalDivisorPairsToZero := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hPg X ξ hX hfl hξ
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set E := C'.ptF (k0 K k Ω) P with hEdef
  have hE : k0 K k Ω ≤ E := fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)
  have hgv := (genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P
  have hψ : ∀ a ∈ E, ∃ φ, φ ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P φ = a :=
    fun a ha => ((hgv.2.1 hPg a ha).1).exists
  obtain ⟨G₀, hG₀, -, hfl0⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC (k0 K k Ω)
  obtain ⟨y, hy, hXy⟩ := (hfl0 X hX.2).1.1 hfl
  have hX₀ : X + y ∈ RationallySpannedDivisors C (k0 K k Ω) := (hG₀ _).1 hXy
  obtain ⟨GE, hGE, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E
  have hyE : y ∈ RationallySpannedDivisors C E := by
    have h1 := sub_mem ((hGE _).2 (rational_divisors_mono C hE hX₀)) ((hGE X).2 hX.1)
    rw [add_sub_cancel_left] at h1
    exact (hGE y).1 h1
  have hOy : C.IsSpannedOverSubfield E (B.LSp y) := by
    have := hyE 0
    simpa [Cv.nInf] using this
  obtain ⟨g, hgE, hg0, hgd⟩ := exists_rational_generator_principal C hC hy hOy
  obtain ⟨ψ, hψL, hψv⟩ := hψ _ (adelePairing_dlog_mem hDe hCa hp hU hC Δ E hE ξ hξ g hgE)
  set Bad := (finite_poles_of_function hU hC' ψ).toFinset with hBad
  have hBadm : ∀ U, U ∈ Bad ↔ ψ ∉ U.1 := fun U => by rw [hBad, Set.Finite.mem_toFinset]; rfl
  have hBadPt : ∀ U ∈ Bad, C'.IsRationalPointOver (k0 K k Ω) U := by
    intro U hU'
    by_contra hnp
    exact (hBadm U).1 hU' (regularAtNonrationalPlaces_holds p K k Ω hp hU C' hC' U hnp ψ hψL)
  set ζ : C'.CurvePlace₂ →₀ C'.F := ∑ U ∈ Bad, Finsupp.single U ψ with hζ
  have hζapp : ∀ W, ζ W = if W ∈ Bad then ψ else 0 := by
    intro W
    rw [hζ, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hζsupp : ζ.support ⊆ Bad := by
    intro W hW
    by_contra h; exact (Finsupp.mem_support_iff.1 hW) (by rw [hζapp, if_neg h])
  refine ⟨ζ, ⟨fun W => ?_, fun W hW => hBadPt W (hζsupp hW), ?_⟩, ?_⟩
  · rw [hζapp]; split_ifs
    · exact hψL
    · exact zero_mem _
  · intro s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hDf hsupp
    have hinf : Infinite (k0 K k Ω ⊓ k0 K k Ω : IntermediateField K Ω) := by
      rw [inf_idem]; exact RationalPointChoice.k0_infinite hU
    obtain ⟨γ, hγL, hγu, hγ⟩ := hLeR p K k Ω hp hU C hC s u rd rp hs hR (k0 K k Ω) (X + y) hX₀
      ξ.support hinf
    have hγ0 : γ ≠ 0 := by
      rintro rfl; rw [Valuation.map_zero] at hγu; exact zero_ne_one hγu
    obtain ⟨D₀, hD₀⟩ := PadicSections.G.CapCntZ.div_exists hC.1 (inv_ne_zero hγ0)
    have hF0 : γ⁻¹ * g ≠ 0 := mul_ne_zero (inv_ne_zero hγ0) hg0
    have hDF : B.IsDivOf Ω C.F (γ⁻¹ * g) (D₀ + y) := fun V t ht => by
      rw [map_mul, hD₀ V t ht, hgd V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
    have hadmF : ∀ x ∈ (X + (D₀ + y) - p • (0 : C.Dv)).support, rp x ∉ ξ.support := by
      intro x hx hxξ
      rw [Finsupp.mem_support_iff] at hx
      apply hx
      have ht := isUnif_chosen_uniformizer hC.1 x
      have h1 := hD₀ x (un C x) ht
      rw [map_inv₀, hγ x hxξ (un C x) ht, ← zpow_neg] at h1
      have h2 : D₀ x = -(X + y) x := le_antisymm ((valuation_uniformizer_zpow_le_iff₂ ht _ _).1 h1.le)
        ((valuation_uniformizer_zpow_le_iff₂ ht _ _).1 h1.ge)
      simp only [smul_zero, sub_zero, Finsupp.add_apply] at h2 ⊢
      linarith
    have h₀ := pairing_dlog_sub_pairing_dlog_mem_of_admissible hDe hCa hp hU hC Δ X ξ hξ s u rd rp hs hR f (γ⁻¹ * g) Df (D₀ + y) Y' 0
      hf hF0 hDf hDF hsupp hadmF
    rw [coordinateLogDeriv_mul Δ (inv_ne_zero hγ0) hg0, adelePairing_add_right hp hU hC Δ, ← hψv] at h₀
    have hf₀ : Δ.pr ξ (Δ.dl γ⁻¹) ∈ s.w :=
      (hs _ (adelePairing_dlog_mem hDe hCa hp hU hC Δ (k0 K k Ω) le_rfl ξ hξ γ⁻¹ (inv_mem hγL))).1
    by_cases hW : rp' P ∈ Bad
    · rw [hζapp, if_pos hW]
      have := add_mem h₀ hf₀
      convert this using 1; ring
    · have hvψ : C'.vl P ψ ∈ s.w := by
        refine (hR'.2.2.2.2.2.1 P ψ hψL ?_).2
        by_contra h; exact hW ((hBadm _).2 h)
      have hvl0 : C'.vl P 0 = 0 := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C' P 0 0 (by simp)
      rw [hζapp, if_neg hW, hvl0]
      have := add_mem (add_mem h₀ hf₀) hvψ
      convert this using 1; ring
  · intro η
    have hfs := (hRs p K k Ω hp hU C' hC' Δ').1 (ψ * η)
    rw [finsum_eq_sum_of_support_subset (s := Bad) _ (fun V hV => by
      rw [Function.mem_support] at hV
      rw [Finset.mem_coe, hBadm]
      intro hψV
      exact hV (residue_regular_mul_regularForm_eq_zero hp hU hC' Δ' V ψ hψV η η.2))] at hfs
    unfold CoordinateDerivation₂.pr
    rw [Finsupp.sum_of_support_subset ζ hζsupp _ (fun V _ => by
      rw [zero_mul, residue_zero₂ hp hU hC' Δ'])]
    rw [← hfs]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [hζapp, if_pos hV]

end PadicSections.G.Mv
