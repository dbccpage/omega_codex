import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.RationalValues
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.ConstantDivisorPairing

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_orthogonal_image_adele_of_orthogonal (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hRs : ResidueStatement) (hVx : LocalEquationAuxiliaryA) {p : ℕ} {K k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω}
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (hPg : C'.IsGenericPointOver (k0 K k Ω) P) (X : C.Dv)
    (hX : IsPointFieldDegreeZeroDivisor k C P X) (ξ : C.CurvePlace₂ →₀ C.F) (hξ : IsRationalRepartition k C ξ) (hperp : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.pr ξ h = 0) :
    ∃ ζ : C'.CurvePlace₂ →₀ C'.F, PhR k p Δ Δ' P X ξ ζ ∧ ∀ η : Δ'.FormsWithBoundedPoles 0, Δ'.pr ζ η = 0 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have := Fact.mk hp
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨φ, hφL, hφV⟩ := exists_function_sub_regular_of_orthogonal_forms hRs hp hU hC Δ ξ hξ hperp
  set T := ξ.support with hTdef
  have hTpt : ∀ V ∈ T, C.IsRationalPointOver (k0 K k Ω) V := fun V hV => (hξ V).2 (Finsupp.mem_support_iff.1 hV)
  have hφreg : ∀ V, V ∉ T → φ ∈ V.1 := by
    intro V hV
    have h := hφV V
    rw [Finsupp.notMem_support_iff.1 hV, zero_sub] at h
    simpa using neg_mem h
  set E := C'.ptF (k0 K k Ω) P with hEdef
  have hE : k0 K k Ω ≤ E := fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)
  have hgv := (genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P
  have hψ : ∀ a ∈ E, ∃ φ, φ ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P φ = a :=
    fun a ha => ((hgv.2.1 hPg a ha).1).exists
  set XT : C.Dv := ∑ V ∈ T, Finsupp.single V (X V) with hXT
  have hXTapp : ∀ V, XT V = if V ∈ T then X V else 0 := by
    intro V; rw [hXT, Finsupp.finsetSum_apply]; simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  set X' := X - XT with hX'
  have hX'app : ∀ V, X' V = if V ∈ T then 0 else X V := by
    intro V; rw [hX', Finsupp.sub_apply, hXTapp]; split_ifs <;> simp
  obtain ⟨G₀, hG₀, hG₀pt, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC (k0 K k Ω)
  have hXT0 : XT ∈ RationallySpannedDivisors C (k0 K k Ω) := by
    refine (hG₀ XT).1 (mem_addSubgroup_of_support_rational C (k0 K k Ω) G₀ hG₀pt (fun V hV => hTpt V ?_))
    by_contra h; exact (Finsupp.mem_support_iff.1 hV) (by rw [hXTapp, if_neg h])
  obtain ⟨GE, hGE, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E
  have hX'E : X' ∈ RationallySpannedDivisors C E :=
    (hGE X').1 (sub_mem ((hGE X).2 hX.1) ((hGE XT).2 (rational_divisors_mono C hE hXT0)))
  set c₁ : Ω := ∑ V ∈ T, (X V : Ω) * C.vl V (ξ V - φ) with hc₁
  set c₂ : Ω := ∑ V ∈ X'.support, (X' V : Ω) * C.vl V φ with hc₂
  have hc₁E : c₁ ∈ E := hE (sum_mem fun V hV => mul_mem (intCast_mem _ _)
    (value_mem_k0_of_regular hp hU hC V (hTpt V hV) _ (sub_mem (hξ V).1 hφL) (hφV V)))
  have hc₂E : c₂ ∈ E := hVx p K k Ω hp hU C hC E X' φ hX'E (functionsOver_mono_field hE hφL)
    (fun V hV => by
      have hVT : V ∈ T := by by_contra h; exact hV (hφreg V h)
      refine ⟨RationalSupport.pt_mono _ _ hE (placeDivisorSecondStatement_holds p K k Ω hp hU C hC) V (hTpt V hVT), ?_⟩
      rw [Finsupp.mem_support_iff, hX'app, if_pos hVT]; exact fun h => h rfl)
  obtain ⟨ψ, hψL, hψv⟩ := hψ _ (add_mem (neg_mem hc₁E) hc₂E)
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
  · intro s u rd rp u' rd' rp' hs hR hR' f Dd Y hf hDf hsupp
    have hfix := reduction_place_eq_self_of_rational gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hC s u rd rp hs hR
    have hterm : ∀ V, rp V ∈ T → ((Dd V : Ω) + (X V : Ω)) = 0 := by
      intro V hV
      have e : (X + Dd - p • Y) V = 0 := by
        by_contra h0; exact hsupp V (Finsupp.mem_support_iff.2 h0) hV
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at e
      have e' : ((X V + Dd V - (p : ℤ) * Y V : ℤ) : Ω) = 0 := by rw [e]; simp
      push_cast at e'
      rw [CharP.cast_eq_zero, zero_mul, sub_zero] at e'
      rw [add_comm]; exact e'
    set S := T ∪ Dd.support ∪ X.support with hS
    have hTS : T ⊆ S := fun V hV => by simp [hS, hV]
    have hres : ∑ V ∈ S, Δ.rs V (φ * Δ.dl f) = 0 := by
      have hfs := (hRs p K k Ω hp hU C hC Δ).1 (φ * Δ.dl f)
      rwa [finsum_eq_sum_of_support_subset (s := S) _ (fun V hV => by
        rw [Function.mem_support] at hV
        rw [Finset.mem_coe]
        by_contra hVS
        apply hV
        have hVT : V ∉ T := fun h => hVS (hTS h)
        rw [residue_regular_mul_dlog hDe hCa hp hU hC Δ V φ (hφreg V hVT) f hf Dd hDf]
        have : Dd V = 0 := by
          by_contra h; exact hVS (by simp [hS, Finsupp.mem_support_iff, h])
        rw [this]; simp)] at hfs
    have hout : ∀ V ∈ S \ T, Δ.rs V (φ * Δ.dl f) = (Dd V : Ω) * C.vl V φ := fun V hV =>
      residue_regular_mul_dlog hDe hCa hp hU hC Δ V φ (hφreg V (Finset.mem_sdiff.1 hV).2) f hf Dd hDf
    have hpr : Δ.pr ξ (Δ.dl f) =
        ∑ V ∈ T, ((Dd V : Ω) * C.vl V (ξ V - φ) + Δ.rs V (φ * Δ.dl f)) := by
      unfold CoordinateDerivation₂.pr Finsupp.sum
      refine Finset.sum_congr rfl fun V hV => ?_
      rw [← residue_regular_mul_dlog hDe hCa hp hU hC Δ V _ (hφV V) f hf Dd hDf, ← residue_add₂ hp hU hC Δ]
      congr 1; ring
    have hc₂' : c₂ = ∑ V ∈ S \ T, (X V : Ω) * C.vl V φ := by
      rw [hc₂]
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro V hV
        have hVT : V ∉ T := by
          intro h; apply Finsupp.mem_support_iff.1 hV; rw [hX'app, if_pos h]
        refine Finset.mem_sdiff.2 ⟨?_, hVT⟩
        have : X V ≠ 0 := by
          have := Finsupp.mem_support_iff.1 hV; rwa [hX'app, if_neg hVT] at this
        simp [hS, Finsupp.mem_support_iff, this]
      · intro V hV
        have hVT := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hV).1).2
        have h0 : X' V = 0 := Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hV).2
        rw [hX'app, if_neg hVT] at h0
        rw [h0]; simp
      · intro V hV
        have hVT : V ∉ T := by
          intro h; apply Finsupp.mem_support_iff.1 hV; rw [hX'app, if_pos h]
        rw [hX'app, if_neg hVT]
    have hsplit := Finset.sum_sdiff hTS (f := fun V => Δ.rs V (φ * Δ.dl f))
    rw [hres] at hsplit
    have key : Δ.pr ξ (Δ.dl f) - (-c₁ + c₂) =
        ∑ V ∈ T, ((Dd V : Ω) + (X V : Ω)) * C.vl V (ξ V - φ) -
          ∑ V ∈ S \ T, ((Dd V : Ω) + (X V : Ω)) * C.vl V φ := by
      rw [hpr, hc₁, hc₂', Finset.sum_add_distrib]
      have e1 : ∑ V ∈ T, Δ.rs V (φ * Δ.dl f) = -∑ V ∈ S \ T, (Dd V : Ω) * C.vl V φ := by
        rw [← Finset.sum_congr rfl hout]; linear_combination hsplit
      rw [e1]
      simp only [add_mul, Finset.sum_add_distrib]
      ring
    have hmain : Δ.pr ξ (Δ.dl f) - (-c₁ + c₂) ∈ s.w := by
      rw [key]
      refine sub_mem (sum_mem fun V hV => ?_) (sum_mem fun V hV => ?_)
      · rw [hterm V (by rw [hfix V (hTpt V hV)]; exact hV), zero_mul]; exact zero_mem _
      · by_cases hrp : rp V ∈ T
        · rw [hterm V hrp, zero_mul]; exact zero_mem _
        · refine mul_mem (add_mem (intCast_mem _ _) (intCast_mem _ _)) ?_
          exact (hR.2.2.2.2.2.1 V φ hφL (hφreg _ hrp)).2
    by_cases hW : rp' P ∈ Bad
    · rw [hζapp, if_pos hW, hψv]; exact hmain
    · have hvψ : C'.vl P ψ ∈ s.w := by
        refine (hR'.2.2.2.2.2.1 P ψ hψL ?_).2
        by_contra h; exact hW ((hBadm _).2 h)
      have hvl0 : C'.vl P 0 = 0 := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C' P 0 0 (by simp)
      rw [hζapp, if_neg hW, hvl0, sub_zero]
      have := add_mem hmain hvψ
      rw [hψv] at this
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
