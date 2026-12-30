import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.TorsionFamily
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.UniqueEffectiveDivisor
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.CanonicalDivisorClass
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.TorsionOffTheta
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.InfinitelyManyCosets
import Gln.AnabelianGeometry.Foundations.Curves.CurveModels.DivisorReplacement
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.SimplePoleConstant
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree

noncomputable section

open Classical

namespace PadicSections.G.TorsionOverSubfield

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.TorsionEffectivePoints PadicSections.G.UniqueEffectiveDivisor PadicSections.G.FixedPointSums

theorem primeToPTorsionFamily_of (hKp : PlaceDivisorFunctionFieldClause) (hSp0 : RingHomExtendsToSpecialization) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) (hJac : Jac) (hJh : PlaceDivisorSeventhStatement)
    (hS0a : S0a) (hDl : CurveBaseChangeStatement) (hAc : PlaceDivisorThirdStatement) (hPv : PlaceDivisorSecondStatement) : PrimeToPTorsionFamily := by
  intro p k Ω _ _ _ hp hU C hC hg c hc hcd
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  set k₀ := k0 k k Ω with hk₀
  have hcl : IsAlgClosedFiniteTrdeg k₀ := (PadicSections.G.ThetaVarieties.c0_of p k k Ω hp hU).1
  obtain ⟨κ', hMd⟩ := PadicSections.G.CurveModelOverBase.divisorReplacement_of_specialisation hKp hSp0 hJR hJ8 hJ8L p k Ω hp hU C hC
  set C' : Cv k Ω := { C with κ := κ' } with hC'
  obtain ⟨T, hJ, hOK⟩ := hJac p k k Ω hp hU C' hMd
  obtain ⟨Φ, d, η, i, -, hTh0, -, hϑ, hΛ, hσ, -, -⟩ := hJ
  have hJh' := (hJh p k k Ω hp hU C' hMd.1 Φ d hTh0).2.1
  have hAc' := hAc p k k Ω hp hU C' hMd.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1
  have hdegpnt : ∀ V : C.CurvePlace₂, (C.pnt V).deg = 1 := by
    intro V; unfold Cv.pnt B.HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg1 V]; simp
  have hbot : ∀ V : C.CurvePlace₂, C.IsRationalPointOver ⊥ V → C.IsRationalPointOver k₀ V := fun V hV => by
    have h1 := (hPv p k k Ω hp hU C hC ⊥ V).1 hV
    exact (hPv p k k Ω hp hU C hC _ V).2 fun f hf hfV =>
      (bot_le : (⊥ : IntermediateField k Ω) ≤ k₀) (h1 f hf hfV)
  have hinf : C.IsRationalPointOver k₀ C.inf := hbot _ hC.2.2.2.2.2.2.2.1
  have hκpt : ∀ V ∈ κ'.support, C.IsRationalPointOver k₀ V := fun V hV => hbot V (hMd.1.2.2.2.2.2.2.2.2.1 V hV)
  have hκdeg : κ'.deg = (C.g : ℤ) - 1 := hMd.1.2.2.2.2.2.2.2.2.2.1
  have hfx : ∀ (Z : C.Dv) (hZ : Z ∈ B.DegreeZeroDivisors Ω C.F), (∀ V ∈ Z.support, C.IsRationalPointOver k₀ V) →
      T.IsFixedOverSubfield k₀ (i.symm ⟨Z, hZ⟩) := by
    intro Z hZ hZpt σ hσ'
    apply i.injective
    apply Subtype.ext
    rw [hσ σ, AddEquiv.apply_symm_apply]
    exact galoisAction_divisor_eq_of_support_fixed C' fun V hV => (hAc'.2.2 σ).2.2 k₀ V (hZpt V hV) hσ'
  have hsupp_sub : ∀ (A B : C.Dv), (∀ V ∈ A.support, C.IsRationalPointOver k₀ V) → (∀ V ∈ B.support, C.IsRationalPointOver k₀ V) →
      ∀ V ∈ (A - B).support, C.IsRationalPointOver k₀ V := fun A B hA hB V hV => by
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
    · exact hA V h
    · exact hB V h
  have hpntpt : ∀ V ∈ (C.pnt C.inf).support, C.IsRationalPointOver k₀ V := fun V hV => by
    unfold Cv.pnt at hV; rw [Finsupp.mem_support_single] at hV; rw [hV.1]; exact hinf
  have hNpt : ∀ N : ℤ, ∀ V ∈ (C.nInf N).support, C.IsRationalPointOver k₀ V := fun N V hV => by
    have : V ∈ (Finsupp.single C.inf (1 : ℤ)).support := Finsupp.support_smul hV
    rw [Finsupp.mem_support_single] at this
    rw [this.1]; exact hinf
  set ZA : C.Dv := c - C.pnt C.inf - κ' with hZA
  have hZA0 : ZA ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F ZA = 0
    rw [hZA, map_sub, map_sub]
    show c.deg - (C.pnt C.inf).deg - κ'.deg = 0
    rw [hcd, hdegpnt, hκdeg]; ring
  set Zz : C.Dv := C.nInf ((C.g : ℤ) - 1) - κ' with hZz
  have hZz0 : Zz ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F Zz = 0
    rw [hZz, map_sub]
    show (C.nInf ((C.g : ℤ) - 1)).deg - κ'.deg = 0
    rw [PadicSections.G.CanonicalDivisorPoints.deg_nInf C hF, hκdeg, sub_self]
  set A₀ := i.symm ⟨ZA, hZA0⟩ with hA₀
  set z := i.symm ⟨Zz, hZz0⟩ with hz
  have hA₀fx : T.IsFixedOverSubfield k₀ A₀ := hfx ZA hZA0 (hsupp_sub _ _ (hsupp_sub _ _ hc hpntpt) hκpt)
  have hzfx : T.IsFixedOverSubfield k₀ z := hfx Zz hZz0 (hsupp_sub _ _ (hNpt _) hκpt)
  have hiz : ((i z : B.DegreeZeroDivisors Ω C.F) : C.Dv) = Zz := by rw [hz, AddEquiv.apply_symm_apply]
  have hiA : ((i A₀ : B.DegreeZeroDivisors Ω C.F) : C.Dv) = ZA := by rw [hA₀, AddEquiv.apply_symm_apply]
  have hz0 : T.ϑ z = 0 := by
    rw [hϑ z]
    have hd : d (κ' + ((i z : B.DegreeZeroDivisors Ω C.F) : C.Dv)) = 0 := by
      rw [hiz, hZz, add_sub_cancel]
      apply (hJh' _ (PadicSections.G.CanonicalDivisorPoints.deg_nInf C hF _)).2
      intro h0
      have hnn : 0 ≤ C.nInf ((C.g : ℤ) - 1) := by
        intro V
        simp only [Cv.nInf, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul]
        have : (0 : ℤ) ≤ Finsupp.single C.inf (1 : ℤ) V := by
          rw [Finsupp.single_apply]; split_ifs <;> norm_num
        have hg1 : (0 : ℤ) ≤ (C.g : ℤ) - 1 := by omega
        positivity
      have h1 := one_mem_riemannRochSpace_of_nonneg (C := C) _ hnn
      have hfd : FiniteDimensional Ω (B.LSp (C.nInf ((C.g : ℤ) - 1))) := (hC.2.1.1 _).1
      have : B.LSp (C.nInf ((C.g : ℤ) - 1)) = ⊥ := Submodule.finrank_eq_zero.1 h0
      rw [this, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    show _ * d (κ' + _) = 0
    rw [hd, mul_zero]
  set G : Set T.M := {X | T.IsFixedOverSubfield k₀ X ∧ (∃ m : ℕ, ¬ p ∣ m ∧ X ∈ T.TorsionPreimageSubgroup m) ∧ T.ϑ (X + A₀) ≠ 0} with hG
  have hnew : ∀ L : List T.M, (∀ x ∈ L, x ∈ G) → ∃ X ∈ G, ∀ x ∈ L, X - x ∉ T.Λ := by
    intro L hL
    obtain ⟨X, h1, h2, h3, h4⟩ := newX hS0a hDl hp hU T hOK hcl A₀ z hA₀fx hzfx hz0 L.length L.get
      (fun j => (hL _ (List.get_mem L j)).1)
    refine ⟨X, ⟨h1, h2, h3⟩, fun x hx => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
    exact h4 j
  obtain ⟨R, hRG, hRi, hRp⟩ := PadicSections.G.InfinitelyManyClasses.inf_classes T.Λ G hnew
  let φ : T.M → C.Dv := fun X => c + ((i X : B.DegreeZeroDivisors Ω C.F) : C.Dv)
  have hφi : Set.InjOn φ R := by
    intro X _ X' _ h
    have : ((i X : B.DegreeZeroDivisors Ω C.F) : C.Dv) = ((i X' : B.DegreeZeroDivisors Ω C.F) : C.Dv) := add_left_cancel h
    exact i.injective (Subtype.ext this)
  have hsubΛ : ∀ X X' : T.M, φ X - φ X' ∈ B.Prin Ω C.F → X - X' ∈ T.Λ := by
    intro X X' h
    rw [hΛ]
    have e : φ X - φ X' = ((i (X - X') : B.DegreeZeroDivisors Ω C.F) : C.Dv) := by
      simp only [φ, map_sub, AddSubgroup.coe_sub]; abel
    rwa [← e]
  refine ⟨φ '' R, hRi.image hφi, ?_, ?_⟩
  · rintro _ ⟨X, hXR, rfl⟩
    obtain ⟨-, ⟨m, hm, hXm⟩, hϑX⟩ := hRG hXR
    have hiX0 : ((i X : B.DegreeZeroDivisors Ω C.F) : C.Dv).deg = 0 := (i X).2
    have hdegφ : (φ X).deg = (C.g : ℤ) := by
      show B.degHom Ω C.F (c + _) = _
      rw [map_add]
      show c.deg + ((i X : B.DegreeZeroDivisors Ω C.F) : C.Dv).deg = _
      rw [hcd, hiX0, add_zero]
    refine ⟨hdegφ, ?_, m, hm, ?_⟩
    ·
      have e1 : κ' + ((i (X + A₀) : B.DegreeZeroDivisors Ω C.F) : C.Dv) = φ X - C.pnt C.inf := by
        simp only [φ, map_add, AddSubgroup.coe_add, hiA, hZA]; abel
      have hdeg' : (φ X - C.pnt C.inf).deg = (C.g : ℤ) - 1 := by
        show B.degHom Ω C.F (φ X - C.pnt C.inf) = _
        rw [map_sub]
        show (φ X).deg - (C.pnt C.inf).deg = _
        rw [hdegφ, hdegpnt]
      have hd : d (φ X - C.pnt C.inf) ≠ 0 := by
        intro h0
        apply hϑX
        rw [hϑ (X + A₀)]
        show _ * d (κ' + _) = 0
        rw [e1, h0, mul_zero]
      have hl0 : C.ℓ (φ X - C.pnt C.inf) = 0 := by
        by_contra h
        exact hd ((hJh' _ hdeg').2 h)
      have hle : C.ℓ (φ X) ≤ 1 := by
        have := PadicSections.K.riemann_roch_one_point_step Ω C.F hF (φ X - C.pnt C.inf) C.inf
        rw [show φ X - C.pnt C.inf + Finsupp.single C.inf 1 = φ X by unfold Cv.pnt; abel] at this
        unfold Cv.ℓ at hl0 ⊢
        omega
      have hge : 1 ≤ C.ℓ (φ X) := by
        have := (hC.2.1.1 (φ X)).2
        rw [hdegφ] at this
        unfold Cv.ℓ
        omega
      omega
    · have hmX : m • X ∈ T.Λ := hXm
      rw [hΛ] at hmX
      have e : ((i (m • X) : B.DegreeZeroDivisors Ω C.F) : C.Dv) = (m : ℤ) • (φ X - c) := by
        simp only [φ, map_nsmul, AddSubgroup.coe_nsmul, add_sub_cancel_left, natCast_zsmul]
      rwa [e] at hmX
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩ h
    rw [hRp X hX X' hX' (hsubΛ X X' h)]

end PadicSections.G.TorsionOverSubfield
