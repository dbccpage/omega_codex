import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.ZeroOrderBound
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DivisorReduction
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem mapDomain_sumOfPoints {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (f : C.CurvePlace₂ → C.CurvePlace₂)
    (Q : Fin C.g → C.CurvePlace₂) : Finsupp.mapDomain f (C.PlaceSumDivisor₂ Q) = C.PlaceSumDivisor₂ (f ∘ Q) := by
  unfold Cv.PlaceSumDivisor₂
  have := map_sum (Finsupp.mapDomain.addMonoidHom f) (fun j => Finsupp.single (Q j) (1 : ℤ)) Finset.univ
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single] at this
  exact this

theorem mem_principal_of_pTorsion_of_specializes_zero (hJ8 : J8) (hJ8L : J8L) (hPp : MultiplicationByIntegerProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (hJ : HasJacobianThetaData p K k Ω C) (s' : Sp Ω)
    (u' : ValuationSubring C.F) (rd' : u' →+* C.F) (rp' : C.CurvePlace₂ → C.CurvePlace₂) (hOv' : s'.IsSpecializationOver (k0 K k Ω))
    (hRj' : C.IsCurveReductionAlong (k0 K k Ω) s' u' rd' rp') (X : C.Dv) (hX0 : X ∈ B.DegreeZeroDivisors Ω C.F)
    (hpX : p • X ∈ B.Prin Ω C.F) (hmd : Finsupp.mapDomain rp' X = 0) : X ∈ B.Prin Ω C.F := by
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  obtain ⟨TT, Φ, d, η, i, hJd, hOK⟩ := hJ
  set X' : TT.M := i.symm ⟨X, hX0⟩ with hX'
  have hiX' : (i X' : C.Dv) = X := by rw [hX']; simp
  have hpXΛ : p • X' ∈ TT.Λ := by
    rw [hJd.2.2.2.2.1]
    rw [map_nsmul]
    simpa [hiX'] using hpX
  have hfl0 : TT.fl (p • X') = ⊥ := hOK.o5c _ hpXΛ
  have hfl : TT.fl X' ≤ k0 K k Ω := (hPp p K k Ω hp hU C.g TT hOK).1 _ X' hCl (by rw [hfl0]; exact bot_le)
  obtain ⟨y, hyΛ, hFx⟩ := hOK.o6b _ hCl X' hfl
  have hred := (hOK.o6a _ hCl _ hFx).2 s' hOv'
  obtain ⟨u'', rd'', rp'', hRj'', hmdJ⟩ := hJd.2.2.2.2.2.2.2 s' hOv'
  have hj8' := hJ8 p K k Ω hp hU C hC s' u' rd' rp' hOv' hRj'
  have hj8'' := hJ8 p K k Ω hp hU C hC s' u'' rd'' rp'' hOv' hRj''
  have hrr : rp'' = rp' := by
    funext V
    exact (hj8''.1 V (rp' V)).mpr ((hj8'.1 V (rp' V)).mp rfl)
  have h1 := hmdJ (X' + y)
  rw [hred, hrr, map_add, AddSubgroup.coe_add, Finsupp.mapDomain_add, hiX', hmd, zero_add] at h1
  have hiy : (i y : C.Dv) ∈ B.Prin Ω C.F := (hJd.2.2.2.2.1 y).mp hyΛ
  have hmy := (hJ8L p K k Ω hp hU C hC s' u' rd' rp' hOv' hRj').1 _ hiy
  have : X = Finsupp.mapDomain rp' (i y : C.Dv) - (i y : C.Dv) := by rw [← h1]; abel
  rw [this]
  exact (B.Prin Ω C.F).sub_mem hmy hiy

theorem effective_eq_of_dim_eq_one_of_principal {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Bd B' : C.Dv)
    (hB0 : 0 ≤ Bd) (hB'0 : 0 ≤ B') (hℓ : C.ℓ Bd = 1) (hpr : B' - Bd ∈ B.Prin Ω C.F) : B' = Bd := by
  obtain ⟨w, hw0, hw⟩ := hpr
  have hwL : w ∈ B.LSp Bd := by
    rw [mem_riemannRochSpace_iff₂]
    intro V t ht
    rw [hw V t ht]
    refine (valuation_unif_zpow_le_iff₄ ht _ _).2 ?_
    have := hB'0 V
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega
  obtain ⟨a, ha⟩ := PadicSections.G.Mv.ValueDivisorTransport.exists_eq_algebraMap_of_mem_lSp hB0 hℓ (hC.2.1.1 Bd).1 hwL
  have ha0 : a ≠ 0 := fun h0 => hw0 (by rw [ha, h0, map_zero])
  ext V
  obtain ⟨t, ht⟩ := (⟨_, isUnif_chosen_uniformizer hC.1 V⟩ : ∃ t, B.IsUnif V t)
  have h1 := hw V t ht
  rw [ha, valuation_const_eq_one₄ V a ha0, ← zpow_zero (V.1.valuation t)] at h1
  have h2 := uniformizer_valuation_zpow_injective ht h1
  simp only [Finsupp.sub_apply] at h2
  omega

end PadicSections.G
