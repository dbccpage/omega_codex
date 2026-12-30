import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.RationalPoint
import Gln.AnabelianGeometry.Foundations.Curves.NonHyperelliptic.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem GenericPointUniqueness.co (hWd : SpecialDivisorStatements.NoUniversallySpecialPlace) : SpecialDivisorStatements.GenericPointUniqueDifference := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC hg L hL hk P V hP hfl
  have : IsAlgClosed Ω := hU.2.2.1
  have hprin0 : ∀ y : C.Dv, y ∈ B.Prin Ω C.F → y ∈ B.DegreeZeroDivisors Ω C.F := by
    intro y hy
    obtain ⟨f, hf, hD⟩ := hy
    exact (AddMonoidHom.mem_ker).2 (LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf hD)
  have hX := RationalPointSpecialization.mem2 hp hU hC V P
  obtain ⟨y, hy, hsupp⟩ := JacobianConstruction.jc p K k Ω hp hU C hC L _ hL hX hfl
  set τ := C.pnt V - C.pnt P + y with hτ
  obtain ⟨s, hag, hrp⟩ := ((placeDivisorEleventhStatement_of jR_holds) p K k Ω hp hU C hC L P hk hP).1 (BaseSpecialization.sp0 Ω)
    C.inf (fun c _ => BaseSpecialization.identitySpecialization_to_self c)
  have hsL : s.IsSpecializationOver L := fun c hc => hag c hc c (BaseSpecialization.identitySpecialization_to_self c)
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  obtain ⟨u, rd, rp, hRj⟩ := jR_holds p K k Ω hp hU C hC s hsk
  have hPi := hrp u rd rp hRj
  have hfix : ∀ W ∈ τ.support, rp W = id W := fun W hW =>
    (JacobianConstruction.j8 p K k Ω hp hU C hC s u rd rp hsk hRj).2.1 L W hsL hL (hsupp W hW)
  have hR0 := (JacobianConstruction.j8L p K k Ω hp hU C hC s u rd rp hsk hRj).1 _ ((B.Prin Ω C.F).neg_mem hy)
  have hmap : Finsupp.mapDomain rp (-y) = C.pnt (rp V) - C.pnt C.inf - τ := by
    have e : -y = (C.pnt V - C.pnt P) - τ := by rw [hτ]; abel
    rw [e, Finsupp.mapDomain_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_congr hfix,
      Finsupp.mapDomain_id]
    unfold Cv.pnt
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hPi]
  rw [hmap] at hR0
  set a := rp V with ha
  have hτ0 : τ ∈ B.DegreeZeroDivisors Ω C.F := add_mem hX (hprin0 y hy)
  have hflτ : C.fl τ ≤ L := (JacobianConstruction.jp p K k Ω hp hU C hC L τ hsupp).2.2 hτ0
  have hfla : C.fl (C.pnt a - C.pnt C.inf) ≤ L := by
    have e : C.pnt a - C.pnt C.inf = τ + (C.pnt a - C.pnt C.inf - τ) := by abel
    rw [e, ((JacobianConstruction.j5 p K k Ω hp hU C hC L τ τ hτ0 hτ0).2.1 _ hR0).1]
    exact hflτ
  have haL : C.IsRationalPointOver L a := RationalPointSpecialization.ptL hp hU hC hL hfla
  by_cases hai : a = C.inf
  · rw [hai, sub_self, zero_sub] at hR0
    have hτP : τ ∈ B.Prin Ω C.F := by simpa using (B.Prin Ω C.F).neg_mem hR0
    have hXP : C.pnt V - C.pnt P ∈ B.Prin Ω C.F := by
      have e : C.pnt V - C.pnt P = τ - y := by rw [hτ]; abel
      rw [e]; exact sub_mem hτP hy
    exact (gn_holds₃ p K k Ω hp hU C hC).2.2.1 V P hXP
  · exfalso
    have hPv := placeDivisorSecondStatement_holds p K k Ω hp hU C hC
    have hPtbot : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
    have hinfL : C.IsRationalPointOver L C.inf := RationalSupport.pt_mono ⊥ _ bot_le hPv _ hPtbot
    have hPne : P ≠ C.inf := by
      rintro rfl; exact ThetaTensorSpanPart01.not_rational_of_generic le_rfl hP hinfL
    have hD : C.pnt V + C.pnt C.inf - (C.pnt P + C.pnt a) ∈ B.Prin Ω C.F := by
      have e : C.pnt V + C.pnt C.inf - (C.pnt P + C.pnt a) =
          -y - (C.pnt a - C.pnt C.inf - τ) := by rw [hτ]; abel
      rw [e]; exact sub_mem ((B.Prin Ω C.F).neg_mem hy) hR0
    have hne : C.pnt P + C.pnt a ≠ C.pnt V + C.pnt C.inf := by
      intro h
      have h2 := congrArg (fun D : C.Dv => D C.inf) h
      simp only [Cv.pnt, Finsupp.add_apply, Finsupp.single_apply] at h2
      rw [if_neg hPne, if_neg hai, if_pos trivial] at h2
      split_ifs at h2 <;> omega
    have h0 : (0 : C.Dv) ≤ C.pnt P + C.pnt a := by
      unfold Cv.pnt
      exact add_nonneg (Finsupp.single_nonneg.2 zero_le_one) (Finsupp.single_nonneg.2 zero_le_one)
    have h0' : (0 : C.Dv) ≤ C.pnt V + C.pnt C.inf := by
      unfold Cv.pnt
      exact add_nonneg (Finsupp.single_nonneg.2 zero_le_one) (Finsupp.single_nonneg.2 zero_le_one)
    have h2 := RiemannRochConstantValue.two_le hp hU hC h0 h0' hne hD
    have hsa : ∀ W ∈ (C.pnt a).support, C.IsRationalPointOver L W := by
      intro W hW
      unfold Cv.pnt at hW
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hW)]
      exact haL
    refine hWd p K k Ω hp hU C hC 1 hg a ?_
    intro E hE0 hE1
    obtain ⟨W, rfl⟩ := DegreeTwoDivisors.eff1 hC.1 hE0 (by exact_mod_cast hE1)
    exact h2.trans (RationalPointSpecialization.spec hp hU hC hL hk hP hsa W)

end PadicSections.G.Mv
