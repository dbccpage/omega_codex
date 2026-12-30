import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.RationalPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.JacobiInversion

noncomputable section

open Classical

namespace PadicSections.G.JacobianGaloisPointSum

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData PadicSections.G.JacobianAssembly PadicSections.G.JacobianThetaDegree PadicSections.G.JacobianFixedPoints
  PadicSections.G.JacobianFixedField PadicSections.G.JacobiInversion

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem mapDomain_tupleDivisor_sub_infinity (f : C.CurvePlace₂ → C.CurvePlace₂) (hf : f C.inf = C.inf) (P : Fin C.g → C.CurvePlace₂) (N : ℤ) :
    Finsupp.mapDomain f (C.PlaceSumDivisor₂ P - C.nInf N) = C.PlaceSumDivisor₂ (f ∘ P) - C.nInf N := by
  simp [Cv.PlaceSumDivisor₂, Cv.nInf, Finsupp.mapDomain_sub, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, Finsupp.smul_single, hf]

theorem galois_divisor_eq_mapDomain (σ : Ω ≃ₐ[K] Ω) (X : C.Dv) : C.gs σ X = Finsupp.mapDomain (C.gp σ) X := rfl

theorem key (f : C.CurvePlace₂ → C.CurvePlace₂) (hf : f C.inf = C.inf) (P Q : Fin C.g → C.CurvePlace₂)
    (hPQ : ∀ j, f (P j) = Q j) (X Y : C.Dv)
    (h1 : Finsupp.mapDomain f (X - (C.PlaceSumDivisor₂ P - C.nInf C.g)) ∈ B.Prin Ω C.F)
    (h2 : Y - (C.PlaceSumDivisor₂ Q - C.nInf C.g) ∈ B.Prin Ω C.F) :
    Finsupp.mapDomain f X - Y ∈ B.Prin Ω C.F := by
  have hfP : f ∘ P = Q := funext hPQ
  have e : Finsupp.mapDomain f X =
      Finsupp.mapDomain f (X - (C.PlaceSumDivisor₂ P - C.nInf C.g)) + (C.PlaceSumDivisor₂ Q - C.nInf C.g) := by
    rw [← hfP, ← mapDomain_tupleDivisor_sub_infinity f hf, ← Finsupp.mapDomain_add, sub_add_cancel]
  rw [e, show ∀ a b c : C.Dv, a + b - c = a - (c - b) from fun a b c => by abel]
  exact sub_mem h1 h2

end

theorem s6d : S6d := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL L hL' X hX
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  have : IsAlgClosed Ω := h.hU.2.2.1
  have hm := h.md.1
  obtain ⟨-, hiff, hPQ⟩ := hJ6 p K k Ω h.hp h.hU C hm L hL'
  obtain ⟨P, hP, hy0⟩ := (hiff (vv D X) (underlyingDivisor_mem_degreeZero D X)).1 hX
  obtain ⟨hred, hconj⟩ := hPQ P hP
  have hEP : C.PlaceSumDivisor₂ P - C.nInf C.g ∈ B.DegreeZeroDivisors Ω C.F := by
    have := sub_mem (underlyingDivisor_mem_degreeZero D X) (curve_principal_le_degreeZero C hm.1 hy0)
    rwa [sub_sub_cancel] at this
  have hk : k0 K k Ω ≤ L := ((hC0 p K k Ω h.hp h.hU).2.1 L hL').1
  have hinfL : C.IsRationalPointOver L C.inf := pt_up h hPc hAc L ⊥ hL' bot_le _ hm.2.2.2.2.2.2.2.1
  refine ⟨?_, fun Y => ?_⟩
  · have hZ : (mkT D).ϑ (mk D _ hEP) ≠ 0 := by
      rw [Ne, theta_zero_iff h, not_not, vv_mk_eq_self, ← add_sub_assoc]
      exact hJ6c p K k Ω h.hp h.hU C h.md L P hL' hP
    have hy : mk D _ (sub_mem (underlyingDivisor_mem_degreeZero D X) hEP) ∈ (mkT D).Λ := hy0
    have eX : X = mk D _ hEP + ((⟨_, hy⟩ : (mkT D).Λ) : (mkT D).M) := by
      apply eq_of_underlyingDivisor_eq D
      rw [underlyingDivisor_add]
      show vv D X = (C.PlaceSumDivisor₂ P - C.nInf C.g) + (vv D X - (C.PlaceSumDivisor₂ P - C.nInf C.g))
      abel
    rw [eX, o1 h]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hZ
  · obtain ⟨Q, hQ⟩ := jac_inv h hGn (vv D Y) (underlyingDivisor_mem_degreeZero D Y)
    obtain ⟨s, hsL, hs⟩ := hred Q
    have hs0 : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
    obtain ⟨u, rd, hr⟩ := h.rj s hs0
    have hrinf : D.rp s C.inf = C.inf :=
      (hJ8 p K k Ω h.hp h.hU C hm s u rd (D.rp s) hs0 hr).2.1 L C.inf hsL hL' hinfL
    refine ⟨s, hsL, ?_, fun hY => ?_⟩
    · show Finsupp.mapDomain (D.rp s) (vv D X) - vv D Y ∈ B.Prin Ω C.F
      exact key _ hrinf P Q (hs u rd (D.rp s) hr) _ _
        ((hJ8L p K k Ω h.hp h.hU C hm s u rd (D.rp s) hs0 hr).1 _ hy0) hQ
    · obtain ⟨Q2, hQ2, hY2⟩ := (hiff (vv D Y) (underlyingDivisor_mem_degreeZero D Y)).1 hY
      obtain ⟨σ, hσL, hσ⟩ := hconj Q2 hQ2
      have hσinf : C.gp σ C.inf = C.inf :=
        ((hAc p K k Ω h.hp h.hU C hm).2.2 σ).2.2 ⊥ C.inf hm.2.2.2.2.2.2.2.1 (fix_bot σ)
      refine ⟨σ, hσL, ?_⟩
      show C.gs σ (vv D X) - vv D Y ∈ B.Prin Ω C.F
      rw [galois_divisor_eq_mapDomain]
      exact key _ hσinf P Q2 hσ _ _ (B.push_mem_Prin (C.lift σ) hy0) hY2

end PadicSections.G.JacobianGaloisPointSum
