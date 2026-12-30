import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part01

noncomputable section

open Classical

namespace PadicSections.G.JacobianFixedPoints

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData PadicSections.G.JacobianAssembly PadicSections.G.JacobianThetaDegree

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} {D : Dat C}

theorem pts_of_fix (h : Good p k D) (hPc : GaloisActionFirstClause) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    (X : (mkT D).M) (hX : (mkT D).IsFixedOverSubfield L X) : ∀ V ∈ (vv D X).support, C.IsRationalPointOver L V := by
  intro V hV
  have hP := hPc p K k Ω h.hp h.hU C h.md.1 L V hL
  have hmem : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V ∈ (vv D X).support := by
    intro σ hσ
    have e : C.gs σ (vv D X) (C.gp σ V) = vv D X V := B.HDiv.push_apply _ _ _
    have e2 : C.gs σ (vv D X) = vv D X := by
      rw [← smul_val, hX σ hσ]
    rw [e2] at e
    rw [Finsupp.mem_support_iff] at hV ⊢
    rwa [e]
  apply hP.1.1
  apply hP.2
  apply Set.Finite.subset (vv D X).support.finite_toSet
  rintro W ⟨σ, hσ, rfl⟩
  exact hmem σ hσ

theorem pt_up (h : Good p k D) (hPc : GaloisActionFirstClause) (hAc : PlaceDivisorThirdStatement) (L L' : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    (hLL : L' ≤ L) (V : C.CurvePlace₂) (hV : C.IsRationalPointOver L' V) : C.IsRationalPointOver L V := by
  apply ((hPc p K k Ω h.hp h.hU C h.md.1 L V hL).1).1
  intro σ hσ
  exact ((hAc p K k Ω h.hp h.hU C h.md.1).2.2 σ).2.2 L' V hV fun c hc => hσ c (hLL hc)

end

theorem s6b : S6b := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL L hL' X hX
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  have : IsAlgClosed Ω := h.hU.2.2.1
  obtain ⟨y, hy, hpt⟩ := hJc p K k Ω h.hp h.hU C h.md.1 L (vv D X) hL' (underlyingDivisor_mem_degreeZero D X) hX
  have hy0 : y ∈ B.DegreeZeroDivisors Ω C.F := curve_principal_le_degreeZero C h.md.1.1 hy
  refine ⟨mk D y hy0, hy, fun σ hσ => eq_of_underlyingDivisor_eq D ?_⟩
  rw [smul_val, underlyingDivisor_add, vv_mk_eq_self]
  exact galois_divisor_eq_self_of_fixed_on_support σ _ fun V hV => ((hAc p K k Ω h.hp h.hU C h.md.1).2.2 σ).2.2 L V (hpt V hV) hσ

theorem s8 : S8 := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL s hs
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  obtain ⟨u, rd, hr⟩ := h.rj s hs
  refine ⟨fun y hy => (hJ8L p K k Ω h.hp h.hU C h.md.1 s u rd (D.rp s) hs hr).1 (vv D y) hy,
    fun X L hL' hsL σ hσ => eq_of_underlyingDivisor_eq D ?_⟩
  rw [smul_val, red_val]
  refine galois_divisor_eq_self_of_fixed_on_support σ _ fun V hV => ?_
  obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hV)
  exact ((hAc p K k Ω h.hp h.hU C h.md.1).2.2 σ).2.2 L _
    ((hJ8 p K k Ω h.hp h.hU C h.md.1 s u rd (D.rp s) hs hr).2.2 L W hL' hsL) hσ

theorem s6a : S6a := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL L hL' X hX
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  have hk : k0 K k Ω ≤ L := ((hC0 p K k Ω h.hp h.hU).2.1 L hL').1
  have hpX := pts_of_fix h hPc L hL' X hX
  obtain ⟨Φ, hΦ, hd⟩ := h.fr
  have hm := h.md.1
  have hκ : ∀ V ∈ C.κ.support, C.IsRationalPointOver L V := fun V hV =>
    pt_up h hPc hAc L ⊥ hL' bot_le V (hm.2.2.2.2.2.2.2.2.1 V hV)
  have hinf : C.IsRationalPointOver L C.inf := pt_up h hPc hAc L ⊥ hL' bot_le _ hm.2.2.2.2.2.2.2.1
  have hD0 : ∀ V ∈ Φ.D₀.support, C.IsRationalPointOver L V := fun V hV =>
    pt_up h hPc hAc L (k0 K k Ω) hL' hk V (hΦ.1 V hV)
  refine ⟨?_, fun s hs => ?_⟩
  · rw [ϑ_eq]
    refine mul_mem ?_ ?_
    · exact h.ev.choose_spec.1 L X hL' fun σ hσ => congrArg (vv D) (hX σ hσ)
    · refine hJL p K k Ω h.hp h.hU C hm Φ D.d L _ hd (deg_thetaCharacteristic_add_underlyingDivisor h X) (fun V hV => ?_)
        (hΦ.2 L _ hinf hk)
      have hV' : C.IsRationalPointOver L V := by
        rcases Finset.mem_union.1 hV with hV | hV
        · rcases Finset.mem_union.1 (Finsupp.support_add hV) with hV | hV
          · exact hκ V hV
          · exact hpX V hV
        · exact hD0 V hV
      exact ⟨hV', hΦ.2 L V hV' hk⟩
  · have hs0 : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs c (hk hc)
    obtain ⟨u, rd, hr⟩ := h.rj s hs0
    refine eq_of_underlyingDivisor_eq D ?_
    rw [red_val]
    exact map_fix _ _ fun V hV =>
      (hJ8 p K k Ω h.hp h.hU C hm s u rd (D.rp s) hs0 hr).2.1 L V hs hL' (hpX V hV)

end PadicSections.G.JacobianFixedPoints
