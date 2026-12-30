import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part02

noncomputable section

open Classical

namespace PadicSections.G.JacobianFixedField

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData PadicSections.G.JacobianAssembly PadicSections.G.JacobianThetaDegree PadicSections.G.JacobianFixedPoints

theorem fix_bot {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (σ : Ω ≃ₐ[K] Ω) :
    ∀ c ∈ (⊥ : IntermediateField K Ω), σ c = c := fun c hc => by
  obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 hc
  exact σ.commutes c'

theorem s5h : S5h := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL X
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  have : IsAlgClosed Ω := h.hU.2.2.1
  have hm := h.md.1
  have hX1 : ∀ V : C.CurvePlace₂, C.pnt V - C.nInf 1 ∈ B.DegreeZeroDivisors Ω C.F := fun V => by
    rw [B.DegreeZeroDivisors, AddMonoidHom.mem_ker, map_sub, Cv.pnt, Cv.nInf, map_zsmul, deg_single hm.1,
      deg_single hm.1]
    simp
  have H5 := fun V : C.CurvePlace₂ => hJ5 p K k Ω h.hp h.hU C hm ⊥ _ _ (hX1 V) (hX1 V)
  have htr : ∀ V, Algebra.trdeg K (C.fl (C.pnt V - C.nInf 1)) < Cardinal.aleph0 := fun V =>
    lt_of_le_of_lt (H5 V).2.2.2.2.1 (Cardinal.natCast_lt_aleph0)
  have hC := hC0 p K k Ω h.hp h.hU
  have hex : ∀ S : Finset C.CurvePlace₂, ∃ L, IsAlgClosedFiniteTrdeg L ∧ ∀ V ∈ S, C.fl (C.pnt V - C.nInf 1) ≤ L := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨k0 K k Ω, hC.1, by simp⟩
    | insert V S hV ih =>
      obtain ⟨L, hL, hS⟩ := ih
      obtain ⟨L'', hL'', hle, -⟩ := hC.2.2.1 L _ hL.2 (htr V)
      refine ⟨L'', hL'', fun W hW => ?_⟩
      rcases Finset.mem_insert.1 hW with rfl | hW
      · exact le_sup_right.trans hle
      · exact (hS W hW).trans (le_sup_left.trans hle)
  obtain ⟨L, hL', hS⟩ := hex (vv D X).support
  refine ⟨L, hL', fun σ hσ => eq_of_underlyingDivisor_eq D ?_⟩
  rw [smul_val]
  refine galois_divisor_eq_self_of_fixed_on_support σ _ fun V hV => ?_
  have h4 := ((H5 V).2.2.2.1 σ).2 fun a ha => hσ a (hS V hV ha)
  have hinf : C.gp σ C.inf = C.inf :=
    ((hAc p K k Ω h.hp h.hU C hm).2.2 σ).2.2 ⊥ C.inf hm.2.2.2.2.2.2.2.1 (fix_bot σ)
  have e : C.gs σ (C.pnt V - C.nInf 1) - (C.pnt V - C.nInf 1) = C.pnt (C.gp σ V) - C.pnt V := by
    unfold Cv.gs Cv.pnt Cv.nInf
    unfold Cv.gp at hinf
    rw [map_sub, map_zsmul]
    simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hinf]
    unfold Cv.gp
    abel
  rw [e] at h4
  exact (hGn p K k Ω h.hp h.hU C hm).2.2.1 _ _ h4

end PadicSections.G.JacobianFixedField
