import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Clauses

noncomputable section

open Classical

namespace PadicSections.G.JacobianThetaDegree

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData PadicSections.G.JacobianAssembly

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} {D : Dat C}

theorem deg_single [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (n : ℤ) :
    B.degHom Ω C.F (Finsupp.single V n) = n := by
  change B.HDiv.deg _ = n
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), PadicSections.V.CPDeg1_main Ω C.F hF V]
  simp

theorem deg_thetaCharacteristic_add_underlyingDivisor (h : Good p k D) (X : (mkT D).M) : (C.κ + vv D X).deg = (C.g : ℤ) - 1 := by
  have h0 : B.degHom Ω C.F (vv D X) = 0 := (AddMonoidHom.mem_ker).1 (underlyingDivisor_mem_degreeZero D X)
  change B.degHom Ω C.F (C.κ + vv D X) = _
  rw [map_add, h0, add_zero]
  exact h.md.1.2.2.2.2.2.2.2.2.2.1

theorem theta_zero_iff (h : Good p k D) (X : (mkT D).M) :
    (mkT D).ϑ X = 0 ↔ C.ℓ (C.κ + vv D X) ≠ 0 := by
  rw [ϑ_eq, mul_eq_zero]
  simp only [Units.ne_zero, false_or]
  exact h.j0 _ (deg_thetaCharacteristic_add_underlyingDivisor h X)

theorem galois_divisor_eq_self_of_fixed_on_support (σ : Ω ≃ₐ[K] Ω) (X : C.Dv) (hX : ∀ V ∈ X.support, C.gp σ V = V) :
    C.gs σ X = X := by
  unfold Cv.gs
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_congr (g := id) (fun V hV => hX V hV) |>.trans Finsupp.mapDomain_id

theorem map_fix (f : C.CurvePlace₂ → C.CurvePlace₂) (X : C.Dv) (hX : ∀ V ∈ X.support, f V = V) :
    Finsupp.mapDomain f X = X := by
  rw [Finsupp.mapDomain_congr (g := id) fun V hV => hX V hV, Finsupp.mapDomain_id]

end

theorem s5 : S5 := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  have H := fun (L : IntermediateField K Ω) (X Y : (mkT D).M) =>
    hJ5 p K k Ω h.hp h.hU C h.md.1 L (vv D X) (vv D Y) (underlyingDivisor_mem_degreeZero D X) (underlyingDivisor_mem_degreeZero D Y)
  refine ⟨fun X => (H ⊥ X X).1, fun X => (H ⊥ X X).2.2.2.2.1, fun y hy => ((H ⊥ 0 0).2.1 (vv D y) hy).2,
    fun X Y => (H ⊥ X Y).2.2.2.2.2.1, fun X σ hσ => ((H ⊥ X X).2.2.2.1 σ).2 hσ,
    fun X σ hσ => ((H ⊥ X X).2.2.2.1 σ).1 hσ, fun X L hX => ⟨1, ?_⟩⟩
  rw [pow_one, divisorClassField_eq_underlyingDivisor, vv_map_nsmul]
  exact (H L X X).2.2.2.2.2.2 hX

theorem s9 : S9 := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL A hA
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  apply hJ9 p K k Ω h.hp h.hU C h.md (vv D A) (underlyingDivisor_mem_degreeZero D A)
  intro X hX
  have := hA (mk D X hX)
  rw [theta_zero_iff h, theta_zero_iff h, underlyingDivisor_add, vv_mk_eq_self, ← add_assoc] at this
  exact not_iff_not.1 this

theorem s6c : S6c := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL L hL'
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  have : IsAlgClosed Ω := h.hU.2.2.1
  obtain ⟨⟨P, hP⟩, hiff, -⟩ := hJ6 p K k Ω h.hp h.hU C h.md.1 L hL'
  have hm : C.PlaceSumDivisor₂ P - C.nInf C.g ∈ B.DegreeZeroDivisors Ω C.F := by
    rw [B.DegreeZeroDivisors, AddMonoidHom.mem_ker, map_sub, Cv.PlaceSumDivisor₂, map_sum, Cv.nInf, map_zsmul]
    simp only [deg_single h.md.1.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  refine ⟨mk D _ hm, ?_⟩
  exact (hiff _ hm).2 ⟨P, hP, by rw [sub_self]; exact zero_mem _⟩

theorem s11 : JacobianConstructionEleventhClause := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL F N hN
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  obtain ⟨A, hA, hAk, hAl⟩ := hMv0 p K k Ω h.hp h.hU C h.md.1 (F.image (vv D)) N
    (by simp only [Finset.mem_image]; rintro _ ⟨X, -, rfl⟩; exact underlyingDivisor_mem_degreeZero D X) hN
  refine ⟨mk D A hA, fun σ hσ => eq_of_underlyingDivisor_eq D ?_, fun X hX n hn => ?_⟩
  · rw [smul_val, vv_mk_eq_self]
    exact galois_divisor_eq_self_of_fixed_on_support σ A fun V hV =>
      ((hAc p K k Ω h.hp h.hU C h.md.1).2.2 σ).2.2 (k0 K k Ω) V (hAk V hV) hσ
  · rw [Ne, theta_zero_iff h, not_not, underlyingDivisor_add, vv_map_zsmul, vv_mk_eq_self, ← add_assoc]
    exact hAl _ (Finset.mem_image_of_mem _ hX) n hn

end PadicSections.G.JacobianThetaDegree
