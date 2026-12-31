import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDivisors.ReductionOfQuotient
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

theorem HS_of (hS3 : X.S3) (hSq : GaussModelSubfieldStatementA) (hTo : X.BoundedDegreeModelStatementB) (hOnA : X.OnA) (hOnB : X.OnB) (hM1 : M1)
    (hM2 : M2) (hM7 : M7) (hM8 : M8) (hM9 : M9) (hCn : ModelConstantsStatement) : HS := by
  intro _ l _ Ω κ F _ _ _ _ b k τ hA
  have hBase : PadicSections.V.CurveBasicProperties.{0} := PadicSections.V.CBaseT_base
  have hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.K.deg_principal_eq_zero
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨M, hSt⟩ := hS3 l Ω κ F b hA.ff.2.1
  obtain ⟨k0, hk0⟩ := hM9 l Ω κ F b M k τ hA
  obtain ⟨hkk, hRa, -⟩ := hk0 k0 le_rfl
  refine ⟨M, k0, hkk, ?_⟩
  intro σ hσ Q
  have hA0 : Ac b.j k0 τ := hRa.1
  have hok := exists_const_image_integral_iff hA0 hσ
  obtain ⟨hRt, hRV, hRb, -⟩ := hRa.2 σ hσ
  obtain ⟨M', w, hle, hfixt, hgw, hQw⟩ := hSq l Ω κ F b M k0 τ Q hA0
  have he' : PreservesIntegralConstants b M'.t (τ σ).σ := preservesIntegralConstants_of_kAut b M'.t (τ σ) hok (hfixt σ hσ)
  have he : PreservesIntegralConstants b M.t (τ σ).σ := preservesIntegralConstants_of_kAut b M.t (τ σ) hok hRt
  obtain ⟨wQ, -⟩ : ∃ w, M.PlaceReducesTo₂ Q w := (hM2 l Ω κ F b M).2.1 Q
  obtain ⟨i0, hi0⟩ := hle ⟨wQ.1, rfl⟩
  obtain ⟨q', -, hcof⟩ := (hM7 l Ω κ F b M' F M (AlgHom.id Ω F) i0).2 wQ.1 (by
    rw [← hi0]; ext x; simp [ValuationSubring.mem_comap])
  have : Infinite (HPlace κ (M'.Fb i0)) := (hBase κ (M'.Fb i0) (M'.rd i0).1).2.2.2.2.1
  obtain ⟨W, W', -, hgW, hgW', hov⟩ := hcof.exists
  obtain ⟨Q0, hQ0⟩ := ((hM2 l Ω κ F b M').2.2 ⟨i0, W⟩).1
  have hQ0M : M.PlaceReducesTo₂ Q0 ⟨wQ.1, W'⟩ := hov Q0 Q0 hQ0 (by ext x; simp [ValuationSubring.mem_comap])
  obtain ⟨N, hN, hNm⟩ := hTo l Ω κ F b M k0 τ Q Q0 hA0 hSt
  have hNm' : N • df Q Q0 ∈ M'.SameComponentClasses := (hM8 l Ω κ F b M M' hle).2 hNm
  obtain ⟨E1, hyp136, hyp132, hyp133⟩ := ((hOnB l Ω κ F b M').1 _).1 hNm'
  set P : HDiv Ω F := Finsupp.single Q 1 - Finsupp.single Q0 1 with hP
  have hmk : (QuotientAddGroup.mk (N • P) : Pic Ω F) = QuotientAddGroup.mk E1 := by
    rw [QuotientAddGroup.mk_nsmul]; exact hyp133
  have hprin : N • P - E1 ∈ Prin Ω F := QuotientAddGroup.eq_iff_sub_mem.1 hmk
  obtain ⟨h0, hh0, hD0⟩ := hprin
  set D0 : HDiv Ω F := N • P - E1 with hyp120
  set E : HDiv Ω F := HDiv.push (τ σ) D0 - D0 with hEdef
  have hE : IsPrincipalDivisorOf ((τ σ).σ h0 / h0) E :=
    ⟨div_ne_zero (by simpa using hh0) hh0, isDivOf_div_sub (isDivOf_push_of_isDivOf (τ σ) hD0) hD0⟩
  have hgQ : IsOverGoodPlace M' Q := ⟨w, hgw, hQw⟩
  have hgQ0 : IsOverGoodPlace M' Q0 := ⟨⟨i0, W⟩, hgW, hQ0⟩
  have hPon : M'.IsSupportedOverGoodPoints P := model_on_sub M' (model_on_single M' hgQ 1) (model_on_single M' hgQ0 1)
  have hD0on : M'.IsSupportedOverGoodPoints D0 := model_on_sub M' (model_on_nsmul M' N hPon) hyp136
  have hEon : M'.IsSupportedOverGoodPoints E := model_on_sub M' (model_on_push M' (τ σ) he' hD0on) hD0on
  set D4 : HDiv Ω F := HDiv.push (τ σ) P - P with hD4
  have hdgE : ∀ i, M'.dg E i = N * M'.dg D4 i := by
    intro i
    rw [hEdef, hyp120, map_sub, map_nsmul, model_dg_sub, model_dg_sub, model_dg_nsmul,
      model_dg_sub, model_dg_nsmul, model_dg_push_eq_zero M' (τ σ) he' hyp132, hyp132, hD4,
      model_dg_sub M' (HDiv.push (τ σ) P) P, hP, model_dg_sub M' (Finsupp.single Q 1)]
    ring
  have hdvE : ∀ i, (N : ℤ) ∣ M'.dg E i := fun i => ⟨_, hdgE i⟩
  choose c E' hE' hz using fun i => exists_divisor_red_quotient_zero_at_fixed M' hM1 hBase (τ σ) he' hh0 i
  have hfl := fl_badPlaceOrdersMod M' hM2 hCn hBase hDP hE hEon N hdvE c E' hE'
  have hold : ∀ w', M.IsInheritedBadPlace M' w' → BadPlaceOrdersMod M' N E' w' = 0 := by
    rintro ⟨i, V⟩ ⟨wo, hbad, hV, hpl⟩
    have hfix : ∀ z, z ∈ M'.V i ↔ (τ σ).σ.symm z ∈ M'.V i := fun z => by
      rw [← hV, ← hRV wo.1 ((τ σ).σ.symm z), RingEquiv.apply_symm_apply]
    have hWfix : ∀ x, M'.red i ((τ σ).σ x) ∈ V.1 ↔ M'.red i x ∈ V.1 := fun x => by
      rw [← hpl, ← hpl]; exact hRb wo hbad x
    simp [BadPlaceOrdersMod, hz i hfix V hWfix]
  have hs0 := (hSt M' hle).2.2 N _ hfl hold
  have hOr : M'.IsResidueOrder ((τ σ).σ h0 / h0) (fun w => E' w.1 w.2) := fun i => ⟨c i, E' i, hE' i, fun W => rfl⟩
  have hdiv : ∀ w, ¬ M'.Gd w → (N : ℤ) ∣ (fun w : M'.SpecialFibrePlace => E' w.1 w.2) w := by
    intro w hw
    have := congrFun hs0 w
    simp only [BadPlaceOrdersMod, if_neg hw, Pi.zero_apply] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨x, E'', hx, hE''on, hE''dg⟩ :=
    hOnA l Ω κ F b M' _ E _ N (hSt M' hle).1 hN hE hEon hOr hdiv
  have hD4on : M'.IsSupportedOverGoodPoints D4 := model_on_sub M' (model_on_push M' (τ σ) he' hPon) hPon
  have hDon : M'.IsSupportedOverGoodPoints (D4 - E'') := model_on_sub M' hD4on hE''on
  have hDdg : ∀ i, M'.dg (D4 - E'') i = 0 := by
    intro i
    rw [model_dg_sub]
    have h1 := hE''dg i
    rw [hdgE i] at h1
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have : (N : ℤ) * (M'.dg D4 i - M'.dg E'' i) = 0 := by rw [mul_sub, h1]; ring
    exact (mul_eq_zero.1 this).resolve_left hN0
  have hcl : (QuotientAddGroup.mk (D4 - E'') : Pic Ω F) ∈ M'.SameComponentClasses :=
    ((hOnB l Ω κ F b M').1 _).2 ⟨_, hDon, hDdg, rfl⟩
  have hE''0 : (QuotientAddGroup.mk E'' : Pic Ω F) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨x, hx.1, hx.2⟩
  have hpushP : HDiv.push (τ σ) P =
      Finsupp.single (HPlace.push (τ σ) Q) 1 - Finsupp.single (HPlace.push (τ σ) Q0) 1 := by
    rw [hP, map_sub]
    simp [HDiv.push, Finsupp.mapDomain_single]
  have hcl2 : df (HPlace.push (τ σ) Q) Q - df (HPlace.push (τ σ) Q0) Q0 ∈ M.SameComponentClasses := by
    apply (hOnB l Ω κ F b M).2.2 hSt M' hle
    have : df (HPlace.push (τ σ) Q) Q - df (HPlace.push (τ σ) Q0) Q0 =
        (QuotientAddGroup.mk (D4 - E'') : Pic Ω F) := by
      rw [QuotientAddGroup.mk_sub, hE''0, sub_zero, hD4, hpushP, hP]
      unfold df
      rw [← QuotientAddGroup.mk_sub]
      congr 1
      abel
    rw [this]; exact hcl
  have hfix0 : ∀ a, (τ σ).σ a ∈ M.V (⟨wQ.1, W'⟩ : M.SpecialFibrePlace).1 ↔ a ∈ M.V (⟨wQ.1, W'⟩ : M.SpecialFibrePlace).1 :=
    fun a => hRV wQ.1 a
  have hq0 := df_push_mem_pm_of_fixed_part M (τ σ) he hfix0 hgW' hQ0M
  have := add_mem hcl2 hq0
  rwa [sub_add_cancel] at this

theorem HS_holds_of (hS3 : X.S3) (hSq : GaussModelSubfieldStatementA) (hTo : X.BoundedDegreeModelStatementB) (hOnA : X.OnA) (hOnB : X.OnB) (hM1 : M1)
    (hM2 : M2) (hM7 : M7) (hM8 : M8) (hM9 : M9) (hCn : ModelConstantsStatement) : HS :=
  HS_of hS3 hSq hTo hOnA hOnB hM1 hM2 hM7 hM8 hM9 hCn

end PadicSections.G.LocalCurveModels
