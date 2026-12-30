import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]

theorem pullbackClass_mk (hk : IsAlgClosed k) (hF : B.IsFunField k F) (hE : B.IsFunField k E)
    (hPuE : ZarhinThetaJacobians.PuE) (hU : DivisorPullbackUnique) (hA : DivisorPullbackAdditive) (hD : DivisorPullbackOfPrincipal)
    (a : F →ₐ[k] E) (D : B.HDiv k F) (D' : B.HDiv k E) (h : ZarhinThetaJacobians.IsDivisorPullback₂ a D D') :
    pu a (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' := by
  have ex : ∃ u : B.Pic k F →+ B.Pic k E, ∀ (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      u (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' := by
    choose pb hpb using hPuE k F E hF hE a
    let pbh : B.HDiv k F →+ B.HDiv k E := AddMonoidHom.mk' pb fun D₁ D₂ =>
      hU k F E hk hF hE a _ _ _ (hpb (D₁ + D₂)) (hA k F E hk hF hE a _ _ _ _ (hpb D₁) (hpb D₂))
    have hle : B.Prin k F ≤ (B.Prin k E).comap pbh := by
      rintro D ⟨g, hg, hgD⟩
      refine ⟨a g, ?_, hD k F E hk hF hE a g D (pb D) hg hgD (hpb D)⟩
      intro h0
      exact hg (a.toRingHom.injective (by simpa using h0))
    refine ⟨QuotientAddGroup.map _ _ pbh hle, fun D D' h => ?_⟩
    rw [QuotientAddGroup.map_mk]
    change (QuotientAddGroup.mk (pb D) : B.Pic k E) = _
    rw [hU k F E hk hF hE a D (pb D) D' (hpb D) h]
  unfold pu
  rw [dif_pos ex]
  exact Classical.choose_spec ex D D' h

theorem pushforwardClass_mk (hk : IsAlgClosed k) (hF : B.IsFunField k F) (hE : B.IsFunField k E)
    (hPh : DivisorPushforwardAdditive) (hD : DivisorPushforwardPrincipal)
    (a : F →ₐ[k] E) (D' : B.HDiv k E) (D : B.HDiv k F) (h : ZarhinThetaJacobians.IsDivisorPushforward a D' D) :
    ph a (QuotientAddGroup.mk D') = QuotientAddGroup.mk D := by
  obtain ⟨hex, huq, hadd⟩ := hPh k F E hk hF hE a
  have ex : ∃ u : B.Pic k E →+ B.Pic k F, ∀ (D' : B.HDiv k E) (D : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D →
      u (QuotientAddGroup.mk D') = QuotientAddGroup.mk D := by
    choose pf hpf using hex
    let pfh : B.HDiv k E →+ B.HDiv k F := AddMonoidHom.mk' pf fun D₁ D₂ =>
      huq _ _ _ (hpf (D₁ + D₂)) (hadd _ _ _ _ (hpf D₁) (hpf D₂))
    have hle : B.Prin k E ≤ (B.Prin k F).comap pfh := fun D hD' =>
      hD k F E hk hF hE a D (pf D) hD' (hpf D)
    refine ⟨QuotientAddGroup.map _ _ pfh hle, fun D' D h => ?_⟩
    rw [QuotientAddGroup.map_mk]
    change (QuotientAddGroup.mk (pf D') : B.Pic k F) = _
    rw [huq D' (pf D') D (hpf D') h]
  unfold ph
  rw [dif_pos ex]
  exact Classical.choose_spec ex D' D h

end

theorem divisorClass_pullback_pushforward_functorial (hPuE : ZarhinThetaJacobians.PuE) (hU : DivisorPullbackUnique) (hA : DivisorPullbackAdditive) (hD : DivisorPullbackOfPrincipal)
    (hPh : DivisorPushforwardAdditive) (hPD : DivisorPushforwardPrincipal) (hFI : PushforwardPullbackDegree) (hG : PullbackPushforwardGaloisSum)
    (hC : DivisorPullbackComp) (hPC : DivisorPushforwardComp) (hQ : PullbackPushforwardEquivariant) : PuP := by
  intro k F E G _ _ _ _ _ _ _ hk hF hE hG' a b
  have puk := fun {F E : Type} [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : B.IsFunField k F) (hE : B.IsFunField k E) (a : F →ₐ[k] E) =>
    pullbackClass_mk hk hF hE hPuE hU hA hD a
  have phk := fun {F E : Type} [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : B.IsFunField k F) (hE : B.IsFunField k E) (a : F →ₐ[k] E) =>
    pushforwardClass_mk hk hF hE hPh hPD a
  refine ⟨puk hF hE a, phk hF hE a, ?_, ?_, ?_, ?_, ?_⟩
  · refine AddMonoidHom.ext fun x => ?_
    induction x using QuotientAddGroup.induction_on with
    | H D =>
      obtain ⟨D', hD'⟩ := hPuE k F E hF hE a D
      obtain ⟨D'', hD''⟩ := hPuE k E G hE hG' b D'
      rw [AddMonoidHom.comp_apply, puk hF hE a D D' hD', puk hE hG' b D' D'' hD'',
        puk hF hG' (b.comp a) D D'' (hC k F E G hk hF hE hG' a b D D' D'' hD' hD'')]
  · refine AddMonoidHom.ext fun x => ?_
    induction x using QuotientAddGroup.induction_on with
    | H D'' =>
      obtain ⟨D', hD'⟩ := (hPh k E G hk hE hG' b).1 D''
      obtain ⟨D, hD⟩ := (hPh k F E hk hF hE a).1 D'
      rw [AddMonoidHom.comp_apply, phk hE hG' b D'' D' hD', phk hF hE a D' D hD,
        phk hF hG' (b.comp a) D'' D (hPC k F E G hk hF hE hG' a b D'' D' D hD' hD)]
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H D =>
      obtain ⟨D', hD'⟩ := hPuE k F E hF hE a D
      obtain ⟨D'', hD''⟩ := (hPh k F E hk hF hE a).1 D'
      rw [puk hF hE a D D' hD', phk hF hE a D' D'' hD'', hFI k F E hk hF hE a D D' D'' hD' hD'',
        QuotientAddGroup.mk_nsmul]
  · intro H _ hH y
    induction y using QuotientAddGroup.induction_on with
    | H Y =>
      obtain ⟨D, hDY⟩ := (hPh k F E hk hF hE a).1 Y
      obtain ⟨D', hD'⟩ := hPuE k F E hF hE a D
      rw [phk hF hE a Y D hDY, puk hF hE a D D' hD', hG k F E hk hF hE a H hH Y D D' hDY hD']
      rw [← QuotientAddGroup.mk'_apply, map_sum]
      rfl
  · intro s s' hs x y
    obtain ⟨hq1, hq2⟩ := hQ k F E hk hF hE a s s' hs
    refine ⟨?_, ?_⟩
    · induction x using QuotientAddGroup.induction_on with
      | H D =>
        obtain ⟨D', hD'⟩ := hPuE k F E hF hE a D
        change pu a (QuotientAddGroup.mk (B.HDiv.push s D)) =
          B.Pic.push s' (pu a (QuotientAddGroup.mk D))
        rw [puk hF hE a D D' hD', puk hF hE a _ _ (hq1 D D' hD')]
        rfl
    · induction y using QuotientAddGroup.induction_on with
      | H D' =>
        obtain ⟨D, hD⟩ := (hPh k F E hk hF hE a).1 D'
        change ph a (QuotientAddGroup.mk (B.HDiv.push s' D')) =
          B.Pic.push s (ph a (QuotientAddGroup.mk D'))
        rw [phk hF hE a D' D hD, phk hF hE a _ _ (hq2 D' D hD)]
        rfl

end PadicSections.G.Mv
