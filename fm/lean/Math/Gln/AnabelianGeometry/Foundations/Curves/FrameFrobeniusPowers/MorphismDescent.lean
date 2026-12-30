import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.RootField

noncomputable section

open Classical

namespace PadicSections.G.PointFieldPower

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame PadicSections.G.FrobeniusExponentFrame PadicSections.G.FrobeniusRootField PadicSections.G.ValuationLtOneComap

theorem pointField_le_frobeniusRootField {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hΩ : IsAlgClosed Ω) (i : ℕ) (C C₁ : Cv k Ω) (J : C.F →ₐ[Ω] C₁.F)
    (hund : ∀ W : C₁.CurvePlace₂, (und J W).1 = W.1.comap (J : C.F →+* C₁.F))
    (hFLq : ∀ x : C₁.F, (∃ y ∈ C₁.FunctionSubfieldOver (k0 k k Ω), x = y ^ p ^ i) ↔ ∃ f ∈ C.FunctionSubfieldOver (k0 k k Ω), x = J f)
    (W : C₁.CurvePlace₂) : C₁.ptF (k0 k k Ω) W ≤ frobeniusRootField₂ p (C.ptF (k0 k k Ω) (und J W)) i := by
  unfold Cv.ptF
  apply IntermediateField.adjoin_le_iff.2
  rintro a (ha | ⟨f, hf, hfW, rfl⟩)
  · rw [SetLike.mem_coe, mem_frobeniusRootField]
    exact IntermediateField.subset_adjoin _ _ (Or.inl (pow_mem ha _))
  · rw [SetLike.mem_coe, mem_frobeniusRootField]
    obtain ⟨h', hh', hjh⟩ := (hFLq (f ^ p ^ i)).1 ⟨f, hf, rfl⟩
    have hmem : h' ∈ (und J W).1 := by
      rw [hund W]; show J h' ∈ W.1; rw [← hjh]; exact pow_mem hfW _
    rw [← placeValue_pow_char_pow p C₁ W f i hΩ, hjh, ← vl_eq_vl_map_of_eq_comap J W (und J W) (hund W) h']
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨h', hh', hmem, rfl⟩)

theorem frobeniusPowerModelMapUpToPowExists_of_hypotheses (hMp0 : FunctionFieldMapProperties) (hTwP : TwP) (hJR : CurveWithFormFifthStatement) (hXt : PlaceDivisorEleventhStatement) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hAc : PlaceDivisorThirdStatement)
    (hC0 : C0) : FrobeniusPowerModelMapUpToPowExists := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ _ N hN 𝓕 h𝓕 i Zm' hZm' J hJ hTw
  have hp : p.Prime := Fact.out
  obtain ⟨⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, hZm, hMor, -⟩, -, -⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hMd0' : Zm'.C.IsCurveModel := hZm'.2.1.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hΩ : IsAlgClosed Ω := hU2.2.2.1
  obtain ⟨-, hund, -, -, hgp, hrp, -⟩ := hMp0 p k k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 J hTw.1
  obtain ⟨-, hbij, -, hFLq⟩ := hTwP p k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 i J hTw
  have hC0' := hC0 p k k Ω hp hU2
  have hL : IsAlgClosedFiniteTrdeg (k0 k k Ω) := hC0'.1
  obtain ⟨P', hP'⟩ := (hGv p k k Ω hp hU2 Zm'.C hMd0' (k0 k k Ω)).1 hL.2
  set inv := Function.surjInv hbij.2
  have hinv : ∀ V', und J (inv V') = V' := Function.surjInv_eq hbij.2
  have hinv' : ∀ W, inv (und J W) = W := Function.leftInverse_surjInv hbij
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (𝓕.π' (inv P'))
  have hfl0 := (hMor (inv P') y₀ hy₀.symm).1
  have hfl1 : 𝓕.T.fl y₀ ≤ frobeniusRootField₂ p (Zm'.C.ptF (k0 k k Ω) P') i := by
    have := pointField_le_frobeniusRootField p hΩ i Zm'.C 𝓕.Zm.C J hund hFLq (inv P')
    rw [hinv] at this
    exact hfl0.trans this
  have hiter : ∀ (j : ℕ) (X : 𝓕.T.M), 𝓕.T.fl X ≤ frobeniusRootField₂ p (Zm'.C.ptF (k0 k k Ω) P') j →
      ∃ e : ℕ, 𝓕.T.fl (p ^ e • X) ≤ Zm'.C.ptF (k0 k k Ω) P' := by
    intro j
    induction j with
    | zero =>
      intro X hX
      refine ⟨0, ?_⟩
      intro a ha
      rw [pow_zero, one_smul] at ha
      have := hX ha
      rw [mem_frobeniusRootField, pow_zero, pow_one] at this
      exact this
    | succ j ih =>
      intro X hX
      obtain ⟨e₁, he₁⟩ := hT.o5g X (frobeniusRootField₂ p (Zm'.C.ptF (k0 k k Ω) P') j) (fun a ha => by
        rw [mem_frobeniusRootField, ← pow_mul, ← pow_succ']
        exact hX ha)
      obtain ⟨e₂, he₂⟩ := ih _ he₁
      exact ⟨e₂ + e₁, by rw [pow_add, mul_smul]; exact he₂⟩
  obtain ⟨e, he⟩ := hiter i y₀ hfl1
  set π₂ : Zm'.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T := fun V' => p ^ e • 𝓕.π' (inv V')
  have hrel : ∀ W, π₂ (und J W) = p ^ e • 𝓕.π' W := fun W => by
    show p ^ e • 𝓕.π' (inv (und J W)) = _
    rw [hinv']
  have hMn := PadicSections.G.MorphismMultiples.mor_nsmul hT hMor (p ^ e)
  have hsig : ∀ V' y, π₂ V' = ZarhinThetaJacobians.cl 𝓕.T y → ∀ σ : Ω ≃ₐ[k] Ω, (∀ c ∈ k0 k k Ω, σ c = c) →
      π₂ (Zm'.C.gp σ V') = ZarhinThetaJacobians.cl 𝓕.T (σ • y) := by
    intro V' y hy σ hσ
    obtain ⟨W, rfl⟩ := hbij.2 V'
    rw [← hgp σ hσ W, hrel]
    rw [hrel] at hy
    exact (hMn W y hy).2.1 σ hσ
  refine ⟨e, π₂, fun V' y hy => ⟨?_, hsig V' y hy, ?_⟩, hrel⟩
  · by_cases hGV : Zm'.C.IsGenericPointOver (k0 k k Ω) V'
    · have hmap : (k0 k k Ω).map (1 : Ω ≃ₐ[k] Ω).toAlgHom = k0 k k Ω := by
        ext a; simp [IntermediateField.mem_map]
      obtain ⟨σ, hσ1, hσP⟩ := (hXt p k k Ω hp hU2 Zm'.C hMd0' (k0 k k Ω) P' le_rfl hP').2 1 V' hL.2
        (by rw [hmap]; exact hGV)
      have hσ : ∀ c ∈ k0 k k Ω, σ c = c := fun c hc => by rw [hσ1 c hc]; rfl
      have hbase : π₂ P' = ZarhinThetaJacobians.cl 𝓕.T (p ^ e • y₀) := by
        show p ^ e • 𝓕.π' (inv P') = _
        rw [← hy₀]
        exact (QuotientAddGroup.mk_nsmul _ _ _).symm
      have hcσ := hsig P' _ hbase σ hσ
      rw [hσP, hy] at hcσ
      have hl : σ • (p ^ e • y₀) - y ∈ 𝓕.T.Λ := (QuotientAddGroup.eq_iff_sub_mem).1 hcσ.symm
      have e' : y = σ • (p ^ e • y₀) - (σ • (p ^ e • y₀) - y) := by abel
      intro a ha
      rw [e'] at ha
      have ha2 := hT.o5d _ _ ha
      rw [hT.o5c _ hl, sup_bot_eq, (hT.o4 σ).2.1] at ha2
      have ha3 : a ∈ (Zm'.C.ptF (k0 k k Ω) P').map σ.toAlgHom := IntermediateField.map_mono _ he ha2
      have := map_pointField_le_pointField_galoisPlace hMd0' σ hσ P' ha3
      rwa [hσP] at this
    · have hG := (hGv p k k Ω hp hU2 Zm'.C hMd0' (k0 k k Ω)).2
      have hVpt : Zm'.C.IsRationalPointOver (k0 k k Ω) V' := by
        apply (hPv p k k Ω hp hU2 Zm'.C hMd0' (k0 k k Ω) V').2
        intro g hg hgV
        have hgFL : g ∈ Zm'.C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hg)
        exact mem_of_isAlgClosed_of_isAlgebraic _ hL.1 _ ((hG V').2.2.1 hGV _
          (placeValue_mem_ptF Zm'.C (k0 k k Ω) V' g hgFL hgV))
      intro a ha
      have hk0 : k0 k k Ω ≤ Zm'.C.ptF (k0 k k Ω) V' := fun b hb =>
        IntermediateField.subset_adjoin k _ (Or.inl hb)
      apply hk0
      apply (hC0'.2.1 (k0 k k Ω) hL).2
      intro σ hσ
      have hgp' : Zm'.C.gp σ V' = V' := ((hAc p k k Ω hp hU2 Zm'.C hMd0').2.2 σ).2.2 (k0 k k Ω) V' hVpt hσ
      have hcσ := hsig V' y hy σ hσ
      rw [hgp', hy] at hcσ
      have hl : σ • y - y ∈ 𝓕.T.Λ := (QuotientAddGroup.eq_iff_sub_mem).1 hcσ.symm
      exact hT.o5f y σ hl a ha
  · intro s u rd rp hs hR
    obtain ⟨u₁, rd₁, rp₁, hR₁⟩ := hJR p k k Ω hp hU2 𝓕.Zm.C hMd0 s hs
    obtain ⟨W, rfl⟩ := hbij.2 V'
    rw [← hrp s u rd rp u₁ rd₁ rp₁ hs hR hR₁ W, hrel]
    rw [hrel] at hy
    exact (hMn W y hy).2.2 s u₁ rd₁ rp₁ hs hR₁

end PadicSections.G.PointFieldPower
