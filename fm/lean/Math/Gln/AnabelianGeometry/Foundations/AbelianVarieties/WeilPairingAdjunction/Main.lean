import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.JacobianStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.AbelJacobiSum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.BasedMorphismStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobiStatement
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem weilPairingAdjunction_of_adjointHomomorphism (hAdE : AdE) (hMdJ : MdJ) (hMD : BasedTranslateIsMorphism) (hKS : ConstantShiftInvariance) (hZm : FixedAdjoinField.AbelJacobiIsMorphism)
    (hMp0 : FunctionFieldMapProperties) (hMk : AlgebraicBaseChangeAuxiliaryB) (hSwH : SwH) (hKtj : Ktj) (hKth : Kth) (hS2 : ThetaVarieties.S2) : JacobianGaloisActionStatementB := by
  classical
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC C₁ hC₁ T Φ d η i hJd T₁ Φ₁ d₁ η₁ i₁ hJd₁ hT hT₁ j hj
  have : IsAlgClosed Ω := hU.2.2.1
  have hcn : ∀ {T' : ThetaVarietyData K Ω} (x : T'.M), ZarhinThetaJacobians.cl T' (-x) = -ZarhinThetaJacobians.cl T' x :=
    fun x => QuotientAddGroup.mk_neg _ x
  have hcs : ∀ {T' : ThetaVarietyData K Ω} (n : ℕ) (x : T'.M), ZarhinThetaJacobians.cl T' (n • x) = n • ZarhinThetaJacobians.cl T' x :=
    fun {T'} n x => map_nsmul (QuotientAddGroup.mk' T'.Λ) n x
  have hcz : ∀ {T' : ThetaVarietyData K Ω} (x : T'.M), ZarhinThetaJacobians.cl T' x = 0 ↔ x ∈ T'.Λ :=
    fun x => QuotientAddGroup.eq_zero_iff x
  have hMd := hMdJ p K k Ω hp hU C hC T Φ d η i hJd hT
  have hMd₁ := hMdJ p K k Ω hp hU C₁ hC₁ T₁ Φ₁ d₁ η₁ i₁ hJd₁ hT₁
  obtain ⟨AJ, hAJm, hAJ⟩ := hZm p K k Ω hp hU C hMd T hT Φ d η i hJd
  obtain ⟨AJ₁, hAJ₁m, hAJ₁⟩ := hZm p K k Ω hp hU C₁ hMd₁ T₁ hT₁ Φ₁ d₁ η₁ i₁ hJd₁
  have hMp := hMp0 p K k Ω hp hU C C₁ hC hC₁ j hj
  have hπ₀m : Mor k C₁ T (AJ ∘ und j) := hMp.2.2.2.2.2.2 T AJ hAJm
  have hund : ∀ (W : C₁.CurvePlace₂) (V : C.CurvePlace₂), W.1.comap j.toRingHom = V.1 → und j W = V :=
    fun W V h => Subtype.ext ((hMp.2.1 W).trans h)
  obtain ⟨v, hvH, hv⟩ := hSwH p K k Ω hp hU C.g T hT C₁ hC₁ T₁ Φ₁ d₁ η₁ i₁ hJd₁ hT₁ _ hπ₀m
  obtain ⟨ph, hphH, hph⟩ :=
    (hMk p K k Ω hp hU C₁ hC₁ T₁ Φ₁ d₁ η₁ i₁ hJd₁ C.g T hT).2 _ hπ₀m
  have hnegH : -v ∈ ZarhinThetaJacobians.Hom k T T₁ := by
    simp only [ZarhinThetaJacobians.Hom, Set.mem_ofPred_eq] at hvH ⊢
    intro X X' h
    have h' : v (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T₁ (-X') := by
      rw [hcn, ← h, AddMonoidHom.neg_apply, neg_neg]
    obtain ⟨h1, h2⟩ := hvH X (-X') h'
    refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
    · rw [AddMonoidHom.neg_apply, h1 σ hσ, smul_neg, hcn, neg_neg]
    · rw [AddMonoidHom.neg_apply, h2 s hs, map_neg, hcn, neg_neg]
  have hvneg : ∀ (B : T.M) (B₁ : T₁.M), (-v) (ZarhinThetaJacobians.cl T B) = ZarhinThetaJacobians.cl T₁ B₁ →
      HasThetaPullbackDatum C₁ T (AJ ∘ und j) B (-(i₁ B₁ : C₁.Dv)) := by
    intro B B₁ h
    have h' : v (ZarhinThetaJacobians.cl T B) = ZarhinThetaJacobians.cl T₁ (-B₁) := by
      rw [hcn, ← h, AddMonoidHom.neg_apply, neg_neg]
    have := (hv B (-B₁)).mp h'
    rwa [map_neg, AddSubgroup.coe_neg] at this
  refine ⟨-v, hnegH, ph, hphH, ?_, ?_, ?_⟩
  · intro X X₁ hPu
    have hneg : ZarhinThetaJacobians.IsDivisorPullback₂ j (-(i X : C.Dv)) (-(i₁ X₁ : C₁.Dv)) := by
      intro W V t u hWV ht hu
      have := hPu W V t u hWV ht hu
      simp only [Finsupp.coe_neg, Pi.neg_apply, zpow_neg]
      rw [this]
    have hk := hKth p K k Ω hp hU C hC C.g T hT AJ hAJm C₁ j hC₁ hMp.1 X (-(i X : C.Dv))
      (-(i₁ X₁ : C₁.Dv)) (AJ ∘ und j)
      (hKtj p K k Ω hp hU C hC C.g T hT AJ hAJm Φ d η i hJd hAJ X) hneg
      (fun W V h => by simp only [Function.comp]; rw [hund W V h])
    have hvX : v (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T₁ (-X₁) :=
      (hv X (-X₁)).mpr (by rw [map_neg, AddSubgroup.coe_neg]; exact hk)
    rw [AddMonoidHom.neg_apply, hvX, hcn, neg_neg]
  · intro X X₁ hPh
    rw [hph X₁]
    have hmap : (i X : C.Dv) = Finsupp.mapDomain (und j) (i₁ X₁ : C₁.Dv) := by
      ext V
      rw [hPh V, Finsupp.mapDomain, Finsupp.sum_apply]
      apply Finsupp.sum_congr
      intro W _
      rw [Finsupp.single_apply]
      by_cases h : und j W = V
      · rw [if_pos h, if_pos (by rw [← h]; exact (hMp.2.1 W).symm)]
      · rw [if_neg h, if_neg (fun h' => h (hund W V h'))]
    rw [show ((i₁ X₁ : C₁.Dv).sum fun W n => n • (AJ ∘ und j) W) =
        (Finsupp.mapDomain (und j) (i₁ X₁ : C₁.Dv)).sum (fun V n => n • AJ V) from
      (Finsupp.sum_mapDomain_index (h := fun V n => n • AJ V) (fun _ => zero_smul ℤ _)
        (fun _ _ _ => add_smul _ _ _)).symm, ← hmap]
    exact sum_abelJacobi_eq_class hC i AJ hAJ X
  · intro m A₁ A B B₁ hpm hA₁ hB hph1 hpu1
    have hKc := hvneg B B₁ hpu1
    have hshift : ∀ W, (ph ∘ AJ₁) W = (AJ ∘ und j) W + -(AJ ∘ und j) C₁.inf := by
      intro W
      obtain ⟨yW, hW, hiW⟩ := hAJ₁ W
      show ph (AJ₁ W) = _
      rw [hW, hph yW, hiW, Finsupp.sum_sub_index (h := fun W n => n • (AJ ∘ und j) W)
        (fun _ _ _ => sub_smul _ _ _)]
      unfold Cv.pnt
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul, one_smul,
        sub_eq_add_neg]
    have hMor : Mor k C₁ T (ph ∘ AJ₁) := by
      have hf : (ph ∘ AJ₁) = fun V => (AJ ∘ und j) V - (AJ ∘ und j) C₁.inf :=
        funext fun W => by rw [hshift W, sub_eq_add_neg]
      rw [hf]; exact hMD p K k Ω hp hU C₁ hC₁ C.g T hT _ hπ₀m
    have hKc' : HasThetaPullbackDatum C₁ T (ph ∘ AJ₁) B (i₁ (-B₁) : C₁.Dv) := by
      rw [map_neg, AddSubgroup.coe_neg]
      exact hKS p K k Ω hp hU C₁ hC₁ C.g T hT _ _ hπ₀m hMor _ hshift B _ hKc
    have hB₁ : B₁ ∈ T₁.TorsionPreimageSubgroup m := by
      have h0 : (-v) (ZarhinThetaJacobians.cl T (m • B)) = 0 := by
        rw [(hcz _).mpr hB, map_zero]
      rw [hcs, map_nsmul, hpu1, ← hcs] at h0
      exact (hcz _).mp h0
    have hE := hAdE p K k Ω hp hU C₁ hC₁ T₁ Φ₁ d₁ η₁ i₁ hJd₁ hT₁ C.g T hT ph hphH AJ₁ hAJ₁ hMor m B
      (-B₁) hpm hB hKc' A₁ A hA₁ hph1
    have hS := hS2 p K k Ω hp hU C₁.g T₁ hT₁ m hpm
    have hprod : T₁.ee m A₁ B₁ * T₁.ee m A₁ (-B₁) = 1 := by
      rw [← (hS.1 B₁ (-B₁) A₁ hB₁ ((T₁.TorsionPreimageSubgroup m).neg_mem hB₁) hA₁).2, add_neg_cancel]
      exact (hS.2.1 A₁ 0 hA₁ T₁.Λ.zero_mem).1
    linear_combination (T₁.ee m A₁ B₁) * hE - (T.ee m A B) * hprod

end PadicSections.G.Mv
