import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.ExistenceOfPoints
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem EffectiveDivisorDifferenceMap.zm0 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC0 : C.IsCurveModel) {T : ThetaVarietyData K Ω} {h : ℕ} (hT : T.IsThetaVariety p k h) {Φ : C.Frm} {d : C.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ} {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)}
    (hJd : C.IsJacobianData (k0 K k Ω) T Φ d η i) :
    ∃ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π ∧
      ∀ V : C.CurvePlace₂, ∃ y : T.M, π V = ZarhinThetaJacobians.cl T y ∧ (i y : C.Dv) = C.pnt V - C.pnt C.inf := by
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have : IsAlgClosed Ω := hU.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.2.2.2.2.1
  have hmemV : ∀ V : C.CurvePlace₂, C.pnt V - C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F := by
    intro V
    show B.degHom Ω C.F (C.pnt V - C.pnt C.inf) = 0
    rw [map_sub]
    show B.HDiv.deg (C.pnt V) - B.HDiv.deg (C.pnt C.inf) = 0
    unfold Cv.pnt B.HDiv.deg
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hdeg1, hdeg1]
    simp
  let yV : C.CurvePlace₂ → T.M := fun V => i.symm ⟨_, hmemV V⟩
  have hiyV : ∀ V, (i (yV V) : C.Dv) = C.pnt V - C.pnt C.inf := fun V => by
    show ((i (i.symm ⟨_, hmemV V⟩)) : C.Dv) = _
    rw [AddEquiv.apply_symm_apply]
  have hyinj : ∀ (y : T.M) (V : C.CurvePlace₂), (i y : C.Dv) = C.pnt V - C.pnt C.inf → y = yV V :=
    fun y V h => i.injective (Subtype.ext (h.trans (hiyV V).symm))
  have hPtbot : C.IsRationalPointOver ⊥ C.inf := hC0.2.2.2.2.2.2.2.1
  have hPv := placeDivisorSecondStatement_holds p K k Ω hp hU C hC0
  have hclΛ : ∀ a b : T.M, -a + b ∈ T.Λ → ZarhinThetaJacobians.cl T a = ZarhinThetaJacobians.cl T b := fun a b h =>
    (QuotientAddGroup.eq).2 h
  refine ⟨fun V => ZarhinThetaJacobians.cl T (yV V), ?_, fun V => ⟨yV V, rfl, hiyV V⟩⟩
  intro V y hy
  have hyy : -(yV V) + y ∈ T.Λ := (QuotientAddGroup.eq).1 hy
  refine ⟨?_, ?_, ?_⟩
  ·
    have e : y = yV V - (-(-(yV V) + y)) := by abel
    have h1 : T.fl y ≤ T.fl (yV V) := by
      rw [e]
      refine (hT.o5d _ _).trans ?_
      rw [hT.o5c _ (T.Λ.neg_mem hyy), sup_bot_eq]
    refine h1.trans ?_
    rw [hJd.2.2.2.2.2.2.1 (yV V), hiyV V]
    refine (JacobianConstruction.jp p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) V) _ ?_).2.2 (hmemV V)
    intro W hW
    have hsub := Finsupp.support_sub hW
    rw [Finset.mem_union] at hsub
    rcases hsub with h | h
    · have : W = V := by
        unfold Cv.pnt at h
        exact Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      subst this
      refine (hPv _ W).2 fun f hf hfW => ?_
      exact IntermediateField.subset_adjoin K _
        (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfW, rfl⟩)
    · have : W = C.inf := by
        unfold Cv.pnt at h
        exact Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      subst this
      exact RationalSupport.pt_mono ⊥ _ bot_le hPv _ hPtbot
  ·
    intro σ hσ
    have hbot : ∀ c ∈ (⊥ : IntermediateField K Ω), σ c = c := by
      intro c hc
      obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hc
      exact σ.commutes r
    have hinf : C.gp σ C.inf = C.inf :=
      ((JacobianConstruction.ac p K k Ω hp hU C hC0).2.2 σ).2.2 ⊥ C.inf hPtbot hbot
    have hgs : (i (σ • yV V) : C.Dv) = C.pnt (C.gp σ V) - C.pnt C.inf := by
      rw [hJd.2.2.2.2.2.1 σ (yV V), hiyV V]
      show B.HDiv.push (C.lift σ) (Finsupp.single V 1 - Finsupp.single C.inf 1) = _
      rw [map_sub]
      simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
      conv_rhs => rw [← hinf]
      rfl
    show ZarhinThetaJacobians.cl T (yV (C.gp σ V)) = ZarhinThetaJacobians.cl T (σ • y)
    rw [← hyinj _ _ hgs]
    apply hclΛ
    have : -(σ • yV V) + σ • y = σ • (-(yV V) + y) := by rw [smul_add, smul_neg]
    rw [this]; exact (hT.o4 σ).1 _ hyy
  ·
    intro s u rd rp hs hR
    obtain ⟨u', rd', rp', hR', hred⟩ := hJd.2.2.2.2.2.2.2 s hs
    have hj8 := JacobianConstruction.j8 p K k Ω hp hU C hC0 s u rd rp hs hR
    have hj8' := JacobianConstruction.j8 p K k Ω hp hU C hC0 s u' rd' rp' hs hR'
    have hrr : ∀ W, rp' W = rp W := fun W => ((hj8.1 W (rp' W)).2 ((hj8'.1 W (rp' W)).1 rfl)).symm
    have hPtk0 : C.IsRationalPointOver (k0 K k Ω) C.inf := RationalSupport.pt_mono ⊥ _ bot_le hPv _ hPtbot
    have hI : rp' C.inf = C.inf := hj8'.2.1 (k0 K k Ω) C.inf hs hL hPtk0
    have hr : (i (T.red s (yV V)) : C.Dv) = C.pnt (rp V) - C.pnt C.inf := by
      rw [hred, hiyV V, Finsupp.mapDomain_sub]
      unfold Cv.pnt
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hI, hrr]
    show ZarhinThetaJacobians.cl T (yV (rp V)) = ZarhinThetaJacobians.cl T (T.red s y)
    rw [← hyinj _ _ hr]
    apply hclΛ
    have : -(T.red s (yV V)) + T.red s y = T.red s (-(yV V) + y) := by rw [map_add, map_neg]
    rw [this]; exact (hT.o8 s hs).1 _ hyy


theorem EffectiveDivisorDifferenceMap.find0 (hFi : InfiniteFibreProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) (hI : I1 k C T π) : Find C T π (-π) := by
  have hXt : PlaceDivisorEleventhStatement := placeDivisorEleventhStatement_of jR_holds
  have hJR : CurveWithFormFifthStatement := jR_holds
  have hJ8 : J8 := JacobianConstruction.j8
  intro n hn x
  by_contra hinf
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨L, hL, hFx⟩ := hT.o5h x'
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  have hM₁ : Mor k C T (fun V => n • π V) := IntegerMultipleMorphism.morphism_zsmul hT n hM
  have hM₂ : Mor k C T (fun V => (-n) • π V) := IntegerMultipleMorphism.morphism_zsmul hT (-n) hM
  have hsub : {V : C.CurvePlace₂ × C.CurvePlace₂ | V.1 ≠ V.2 ∧ n • (π V.1 + (-π) V.2) = ZarhinThetaJacobians.cl T x'} ⊆
      {V | (fun V => n • π V) V.1 + (fun V => (-n) • π V) V.2 = ZarhinThetaJacobians.cl T x'} := by
    rintro V ⟨_, hV⟩
    simp only [Set.mem_setOf_eq]
    rw [← hV, Pi.neg_apply, smul_add, smul_neg, neg_smul]
  obtain ⟨W₁, W₂, hsum, hgen, V, hV, s, hsL, u, rd, rp, u₂, rd₂, rp₂, hRj, hRj₂, e1, e2⟩ :=
    hFi p K k Ω hp hU h T hT C C hC hC _ _ hM₁ hM₂ L x' _ hL hFx hsub hinf
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have hrp : rp = rp₂ := SumOfTwoCurvesPointExistence.rpU hJ8 hp hU hC hsk hRj hRj₂
  have hW : W₁ ≠ W₂ := by
    intro hEq
    apply hV.1
    rw [← e1, ← e2, hrp, hEq]
  obtain ⟨hI1, hI2⟩ := hI n hn
  rcases hgen with hg | hg
  · have hsp := exists_add_eq_class hXt hJR hp hU hT hC hC hM₁ hM₂ hL hk hFx hg hsum
    have ht : -ZarhinThetaJacobians.cl T x' = 0 := by
      refine hI2 _ fun V₁ => ?_
      obtain ⟨V₂, hV₂⟩ := hsp V₁
      refine ⟨V₂, SumOfTwoCurvesPointExistence.alg _ _ _ ?_⟩
      simpa only [neg_smul] using hV₂
    rw [neg_eq_zero] at ht
    rw [ht] at hsum
    have : n • π W₂ = n • π W₁ := by
      have := SumOfTwoCurvesPointExistence.alg _ _ _ (by simpa only [neg_smul] using hsum)
      rw [this, neg_zero, add_zero]
    exact hW (hI1 W₁ W₂ (generic_place_anti C hk W₁ hg) this.symm).symm
  · have hsum' : (fun V => (-n) • π V) W₂ + (fun V => n • π V) W₁ = ZarhinThetaJacobians.cl T x' := by
      rw [add_comm]; exact hsum
    have hsp := exists_add_eq_class hXt hJR hp hU hT hC hC hM₂ hM₁ hL hk hFx hg hsum'
    have ht : ZarhinThetaJacobians.cl T x' = 0 := by
      refine hI2 _ fun V₁ => ?_
      obtain ⟨V₂, hV₂⟩ := hsp V₁
      refine ⟨V₂, ?_⟩
      exact SumOfTwoCurvesPointExistence.eq_add_of_neg_add_eq_left _ _ _ (by simpa only [neg_smul] using hV₂)
    rw [ht] at hsum
    have : n • π W₁ = n • π W₂ := by
      have := SumOfTwoCurvesPointExistence.alg _ _ _ (by simpa only [neg_smul] using hsum)
      rw [this, neg_zero, add_zero]
    exact hW (hI1 W₂ W₁ (generic_place_anti C hk W₂ hg) this.symm)

theorem EffectiveDivisorDifferenceMap.y1F (hFi : InfiniteFibreProperty) (hI : EffectiveDivisorStatements.Y1I) : EffectiveDivisorStatements.Y1F := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC T₀ Φ d η i hJd hT₀ ι hι n₀ hn₀ π hπ hg _
  obtain ⟨π₀, hM₀, hπ₀⟩ := EffectiveDivisorDifferenceMap.zm0 hp hU hC hT₀ hJd
  have hπV : ∀ V, π V = ι (n₀ • π₀ V) := by
    intro V
    obtain ⟨y, hy, hiy⟩ := hπ₀ V
    rw [hπ V y hiy, hy]
  have hI₀ : I1 k C T₀ π₀ := by
    refine hI p K k Ω hp hU C.g T₀ hT₀ C hC T₀ Φ d η i hJd hT₀ (AddMonoidHom.id _)
      (fun a b h => h) 1 one_ne_zero π₀ (fun V y hy => ?_) hg
    obtain ⟨y', hy', hiy'⟩ := hπ₀ V
    have : y = y' := i.injective (Subtype.ext (hy.trans hiy'.symm))
    rw [hy', this, one_smul]; rfl
  have hF₀ := EffectiveDivisorDifferenceMap.find0 hFi hp hU hT₀ hC hM₀ hI₀
  intro n hn x
  have hnn : n * n₀ ≠ 0 := mul_ne_zero hn hn₀
  have hform : ∀ V₁ V₂ : C.CurvePlace₂,
      n • (π V₁ + (-π) V₂) = ι ((n * n₀) • (π₀ V₁ + (-π₀) V₂)) := by
    intro V₁ V₂
    simp only [Pi.neg_apply, hπV, map_add, map_neg, map_zsmul, mul_smul, smul_add, smul_neg]
  by_cases hS : {V : C.CurvePlace₂ × C.CurvePlace₂ | V.1 ≠ V.2 ∧ n • (π V.1 + (-π) V.2) = x}.Nonempty
  · obtain ⟨W, hW1, hW2⟩ := hS
    refine (hF₀ (n * n₀) hnn ((n * n₀) • (π₀ W.1 + (-π₀) W.2))).subset ?_
    rintro V ⟨hV1, hV2⟩
    refine ⟨hV1, hι ?_⟩
    rw [← hform, ← hform, hV2, hW2]
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS]; exact Set.finite_empty

end PadicSections.G.Mv
