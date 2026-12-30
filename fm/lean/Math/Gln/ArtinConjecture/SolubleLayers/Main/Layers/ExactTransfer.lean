import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.ExactBaseChange
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinSoluble.Main.Wide.Exact
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open ArtinGaloisProofs.StrongArtinGaloisFamilies hiding exI exB functionalEquation_res_tensor
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

def Weak : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), Layer F → Layer K → letI := ArtinGalois.Top.alg h
  (∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S) ∧ ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC f S

theorem Weak.artin (wk : Weak) (h : StrongArtinOfHypothesis) (F : Fld) [NumberField F] (hF : Layer F) : ∀ d, StrongArtinUpToDimension F d :=
  h F fun E _ le hE χ hχ _ => (wk F E le hF hE).1 χ hχ

theorem exI (hM : Main) (hB : Base) (hO : Ops) (hFG : FunGam) (hFS : FunSum) (h22 : ParameterEqOfGammaFactorEq) (hEx : ExactOf)
    (h41a : StrongArtinOfHypothesis) (h41b : MonomialFactorComparison) (wk : Weak) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks)
    (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (hF : Layer F) (hK : Layer K) :
    letI := ArtinGalois.Top.alg h
    ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S := by
  letI := ArtinGalois.Top.alg h
  intro f hf
  obtain ⟨S, hW⟩ := (wk F K h hF hK).1 f hf
  refine ⟨S, (hEx F K).1 f S hW ?_⟩
  intro a ε r hL
  have hSAF := wk.artin h41a F hF
  have hSAK := wk.artin h41a K hK
  have hExF := hO.1 a ε r hL F F
  have hExK := hO.1 a ε r hL F K
  have hyp150 := hO.1 a ε r hL K K
  have hKp := hO.2.1 a ε r hL F K
  have hKpF := hO.2.1 a ε r hL F F
  have hsf := single_sum hf
  have hCf := hM.comp a ε r hL K (single f) hsf.2
  obtain ⟨φ, hφ1⟩ := hCf.1
  have hφ : OfForm r f φ := (hyp150.2.2.2.2.2 f φ).1 hφ1
  obtain ⟨-, hφd, hφdet, -⟩ := hCf.2 φ hφ1
  obtain ⟨θ, hθ⟩ := hExK.2.1 φ
  have hIsS : IsSum S := (hB.dict F K).2.2.1 f S hW
  have hCS := hM.comp a ε r hL F S hIsS.2
  obtain ⟨X, hX⟩ := hCS.1
  obtain ⟨hXn, hXd, hXdet, -⟩ := hCS.2 X hX
  refine ⟨φ, θ, X, hφ, hθ, hX, ?_⟩
  have hsmφ : Small φ := hM.small a ε r hL K (single f) φ hsf hφ1
  have hθk := hKp.1 φ θ hθ
  have hsmθ : Small θ := hθk.1 hsmφ
  have hθdet : HasAutomorphicDeterminant r θ := hθk.2.1 hφdet
  have hθd : HasDat θ (ind F (cuspFormDatum f)) := by
    have := hθk.2.2.2 _ hφd
    rwa [sumDatum_single] at this
  have hsmX : Small X := hM.small a ε r hL F S X hIsS hX
  have hpX : Poly X := (hKpF.2.2.2.2.1 X X).2.2 hsmX
  have hnear : ArtinGalois.Par.Near X θ := by
    refine (hKpF.2.2.2.2.2 X θ _ _ hXd hθd).2 ⟨?_, ((hB.dict F K).1 f S hf hIsS).1 hW⟩
    obtain ⟨hfn, -⟩ := hφ
    rw [hXn, hW.2.2.1, hR.1 F K φ θ hθ, ← hfn, mul_comm]
  have hfX : Functional ε r X := (hFS a ε r hL F F S S X X X hIsS hIsS hX hX).1
  have hfθ : Functional ε r θ := (hFS a ε r hL F K (single f) (single f) φ φ φ hsf hsf hφ1 hφ1).2.2 θ hθ
  have descentField2 : GamEq ε r X θ := hFG a ε r hL F X θ hnear hfX hfθ hpX
  have h22' := h22 a ε r hL F X θ hnear hXdet hθdet descentField2
  refine ⟨h41b a ε r hL F X θ hnear hXdet hθdet ?_, ?_, ?_⟩
  · intro m ρ A φ' ψ' hρ hA hten1 hten2
    obtain ⟨T, hT, hTA⟩ := exists_ofSum_of_ofArtin hM hO hR F hSAF a ε r hL ρ A hρ hA
    have hnear' : ArtinGalois.Par.Near φ' ψ' := by
      filter_upwards [hnear] with v hv
      rw [hR.2.2.2.1 _ _ _ _ _ _ _ (hten1.1 v), hR.2.2.2.1 _ _ _ _ _ _ _ (hten2.1 v), hv]
    have hf1 : Functional ε r φ' := ((hFS a ε r hL F F S T X A φ' hIsS hT hX hTA).2.1 hten1).1
    obtain ⟨AK, hAK⟩ := (hExK.1 A A).2.2.2.2
    have hAKart : OfArtin K ρ AK := (hO.2.2.2.1 F K h m ρ).1 A AK hρ hA hAK
    obtain ⟨TK, hTK, hTKA⟩ := exists_ofSum_of_ofArtin hM hO hR K hSAK a ε r hL ρ AK (artinRep_mono h hρ) hAKart
    obtain ⟨η', hη'⟩ := (hyp150.1 AK φ).1
    have hAθ : IsTensorFamily₃ A θ ψ' := ((hExF.2.2.1 θ A ψ' ψ').1 hten2).2
    have hind : Ind η' ψ' := (hO.2.2.1 F K).1 A ψ' AK φ η' θ hAK hη' hθ hAθ
    have hf2 : Functional ε r ψ' := ((hFS a ε r hL F K TK (single f) AK φ η' hTK hsf hTKA hφ1).2.1 hη').2 ψ' hind
    have hpA : Poly A := (hKpF.2.2.2.2.1 A A).2.2 (hM.small a ε r hL F T A hT hTA)
    exact hFG a ε r hL F φ' ψ' hnear' hf1 hf2 ((hKpF.2.2.1 X A φ' hten1).2.1 hpX hpA)
  · funext w hw
    exact h22'.2.1 w hw (hsmX.2.1 w hw) (hsmθ.2.1 w hw)
  · funext w hw
    exact h22'.2.2 w hw (hsmX.2.2 w hw) (hsmθ.2.2 w hw)

theorem functional_equation_restrict_tensor_cuspForm (hM : Main) (hB : Base) (hO : Ops) (hFG : FunGam) (hFS : FunSum) (h22 : ParameterEqOfGammaFactorEq) (hEx : ExactOf)
    (h41a : StrongArtinOfHypothesis) (h41b : MonomialFactorComparison) (wk : Weak) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks)
    (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (hF : Layer F) (hK : Layer K)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) :
    letI := ArtinGalois.Top.alg h
    ∀ (f : RamanujanSelberg.Form F) (φ : Fam F) (θ : Fam K) (g : RamanujanSelberg.Form K) (ζ P : Fam K), Sph f.φ → OfForm r f φ → Res φ θ →
      Sph g.φ → OfForm r g ζ → IsTensorFamily₃ θ ζ P → FamilySelfFunctionalEquation ε P := by
  letI := ArtinGalois.Top.alg h
  intro f φ θ g ζ P hf hφ hres hg hζ hP
  have hExF := hO.1 a ε r hL F F
  have hyp150 := hO.1 a ε r hL K K
  have hKpF := hO.2.1 a ε r hL F F
  have hKpK := hO.2.1 a ε r hL K K
  have hKp := hO.2.1 a ε r hL F K
  obtain ⟨Sg, hSgW, hSgE⟩ := exI hM hB hO hFG hFS h22 hEx h41a h41b wk hR F K h hF hK g hg
  obtain ⟨φg, β, hφg, hβ, hβS⟩ := hSgE a ε r hL
  have hsg := single_sum hg
  have hφg1 : OfSum r (single g) φg := (hyp150.2.2.2.2.2 g φg).2 hφg
  have hζ1 : OfSum r (single g) ζ := (hyp150.2.2.2.2.2 g ζ).2 hζ
  have hiso : IsLocallyIsomorphicFamily ζ φg := ((hM.comp a ε r hL K (single g) hsg.2).2 ζ hζ1).2.2.2 φg hφg1
  have hP1 : IsTensorFamily₃ ζ θ P := ((hyp150.2.2.1 θ ζ P P).1 hP).2
  have hP2 : IsTensorFamily₃ φg θ P := ((hyp150.2.2.1 ζ φg θ P).2.2 hiso).2.2.1 hP1
  have hP3 : IsTensorFamily₃ θ φg P := ((hyp150.2.2.1 φg θ P P).1 hP2).2
  obtain ⟨Z, hZ⟩ := (hExF.1 φ β).1
  have hindPZ : Ind P Z := (hO.2.2.1 F K).1 φ Z θ φg P β hres hP3 hβ hZ
  have hsf := single_sum hf
  have hφ1 : OfSum r (single f) φ := (hExF.2.2.2.2.2 f φ).2 hφ
  have hpφ : Poly φ := (hKpF.2.2.2.2.1 φ φ).2.2 (hM.small a ε r hL F (single f) φ hsf hφ1)
  have hpθ : Poly θ := (hKp.2.1 φ θ hres).2.2.1 hpφ
  have hpφg : Poly φg := (hKpK.2.2.2.2.1 φg φg).2.2 (hM.small a ε r hL K (single g) φg hsg hφg1)
  have hpP : Poly P := (hKpK.2.2.1 θ φg P hP3).2.1 hpθ hpφg
  refine ((hM.indFE a ε r hL F K P Z hindPZ hpP).1).1 ?_
  have hSgsum : IsSum Sg := (hB.dict F K).2.2.1 g Sg hSgW
  have hfunZ : Functional ε r Z := ((hFS a ε r hL F F (single f) Sg φ β Z hsf hSgsum hφ1 hβS).2.1 hZ).1
  obtain ⟨o, ho, hoae⟩ := (hB.tw F).2.2
  have hos : Sph o.φ := ho.2.1
  obtain ⟨co, hco1⟩ := (hM.comp a ε r hL F (single o) (single_sum hos).2).1
  have hco : OfForm r o co := (hExF.2.2.2.2.2 o co).1 hco1
  obtain ⟨Z', hZ'⟩ := (hExF.1 Z co).1
  have hfeZ' : FamilySelfFunctionalEquation ε Z' := hfunZ Z' ⟨o, co, ho.1, hco, hZ'⟩
  obtain ⟨φo, hφo⟩ := (hExF.1 φ co).1
  have hae : EqAtAlmostAllPlaces (cuspFormDatum f) (cuspFormDatum f * cuspFormDatum o) := by
    filter_upwards [hoae] with v hv m hm
    simp only [Pi.mul_apply, hv m hm, Pi.one_apply, mul_one]
  have hφoF : OfForm r f φo := (hM.compTw a ε r hL F f f φ φo hφ hf).2 o co ho.1 hco hφo hae
  have hisoφ : IsLocallyIsomorphicFamily φ φo := ((hM.comp a ε r hL F (single f) hsf.2).2 φ hφ1).2.2.2 φo
    ((hExF.2.2.2.2.2 f φo).2 hφoF)
  have hZβ : IsTensorFamily₃ β φ Z := ((hExF.2.2.1 φ β Z Z).1 hZ).2
  have hZ'β : IsTensorFamily₃ β φo Z' := (hO.2.2.1 F F).2.2.1 β φ co Z φo Z' hZβ hφo hZ'
  have hZβo : IsTensorFamily₃ β φo Z := by
    have : IsTensorFamily₃ φo β Z := ((hExF.2.2.1 φ φo β Z).2.2 hisoφ).2.2.1 hZ
    exact ((hExF.2.2.1 φo β Z Z).1 this).2
  have hisoZ : IsLocallyIsomorphicFamily Z Z' := ((hExF.2.2.1 β φo Z Z').1 hZβo).1.1 hZ'β
  have hpβ : Poly β := (hKpF.2.2.2.2.1 β β).2.2 (hM.small a ε r hL F Sg β hSgsum hβS)
  have hpZ : Poly Z := (hKpF.2.2.1 φ β Z hZ).2.1 hpφ hpβ
  have hpco : Poly co := (hKpF.2.2.2.2.1 co co).2.2 (hM.small a ε r hL F (single o) co (single_sum hos) hco1)
  have hpZ' : Poly Z' := (hKpF.2.2.1 Z co Z' hZ').2.1 hpZ hpco
  exact functional_equation_of_family_iso hO a ε r hL F hisoZ hpZ hpZ' hfeZ'

theorem exB (hM : Main) (hB : Base) (hO : Ops) (hFG : FunGam) (hFS : FunSum) (h22 : ParameterEqOfGammaFactorEq) (hEx : ExactOf)
    (h41a : StrongArtinOfHypothesis) (h41b : MonomialFactorComparison) (wk : Weak) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks)
    (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (hF : Layer F) (hK : Layer K) :
    letI := ArtinGalois.Top.alg h
    ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S := by
  letI := ArtinGalois.Top.alg h
  intro f hf
  obtain ⟨S, hWB⟩ := (wk F K h hF hK).2 f hf
  have hS := (hB.dict F K).2.2.2 f S hWB
  refine ⟨S, (hEx F K).2 f S hWB ?_⟩
  intro a ε r hL
  have hSAK := wk.artin h41a K hK
  have hExF := hO.1 a ε r hL F F
  have hExK := hO.1 a ε r hL F K
  have hyp150 := hO.1 a ε r hL K K
  have hKp := hO.2.1 a ε r hL F K
  have hKpF := hO.2.1 a ε r hL F F
  have hKpK := hO.2.1 a ε r hL K K
  have hsf := single_sum hf
  have hCf := hM.comp a ε r hL F (single f) hsf.2
  obtain ⟨φ, hφ1⟩ := hCf.1
  have hφ : OfForm r f φ := (hExF.2.2.2.2.2 f φ).1 hφ1
  obtain ⟨-, hφd, hφdet, -⟩ := hCf.2 φ hφ1
  obtain ⟨θ, hres⟩ := (hExK.1 φ φ).2.2.2.2
  have hCS := hM.comp a ε r hL K S hS.2
  obtain ⟨X, hX⟩ := hCS.1
  obtain ⟨hXn, hXd, hXdet, -⟩ := hCS.2 X hX
  refine ⟨φ, θ, X, hφ, hres, hX, ?_⟩
  have hsmφ : Small φ := hM.small a ε r hL F (single f) φ hsf hφ1
  have hθk := hKp.2.1 φ θ hres
  have hsmθ : Small θ := hθk.1 hsmφ
  have hθdet : HasAutomorphicDeterminant r θ := hθk.2.1 hφdet
  have hpθ : Poly θ := hθk.2.2.1 ((hKpF.2.2.2.2.1 φ φ).2.2 hsmφ)
  have hθd : HasDat θ (res K (cuspFormDatum f)) := by
    have := hθk.2.2.2 _ hφd
    rwa [sumDatum_single] at this
  have hsmX : Small X := hM.small a ε r hL K S X hS hX
  have hpX : Poly X := (hKpK.2.2.2.2.1 X X).2.2 hsmX
  have hnear : ArtinGalois.Par.Near X θ := by
    refine (hKpK.2.2.2.2.2 X θ _ _ hXd hθd).2 ⟨?_, ((hB.dict F K).2.1 f S hf hS).1 hWB⟩
    obtain ⟨hfn, -⟩ := hφ
    obtain ⟨hn, -⟩ := hres
    rw [hXn, hWB.2.2.1, ← hn, ← hfn]
  have hfeR := functional_equation_restrict_tensor_cuspForm hM hB hO hFG hFS h22 hEx h41a h41b wk hR F K h hF hK a ε r hL
  have hfX : Functional ε r X := (hFS a ε r hL K K S S X X X hS hS hX hX).1
  have hfθ : Functional ε r θ := by
    rintro η ⟨χ, c, hχn, hc, hten⟩
    exact hfeR f φ θ χ c η hf hφ hres (sph_one hB.hk χ hχn) hc hten
  have descentField2 : GamEq ε r X θ := hFG a ε r hL K X θ hnear hfX hfθ hpX
  have h22' := h22 a ε r hL K X θ hnear hXdet hθdet descentField2
  refine ⟨h41b a ε r hL K X θ hnear hXdet hθdet ?_, ?_, ?_⟩
  · intro m ρ A φ' ψ' hρ hA hten1 hten2
    obtain ⟨T, hT, hTA⟩ := exists_ofSum_of_ofArtin hM hO hR K hSAK a ε r hL ρ A hρ hA
    have hnear' : ArtinGalois.Par.Near φ' ψ' := by
      filter_upwards [hnear] with v hv
      rw [hR.2.2.2.1 _ _ _ _ _ _ _ (hten1.1 v), hR.2.2.2.1 _ _ _ _ _ _ _ (hten2.1 v), hv]
    have hf1 : Functional ε r φ' := ((hFS a ε r hL K K S T X A φ' hS hT hX hTA).2.1 hten1).1
    have hpA : Poly A := (hKpK.2.2.2.2.1 A A).2.2 (hM.small a ε r hL K T A hT hTA)
    have hpψ' : Poly ψ' := (hKpK.2.2.1 θ A ψ' hten2).2.1 hpθ hpA
    have hf2 : Functional ε r ψ' := by
      rintro η ⟨χ, c, hχn, hc, hten⟩
      have hχs := sph_one hB.hk χ hχn
      obtain ⟨θs, hθs, hAfin, hAre, hAco⟩ := id hTA
      choose g hgs hgn hgd using fun i => (hB.tw K).1 (T.f i) χ (hT.2 i) hχs hχn
      choose ζ hζ using fun i => (hyp150.1 (θs i) c).1
      have hζf : ∀ i, OfForm r (g i) (ζ i) := fun i =>
        (hM.compTw a ε r hL K (T.f i) (g i) (θs i) (ζ i) (hθs i) (hgs i)).2 χ c hχn hc (hζ i) (hgd i)
      choose E hE using fun i => (hyp150.1 θ (θs i)).1
      choose P hP using fun i => (hyp150.1 (E i) c).1
      have hPt : ∀ i, IsTensorFamily₃ θ (ζ i) (P i) := fun i => (hO.2.2.1 K K).2.2.1 θ (θs i) c (E i) (ζ i) (P i) (hE i) (hζ i) (hP i)
      have hc1 : OfSum r (single χ) c := (hyp150.2.2.2.2.2 χ c).2 hc
      have hpc : Poly c := (hKpK.2.2.2.2.1 c c).2.2 (hM.small a ε r hL K (single χ) c (single_sum hχs) hc1)
      have hpP : ∀ i, Poly (P i) := fun i => by
        have hθs1 : OfSum r (single (T.f i)) (θs i) := (hyp150.2.2.2.2.2 _ _).2 (hθs i)
        have hpθs : Poly (θs i) :=
          (hKpK.2.2.2.2.1 (θs i) (θs i)).2.2 (hM.small a ε r hL K _ _ (single_sum (hT.2 i)) hθs1)
        exact (hKpK.2.2.1 (E i) c (P i) (hP i)).2.1 ((hKpK.2.2.1 θ (θs i) (E i) (hE i)).2.1 hpθ hpθs) hpc
      have hpη : Poly η := (hKpK.2.2.1 ψ' c η hten).2.1 hpψ' hpc
      refine (hO.2.2.2.2 a ε r hL K K).1 T.r 0 η P Fin.elim0 ?_ hpη
        (fun i => ⟨hpP i, hfeR f φ θ (g i) (ζ i) (P i) hf hφ hres (hgs i) (hζf i) (hPt i)⟩) (fun j => j.elim0)
      refine sumEq_one η P (fun v => ?_) (fun w hw => ?_) (fun w hw => ?_)
      · rw [hR.2.2.2.1 _ _ _ _ _ _ _ (hten.1 v), hR.2.2.2.1 _ _ _ _ _ _ _ (hten2.1 v),
          (hR.2.2.1 _ _ _ _ _ _ _ (hAfin v)).2]
        funext w
        simp only [Finset.sum_apply, Pi.mul_apply, hT.1 _, Complex.ofReal_zero, nrm_zero, mul_one]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hR.2.2.2.1 _ _ _ _ _ _ _ ((hP i).1 v), hR.2.2.2.1 _ _ _ _ _ _ _ ((hE i).1 v)]
        simp only [Pi.mul_apply]
      · rw [hten.2.1 w hw, hten2.2.1 w hw, hAre w hw]
        simp only [hT.1 _, add_zero, Prod.mk.eta, Multiset.map_id']
        rw [real_tensor_parameter_sum_right, real_tensor_parameter_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hP i).2.1 w hw, (hE i).2.1 w hw]
      · rw [hten.2.2 w hw, hten2.2.2 w hw, hAco w hw]
        simp only [hT.1 _, Complex.ofReal_zero, add_zero, Prod.mk.eta, Multiset.map_id']
        rw [complex_tensor_parameter_sum_right, complex_tensor_parameter_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hP i).2.2 w hw, (hE i).2.2 w hw]
    exact hFG a ε r hL K φ' ψ' hnear' hf1 hf2 ((hKpK.2.2.1 X A φ' hten1).2.1 hpX hpA)
  · funext w hw
    exact h22'.2.1 w hw (hsmX.2.1 w hw) (hsmθ.2.1 w hw)
  · funext w hw
    exact h22'.2.2 w hw (hsmX.2.2 w hw) (hsmθ.2.2 w hw)

end ArtinSoluble.Main.Wide.Exact
