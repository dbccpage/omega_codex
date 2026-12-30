import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.StalkVanishingComposition
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace OpenWeakLefschetz
variable {Λ : Type} [CommRing Λ] {U W X X₀ V : SmallScheme₂}

theorem exists_push_isCartesianOfDegree {k : U ⟶ W} {m : ℤ} {A A' : D Λ U} {L L' : D Λ W} (a : DerivedArrowOver (𝟙 U) m A A') (ha : a.IsCartesianOfDegree)
    {p : DerivedArrowOver k 0 A L} (hp : p.IsPush) {p' : DerivedArrowOver k 0 A' L'} (hp' : p'.IsPush) :
    ∃ c : DerivedArrowOver (𝟙 W) m L L', c.IsCartesianOfDegree ∧ p.comp c k m = a.comp p' k m := by
  obtain ⟨c, hc⟩ := (hp m m (by omega) L').2 (a.comp p' k m)
  have hc' : p.comp c k m = a.comp p' k m := hc
  have ha' : a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha
  have h₁ : (p.comp c k m).IsPush := by
    rw [hc']; exact ha'.comp hp' _ _
  exact ⟨c, (DerivedArrowOver.isPush_iff_isCartesianOfDegree c).1 (DerivedArrowOver.IsPush.of_comp _ _ h₁ hp), hc'⟩

theorem exists_isCartesianOfDegree_shriek_push {k : V ⟶ X} {j : X₀ ⟶ X} [IsOpenImmersion j] [Etale j] {k₀ : U ⟶ X₀} {k' : U ⟶ V}
    (sq : IsPullback k' k₀ k j) {J' : D Λ V} {ψ : DerivedArrowOver k' 0 (done Λ U) J'} (hψ : ψ.IsCartesianOfDegree) (hJ : Bdd J')
    {K : D Λ X} {φ : DerivedArrowOver k 0 J' K} (hφ : φ.IsPush) (hK : VanOn K (Set.range j)ᶜ) {m : ℤ} {ωU : D Λ U}
    (a : DerivedArrowOver (𝟙 U) m (done Λ U) ωU) (ha : a.IsCartesianOfDegree) {B₀ : D Λ X₀} {eB : DerivedArrowOver k₀ 0 ωU B₀} (heB : eB.IsPush)
    {B : D Λ X} {eE : DerivedArrowOver j 0 B₀ B} (heE : eE.IsExt0) : ∃ c : DerivedArrowOver (𝟙 X) m K B, c.IsCartesianOfDegree := by
  have hχ : (DerivedArrowOver.cartesianArrow j K).IsCartesianOfDegree := DerivedArrowOver.cart_isCartesianOfDegree j K
  obtain ⟨φ', bc⟩ := exists_isBC sq φ ψ (DerivedArrowOver.cartesianArrow j K) hψ hχ
  have hφ' : φ'.IsPush := baseChangeAlong_etale (Λ := Λ) k j φ' φ ψ (DerivedArrowOver.cartesianArrow j K) bc hJ hφ
  obtain ⟨c₀, hc₀, -⟩ := exists_push_isCartesianOfDegree a ha hφ' heB
  have he : (DerivedArrowOver.cartesianArrow j K).IsExt0 := ⟨hχ, hK⟩
  obtain ⟨c, hc, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 heE (DerivedArrowOver.cartesianArrow j K) hχ m c₀
  exact ⟨c, isCartesianOfDegree_of_isExt0_comp_eq (IsPullback.id_vert j) (by simp) (by simp) he heE hc₀ hc⟩

theorem artin_J {l k : ℕ} [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) [IsAffine V]
    (f : V ⟶ Sp κ) [LocallyOfFiniteType f] (d : ℕ)
    (hd : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ V), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
      Algebra.trdeg κ Ω ≤ d) (J' : D Λ V) [J'.IsGE 0] [J'.IsLE 0] (a : ℤ) (ha : d < a) : Subsingleton (EtaleHypercohomology J' a) := by
  obtain ⟨F, e, he⟩ := exists_single_isCartesianOfDegree J' 0
  have := artin' hl f d hd F a ha
  have hA := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree e).2 he).acyc a a (by omega)
  exact hA.2.subsingleton

end OpenWeakLefschetz
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace OpenWeakLefschetz
variable {Λ : Type} [Field Λ] {U X X₀ : SmallScheme₂}

theorem dual_step (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (h2 : DualityFunctoriality T) (hO : BidualityRestrictsToOpen T) [IsQuasiCompactSeparated X] [IsNoetherian X] (z : DualizingObject T X)
    (j : X₀ ⟶ X) [IsOpenImmersion j] (k₀ : U ⟶ X₀) [IsOpenImmersion k₀] {ω₀ : D Λ X₀} {ωU : D Λ U}
    (w₀ : DerivedArrowOver j 0 ω₀ z.ω) (hw₀ : w₀.IsCartesianOfDegree) (wU : DerivedArrowOver k₀ 0 ωU ω₀) (hwU : wU.IsCartesianOfDegree) {J : D Λ X₀}
    (e₀ : DerivedArrowOver k₀ 0 (done Λ U) J) (he₀ : e₀.IsExt0) (hJ : IsConstructibleComplex J) {B₀ : D Λ X₀} (eB : DerivedArrowOver k₀ 0 ωU B₀) (heB : eB.IsPush) :
    IsConstructibleComplex B₀ ∧ ∀ {B : D Λ X} (eE : DerivedArrowOver j 0 B₀ B), eE.IsExt0 → ∀ b : ℤ, Subsingleton (EtaleHypercohomology B (-b)) → Subsingleton (EtaleHypercohomology J b) := by
  obtain ⟨π₀, -, hπ₀⟩ := h2.ext0 k₀ (T.un ωU) wU eB e₀ hwU heB he₀ (h1.isDualUnitMap ωU)
  have hbd : Bdd z.ω := by
    obtain ⟨⟨a, -, h, -⟩, -⟩ := z.cons
    exact ⟨a, h⟩
  obtain ⟨hcB, hfl⟩ := hO j w₀ hw₀ hbd z.auxiliaryComponent₄ π₀ hπ₀ hJ
  refine ⟨hcB, fun {B} eE hE b hz => ?_⟩
  obtain ⟨⟨a₁, b₁, h₁, h₂'⟩, -⟩ := hJ
  obtain ⟨L, eL, -, hL⟩ := DerivedArrowOver.exists_push j J a₁
  obtain ⟨π, -, hπ⟩ := h2.ext0 j (T.flip π₀) w₀ eL eE hw₀ hL hE hfl
  obtain ⟨⟨a₂, b₂, h₃, h₄⟩, -⟩ := hcB
  have : B.IsGE a₂ := isGE_of_isExt0 hE a₂
  have : B.IsLE b₂ := isLE_of_isExt0 hE b₂
  have hp := (z.perf B a₂ b₂ (fun x hx => absurd (Set.mem_univ _) hx) (-b) b (by omega)).1
  have hs : Subsingleton (DerivedArrowOver (𝟙 X) b z.ω B) := hp.subsingleton
  have hs' : Subsingleton (EtaleHypercohomology L b) := (h1.toHom_bij π b hπ).1.subsingleton
  exact (hL.acyc b b (by omega)).2.subsingleton

end OpenWeakLefschetz

theorem v4_core {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (h2 : DualityFunctoriality T) (hO : BidualityRestrictsToOpen T) (hCD : ConstructibleComplexCalculus Λ) (hD : StDual Λ l) (hP : StPure Λ l) :
    ProjectivePairStatement Λ l := by
  intro κ _ _ hl X f hf Z Y U V hU hV hA n _ hT hK X₀ j _ hj J ι hι b hb
  have : IsProper f := hf.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have hZ : IsClosed Z := by
    rw [← compl_compl Z, ← hj]
    exact (j.isOpenEmbedding.isOpen_range).isClosed_compl
  have z : DualizingObject T X := (hD T κ hl f hf).some
  have hUj : Set.range U.ι ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι, hU, hj]
    exact Set.compl_subset_compl.2 Set.subset_union_left
  have hUV : Set.range U.ι ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, hU, hV]
    exact Set.compl_subset_compl.2 Set.subset_union_right
  let k₀ : (U : SmallScheme₂) ⟶ X₀ := IsOpenImmersion.lift j U.ι hUj
  have hk₀ : k₀ ≫ j = U.ι := IsOpenImmersion.lift_fac j U.ι hUj
  have : IsOpenImmersion k₀ := by
    have : IsOpenImmersion (k₀ ≫ j) := by rw [hk₀]; infer_instance
    exact IsOpenImmersion.of_comp k₀ j
  let k' : (U : SmallScheme₂) ⟶ V := IsOpenImmersion.lift V.ι U.ι hUV
  have hk' : k' ≫ V.ι = U.ι := IsOpenImmersion.lift_fac V.ι U.ι hUV
  have hrk : (Set.range k₀)ᶜ = j ⁻¹' Y := by
    ext x
    have h0 : j x ∈ Set.range j := ⟨x, rfl⟩
    rw [hj] at h0
    constructor
    · intro hx
      by_contra hy
      apply hx
      have h3 : j x ∈ Set.range U.ι := by
        rw [Scheme.Opens.range_ι, hU]
        exact fun h => h.elim h0 hy
      obtain ⟨u, hu⟩ := h3
      refine ⟨u, j.isOpenEmbedding.injective ?_⟩
      rw [← hu, ← Scheme.Hom.comp_apply, hk₀]
    · rintro hy ⟨u, rfl⟩
      have h3 : (k₀ ≫ j) u ∈ Set.range U.ι := by rw [hk₀]; exact ⟨u, rfl⟩
      rw [Scheme.Opens.range_ι, hU] at h3
      exact h3 (Or.inr hy)
  have sq : IsPullback k' k₀ V.ι j := by
    refine IsOpenImmersion.isPullback k' k₀ V.ι j (hk₀.trans hk'.symm) ?_
    apply TopologicalSpace.Opens.ext
    change j ⁻¹' (Set.range V.ι) = Set.range k₀
    rw [Scheme.Opens.range_ι, hV, Set.preimage_compl, ← hrk, compl_compl]
  obtain ⟨JX, P, R, hsub, -, hge, hle⟩ := exists_res_tri hZ (done Λ X)
  have : JX.IsGE 0 := (hge 0 inferInstance).1
  have : JX.IsLE 0 := (hle 0 inferInstance).1
  have hχ : (DerivedArrowOver.cartesianArrow V.ι JX).IsCartesianOfDegree := DerivedArrowOver.cart_isCartesianOfDegree V.ι JX
  have : ((derivedEtalePullback Λ V.ι).obj JX).IsGE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hχ 0 0 (by omega)
  have : ((derivedEtalePullback Λ V.ι).obj JX).IsLE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isLE hχ 0 0 (by omega)
  obtain ⟨K, φ, -, hφ⟩ := DerivedArrowOver.exists_push V.ι ((derivedEtalePullback Λ V.ι).obj JX) 0
  have hKZ := hK V.ι (by rw [Scheme.Opens.range_ι, hV]) R.a hsub _ hχ φ hφ
  have hc₁ : ((DerivedArrowOver.u j).comp R.a j 0).IsExt0 :=
    IsSub.isExt0 j (by rw [hj, compl_compl]; exact hsub) (DerivedArrowOver.cst_isCartesianOfDegree (f := j) _)
  have hc : ((DerivedArrowOver.u k₀).comp ((DerivedArrowOver.u j).comp R.a j 0) U.ι 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cst_isCartesianOfDegree (f := k₀) _).comp hc₁.1 _ _
  obtain ⟨ψ, hψ⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hχ k' U.ι hk' 0 0 (by omega) (done Λ U)).2
    ((DerivedArrowOver.u k₀).comp ((DerivedArrowOver.u j).comp R.a j 0) U.ι 0)
  have hψ' : ψ.comp (DerivedArrowOver.cartesianArrow V.ι JX) U.ι 0 = _ := hψ
  have hψ₂ : (ψ.comp (DerivedArrowOver.cartesianArrow V.ι JX) U.ι 0 hk' (by omega)).IsCartesianOfDegree := by rw [hψ']; exact hc
  have hψc : ψ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hψ₂ hχ
  have hw₀ : (DerivedArrowOver.cartesianArrow j z.ω).IsCartesianOfDegree := DerivedArrowOver.cart_isCartesianOfDegree j z.ω
  have hwU : (DerivedArrowOver.cartesianArrow k₀ ((derivedEtalePullback Λ j).obj z.ω)).IsCartesianOfDegree := DerivedArrowOver.cart_isCartesianOfDegree k₀ ((derivedEtalePullback Λ j).obj z.ω)
  obtain ⟨w, hw⟩ := hP T κ hl f hf z U.ι n
  have hcc : ((DerivedArrowOver.cartesianArrow k₀ ((derivedEtalePullback Λ j).obj z.ω)).comp (DerivedArrowOver.cartesianArrow j z.ω) U.ι 0).IsCartesianOfDegree := hwU.comp hw₀ _ _
  obtain ⟨a, ha⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcc (𝟙 _) U.ι (by simp) (2 * (n : ℤ)) (2 * (n : ℤ)) (by omega) (done Λ U)).2 w
  have ha₁ : a.comp ((DerivedArrowOver.cartesianArrow k₀ ((derivedEtalePullback Λ j).obj z.ω)).comp (DerivedArrowOver.cartesianArrow j z.ω) U.ι 0) U.ι (2 * (n : ℤ)) = w := ha
  have ha₂ : (a.comp ((DerivedArrowOver.cartesianArrow k₀ ((derivedEtalePullback Λ j).obj z.ω)).comp (DerivedArrowOver.cartesianArrow j z.ω) U.ι 0) U.ι (2 * (n : ℤ))).IsCartesianOfDegree := by
    rw [ha₁]; exact hw
  have ha' : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ ha₂ hcc
  obtain ⟨⟨c₁, -, hc1, -⟩, -⟩ := z.cons
  have : ((derivedEtalePullback Λ j).obj z.ω).IsGE c₁ := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hw₀ c₁ c₁ (by omega)
  have : ((derivedEtalePullback Λ k₀).obj ((derivedEtalePullback Λ j).obj z.ω)).IsGE c₁ := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hwU c₁ c₁ (by omega)
  obtain ⟨B₀, eB, -, heB⟩ := DerivedArrowOver.exists_push k₀ ((derivedEtalePullback Λ k₀).obj ((derivedEtalePullback Λ j).obj z.ω)) c₁
  have he₀ : ((DerivedArrowOver.u k₀).comp ι k₀ 0).IsExt0 :=
    IsSub.isExt0 k₀ (by rw [hrk]; exact hι) (DerivedArrowOver.cst_isCartesianOfDegree (f := k₀) _)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact (U : Set X))
  have hJc : IsConstructibleComplex J := hCD.ext0 k₀ _ he₀ (hCD.done U)
  obtain ⟨hcB, hdu⟩ := OpenWeakLefschetz.dual_step T h1 h2 hO z j k₀ _ hw₀ _ hwU _ he₀ hJc eB heB
  obtain ⟨B, eE, hE, -, -⟩ := exists_isExt0 j B₀
  refine hdu eE hE b ?_
  obtain ⟨c, hc'⟩ := OpenWeakLefschetz.exists_isCartesianOfDegree_shriek_push sq hψc ⟨0, inferInstance⟩ hφ (by rw [hj, compl_compl]; exact hKZ) a ha' heB hE
  have hact := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree c).2 hc').acyc (-b) (2 * (n : ℤ) - b) (by omega)
  have hφa := hφ.acyc (2 * (n : ℤ) - b) (2 * (n : ℤ) - b) (by omega)
  have : IsAffine V := hA
  have hd : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ V), x ≫ V.ι ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) →
      IsPreimmersion x → Algebra.trdeg κ Ω ≤ n := by
    intro Ω _ _ x hx hp
    refine hT Ω (x ≫ V.ι) (by simpa using hx) inferInstance ?_
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact (Set.image_subset_range _ _).trans (by rw [Scheme.Opens.range_ι])
  have hAr := OpenWeakLefschetz.artin_J hl (V.ι ≫ f) n hd ((derivedEtalePullback Λ V.ι).obj JX) (2 * (n : ℤ) - b) (by omega)
  have : Subsingleton (EtaleHypercohomology K (2 * (n : ℤ) - b)) := hφa.1.subsingleton
  exact hact.1.subsingleton

theorem weakLefschetzOpenVariety_of {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (h2 : DualityFunctoriality T) (hO : BidualityRestrictsToOpen T) (hCD : ConstructibleComplexCalculus Λ) (hD : StDual Λ l)
    (hP : StPure Λ l) (hK : PushPullShriekVanishing Λ l) : WeakLefschetzOpenVariety Λ l := by
  intro κ _ _ hl X f hf Z Y U V hU hV hA n _ hT hH X₀ j _ hj J ι hι b hb
  have : IsProper f := hf.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have hZ : IsClosed Z := by
    rw [← compl_compl Z, ← hj]
    exact (j.isOpenEmbedding.isOpen_range).isClosed_compl
  exact v4_core (k := k) T h1 h2 hO hCD hD hP κ hl f hf Z Y U V hU hV hA n hT
    (fun V' k' _ hk' J₁ ι₁ hι₁ J₂ χ hχ K φ hφ => hK κ hl f Z Y hZ U hU n hH k' hk' ι₁ hι₁ χ hχ φ hφ)
    j hj ι hι b hb
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualCartesianPushforward
variable {Λ : Type} [Field Λ]

theorem push_e {X' V' W : SmallScheme₂} (k' : V' ⟶ X') (e : W ⟶ X') [IsOpenImmersion e] (k₁' : V' ⟶ W) [IsOpenImmersion k₁']
    (h₁' : k₁' ≫ e = k') {J' : D Λ V'} (hJ' : Bdd J') {M' : D Λ X'} (φ' : DerivedArrowOver k' 0 J' M') (hφ' : φ'.IsPush) :
    ∃ φ₁ : DerivedArrowOver k₁' 0 J' ((derivedEtalePullback Λ e).obj M'), φ₁.IsCartesianOfDegree ∧ (DerivedArrowOver.cartesianArrow e M').IsPush := by
  obtain ⟨φ₁, bc₁⟩ := exists_isBC (TriangleRotationOpenSub.isPullback_id_of_isOpenImmersion e k₁' k' h₁').flip φ' (DerivedArrowOver.id J') (DerivedArrowOver.cartesianArrow e M') (DerivedArrowOver.id_isCartesianOfDegree _)
    (DerivedArrowOver.cart_isCartesianOfDegree e M')
  have hφ₁ : φ₁.IsPush := baseChangeAlong_etale (Λ := Λ) k' e φ₁ φ' _ _ bc₁ hJ' hφ'
  have hpush : (φ₁.comp (DerivedArrowOver.cartesianArrow e M') (𝟙 V' ≫ k') 0 bc₁.sq.w.symm (add_zero 0)).IsPush := by
    rw [bc₁.w]
    exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.id_isCartesianOfDegree _)).comp hφ' _ _
  exact ⟨φ₁, hφ₁.isCartesianOfDegree_open hJ', DerivedArrowOver.IsPush.of_comp _ _ hpush hφ₁⟩

theorem exists_isCartesianOfDegree_of_dualizing_iso_shift {X' V V' U W : SmallScheme₂} {Y : Set X'} (k : V ⟶ X') [IsOpenImmersion k] (k' : V' ⟶ X')
    [IsOpenImmersion k'] (e : W ⟶ X') [IsOpenImmersion e] (jo : U ⟶ V) [IsOpenImmersion jo] (ko : U ⟶ V')
    [IsOpenImmersion ko] (k₁ : V ⟶ W) [IsOpenImmersion k₁] (k₁' : V' ⟶ W) [IsOpenImmersion k₁'] (h₁ : k₁ ≫ e = k)
    (h₁' : k₁' ≫ e = k') (sq : IsPullback ko jo k' k) (hv : (Set.range k₁)ᶜ ⊆ k₁' '' (k' ⁻¹' Y))
    {J' : D Λ V'} (ι' : DerivedArrowOver (𝟙 V') 0 (done Λ V') J') (hι' : IsSub (k' ⁻¹' Y) ι') (hko : (Set.range ko)ᶜ = k' ⁻¹' Y)
    (hJ' : Bdd J') {M' : D Λ X'} (φ' : DerivedArrowOver k' 0 J' M') (hφ' : φ'.IsPush) {m : ℤ} {ωU : D Λ U}
    (a : DerivedArrowOver (𝟙 U) m (done Λ U) ωU) (ha : a.IsCartesianOfDegree) {P : D Λ V} (eP : DerivedArrowOver jo 0 ωU P) (heP : eP.IsPush)
    {N : D Λ X'} (bN : DerivedArrowOver k 0 P N) (hbN : bN.IsExt0) {Q : D Λ X'} (eQ : DerivedArrowOver e 0 ((derivedEtalePullback Λ e).obj N) Q)
    (heQ : eQ.IsPush) : ∃ c : DerivedArrowOver (𝟙 X') m M' Q, c.IsCartesianOfDegree := by
  obtain ⟨φ₁, hφ₁, hpe⟩ := push_e k' e k₁' h₁' hJ' φ' hφ'
  have hvM : VanOn ((derivedEtalePullback Λ e).obj M') (Set.range k₁)ᶜ :=
    cpt_vanOn_mono (TriangleRotationOpenSub.van_open k₁' φ₁ hφ₁ hι'.1) hv
  have hcx : (DerivedArrowOver.cartesianArrow k₁ ((derivedEtalePullback Λ e).obj M')).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, hvM⟩
  have hψ : ((DerivedArrowOver.u ko).comp ι' ko 0).IsCartesianOfDegree := (IsSub.isExt0 ko (by rw [hko]; exact hι') (DerivedArrowOver.cst_isCartesianOfDegree _)).1
  have hχ : ((DerivedArrowOver.cartesianArrow k₁ ((derivedEtalePullback Λ e).obj M')).comp (DerivedArrowOver.cartesianArrow e M') k 0 h₁).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) h₁ (add_zero 0)
  obtain ⟨p, bcp⟩ := exists_isBC sq φ' _ _ hψ hχ
  have hp : p.IsPush := baseChangeAlong_etale (Λ := Λ) k' k p φ' _ _ bcp hJ' hφ'
  obtain ⟨cV, hcV, -⟩ := OpenWeakLefschetz.exists_push_isCartesianOfDegree a ha hp heP
  have hcN := DerivedArrowOver.cart_isCartesianOfDegree e N
  obtain ⟨bW, hbW⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcN k₁ k h₁ 0 0 (by omega) P).2 bN
  have hbW' : bW.comp (DerivedArrowOver.cartesianArrow e N) k 0 = bN := hbW
  have hbWc : bW.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hbW']; exact hbN.1) hcN
  have hbWe : bW.IsExt0 := ⟨hbWc, vanOn_derivedEtalePullback (TriangleRotationOpenSub.isPullback_id_of_isOpenImmersion e k₁ k h₁) hbN.2⟩
  obtain ⟨θ, hθ, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 hbWe (DerivedArrowOver.cartesianArrow k₁ ((derivedEtalePullback Λ e).obj M')) (DerivedArrowOver.cart_isCartesianOfDegree _ _) m cV
  have hθc : θ.IsCartesianOfDegree := isCartesianOfDegree_of_isExt0_comp_eq (IsPullback.id_vert k₁) (by simp) (by simp) hcx hbWe hcV hθ
  obtain ⟨c, hc, -⟩ := OpenWeakLefschetz.exists_push_isCartesianOfDegree θ hθc hpe heQ
  exact ⟨c, hc⟩
end DualCartesianPushforward
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace OpenImmersionLifts

theorem mem_range_lift {U V X : SmallScheme₂} (jo : U ⟶ V) (k : V ⟶ X) [IsOpenImmersion k] (u : U ⟶ X)
    (h : jo ≫ k = u) (v : V) : v ∈ Set.range jo ↔ k v ∈ Set.range u := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [← h, Scheme.Hom.comp_apply]⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, k.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, h, ht]

theorem closed_of {V X : SmallScheme₂} (k : V ⟶ X) [IsOpenImmersion k] {Y : Set X} (h : Set.range k = Yᶜ) : IsClosed Y := by
  rw [← compl_compl Y, ← h]
  exact k.isOpenEmbedding.isOpen_range.isClosed_compl

theorem lift_ex {V W X : SmallScheme₂} (e : W ⟶ X) [IsOpenImmersion e] (k : V ⟶ X) [IsOpenImmersion k]
    (h : Set.range k ⊆ Set.range e) : ∃ k₁ : V ⟶ W, IsOpenImmersion k₁ ∧ k₁ ≫ e = k := by
  refine ⟨IsOpenImmersion.lift e k h, ?_, IsOpenImmersion.lift_fac e k h⟩
  have : IsOpenImmersion (IsOpenImmersion.lift e k h ≫ e) := by rw [IsOpenImmersion.lift_fac]; infer_instance
  exact IsOpenImmersion.of_comp _ e

end OpenImmersionLifts

open OpenImmersionLifts in
theorem mixedExtensionDualShift_of_constructible {Λ : Type} [Field Λ] {l : ℕ} [Coef Λ l 1] (h1 : ∀ T : DerivedTensorData Λ, DualityFormalProperties T) (h2 : ∀ T : DerivedTensorData Λ, DualityFunctoriality T)
    (hO : DualizingOpenBiduality Λ) (hP : StPure Λ l) (_hF6 : OpenPushforwardConstructible Λ l) (hCD : ConstructibleComplexCalculus Λ) (hA : MixedExtensionArrowCalculus Λ) (hMX : MixedExtensionConstructible Λ l) :
    MixedExtensionDualShift Λ l := by
  intro T κ _ _ hl X X' b hb z j _ ω w hw Y Z U hU n _ x x'
  have : IsProper b := hb.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom b
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian b }
  have : IsQuasiCompactSeparated X' := IsQuasiCompactSeparated.of_hom j
  have hY := closed_of x.k x.hk
  have hZ := closed_of x'.k x'.hk
  let Wo : X'.Opens := ⟨(Y ∩ Z)ᶜ, (hY.inter hZ).isOpen_compl⟩
  have hSe : Set.range Wo.ι = (Y ∩ Z)ᶜ := Scheme.Opens.range_ι Wo
  have hUr : Set.range U.ι = (Z ∪ Y)ᶜ := by rw [Scheme.Opens.range_ι, hU]
  obtain ⟨k₁, _, h₁⟩ := lift_ex Wo.ι x.k (by rw [x.hk, hSe]; exact Set.compl_subset_compl.2 Set.inter_subset_left)
  obtain ⟨k₁', _, h₁'⟩ := lift_ex Wo.ι x'.k
    (by rw [x'.hk, hSe]; exact Set.compl_subset_compl.2 Set.inter_subset_right)
  obtain ⟨jo, _, hjo⟩ := lift_ex x.k U.ι (by rw [x.hk, hUr]; exact Set.compl_subset_compl.2 Set.subset_union_right)
  obtain ⟨ko, _, hko⟩ := lift_ex x'.k U.ι (by rw [x'.hk, hUr]; exact Set.compl_subset_compl.2 Set.subset_union_left)
  have hYk : ∀ p : X', p ∉ Set.range x.k ↔ p ∈ Y := fun p => by rw [x.hk]; simp
  have hZk : ∀ p : X', p ∉ Set.range x'.k ↔ p ∈ Z := fun p => by rw [x'.hk]; simp
  have hrjo : (Set.range jo)ᶜ = x.k ⁻¹' Z := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_preimage, mem_range_lift jo x.k U.ι hjo v, hUr, not_not,
      Set.mem_union]
    have := (hYk (x.k v)).not.1 (not_not.2 ⟨v, rfl⟩)
    tauto
  have hrko : (Set.range ko)ᶜ = x'.k ⁻¹' Y := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_preimage, mem_range_lift ko x'.k U.ι hko v, hUr, not_not,
      Set.mem_union]
    have := (hZk (x'.k v)).not.1 (not_not.2 ⟨v, rfl⟩)
    tauto
  have sq : IsPullback ko jo x'.k x.k := by
    refine IsOpenImmersion.isPullback ko jo x'.k x.k (by rw [hjo, hko]) ?_
    apply TopologicalSpace.Opens.ext
    change x.k ⁻¹' Set.range x'.k = Set.range jo
    ext v
    rw [← compl_compl (Set.range jo), hrjo]
    simp only [Set.mem_compl_iff, Set.mem_preimage]
    rw [← hZk, not_not]
  have hv : (Set.range k₁)ᶜ ⊆ k₁' '' (x'.k ⁻¹' Y) := by
    intro p hp
    have hp' : Wo.ι p ∈ Y := by
      rw [← hYk]
      rintro ⟨v, hv⟩
      exact hp ⟨v, Wo.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, h₁, hv])⟩
    have hpS : Wo.ι p ∈ (Y ∩ Z)ᶜ := by rw [← hSe]; exact ⟨p, rfl⟩
    have hpZ : Wo.ι p ∉ Z := fun h => hpS ⟨hp', h⟩
    rw [← hZk, not_not] at hpZ
    obtain ⟨v, hv⟩ := hpZ
    refine ⟨v, by rw [Set.mem_preimage, hv]; exact hp', Wo.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, h₁', hv]
  have : SmoothOfRelativeDimension n ((U.ι ≫ j) ≫ b) := by rw [Category.assoc]; infer_instance
  obtain ⟨wU, hwU⟩ := hP T κ hl b hb z (U.ι ≫ j) n
  have hcc : (((DerivedArrowOver.cartesianArrow jo ((derivedEtalePullback Λ x.k).obj ω)).comp (DerivedArrowOver.cartesianArrow x.k ω) U.ι 0 hjo).comp w (U.ι ≫ j) 0).IsCartesianOfDegree :=
    ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hjo (add_zero 0)).comp hw rfl (add_zero 0)
  obtain ⟨a, ha⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcc (𝟙 _) (U.ι ≫ j) (by simp) (2 * (n : ℤ)) (2 * (n : ℤ)) (by omega)
    (done Λ U)).2 wU
  have ha' : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by beta_reduce at ha; rw [ha]; exact hwU) hcc
  have hb₁ := IsSub.isExt0 jo (by rw [hrjo]; exact x.hι) (DerivedArrowOver.cst_isCartesianOfDegree (f := jo) _)
  have hJ : IsConstructibleComplex x.J := (hMX κ hl (j ≫ b) x hZ).1
  obtain ⟨P, eP, N, bN, πM, heP, hbN, hN, hπM⟩ :=
    DualOpenPart.claim1 T (h1 T) (h2 T) hO hCD z j w hw x.k jo _ hb₁ hJ x.φ x.hφ
  have hvN : VanOn N (Y ∩ Z) := cpt_vanOn_mono hbN.2 (fun p hp => (hYk p).2 hp.1)
  obtain ⟨M₀, T1, hT1⟩ := Tri.exists_fiber x.ρ
  have hsub : IsSub (Y ∩ Z) T1.a := (Tri.isSub_iff_isRes T1).2 (by rw [hT1]; exact x.hρ)
  have hb0 := IsSub.isExt0 Wo.ι (by rw [hSe, compl_compl]; exact hsub) (DerivedArrowOver.cart_isCartesianOfDegree Wo.ι x.M)
  obtain ⟨πe, hov, -⟩ := (h1 T).overExists πM (DerivedArrowOver.cartesianArrow Wo.ι ω) (DerivedArrowOver.cartesianArrow Wo.ι N) (DerivedArrowOver.cartesianArrow Wo.ι x.M)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hπe := T.et Wo.ι πe πM _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hov hπM
  obtain ⟨⟨cN, -, hcN, -⟩, -⟩ := hN
  have : ((derivedEtalePullback Λ Wo.ι).obj N).IsGE cN := EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree Wo.ι N) cN cN (by omega)
  obtain ⟨Q, eQ, -, heQ⟩ := DerivedArrowOver.exists_push Wo.ι ((derivedEtalePullback Λ Wo.ι).obj N) cN
  obtain ⟨π₀, hov₀, hπ₀⟩ := (h2 T).ext0 Wo.ι πe (DerivedArrowOver.cartesianArrow Wo.ι ω) eQ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) heQ hb0 hπe
  have hbω : Bdd ω := by
    obtain ⟨⟨c₀, -, hc₀, -⟩, -⟩ := z.cons
    exact ⟨c₀, EtaleCohomologyTheory.IsCartesianOfDegree.isGE hw c₀ c₀ (by omega)⟩
  obtain ⟨E, πA, hπA⟩ := T.ex ω x.A hbω
  obtain ⟨R', -, hadj⟩ := T.tri T1 π₀ πM πA hbω hπ₀ hπM hπA
  have hsubR : IsSub (Y ∩ Z) R'.b :=
    DualSubobject.claim_sub T (h1 T) Wo.ι hSe πM ⟨cN, hcN⟩ T1.a hb0.1 πe hov hπe eQ heQ π₀ hov₀ R'.b hadj hvN
  obtain ⟨C, Sc, hSc⟩ := Tri.exists_cone R'.b
  have hres : IsRes (Y ∩ Z) Sc.b := (Tri.isSub_iff_isRes Sc).1 (by rw [hSc]; exact hsubR)
  obtain ⟨C₀, S', t, hS'b, ht⟩ := TriangleRotationOpenSub.tri_rot Sc
  obtain ⟨φ₁, harr⟩ := Tri.complete₁ S' R' (DerivedArrowOver.id N) (DerivedArrowOver.id Q) (by rw [hS'b, hSc, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp])
  have hφ₁ := harr.isCartesian_one_of_two_three (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.id_isCartesianOfDegree _)
  obtain ⟨c, hc⟩ := DualCartesianPushforward.exists_isCartesianOfDegree_of_dualizing_iso_shift x.k x'.k Wo.ι jo ko k₁ k₁' h₁ h₁' sq hv x'.ι x'.hι hrko
    ⟨0, (hA.ge x').1⟩ x'.φ x'.hφ a ha' eP heP bN hbN eQ heQ
  have hT' : (𝟙 X' : X' ⟶ X') ⁻¹' (Y ∩ Z) = Z ∩ Y := by ext p; simp [and_comm]
  obtain ⟨ψ, hψ, -⟩ := IsRes.lift c x'.hρ hres (hZ.inter hY) (by rw [hT'])
  have hψc := IsRes.lift_isCartesianOfDegree c (by rw [hT']; exact x'.hρ) hres hc hψ
  exact ⟨E, πA, (ψ.comp t (𝟙 X') (2 * (n : ℤ) - 1) (by simp) (by omega)).comp φ₁ (𝟙 X') (2 * (n : ℤ) - 1)
    (by simp) (by omega), hπA, (hψc.comp ht _ _).comp hφ₁ _ _⟩
end EtaleDuality
end
end
