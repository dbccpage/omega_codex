import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.CechNerve
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

lemma homEquiv_pbId_comp_apply {G Q : Sh Λ X} (π : G ⟶ Q) (U : X.Etale) (x : G.obj.obj (op U)) :
    (((etalePullbackPushAdj Λ (𝟙 X)).homEquiv _ _ ((etalePullbackIdIso Λ X).hom.app G ≫ π)).hom.app (op U)).hom x =
      (π.hom.app (op ((bcE (𝟙 X)).obj U))).hom ((G.obj.map ((etaleBaseChangeIdIso X).hom.app U).op).hom x) := by
  have e1 : (etalePullbackPushAdj Λ (𝟙 X)).homEquiv _ _ ((etalePullbackIdIso Λ X).hom.app G) = (pushId Λ X).inv.app G := by
    rw [← conjugateEquiv_pbId_eq_pushId_inv, conjugateEquiv_apply_app, Adjunction.homEquiv_unit]
    simp
  rw [Adjunction.homEquiv_naturality_right, e1]
  rfl

variable {S : ShortComplex (Sh Λ X)} (hS : S.ShortExact)
include hS

theorem h0surj4c (U : X.Etale) (hsurj : Function.Surjective (S.g.hom.app (op U)).hom)
    {T : Tri ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj S.X₁)) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj S.X₂))
      ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj S.X₃))}
    (A : T.Arr (Tri.ofSES hS) (eh U) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow _ _))
    (y : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₃) (eh U) 0) : ∃ z : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₂) (eh U) 0, T.b.comp z (𝟙 U.left) 0 = y := by
  obtain ⟨g, hg⟩ := hsurj (etSec S.X₃ U y)
  refine ⟨(etSec S.X₂ U).symm g, (etSec S.X₃ U).injective ?_⟩
  rw [← DerivedArrowOver.act_id_map T.b _ (by norm_num : (0 : ℤ) + 0 = 0)]
  have key : ∀ (fg : U.left ⟶ X) (_ : fg = eh U) h₁ h₂ h₃ h₄,
      T.b.comp (DerivedArrowOver.cartesianArrow (eh U) ((singleTerm₂ Λ X).obj S.X₂)) fg 0 h₁ h₂ =
        (DerivedArrowOver.cartesianArrow (eh U) ((singleTerm₂ Λ X).obj S.X₃)).comp (DerivedArrowOver.ofSh ((etalePullbackIdIso Λ X).hom.app S.X₂ ≫ S.g)) fg 0 h₃ h₄ := by
    rintro fg rfl h₁ h₂ h₃ h₄
    rw [← DerivedArrowOver.ofD_degreeZero_single_map]
    exact A.b
  rw [etSec_arrow ((etalePullbackIdIso Λ X).hom.app S.X₂ ≫ S.g) U U (𝟙 U.left) (by simp) T.b (key _ (Category.comp_id _) _ _ _ _)]
  rw [LinearEquiv.apply_symm_apply, ← hg]
  have e2 : etaleHomMk (V := (bcE (𝟙 X)).obj U) ((etaleBaseChange_isPullback (𝟙 X) U).lift (𝟙 U.left) (eh U) (by simp))
      ((etaleBaseChange_isPullback (𝟙 X) U).lift_snd _ _ _) ≫ (etaleBaseChangeIdIso X).hom.app U = 𝟙 U :=
    e_ext ((etaleBaseChange_isPullback (𝟙 X) U).lift_fst _ _ _)
  show (S.X₃.obj.map _).hom ((((etalePullbackPushAdj Λ (𝟙 X)).homEquiv _ _ ((etalePullbackIdIso Λ X).hom.app S.X₂ ≫ S.g)).hom.app (op U)).hom g) = _
  rw [homEquiv_pbId_comp_apply]
  refine (nat_apply4c S.g.hom _ _).symm.trans (congrArg _ ?_)
  refine (map_comp_apply4c _ _ _ _).symm.trans ?_
  have e3 : ((etaleBaseChangeIdIso X).hom.app U).op ≫ (etaleHomMk (V := (bcE (𝟙 X)).obj U) ((etaleBaseChange_isPullback (𝟙 X) U).lift (𝟙 U.left) (eh U)
      (by simp)) ((etaleBaseChange_isPullback (𝟙 X) U).lift_snd _ _ _)).op = 𝟙 (op U) := by
    rw [← op_comp, e2]; rfl
  exact (congrArg (fun h => (S.X₂.obj.map h).hom g) e3).trans (by rw [CategoryTheory.Functor.map_id]; rfl)

theorem subsingleton_cohomology_one_of_surjective (U : X.Etale) (hG : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₂) (eh U) 1))
    (hsurj : Function.Surjective (S.g.hom.app (op U)).hom) : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₁) (eh U) 1) := by
  obtain ⟨T, A⟩ := Tri.exists_pull (Tri.ofSES hS) (eh U) (DerivedArrowOver.cartesianArrow (eh U) _) (DerivedArrowOver.cartesianArrow (eh U) _) (DerivedArrowOver.cartesianArrow (eh U) _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hx : ∀ x : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₁) (eh U) 1, x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := T.ex₁ 0 1 (by norm_num) (done Λ U.left) x (Subsingleton.elim _ _)
    obtain ⟨z, rfl⟩ := h0surj4c hS U hsurj A y
    rw [← DerivedArrowOver.comp_assoc T.c T.b z (a := 1) (b := 0) (c := 1) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (by norm_num) (by norm_num) (by norm_num), T.c_b, DerivedArrowOver.zero_comp]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

theorem subsingleton_cohomology_succ_of_shortExact (U : X.Etale) (k : ℤ) (hG : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₂) (eh U) (1 + k)))
    (hQ : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₃) (eh U) k)) : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₁) (eh U) (1 + k)) := by
  obtain ⟨T, -⟩ := Tri.exists_pull (Tri.ofSES hS) (eh U) (DerivedArrowOver.cartesianArrow (eh U) _) (DerivedArrowOver.cartesianArrow (eh U) _) (DerivedArrowOver.cartesianArrow (eh U) _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hx : ∀ x : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj S.X₁) (eh U) (1 + k), x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := T.ex₁ k (1 + k) rfl (done Λ U.left) x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

theorem cechExact_quotient_of_shortExact {V U : X.Etale} (a : V ⟶ U)
    (hsurj : ∀ n : ℕ, Function.Surjective (S.g.hom.app (op ((Arrow.mk a).cechNerve.obj (op ⦋n⦌)))).hom)
    (hF : CechEx S.X₁.obj a) (hG : CechEx S.X₂.obj a) : CechEx S.X₃.obj a :=
  fun n => alternatingCoface_exactAt_quotient (Functor.whiskerLeft (Arrow.mk a).cechNerve.rightOp S.f.hom)
    (Functor.whiskerLeft (Arrow.mk a).cechNerve.rightOp S.g.hom)
    (fun _ => shortExact_sections_injective hS _) (fun _ _ => shortComplex_sections_comp_eq_zero _ _) (fun _ x hx => shortExact_sections_exact hS _ x hx) (fun n => hsurj n) hF hG n

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem cartan (B : X.Etale → Prop) (Cov : ∀ ⦃V U : X.Etale⦄, (V ⟶ U) → Prop)
    (h₁ : ∀ ⦃V U⦄ (a : V ⟶ U), Cov a → Surjective a.left ∧ ∀ n, B ((Arrow.mk a).cechNerve.obj (op ⦋n⦌)))
    (h₂ : ∀ U, B U → ∀ S ∈ X.smallEtaleTopology U, ∃ (V : X.Etale) (a : V ⟶ U), Cov a ∧ Refines a S)
    (F : Sh Λ X) (hF : ∀ ⦃V U⦄ (a : V ⟶ U), Cov a → CechEx F.obj a) (U : X.Etale) (hU : B U) (n : ℤ) (hn : 0 < n) :
    Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh U) n) := by
  have main : ∀ (m : ℕ) (F : Sh Λ X), (∀ ⦃V U : X.Etale⦄ (a : V ⟶ U), Cov a → CechEx F.obj a) →
      ∀ U, B U → Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh U) ((m : ℤ) + 1)) := by
    intro m
    induction m with
    | zero =>
      intro F hF U hU
      obtain ⟨G, ι, hι, hinj, hcG⟩ := embed4c F
      let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hS : S.ShortExact := ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel ι))
      have hsB : ∀ W, B W → Function.Surjective (S.g.hom.app (op W)).hom := fun W hW =>
        sec_surj hS (fun Sv hSv => by
          obtain ⟨V', a', hc, hr⟩ := h₂ W hW Sv hSv
          exact ⟨V', a', (h₁ a' hc).1, hF a' hc, hr⟩)
      rw [show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num]
      exact subsingleton_cohomology_one_of_surjective hS U (subsingleton_HP_of_injective G U 1 (by norm_num)) (hsB U hU)
    | succ m ih =>
      intro F hF U hU
      obtain ⟨G, ι, hι, hinj, hcG⟩ := embed4c F
      let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hS : S.ShortExact := ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel ι))
      have hsB : ∀ W, B W → Function.Surjective (S.g.hom.app (op W)).hom := fun W hW =>
        sec_surj hS (fun Sv hSv => by
          obtain ⟨V', a', hc, hr⟩ := h₂ W hW Sv hSv
          exact ⟨V', a', (h₁ a' hc).1, hF a' hc, hr⟩)
      have hQ : ∀ ⦃V U' : X.Etale⦄ (a : V ⟶ U'), Cov a → CechEx S.X₃.obj a := fun V U' a hc =>
        cechExact_quotient_of_shortExact hS a (fun n => hsB _ ((h₁ a hc).2 n)) (hF a hc) (hcG a (h₁ a hc).1)
      rw [show (((m + 1 : ℕ) : ℤ) + 1) = 1 + ((m : ℤ) + 1) by push_cast; ring]
      exact subsingleton_cohomology_succ_of_shortExact hS U _ (subsingleton_HP_of_injective G U _ (by omega)) (ih S.X₃ hQ U hU)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  exact main m F hF U hU

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem exists_aff_nbhd {U : X.Etale} (S : Sieve U) (hS : S ∈ X.smallEtaleTopology U) (x : U.left) :
    ∃ (W : X.Etale) (f : W ⟶ U), S f ∧ IsAffine W.left ∧ x ∈ Set.range f.left := by
  obtain ⟨α, T, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  have hx : x ∈ ⋃ i, Set.range (g i).left := by rw [hS]; trivial
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨i, y, rfl⟩ := hx
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) (by simp)
  obtain ⟨z, rfl⟩ := hj
  let W : X.Etale := Scheme.Etale.mk (j ≫ eh (T i))
  let q : W ⟶ T i := etaleHomMk j rfl
  refine ⟨W, q ≫ g i, Sieve.downward_closed _ (Sieve.ofArrows_mk _ _ i) q, ?_, z, ?_⟩
  · exact inferInstanceAs (IsAffine (Spec R))
  · show (j ≫ (g i).left) z = _
    simp
theorem exists_refine {U : X.Etale} [CompactSpace U.left] (S : Sieve U) (hS : S ∈ X.smallEtaleTopology U) :
    ∃ (V : X.Etale) (a : V ⟶ U), IsAffine V.left ∧ Surjective a.left ∧ Refines a S := by
  choose W f hf hW hx using exists_aff_nbhd S hS
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => Set.range (f x).left)
    (fun x => ((f x).left.isOpenMap.isOpen_range).mem_nhds (hx x))
  let g : t → SmallScheme₂ := fun i => (W i.1).left
  let p : ∐ g ⟶ U.left := Sigma.desc fun i => (f i.1).left
  have hz : IsZariskiLocalAtSource (@Etale.{0}) := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0})
  have : Etale p := IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{0}) fun _ => inferInstance
  let V : X.Etale := Scheme.Etale.mk (p ≫ eh U)
  let a : V ⟶ U := etaleHomMk p rfl
  have hι : ∀ i : t, Sigma.ι g i ≫ p = (f i.1).left := fun i => Sigma.ι_desc _ _
  have hw : ∀ i : t, Sigma.ι g i ≫ p ≫ eh U = eh (W i.1) := fun i => by
    rw [← Category.assoc, hι, e_w]
  let w : ∀ i : t, W i.1 ⟶ V := fun i => etaleHomMk (Sigma.ι g i) (hw i)
  refine ⟨V, a, inferInstanceAs (IsAffine (∐ g)), ⟨fun x => ?_⟩, t, inferInstance,
    fun i => W i.1, w, fun i => inferInstanceAs (IsOpenImmersion (Sigma.ι g i)), fun y => ?_, fun i => ?_⟩
  · have : x ∈ ⋃ i ∈ t, Set.range (f i).left := by rw [ht]; trivial
    simp only [Set.mem_iUnion, Set.mem_range] at this
    obtain ⟨i, hi, z, rfl⟩ := this
    refine ⟨Sigma.ι g ⟨i, hi⟩ z, ?_⟩
    show p (Sigma.ι g ⟨i, hi⟩ z) = _
    rw [← Scheme.Hom.comp_apply, hι]
  · obtain ⟨⟨i, z⟩, rfl⟩ := (sigmaMk g).surjective y
    refine ⟨i, ⟨z, (sigmaMk_mk g i z).symm⟩, ?_⟩
    rintro j ⟨z', hz⟩
    have hz' : Sigma.ι g j z' = Sigma.ι g i z := hz.trans (sigmaMk_mk g i z)
    exact congrArg Sigma.fst ((sigmaι_eq_iff g j i z' z).1 hz')
  · have : w i ≫ a = f i.1 := e_ext (hι i)
    rw [this]
    exact hf i.1
theorem IsCechExactQuasiCompactSep.acyc [IsQuasiCompactSeparated X] {F : Sh Λ X} (h : IsCechExactQuasiCompactSep F) (n : ℤ) (hn : 0 < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) := by
  have h0 : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh (top X)) n) :=
    cartan (fun U => IsQuasiCompactSeparated U.left) (fun V U a => IsQuasiCompactSeparated V.left ∧ IsQuasiCompactSeparated U.left ∧ Surjective a.left)
      (fun V U a ha => by
        have := ha.1; have := ha.2.1
        exact ⟨ha.2.2, fun n => cechNerve_isQuasiCompactSeparated a n⟩)
      (fun U hU S hS => by
        obtain ⟨V, a, h1, h2, h3⟩ := exists_refine S hS
        exact ⟨V, a, ⟨⟨inferInstance, inferInstance⟩, hU, h2⟩, h3⟩)
      F (fun V U a ha => h a ha.1 ha.2.1 ha.2.2) (top X) (inferInstanceAs (IsQuasiCompactSeparated X)) n hn
  have h1 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (𝟙 X)).obj ((singleTerm₂ Λ X).obj F)) n) := h0
  have hc : (DerivedArrowOver.cartesianArrow (𝟙 X) ((singleTerm₂ Λ X).obj F)).Acyc :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)).acyc
  exact (hc n n (zero_add n)).1.subsingleton
end EtaleCohomologyTheory
end
end
