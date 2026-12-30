import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem DerivedArrowOver.IsCartesianOfDegree.of_comp_left {K J : D Λ X} {L : D Λ Y} {f : X ⟶ Y} {n : ℤ} {γ : DerivedArrowOver (𝟙 X) 0 J K}
    {α : DerivedArrowOver f n K L} (hγ : γ.IsCartesianOfDegree) (h : (γ.comp α f n).IsCartesianOfDegree) : α.IsCartesianOfDegree := by
  obtain ⟨δ, hδ⟩ := (hγ.bij (𝟙 X) (𝟙 X) (by simp) 0 0 (by simp) K).2 (DerivedArrowOver.id K)
  have hδ' : δ.comp γ (𝟙 X) 0 = DerivedArrowOver.id K := hδ
  have hδc : δ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := 𝟙 X) (k := 0) (by simp) (by simp) (by rw [hδ']; exact DerivedArrowOver.id_isCartesianOfDegree K) hγ
  have e : α = δ.comp (γ.comp α f n) f n := by
    rw [← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := f) (efg := f) (a := 0) (b := n) (c := n) δ γ α (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hδ', DerivedArrowOver.id_comp]
  rw [e]; exact hδc.comp h (by simp) (by simp)


theorem DerivedArrowOver.IsPush.isCartesianOfDegree_homeo {S S' : SmallScheme₂} {g : S' ⟶ S} [IsIntegralHom g] [UniversallyInjective g] [Surjective g]
    {n : ℤ} {L'' : D Λ S'} {L : D Λ S} {χ : DerivedArrowOver g n L'' L} (hχ : χ.IsPush) (hb : Bdd L'') : χ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small χ fun x _ => ?_
  have sq : IsPullback (pullback.fst g (x.x ≫ g)) (pullback.snd g (x.x ≫ g)) g (x.x ≫ g) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨φ', hBC⟩ := exists_isBC sq χ (DerivedArrowOver.cartesianArrow (pullback.fst g (x.x ≫ g)) L'') (DerivedArrowOver.cartesianArrow (x.x ≫ g) L)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := baseChangeAlong_integral g (x.x ≫ g) φ' χ _ _ hBC hb hχ
  let σ : Sp x.Ω ⟶ pullback g (x.x ≫ g) := pullback.lift x.x (𝟙 _) (by simp)
  have hσ1 : σ ≫ pullback.snd g (x.x ≫ g) = 𝟙 _ := pullback.lift_snd _ _ _
  have hσ2 : σ ≫ pullback.fst g (x.x ≫ g) = x.x := pullback.lift_fst _ _ _
  have : IsClosedImmersion σ := by
    have : IsClosedImmersion (σ ≫ pullback.snd g (x.x ≫ g)) := by rw [hσ1]; infer_instance
    exact IsClosedImmersion.of_comp σ (pullback.snd g (x.x ≫ g))
  have : UniversallyInjective (pullback.snd g (x.x ≫ g)) := by
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @UniversallyInjective) sq ‹_›
  have : Surjective σ :=
    ⟨fun z => ⟨IsLocalRing.closedPoint _, (pullback.snd g (x.x ≫ g)).injective (Subsingleton.elim _ _)⟩⟩
  have hcσ : (DerivedArrowOver.cartesianArrow σ ((derivedEtalePullback Λ (pullback.fst g (x.x ≫ g))).obj L'')).IsPush :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).isPush_of_homeo
  have h1 : ((DerivedArrowOver.cartesianArrow σ _).comp φ' (𝟙 _) n hσ1 (by simp)).IsPush := hcσ.comp hφ' hσ1 (by simp)
  have h2 := (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 h1).comp (DerivedArrowOver.cart_isCartesianOfDegree (x.x ≫ g) L) (fg := x.x ≫ g) (k := n)
    (by simp) (by simp))
  rw [DerivedArrowOver.comp_assoc (ef := 𝟙 _) (fg := pullback.fst g (x.x ≫ g) ≫ g) (efg := x.x ≫ g) (a := n) (b := n) (c := n)
    _ _ _ hσ1 sq.w.symm (by simp) (by simp) (by simp) (by simp), hBC.w,
    ← DerivedArrowOver.comp_assoc (ef := x.x) (fg := pullback.fst g (x.x ≫ g) ≫ g) (efg := x.x ≫ g) (a := 0) (b := n) (c := n)
    _ _ _ hσ2 rfl (by simp) (by simp) (by simp) (by simp)] at h2
  have hc3 : ((DerivedArrowOver.cartesianArrow σ _).comp (DerivedArrowOver.cartesianArrow (pullback.fst g (x.x ≫ g)) L'') x.x 0 hσ2 (by simp)).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hσ2 (by simp)
  obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x L'').bij (𝟙 _) x.x (by simp) 0 0 (by simp) _).2
    ((DerivedArrowOver.cartesianArrow σ _).comp (DerivedArrowOver.cartesianArrow (pullback.fst g (x.x ≫ g)) L'') x.x 0 hσ2 (by simp))
  have hγ' : γ.comp (DerivedArrowOver.cartesianArrow x.x L'') x.x 0 = (DerivedArrowOver.cartesianArrow σ _).comp (DerivedArrowOver.cartesianArrow (pullback.fst g (x.x ≫ g)) L'') x.x 0
    hσ2 (by simp) := hγ
  have hγc : γ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x.x) (k := 0) (by simp) (by simp) (by rw [hγ']; exact hc3)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← hγ', DerivedArrowOver.comp_assoc (ef := x.x) (fg := x.x ≫ g) (efg := x.x ≫ g) (a := 0) (b := n) (c := n)
    _ _ _ (by simp) rfl (by simp) (by simp) (by simp) (by simp)] at h2
  exact hγc.of_comp_left h2


theorem bcAlong_of_universalHomeomorphism {S S' : SmallScheme₂} (p : X ⟶ S) (g : S' ⟶ S) [IsIntegralHom g] [UniversallyInjective g]
    [Surjective g] : BCAlong Λ p g := by
  intro X' p' g' n K L K' L' φ' φ ψ χ hBC hK hφ
  have : IsIntegralHom g' := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsIntegralHom)
    hBC.sq.flip ‹_›
  have : UniversallyInjective g' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @UniversallyInjective) hBC.sq.flip ‹_›
  have : Surjective g' := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
    hBC.sq.flip ‹_›
  have hψ : ψ.IsPush := hBC.c₁.isPush_of_homeo
  have hw : p' ≫ g = g' ≫ p := hBC.sq.w.symm
  have h1 : (φ'.comp χ (g' ≫ p) n hw).IsPush := by
    rw [hBC.w]; exact hψ.comp hφ rfl (by simp)
  obtain ⟨a, ha⟩ : Bdd K' := hBC.c₁.bdd hK
  obtain ⟨L₀, φ₀, hL₀, hφ₀⟩ := DerivedArrowOver.exists_push p' K' a
  obtain ⟨b, hb⟩ := (hφ₀.bij (𝟙 _) p' (by simp) n n (by simp) L').2 φ'
  have hb' : φ₀.comp b p' n = φ' := hb
  subst hb'
  rw [DerivedArrowOver.comp_assoc (ef := p') (fg := g) (efg := g' ≫ p) (a := n) (b := n) (c := n) _ _ _ (by simp) (by simp)
    hw (by simp) (by simp) (by simp)] at h1
  have h2 : (b.comp χ g n (by simp) (by simp)).IsPush := DerivedArrowOver.IsPush.of_comp _ _ h1 hφ₀
  have h3 : b.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (h2.isCartesianOfDegree_homeo ⟨a, hL₀⟩) hBC.c₂
  exact hφ₀.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree b).2 h3) (by simp) (by simp)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem DerivedArrowOver.IsPush.isCartesianOfDegree_open {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (hφ : φ.IsPush) (hK : Bdd K) : φ.IsCartesianOfDegree := by
  have sq : IsPullback (𝟙 X) (𝟙 X) j j := IsKernelPair.id_of_mono j
  obtain ⟨φ', hBC⟩ := exists_isBC sq φ (DerivedArrowOver.id K) (DerivedArrowOver.cartesianArrow j L) (DerivedArrowOver.id_isCartesianOfDegree K) (DerivedArrowOver.cart_isCartesianOfDegree j L)
  have h1 : φ'.IsPush := baseChangeAlong_etale j j φ' φ _ _ hBC hK hφ
  have h2 : φ'.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 h1
  have h3 := h2.comp (DerivedArrowOver.cart_isCartesianOfDegree j L) sq.w.symm (by simp) (fg := 𝟙 X ≫ j) (k := 0)
  rw [hBC.w] at h3
  have key : ∀ (fg : X ⟶ Y) (e : 𝟙 X ≫ j = fg), ((DerivedArrowOver.id K).comp φ fg 0 e).IsCartesianOfDegree → φ.IsCartesianOfDegree := by
    intro fg e h
    have : fg = j := e.symm.trans (Category.id_comp j)
    subst this
    exact (DerivedArrowOver.id_isCartesianOfDegree K).of_comp_left h
  exact key _ rfl h3

theorem exists_geometricPoint_lift_openImmersion {j : X ⟶ Y} [IsOpenImmersion j] (x : GPt Y) (hx : x.pt ∈ Set.range j) :
    ∃ y : Sp x.Ω ⟶ X, y ≫ j = x.x := by
  refine ⟨IsOpenImmersion.lift j x.x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  have : p = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
  subst this; exact hx

theorem vanOn_of_open {j : X ⟶ Y} [IsOpenImmersion j] {R : D Λ Y} (h : IsZero ((derivedEtalePullback Λ j).obj R)) :
    ∀ x : GPt Y, x.pt ∈ Set.range j → IsZero ((derivedEtalePullback Λ x.x).obj R) := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_geometricPoint_lift_openImmersion x hx
  exact IsZero.of_iso ((derivedEtalePullback Λ y).map_isZero h) ((derivedPullbackCompIso Λ y j x.x hy).app R).symm

end EtaleCohomologyTheory
end
end
