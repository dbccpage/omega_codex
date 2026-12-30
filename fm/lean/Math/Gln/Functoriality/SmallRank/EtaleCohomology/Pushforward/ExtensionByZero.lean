import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem isCartesianOfDegree_mk_3g {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (a : (derivedEtalePullback Λ f).obj L ⟶ K) [IsIso a] :
    (DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl a) : DerivedArrowOver f 0 K L).IsCartesianOfDegree := by
  show IsIso (ShiftedHom.mk₀ (0 : ℤ) rfl a)
  unfold ShiftedHom.mk₀
  infer_instance

theorem isCartesianOfDegree_of_isZero_3g {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L)
    (h₁ : IsZero ((derivedEtalePullback Λ f).obj L)) (h₂ : IsZero K) : φ.IsCartesianOfDegree :=
  ⟨⟨0, h₁.eq_of_src _ _, ((shiftFunctor (D Λ X) (0 : ℤ)).map_isZero h₂).eq_of_src _ _⟩⟩

theorem pre_bij_3g {K K' : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 K' K} (h : ι.IsCartesianOfDegree) (f : X ⟶ Y) (n : ℤ) (L : D Λ Y) :
    Function.Bijective fun y : DerivedArrowOver f n K L => ι.comp y f n := by
  obtain ⟨α, hα⟩ := (h.bij (𝟙 X) (𝟙 X) (by simp) 0 0 rfl K).2 (DerivedArrowOver.id K)
  have hα' : α.comp ι (𝟙 X) 0 = DerivedArrowOver.id K := hα
  have h2 : ι.comp α (𝟙 X) 0 = DerivedArrowOver.id K' := by
    apply (h.bij (𝟙 X) (𝟙 X) (by simp) 0 0 rfl K').1
    show (ι.comp α (𝟙 X) 0).comp ι (𝟙 X) 0 = (DerivedArrowOver.id K').comp ι (𝟙 X) 0
    rw [DerivedArrowOver.comp_assoc ι α ι (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hα', DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  refine Function.bijective_iff_has_inverse.2 ⟨fun z => α.comp z f n, fun y => ?_, fun z => ?_⟩
  · show α.comp (ι.comp y f n) f n = y
    rw [← DerivedArrowOver.comp_assoc α ι y (ef := 𝟙 X) (fg := f) (efg := f) (a := 0) (b := n) (c := n)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hα', DerivedArrowOver.id_comp]
  · show ι.comp (α.comp z f n) f n = z
    rw [← DerivedArrowOver.comp_assoc ι α z (ef := 𝟙 X) (fg := f) (efg := f) (a := 0) (b := n) (c := n)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), h2, DerivedArrowOver.id_comp]

theorem comp_bijective_of_cart_comp_bijective {j : X ⟶ Y} {L M : D Λ Y} {M' : D Λ X} (n : ℤ)
    (H : Function.Bijective fun a : DerivedArrowOver (𝟙 Y) n M L => (DerivedArrowOver.cartesianArrow j M).comp a j n)
    (χ : DerivedArrowOver j 0 M' M) (hχ : χ.IsCartesianOfDegree) : Function.Bijective fun a : DerivedArrowOver (𝟙 Y) n M L => χ.comp a j n := by
  obtain ⟨ι, hι⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j M).bij (𝟙 X) j (by simp) 0 0 rfl M').2 χ
  have hι' : ι.comp (DerivedArrowOver.cartesianArrow j M) j 0 = χ := hι
  have hc : ι.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp) rfl (hι' ▸ hχ) (DerivedArrowOver.cart_isCartesianOfDegree j M)
  have e : (fun a : DerivedArrowOver (𝟙 Y) n M L => χ.comp a j n) =
      (fun y : DerivedArrowOver j n ((derivedEtalePullback Λ j).obj M) L => ι.comp y j n) ∘
        (fun a : DerivedArrowOver (𝟙 Y) n M L => (DerivedArrowOver.cartesianArrow j M).comp a j n) := by
    funext a
    subst hι'
    exact DerivedArrowOver.comp_assoc ι (DerivedArrowOver.cartesianArrow j M) a (ef := j) (fg := j) (efg := j) (a := 0) (b := n) (c := n)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
  rw [e]
  exact (pre_bij_3g hc j n L).comp H

theorem cart_comp_bijective_shriek_of_isIso_unit {h : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {η : K ⟶ (derivedEtalePullback Λ h).obj L} (hη : IsEtaleShriek η) [IsIso η]
    (N : D Λ Y) (m : ℤ) : Function.Bijective fun a : DerivedArrowOver (𝟙 Y) m N L => (DerivedArrowOver.cartesianArrow h N).comp a h m := by
  have h1 : Function.Bijective fun t : ShiftedHom ((derivedEtalePullback Λ h).obj L) ((derivedEtalePullback Λ h).obj N) m =>
      (ShiftedHom.mk₀ (0 : ℤ) rfl η).comp t (add_zero m) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun t => (ShiftedHom.mk₀ (0 : ℤ) rfl (inv η)).comp t (add_zero m), fun t => ?_, fun t => ?_⟩
    · show (ShiftedHom.mk₀ (0 : ℤ) rfl (inv η)).comp ((ShiftedHom.mk₀ (0 : ℤ) rfl η).comp t (add_zero m))
        (add_zero m) = t
      rw [ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp]
      exact IsIso.inv_hom_id_assoc η t
    · show (ShiftedHom.mk₀ (0 : ℤ) rfl η).comp ((ShiftedHom.mk₀ (0 : ℤ) rfl (inv η)).comp t (add_zero m))
        (add_zero m) = t
      rw [ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp]
      exact IsIso.hom_inv_id_assoc η t
  have hS : Function.Bijective fun s : ShiftedHom L N m => s.map (derivedEtalePullback Λ h) :=
    (Function.Bijective.of_comp_iff' h1 _).1 (hη m N)
  have hD : Function.Bijective (DerivedArrowOver.ofD : ShiftedHom L N m → DerivedArrowOver (𝟙 Y) m N L) := (DerivedArrowOver.ofDEquiv N L m).bijective
  refine (Function.Bijective.of_comp_iff _ hD).1 ?_
  have e : ∀ s : ShiftedHom L N m, (DerivedArrowOver.cartesianArrow h N).comp (DerivedArrowOver.ofD s) h m = s.map (derivedEtalePullback Λ h) := fun s =>
    (DerivedArrowOver.comp_ofD_hom (DerivedArrowOver.cartesianArrow h N) s (zero_add m)).trans (ShiftedHom.comp_mk₀_id _ 0 rfl)
  exact (show ((fun a : DerivedArrowOver (𝟙 Y) m N L => (DerivedArrowOver.cartesianArrow h N).comp a h m) ∘ DerivedArrowOver.ofD) =
    fun s : ShiftedHom L N m => s.map (derivedEtalePullback Λ h) from funext e) ▸ hS

theorem key_bij_3g {V : SmallScheme₂} (j : V ⟶ W) [IsOpenImmersion j] (L' : D Λ W) (hv : VanOn L' (Set.range j)ᶜ)
    {M : D Λ W} {M' : D Λ V} (χ : DerivedArrowOver j 0 M' M) (hχ : χ.IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective fun a : DerivedArrowOver (𝟙 W) n M L' => χ.comp a j n := by
  obtain ⟨L₀, η, hs, hi, hz, -, -⟩ := exists_isEtaleShriek_of_isOpenImmersion j ((derivedEtalePullback Λ j).obj L')
  have hB := fun N m => cart_comp_bijective_shriek_of_isIso_unit hs N m
  have hη : (DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl (inv η)) : DerivedArrowOver j 0 ((derivedEtalePullback Λ j).obj L') L₀).IsCartesianOfDegree := isCartesianOfDegree_mk_3g _
  obtain ⟨κ, hκ⟩ := (hB L' 0).2 (DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl (inv η)))
  have hκ' : (DerivedArrowOver.cartesianArrow j L').comp κ j 0 = DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl (inv η)) := hκ
  have hκc : κ.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small κ fun x _ => ?_
    by_cases hx : x.pt ∈ Set.range j
    · have hr : Set.range x.x ⊆ Set.range j := by
        rintro _ ⟨w, rfl⟩
        have : w = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
        rw [this]; exact hx
      have hl : IsOpenImmersion.lift j x.x hr ≫ j = x.x := IsOpenImmersion.lift_fac j x.x hr
      have t := DerivedArrowOver.tr_comp_cart_eq_cart L' (IsOpenImmersion.lift j x.x hr) j x.x hl
      rw [← t, DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow j L') κ (ef := x.x) (fg := j) (efg := x.x ≫ 𝟙 W) (a := 0) (b := 0)
        (c := 0) hl (by simp) rfl (by omega) (by omega) (by omega), hκ']
      exact (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _).comp hη _ _
    · have z1 : IsZero ((derivedEtalePullback Λ x.x).obj L') := hv x hx
      have z2 : IsZero ((derivedEtalePullback Λ (x.x ≫ 𝟙 W)).obj L₀) := by rw [Category.comp_id]; exact hz x hx
      exact isCartesianOfDegree_of_isZero_3g _ z2 z1
  refine comp_bijective_of_cart_comp_bijective n ?_ χ hχ
  have b2 := hκc.bij (𝟙 W) (𝟙 W) (by simp) n n (add_zero n) M
  have b3 := hκc.bij j j (by simp) n n (add_zero n) ((derivedEtalePullback Λ j).obj M)
  refine (Function.Bijective.of_comp_iff' b3 _).1 ?_
  have e : ((fun y : DerivedArrowOver j n ((derivedEtalePullback Λ j).obj M) L' => y.comp κ j n) ∘
      fun a : DerivedArrowOver (𝟙 W) n M L' => (DerivedArrowOver.cartesianArrow j M).comp a j n) =
      (fun a : DerivedArrowOver (𝟙 W) n M L₀ => (DerivedArrowOver.cartesianArrow j M).comp a j n) ∘
        fun a : DerivedArrowOver (𝟙 W) n M L' => a.comp κ (𝟙 W) n := funext fun a =>
    DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow j M) a κ (ef := j) (fg := 𝟙 W) (efg := j) (a := n) (b := n) (c := n)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
  rw [e]
  exact (hB M n).comp b2

theorem vanOn_derivedEtalePullback {j : X ⟶ Y} {V : SmallScheme₂} {e : W ⟶ Y} {j' : V ⟶ W} {e' : V ⟶ X} (sq : IsPullback j' e' e j)
    {L : D Λ Y} (h : VanOn L (Set.range j)ᶜ) : VanOn ((derivedEtalePullback Λ e).obj L) (Set.range j')ᶜ := by
  intro x hx
  have hp : (x.map e).pt = e x.pt := rfl
  have hx2 : (x.map e).pt ∈ (Set.range j)ᶜ := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv, -⟩ := Scheme.exists_preimage_of_isPullback sq x.pt u (hp.symm.trans hu.symm)
    exact hx ⟨v, hv⟩
  exact (h (x.map e) hx2).of_iso ((derivedPullbackCompIso Λ x.x e (x.x ≫ e) rfl).app L)

theorem exists_isExt0 (j : X ⟶ Y) [IsOpenImmersion j] (K : D Λ X) : ∃ (L : D Λ Y) (φ : DerivedArrowOver j 0 K L), φ.IsExt0 ∧
    (∀ a, K.IsGE a → L.IsGE a) ∧ ∀ b, K.IsLE b → L.IsLE b := by
  obtain ⟨L, η, -, hi, hz, h1, h2⟩ := exists_isEtaleShriek_of_isOpenImmersion j K
  exact ⟨L, DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl (inv η)), ⟨isCartesianOfDegree_mk_3g _, hz⟩, h1, h2⟩

theorem DerivedArrowOver.IsExt0.bij {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {V : SmallScheme₂} {e : W ⟶ Y} {j' : V ⟶ W} {e' : V ⟶ X} (sq : IsPullback j' e' e j) {M : D Λ W} {M' : D Λ V}
    (χ : DerivedArrowOver j' 0 M' M) (hχ : χ.IsCartesianOfDegree) (n : ℤ) (b : DerivedArrowOver e' n M' K) :
    ∃! a : DerivedArrowOver e n M L, χ.comp a (j' ≫ e) n = b.comp φ (j' ≫ e) n sq.w.symm := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have hk := key_bij_3g j' ((derivedEtalePullback Λ e).obj L) (vanOn_derivedEtalePullback sq h.2) χ hχ n
  have c := DerivedArrowOver.cart_isCartesianOfDegree e L
  have b1 := c.bij (𝟙 W) e (by simp) n n (add_zero n) M
  have b2 := c.bij j' (j' ≫ e) rfl n n (add_zero n) M'
  have hb : Function.Bijective fun a : DerivedArrowOver e n M L => χ.comp a (j' ≫ e) n := by
    refine (Function.Bijective.of_comp_iff _ b1).1 ?_
    have e₂ : ((fun a : DerivedArrowOver e n M L => χ.comp a (j' ≫ e) n) ∘
        fun a : DerivedArrowOver (𝟙 W) n M ((derivedEtalePullback Λ e).obj L) => a.comp (DerivedArrowOver.cartesianArrow e L) e n) =
        (fun y : DerivedArrowOver j' n M' ((derivedEtalePullback Λ e).obj L) => y.comp (DerivedArrowOver.cartesianArrow e L) (j' ≫ e) n) ∘
          fun a : DerivedArrowOver (𝟙 W) n M ((derivedEtalePullback Λ e).obj L) => χ.comp a j' n := funext fun a =>
      (DerivedArrowOver.comp_assoc χ a (DerivedArrowOver.cartesianArrow e L) (ef := j') (fg := e) (efg := j' ≫ e) (a := n) (b := n) (c := n)
        (by simp) (by simp) rfl (by omega) (by omega) (by omega)).symm
    rw [e₂]
    exact b2.comp hk
  exact hb.existsUnique _
end EtaleCohomologyTheory
