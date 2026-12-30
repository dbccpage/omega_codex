import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.InductionLemmas
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {W X Y Y' Z U : SmallScheme₂}
theorem res_exists_closed {T : Set Y} (hT : IsClosed T) : ∃ (Z : SmallScheme₂) (i : Z ⟶ Y), IsClosedImmersion i ∧ Set.range i = T := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨T, hT⟩ : TopologicalSpace.Closeds Y)
  refine ⟨I.subscheme, I.subschemeι, inferInstance, ?_⟩
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl
theorem res_isIso_open (f : X ⟶ Y) [IsOpenImmersion f] (h : Function.Surjective f) : IsIso f := by
  have : Epi f.base := (TopCat.epi_iff_surjective _).2 h
  exact IsOpenImmersion.isIso f
theorem res_app {A B : SmallScheme₂} {a b : A ⟶ B} (h : a = b) (t : A) : a t = b t := by rw [h]
theorem res_pt_eq {Ω : Type} [Field Ω] (a b : Sp Ω) : a = b := Subsingleton.elim a b
theorem res_factor_closed (i : Z ⟶ Y) [IsClosedImmersion i] (x : GPt Y) (h : x.pt ∈ Set.range i) :
    ∃ x' : Sp x.Ω ⟶ Z, x' ≫ i = x.x := by
  have : Surjective (pullback.snd i x.x) := ⟨fun y => by
    obtain ⟨z, hz⟩ := h
    obtain ⟨t, -, ht⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := x.x) z (IsLocalRing.closedPoint x.Ω) hz
    exact ⟨t, ht.trans (res_pt_eq _ _)⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i x.x)
  exact ⟨inv (pullback.snd i x.x) ≫ pullback.fst i x.x, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩
theorem res_factor_open (j : U ⟶ Y) [IsOpenImmersion j] (x : GPt Y) (h : x.pt ∈ Set.range j) :
    ∃ x' : Sp x.Ω ⟶ U, x' ≫ j = x.x :=
  ⟨IsOpenImmersion.lift j x.x (by rintro _ ⟨a, rfl⟩; rw [res_pt_eq a (IsLocalRing.closedPoint x.Ω)]; exact h),
    IsOpenImmersion.lift_fac _ _ _⟩
theorem res_exists_section {g : Y' ⟶ Y} [Etale g] (i : Z ⟶ Y) [IsClosedImmersion i]
    (hg : ∀ x : GPt Y, x.pt ∈ Set.range i → ∃! y : Sp x.Ω ⟶ Y', y ≫ g = x.x) :
    ∃ s : Z ⟶ Y', IsClosedImmersion s ∧ s ≫ g = i ∧ g ⁻¹' Set.range i ⊆ Set.range s := by
  let p := pullback.fst i g
  let q := pullback.snd i g
  have hc : p ≫ i = q ≫ g := pullback.condition
  have hdiag : Function.Surjective (pullback.diagonal p) := fun t => by
    obtain ⟨w, rfl, -⟩ := exists_small t
    have e1 : (w.x ≫ pullback.fst p p) ≫ p = (w.x ≫ pullback.snd p p) ≫ p := by
      simp only [Category.assoc, pullback.condition]
    let x : GPt Y := ⟨w.Ω, (w.x ≫ pullback.fst p p) ≫ p ≫ i⟩
    obtain ⟨y, -, hy⟩ := hg x ⟨p (pullback.fst p p w.pt), rfl⟩
    have e2 : (w.x ≫ pullback.fst p p) ≫ q = (w.x ≫ pullback.snd p p) ≫ q := by
      have a1 := hy ((w.x ≫ pullback.fst p p) ≫ q) (by simp only [x, Category.assoc, hc])
      have a2 := hy ((w.x ≫ pullback.snd p p) ≫ q) (by
        show ((w.x ≫ pullback.snd p p) ≫ q) ≫ g = (w.x ≫ pullback.fst p p) ≫ p ≫ i
        rw [Category.assoc _ q g, ← hc, ← Category.assoc (w.x ≫ pullback.snd p p), ← e1, Category.assoc])
      rw [a1, a2]
    have e3 : w.x ≫ pullback.fst p p = w.x ≫ pullback.snd p p := pullback.hom_ext e1 e2
    refine ⟨(w.x ≫ pullback.fst p p) (IsLocalRing.closedPoint w.Ω), ?_⟩
    have : (w.x ≫ pullback.fst p p) ≫ pullback.diagonal p = w.x := by
      apply pullback.hom_ext
      · simp
      · simp [e3]
    exact res_app this _
  have := res_isIso_open _ hdiag
  have : Mono p := (pullback.isIso_diagonal_iff p).1 inferInstance
  have : Etale p := inferInstance
  have := IsOpenImmersion.of_flat_of_mono p
  have hp : Function.Surjective p := fun z => by
    obtain ⟨x, rfl, -⟩ := exists_small z
    obtain ⟨y, hy, -⟩ := hg (x.map i) ⟨x.pt, rfl⟩
    have hl := pullback.lift_fst x.x y hy.symm
    exact ⟨(pullback.lift x.x y hy.symm) (IsLocalRing.closedPoint x.Ω),
      res_app hl _⟩
  have := res_isIso_open p hp
  refine ⟨inv p ≫ q, inferInstance, by rw [Category.assoc, ← hc, IsIso.inv_hom_id_assoc], ?_⟩
  rintro y ⟨z, hz⟩
  obtain ⟨t, ht, ht'⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := g) z y hz
  have e : p ≫ (inv p ≫ q) = q := IsIso.hom_inv_id_assoc p q
  exact ⟨p t, (res_app e t).trans ht'⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
def OffDiag {U T : SmallScheme₂} (j : U ⟶ X) {q : X ⟶ T} {h : U ⟶ T} {B : D Λ U} {B' : D Λ X} {L : D Λ T}
    (η : B ⟶ (derivedEtalePullback Λ h).obj L) (φ : DerivedArrowOver q 0 B' L) : Prop :=
  ∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ h = b ≫ q), (∀ x : GPt T', x.x ≫ a ≫ j ≠ x.x ≫ b) →
    (derivedEtalePullback Λ a).map η ≫ (derivedPullbackCompIso Λ a h (b ≫ q) w).hom.app L ≫ ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom = 0
def DerivedArrowOver.viaEta {U T : SmallScheme₂} {h : U ⟶ T} {B K' : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) {n : ℤ} (ψ : DerivedArrowOver h n K' L) :
    DerivedArrowOver (𝟙 U) n K' B := DerivedArrowOver.ofD ((ShiftedHom.mk₀ 0 rfl η).comp ψ.hom (add_zero n))
theorem tr_ext {U T : SmallScheme₂} {f : U ⟶ T} {n : ℤ} {K : D Λ U} {L : D Λ T} {φ ψ : DerivedArrowOver f n K L} (h : φ.hom = ψ.hom) :
    φ = ψ := h
theorem ofD_injective₂ {U : SmallScheme₂} {n : ℤ} {K L : D Λ U} : Function.Injective (DerivedArrowOver.ofD : ShiftedHom L K n → DerivedArrowOver (𝟙 U) n K L) :=
  (DerivedArrowOver.ofDEquiv K L n).injective
theorem tr_viaEta_id_iff {U T : SmallScheme₂} {h : U ⟶ T} {B : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) (ψ : DerivedArrowOver h 0 B L) :
    DerivedArrowOver.viaEta η ψ = DerivedArrowOver.id B ↔ η ≫ ψ.hom = (shiftFunctorZero _ ℤ).inv.app B := by
  unfold DerivedArrowOver.viaEta DerivedArrowOver.id DerivedArrowOver.ofD₀
  rw [ofD_injective₂.eq_iff, ShiftedHom.mk₀_comp]
  simp [ShiftedHom.mk₀, shiftFunctorZero']
theorem tr_viaEta_comp {U T : SmallScheme₂} {h : U ⟶ T} {B K K' : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) {n m k : ℤ}
    (a : DerivedArrowOver (𝟙 U) m K' K) (ψ : DerivedArrowOver h n K L) (hk : m + n = k) :
    DerivedArrowOver.viaEta η (a.comp ψ h k) = a.comp (DerivedArrowOver.viaEta η ψ) (𝟙 U) k := by
  obtain ⟨a', rfl⟩ := (DerivedArrowOver.ofDEquiv K' K m).surjective a
  have e : (DerivedArrowOver.ofDEquiv K' K m) a' = DerivedArrowOver.ofD a' := rfl
  rw [e]
  unfold DerivedArrowOver.viaEta
  rw [DerivedArrowOver.ofD_comp, DerivedArrowOver.ofD_comp_hom a' ψ hk, ShiftedHom.comp_assoc _ _ _ (add_zero n) hk (by omega)]
theorem tr_viaEta_eq {U T : SmallScheme₂} {h : U ⟶ T} {B K' : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) {n : ℤ}
    (ψ : DerivedArrowOver h n K' L) : DerivedArrowOver.viaEta η ψ = (DerivedArrowOver.ofD ψ.hom).comp (DerivedArrowOver.ofD₀ η) (𝟙 U) n := by
  unfold DerivedArrowOver.viaEta DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp]
theorem ofD_hom_comp_cart {U T : SmallScheme₂} {h : U ⟶ T} {K' : D Λ U} {L : D Λ T} {n : ℤ} (ψ : DerivedArrowOver h n K' L) :
    (DerivedArrowOver.ofD ψ.hom).comp (DerivedArrowOver.cartesianArrow h L) h n = ψ := by
  apply tr_ext
  rw [DerivedArrowOver.ofD_comp_hom]
  exact ShiftedHom.mk₀_id_comp _ _ _
theorem tr_offExpr {U T T' : SmallScheme₂} {h : U ⟶ T} {B : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L)
    {a : T' ⟶ U} {b' : T' ⟶ T} (w : a ≫ h = b') {K : D Λ T'} (ρ : DerivedArrowOver b' 0 K L) :
    DerivedArrowOver.mk ((derivedEtalePullback Λ a).map η ≫ (derivedPullbackCompIso Λ a h b' w).hom.app L ≫ ρ.hom) =
      (DerivedArrowOver.mk ((derivedPullbackCompIso Λ a h b' w).hom.app L ≫ ρ.hom) : DerivedArrowOver a 0 K ((derivedEtalePullback Λ h).obj L)).comp (DerivedArrowOver.ofD₀ η) a 0 := by
  apply tr_ext
  unfold DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.comp_ofD_hom, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp]
  rfl
theorem mk_derivedPullbackCompIso_comp_cart {U T T' : SmallScheme₂} {h : U ⟶ T} {L : D Λ T}
    {a : T' ⟶ U} {b' : T' ⟶ T} (w : a ≫ h = b') {K : D Λ T'} (ρ : DerivedArrowOver b' 0 K L) :
    (DerivedArrowOver.mk ((derivedPullbackCompIso Λ a h b' w).hom.app L ≫ ρ.hom) : DerivedArrowOver a 0 K ((derivedEtalePullback Λ h).obj L)).comp (DerivedArrowOver.cartesianArrow h L) b' 0 = ρ := by
  apply tr_ext
  simp only [DerivedArrowOver.comp, DerivedArrowOver.cartesianArrow, DerivedArrowOver.hom, DerivedArrowOver.mk, ShiftedHom.map_mk₀, CategoryTheory.Functor.map_id, ShiftedHom.mk₀_id_comp]
  erw [ShiftedHom.mk₀_comp]
  exact Iso.inv_hom_id_app_assoc _ _ _
theorem isEtaleShriek_iff_bijective_viaEta {U T : SmallScheme₂} {h : U ⟶ T} {B : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) :
    IsEtaleShriek η ↔ ∀ (n : ℤ) (M : D Λ T),
      Function.Bijective fun a : DerivedArrowOver (𝟙 T) n M L => DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow h M).comp a h n) := by
  have key : ∀ (n : ℤ) (M : D Λ T) (a' : ShiftedHom L M n), DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow h M).comp (DerivedArrowOver.ofD a') h n) =
      DerivedArrowOver.ofD ((ShiftedHom.mk₀ 0 rfl η).comp (a'.map (derivedEtalePullback Λ h)) (add_zero n)) := by
    intro n M a'
    unfold DerivedArrowOver.viaEta
    rw [DerivedArrowOver.comp_ofD_hom]
    simp only [DerivedArrowOver.cartesianArrow, DerivedArrowOver.hom, DerivedArrowOver.mk, ShiftedHom.comp_mk₀_id]
  have hfun : ∀ (n : ℤ) (M : D Λ T), (fun a : DerivedArrowOver (𝟙 T) n M L => DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow h M).comp a h n)) =
      (DerivedArrowOver.ofDEquiv ((derivedEtalePullback Λ h).obj M) B n) ∘ (fun a' : ShiftedHom L M n =>
        (ShiftedHom.mk₀ 0 rfl η).comp (a'.map (derivedEtalePullback Λ h)) (add_zero n)) ∘ (DerivedArrowOver.ofDEquiv M L n).symm := by
    intro n M; funext a
    obtain ⟨a', rfl⟩ := (DerivedArrowOver.ofDEquiv M L n).surjective a
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
    exact key n M a'
  refine forall_congr' fun n => forall_congr' fun M => ?_
  rw [hfun n M, EquivLike.comp_bijective, EquivLike.bijective_comp]
theorem bijective_viaEta_comp {U T : SmallScheme₂} {h : U ⟶ T} {B K' : D Λ U} {L K : D Λ T} {η : B ⟶ (derivedEtalePullback Λ h).obj L} (hη : IsEtaleShriek η)
    {χ : DerivedArrowOver h 0 K' K} (hχ : χ.IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective fun a : DerivedArrowOver (𝟙 T) n K L => DerivedArrowOver.viaEta η (χ.comp a h n) := by
  obtain ⟨t, rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree h K).bij (𝟙 U) h (Category.id_comp h) 0 0 (add_zero 0) K').2 χ
  have ht : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hχ (DerivedArrowOver.cart_isCartesianOfDegree h K)
  have e : (fun a : DerivedArrowOver (𝟙 T) n K L => DerivedArrowOver.viaEta η ((t.comp (DerivedArrowOver.cartesianArrow h K) h 0).comp a h n)) =
      (fun y => t.comp y (𝟙 U) n) ∘ (fun a => DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow h K).comp a h n)) := by
    funext a
    simp only [Function.comp_apply]
    rw [DerivedArrowOver.comp_assoc t (DerivedArrowOver.cartesianArrow h K) a (Category.id_comp h) (Category.comp_id h) (Category.comp_id h)
      (zero_add 0) (zero_add n) (zero_add n), tr_viaEta_comp η t _ (zero_add n)]
  rw [e]
  exact (((DerivedArrowOver.isPush_iff_isCartesianOfDegree t).2 ht).bij (𝟙 U) (𝟙 U) (Category.id_comp _) n n (zero_add n) B).comp
    ((isEtaleShriek_iff_bijective_viaEta η).1 hη n K)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Y' Z U : SmallScheme₂}
theorem res_sub_comp {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (φ φ' : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (h : f ≫ g = fg) (hk : n + m = k) :
    (φ - φ').comp ψ fg k h hk = φ.comp ψ fg k h hk - φ'.comp ψ fg k h hk := by
  rw [eq_sub_iff_add_eq, ← DerivedArrowOver.add_comp, sub_add_cancel]
theorem res_comp_sub {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (φ : DerivedArrowOver f n K L) (ψ ψ' : DerivedArrowOver g m L M) (h : f ≫ g = fg) (hk : n + m = k) :
    φ.comp (ψ - ψ') fg k h hk = φ.comp ψ fg k h hk - φ.comp ψ' fg k h hk := by
  rw [eq_sub_iff_add_eq, ← DerivedArrowOver.comp_add, sub_add_cancel]
theorem res_isGE_tgt {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree) (a : ℤ) [K.IsGE a] :
    ((derivedEtalePullback Λ f).obj L).IsGE a := by
  have : IsIso φ.hom := h
  have e : K ≅ (derivedEtalePullback Λ f).obj L := ((shiftFunctorZero (D Λ X) ℤ).app K).symm ≪≫ (asIso φ.hom).symm
  exact DerivedCategory.TStructure.t.isGE_of_iso e a
theorem res_isLE_tgt {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree) (a : ℤ) [K.IsLE a] :
    ((derivedEtalePullback Λ f).obj L).IsLE a := by
  have : IsIso φ.hom := h
  have e : K ≅ (derivedEtalePullback Λ f).obj L := ((shiftFunctorZero (D Λ X) ℤ).app K).symm ≪≫ (asIso φ.hom).symm
  exact DerivedCategory.TStructure.t.isLE_of_iso e a
section bounds
variable {T : Set Y} {K P J : D Λ Y}
theorem res_isRes_isGE {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h : IsRes T ρ) (a : ℤ) [K.IsGE a] : P.IsGE a := by
  refine isGE_of_small _ _ fun x _ => ?_
  by_cases hx : x.pt ∈ T
  · exact IsCartesianOfDegree.isGE (h.2 x hx) a a (add_zero a)
  · exact res_isGE_zero (h.1 x hx) a
theorem res_isRes_isLE {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h : IsRes T ρ) (a : ℤ) [K.IsLE a] : P.IsLE a := by
  refine isLE_of_small _ _ fun x _ => ?_
  by_cases hx : x.pt ∈ T
  · exact IsCartesianOfDegree.isLE (h.2 x hx) a a (add_zero a)
  · exact res_isLE_zero (h.1 x hx) a
theorem res_isSub_isGE {ι : DerivedArrowOver (𝟙 Y) 0 K J} (h : IsSub T ι) (a : ℤ) [K.IsGE a] : J.IsGE a := by
  refine isGE_of_small _ _ fun x _ => ?_
  by_cases hx : x.pt ∈ T
  · exact res_isGE_zero (h.1 x hx) a
  · have : ((derivedEtalePullback Λ x.x).obj K).IsGE a := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree x.x K) a a (add_zero a)
    exact res_isGE_tgt (h.2 x hx) a
theorem res_isSub_isLE {ι : DerivedArrowOver (𝟙 Y) 0 K J} (h : IsSub T ι) (a : ℤ) [K.IsLE a] : J.IsLE a := by
  refine isLE_of_small _ _ fun x _ => ?_
  by_cases hx : x.pt ∈ T
  · exact res_isLE_zero (h.1 x hx) a
  · have : ((derivedEtalePullback Λ x.x).obj K).IsLE a := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.x K) a a (add_zero a)
    exact res_isLE_tgt (h.2 x hx) a
theorem res_tri_iff (R : Tri J K P) : IsSub T R.a ↔ IsRes T R.b := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x hx => (res_tri_a R x.x).1 (h₂ x hx), fun x hx => (res_tri_b R x.x).2 (h₁ x hx)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x hx => (res_tri_b R x.x).1 (h₂ x hx), fun x hx => (res_tri_a R x.x).2 (h₁ x hx)⟩
end bounds
theorem isCartesianOfDegree_cart_comp_of_cart_comp {j : U ⟶ Y} (x' : W ⟶ U) (x : W ⟶ Y) (h : x' ≫ j = x) {K J : D Λ Y} {a : DerivedArrowOver (𝟙 Y) 0 K J}
    {fg : U ⟶ Y} {hfg : j ≫ 𝟙 Y = fg} (c : ((DerivedArrowOver.cartesianArrow j K).comp a fg 0 hfg).IsCartesianOfDegree) :
    ((DerivedArrowOver.cartesianArrow x K).comp a x 0).IsCartesianOfDegree := by
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart K x' j x h,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K x' j x h) (DerivedArrowOver.cartesianArrow j K) a h hfg (Category.comp_id x) (add_zero 0) (add_zero 0) (add_zero 0)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.tr_isCartesianOfDegree K x' j x h) c _ _
theorem res_vanOn_pull {g : Y' ⟶ Y} {m : ℤ} {K' : D Λ Y'} {K : D Λ Y} {φ : DerivedArrowOver g m K' K} (hφ : φ.IsCartesianOfDegree) {T : Set Y}
    (h : VanOn K T) : VanOn K' (g ⁻¹' T) := fun x hx =>
  res_isZero_src (φ := (DerivedArrowOver.cartesianArrow x.x K').comp φ (x.x ≫ g) m) (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ _ _)
    (h (x.map g) hx)
theorem res_bij_supp {g : Y' ⟶ Y} {i : Z ⟶ Y} [IsClosedImmersion i] {s : Z ⟶ Y'} [IsClosedImmersion s]
    (hs : s ≫ g = i) (hr : g ⁻¹' Set.range i ⊆ Set.range s) {Q : D Λ Y} {Q' : D Λ Y'}
    (hQ : VanOn Q (Set.range i)ᶜ) {ψ : DerivedArrowOver g 0 Q' Q} (hψ : ψ.IsCartesianOfDegree) (m : ℤ) (P : D Λ Y) :
    Function.Bijective fun c : DerivedArrowOver (𝟙 Y) m Q P => ψ.comp c g m := by
  have hχ : (DerivedArrowOver.cartesianArrow i Q).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree i Q).isPush_closed hQ
  obtain ⟨ξ, hξ⟩ := (hψ.bij s i hs 0 0 (add_zero 0) ((derivedEtalePullback Λ i).obj Q)).2 (DerivedArrowOver.cartesianArrow i Q)
  simp only at hξ
  have hξc : ξ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hξ ▸ DerivedArrowOver.cart_isCartesianOfDegree i Q) hψ
  have hQ' : VanOn Q' (Set.range s)ᶜ := fun x hx =>
    res_vanOn_pull hψ hQ x (fun hh => hx (hr hh))
  have hξp := hξc.isPush_closed hQ'
  have b1 := hχ.bij (𝟙 Y) i (Category.comp_id i) m m (zero_add m) P
  have b2 := hξp.bij g i hs m m (zero_add m) P
  have e : (fun y : DerivedArrowOver g m Q' P => ξ.comp y i m hs (zero_add m)) ∘ (fun c : DerivedArrowOver (𝟙 Y) m Q P => ψ.comp c g m) =
      fun c => (DerivedArrowOver.cartesianArrow i Q).comp c i m (Category.comp_id i) (zero_add m) := by
    funext c
    simp only [Function.comp]
    rw [← hξ, DerivedArrowOver.comp_assoc ξ ψ c hs (Category.comp_id g) (Category.comp_id i) (add_zero 0) (zero_add m) (zero_add m)]
  exact (Function.Bijective.of_comp_iff' b2 _).1 (e ▸ b1)
theorem res_fib {j : U ⟶ Y} [IsOpenImmersion j] {K L Q : D Λ Y} (hK : Bdd K) {θ₀ : DerivedArrowOver j 0 ((derivedEtalePullback Λ j).obj K) L}
    (h : θ₀.IsPush) (R : Tri Q K L) (hθ : θ₀.comp R.b j 0 = DerivedArrowOver.cartesianArrow j K) : IsZero ((derivedEtalePullback Λ j).obj Q) := by
  have sq : IsPullback (𝟙 U) (𝟙 U) j j := (IsKernelPair.id_of_mono j)
  obtain ⟨φ', hbc⟩ := exists_isBC sq θ₀ (DerivedArrowOver.id _) (DerivedArrowOver.cartesianArrow j L) (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_etale (Λ := Λ) j j φ' θ₀ _ _ hbc ((DerivedArrowOver.cart_isCartesianOfDegree j K).bdd hK) h
  have hc : φ'.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1 hp
  rw [← res_tri_b R j]
  apply res_of_comp_left hc
  rw [← DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.cartesianArrow j L) R.b (ef := 𝟙 U ≫ j) rfl (Category.comp_id j) (by simp) (add_zero 0) (add_zero 0)
    (add_zero 0), hbc.w, DerivedArrowOver.comp_assoc (DerivedArrowOver.id _) θ₀ R.b (fg := j) rfl (Category.comp_id j) (by simp) (add_zero 0)
    (add_zero 0) (add_zero 0), hθ, DerivedArrowOver.id_comp]
  exact DerivedArrowOver.cart_isCartesianOfDegree j K
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem res_excision {g : Y' ⟶ Y} [Etale g] {T : Set Y} (hT : IsClosed T)
    (hg : ∀ x : GPt Y, x.pt ∈ T → ∃! y : Sp x.Ω ⟶ Y', y ≫ g = x.x)
    {P K : D Λ Y} (hP : VanOn P Tᶜ) (hK : Bdd K) {K' : D Λ Y'} {φ : DerivedArrowOver g 0 K' K}
    (hφ : φ.IsCartesianOfDegree) (m : ℤ) (x : DerivedArrowOver g m K' P) : ∃! b : DerivedArrowOver (𝟙 Y) m K P, φ.comp b g m = x := by
  obtain ⟨Z, i, hi, rfl⟩ := res_exists_closed hT
  obtain ⟨s, hs, hsi, hr⟩ := res_exists_section i hg
  let U : Y.Opens := ⟨(Set.range i)ᶜ, hT.isOpen_compl⟩
  have hj : Set.range U.ι = (Set.range i)ᶜ := Scheme.Opens.range_ι U
  obtain ⟨a, ha⟩ := id hK
  have : ((derivedEtalePullback Λ U.ι).obj K).IsGE a := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree U.ι K) a a (add_zero a)
  obtain ⟨L, θ₀, -, hθ₀⟩ := DerivedArrowOver.exists_push U.ι ((derivedEtalePullback Λ U.ι).obj K) a
  obtain ⟨θ, hθ⟩ := (hθ₀ 0 0 (add_zero 0) K).2 (DerivedArrowOver.cartesianArrow U.ι K)
  simp only at hθ
  obtain ⟨Q, R, rfl⟩ := Tri.exists_fiber θ
  have hzQ := res_fib hK hθ₀ R hθ
  have hQ : VanOn Q (Set.range i)ᶜ := fun y hy => by
    obtain ⟨y', hy'⟩ := res_factor_open U.ι y (by rw [hj]; exact hy)
    exact ((derivedEtalePullback Λ y').map_isZero hzQ).of_iso ((derivedPullbackCompIso Λ y' U.ι y.x hy').app Q).symm
  have hjP : IsZero ((derivedEtalePullback Λ U.ι).obj P) := hP.res_isZero U.ι fun w => hj ▸ ⟨w, rfl⟩
  have hA : ∀ (n : ℤ) (y : DerivedArrowOver (𝟙 Y) n L P), y = 0 := fun n y => (hθ₀ n n (zero_add n) P).1 (by
    show θ₀.comp y U.ι n _ _ = θ₀.comp 0 U.ι n _ _
    rw [DerivedArrowOver.comp_zero]; exact res_eq_zero _ hjP)
  obtain ⟨R', A⟩ := Tri.exists_pull R g (DerivedArrowOver.cartesianArrow g Q) φ (DerivedArrowOver.cartesianArrow g L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hB : ∀ (n : ℤ) (y : DerivedArrowOver g n ((derivedEtalePullback Λ g).obj L) P), y = 0 := fun n y => by
    have sq := IsPullback.of_hasPullback U.ι g
    obtain ⟨φ', hbc⟩ := exists_isBC sq θ₀ (DerivedArrowOver.cartesianArrow (pullback.fst U.ι g) _) (DerivedArrowOver.cartesianArrow g L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hp : φ'.IsPush := baseChangeAlong_etale (Λ := Λ) U.ι g φ' θ₀ _ _ hbc ((DerivedArrowOver.cart_isCartesianOfDegree U.ι K).bdd hK) hθ₀
    refine (hp.bij g (pullback.snd U.ι g ≫ g) rfl n n (zero_add n) P).1 ?_
    show φ'.comp y _ n _ _ = φ'.comp 0 _ n _ _
    rw [DerivedArrowOver.comp_zero]
    refine res_eq_zero _ (hP.res_isZero _ fun w => ?_)
    rw [← pullback.condition, ← hj]
    exact ⟨_, rfl⟩
  have hC := res_bij_supp hsi hr hQ (DerivedArrowOver.cart_isCartesianOfDegree g Q) m P
  have key : ∀ c : DerivedArrowOver (𝟙 Y) m Q P, φ.comp (R.a.comp c (𝟙 Y) m) g m = R'.a.comp ((DerivedArrowOver.cartesianArrow g Q).comp c g m) g m := fun c => by
    rw [← DerivedArrowOver.comp_assoc φ R.a c (Category.comp_id g) (Category.id_comp _) (Category.comp_id g) (add_zero 0) (zero_add m)
      (zero_add m), ← A.a, DerivedArrowOver.comp_assoc R'.a (DerivedArrowOver.cartesianArrow g Q) c (Category.id_comp g) (Category.comp_id g)
      (Category.comp_id g) (add_zero 0) (zero_add m) (zero_add m)]
  have inj : ∀ d : DerivedArrowOver (𝟙 Y) m K P, φ.comp d g m = 0 → d = 0 := fun d hd => by
    obtain ⟨c, rfl⟩ := R.ex₂ m P d (hA _ _)
    rw [key] at hd
    obtain ⟨y0, hy0⟩ := R'.ex₁ (m - 1) m (by omega) P _ hd
    rw [hB _ y0, DerivedArrowOver.comp_zero] at hy0
    have : c = 0 := hC.1 (by
      show (DerivedArrowOver.cartesianArrow g Q).comp c g m _ _ = (DerivedArrowOver.cartesianArrow g Q).comp 0 g m _ _
      rw [DerivedArrowOver.comp_zero]; exact hy0.symm)
    rw [this, DerivedArrowOver.comp_zero]
  obtain ⟨y, hy⟩ := R'.ex₂ m P x (hB _ _)
  obtain ⟨c, hc⟩ := hC.2 y
  simp only at hc
  have ex : φ.comp (R.a.comp c (𝟙 Y) m) g m = x := by rw [key, hc, hy]
  refine ⟨_, ex, fun b hb => ?_⟩
  have := inj (b - R.a.comp c (𝟙 Y) m) (by rw [res_comp_sub, hb, ex, sub_self])
  exact sub_eq_zero.1 this
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem exists_res_tri {T : Set Y} (hT : IsClosed T) (K : D Λ Y) : ∃ (J P : D Λ Y) (R : Tri J K P),
    IsSub T R.a ∧ IsRes T R.b ∧ (∀ a, K.IsGE a → J.IsGE a ∧ P.IsGE a) ∧ ∀ b, K.IsLE b → J.IsLE b ∧ P.IsLE b := by
  let U : Y.Opens := ⟨Tᶜ, hT.isOpen_compl⟩
  have hj : Set.range U.ι = Tᶜ := Scheme.Opens.range_ι U
  obtain ⟨J, φ, hφ, -, -⟩ := exists_isExt0 (Λ := Λ) U.ι ((derivedEtalePullback Λ U.ι).obj K)
  obtain ⟨a, ha, -⟩ := DerivedArrowOver.IsExt0.bij hφ (IsPullback.id_horiz U.ι).flip (DerivedArrowOver.cartesianArrow U.ι K) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 (DerivedArrowOver.id _)
  have c0 : ((DerivedArrowOver.cartesianArrow U.ι K).comp a (U.ι ≫ 𝟙 Y) 0 rfl (add_zero 0)).IsCartesianOfDegree := by
    have := ha
    exact ha ▸ DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.id_isCartesianOfDegree _) hφ.1 _ _
  obtain ⟨P, R, rfl⟩ := Tri.exists_cone a
  have hs : IsSub T R.a := ⟨by
    have := hφ.2
    rwa [hj, compl_compl] at this, fun x hx => by
    obtain ⟨x', hx'⟩ := res_factor_open U.ι x (by rw [hj]; exact hx)
    exact isCartesianOfDegree_cart_comp_of_cart_comp x' x.x hx' c0⟩
  have hr := (res_tri_iff R).1 hs
  exact ⟨J, P, R, hs, hr, fun a ha => ⟨res_isSub_isGE hs a, res_isRes_isGE hr a⟩,
    fun b hb => ⟨res_isSub_isLE hs b, res_isRes_isLE hr b⟩⟩
theorem Tri.isSub_iff_isRes {T : Set Y} {J K P : D Λ Y} (R : Tri J K P) : IsSub T R.a ↔ IsRes T R.b := res_tri_iff R
theorem IsRes.isGE {T : Set Y} {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h : IsRes T ρ) (a : ℤ) [K.IsGE a] : P.IsGE a :=
  res_isRes_isGE h a
theorem IsRes.isLE {T : Set Y} {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h : IsRes T ρ) (a : ℤ) [K.IsLE a] : P.IsLE a :=
  res_isRes_isLE h a
theorem IsSub.isGE {T : Set Y} {K J : D Λ Y} {ι : DerivedArrowOver (𝟙 Y) 0 K J} (h : IsSub T ι) (a : ℤ) [K.IsGE a] : J.IsGE a :=
  res_isSub_isGE h a
theorem IsSub.isLE {T : Set Y} {K J : D Λ Y} {ι : DerivedArrowOver (𝟙 Y) 0 K J} (h : IsSub T ι) (a : ℤ) [K.IsLE a] : J.IsLE a :=
  res_isSub_isLE h a
theorem VanOn.pull {g : Y' ⟶ Y} {m : ℤ} {K' : D Λ Y'} {K : D Λ Y} {φ : DerivedArrowOver g m K' K} (hφ : φ.IsCartesianOfDegree) {T : Set Y}
    (h : VanOn K T) : VanOn K' (g ⁻¹' T) := res_vanOn_pull hφ h
theorem DerivedArrowOver.eq_zero_of_van {g : Y' ⟶ Y} {m : ℤ} {P' : D Λ Y'} {J : D Λ Y} (φ : DerivedArrowOver g m P' J) {T' : Set Y'} {T : Set Y}
    (hT' : IsClosed T') (hP : VanOn P' T'ᶜ) (hJ : VanOn J T) (h : T' ⊆ g ⁻¹' T) : φ = 0 := by
  obtain ⟨Z, i, hi, rfl⟩ := res_exists_closed hT'
  have hχ : (DerivedArrowOver.cartesianArrow i P').IsPush := (DerivedArrowOver.cart_isCartesianOfDegree i P').isPush_closed hP
  refine (hχ.bij g (i ≫ g) rfl m m (zero_add m) J).1 ?_
  show (DerivedArrowOver.cartesianArrow i P').comp φ (i ≫ g) m rfl (zero_add m) = (DerivedArrowOver.cartesianArrow i P').comp 0 (i ≫ g) m rfl (zero_add m)
  rw [DerivedArrowOver.comp_zero]
  exact res_eq_zero _ (hJ.res_isZero (i ≫ g) fun z => h ⟨z, rfl⟩)
section lift
variable {g : Y' ⟶ Y} {m : ℤ} {K' : D Λ Y'} {K : D Λ Y} (φ : DerivedArrowOver g m K' K) {T' : Set Y'} {T : Set Y}
theorem IsRes.lift {P' P} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h' : IsRes T' ρ') (h : IsRes T ρ)
    (hT' : IsClosed T') (hs : T' ⊆ g ⁻¹' T) : ∃! ψ : DerivedArrowOver g m P' P, ψ.comp ρ g m = ρ'.comp φ g m := by
  obtain ⟨J, R, rfl⟩ := Tri.exists_fiber ρ
  have hJ : VanOn J T := ((res_tri_iff R).2 h).1
  have hz : ∀ (n : ℤ) (y : DerivedArrowOver g n P' J), y = 0 := fun n y => DerivedArrowOver.eq_zero_of_van y hT' h'.1 hJ hs
  obtain ⟨y, hy⟩ := R.hom_pullback_exact_two g m P' (ρ'.comp φ g m) (hz _ _)
  refine ⟨y, hy, fun y' hy' => ?_⟩
  have hd : (y' - y).comp R.b g m = 0 := by rw [res_sub_comp, hy, hy', sub_self]
  obtain ⟨u, hu⟩ := R.triangle_coexact_third g (m - 1) m (by omega) P' (y' - y) hd
  rw [hz _ u, DerivedArrowOver.zero_comp] at hu
  exact sub_eq_zero.1 hu.symm
theorem IsRes.lift_isCartesianOfDegree {P' P} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h' : IsRes (g ⁻¹' T) ρ')
    (h : IsRes T ρ) (hφ : φ.IsCartesianOfDegree) {ψ : DerivedArrowOver g m P' P} (w : ψ.comp ρ g m = ρ'.comp φ g m) : ψ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
  by_cases hx : x.pt ∈ g ⁻¹' T
  · have c1 : ((DerivedArrowOver.cartesianArrow (x.x ≫ g) P).comp ρ (x.x ≫ g) 0).IsCartesianOfDegree := h.2 (x.map g) hx
    rw [res_comp_iff c1, DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x P') ψ ρ rfl (Category.comp_id g) (Category.comp_id _) (zero_add m)
      (add_zero m) (add_zero m), w, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x P') ρ' φ (Category.comp_id x.x) (Category.id_comp g) rfl
      (add_zero 0) (zero_add m) (zero_add m)]
    exact DerivedArrowOver.IsCartesianOfDegree.comp (h'.2 x hx) hφ _ _
  · exact res_isCartesianOfDegree_of_isZero _ (h'.1 x hx) (h.1 (x.map g) hx)
theorem IsRes.isRes_preimage_of_isCartesianOfDegree {P' P} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h : IsRes T ρ) (hφ : φ.IsCartesianOfDegree)
    {ψ : DerivedArrowOver g m P' P} (hψ : ψ.IsCartesianOfDegree) (w : ψ.comp ρ g m = ρ'.comp φ g m) : IsRes (g ⁻¹' T) ρ' := by
  refine ⟨by have := VanOn.pull hψ h.1; rwa [Set.preimage_compl] at this, fun x hx => ?_⟩
  have c1 : ((DerivedArrowOver.cartesianArrow (x.x ≫ g) P).comp ρ (x.x ≫ g) 0).IsCartesianOfDegree := h.2 (x.map g) hx
  have a1 := (res_comp_iff c1 _).1 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree x.x P') hψ rfl (zero_add m))
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x P') ψ ρ rfl (Category.comp_id g) (Category.comp_id _) (zero_add m)
      (add_zero m) (add_zero m), w, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x P') ρ' φ (Category.comp_id x.x) (Category.id_comp g) rfl
      (add_zero 0) (zero_add m) (zero_add m)] at a1
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ a1 hφ
theorem IsSub.lift {J' J} {ι' : DerivedArrowOver (𝟙 Y') 0 K' J'} {ι : DerivedArrowOver (𝟙 Y) 0 K J} (h' : IsSub T' ι') (h : IsSub T ι)
    (hT' : IsClosed T') (hs : T' ⊆ g ⁻¹' T) : ∃! ψ : DerivedArrowOver g m J' J, ι'.comp ψ g m = φ.comp ι g m := by
  obtain ⟨P', R, rfl⟩ := Tri.exists_cone ι'
  have hP : VanOn P' T'ᶜ := ((res_tri_iff R).1 h').1
  have hz : ∀ (n : ℤ) (y : DerivedArrowOver g n P' J), y = 0 := fun n y => DerivedArrowOver.eq_zero_of_van y hT' hP h.1 hs
  obtain ⟨y, hy⟩ := R.ex₂ m J (φ.comp ι g m) (hz _ _)
  refine ⟨y, hy, fun y' hy' => ?_⟩
  have hd : R.a.comp (y' - y) g m = 0 := by rw [res_comp_sub, hy, hy', sub_self]
  obtain ⟨u, hu⟩ := R.ex₁ (m - 1) m (by omega) J (y' - y) hd
  rw [hz _ u, DerivedArrowOver.comp_zero] at hu
  exact sub_eq_zero.1 hu.symm
theorem IsSub.lift_isCartesianOfDegree {J' J} {ι' : DerivedArrowOver (𝟙 Y') 0 K' J'} {ι : DerivedArrowOver (𝟙 Y) 0 K J} (h' : IsSub (g ⁻¹' T) ι')
    (h : IsSub T ι) (hφ : φ.IsCartesianOfDegree) {ψ : DerivedArrowOver g m J' J} (w : ι'.comp ψ g m = φ.comp ι g m) : ψ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
  by_cases hx : x.pt ∈ g ⁻¹' T
  · exact res_isCartesianOfDegree_of_isZero _ (h'.1 x hx) (h.1 (x.map g) hx)
  · have c2 : ((DerivedArrowOver.cartesianArrow (x.x ≫ g) K).comp ι (x.x ≫ g) 0).IsCartesianOfDegree := h.2 (x.map g) hx
    obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x J').bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
      ((DerivedArrowOver.cartesianArrow x.x K').comp ι' x.x 0)
    simp only at ha
    have hac : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha ▸ h'.2 x hx) (DerivedArrowOver.cart_isCartesianOfDegree x.x J')
    apply res_of_comp_left hac
    rw [← DerivedArrowOver.comp_assoc a (DerivedArrowOver.cartesianArrow x.x J') ψ (Category.id_comp _) rfl (by rfl) (add_zero 0) (zero_add m) (zero_add m), ha,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x K') ι' ψ (Category.comp_id x.x) (Category.id_comp g) rfl (add_zero 0) (zero_add m)
      (zero_add m), w, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x K') φ ι rfl (Category.comp_id g) (Category.comp_id _) (zero_add m)
      (add_zero m) (add_zero m)]
    exact (res_comp_iff c2 _).1 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ _ _)
end lift
theorem isRes_of_push {Z : SmallScheme₂} {i : Z ⟶ Y} [IsClosedImmersion i] {K P : D Λ Y} {K' : D Λ Z} {χ : DerivedArrowOver i 0 K' K}
    {φ : DerivedArrowOver i 0 K' P} (hχ : χ.IsCartesianOfDegree) (hφ : φ.IsPush) {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (w : φ.comp ρ i 0 = χ) :
    IsRes (Set.range i) ρ := by
  refine ⟨hφ.vanOn_closed, fun x hx => ?_⟩
  obtain ⟨x', hx'⟩ := res_factor_closed i x hx
  have hφc := hφ.isCartesianOfDegree_closed
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x P).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x' K').comp φ x.x 0 hx')
  simp only at hβ
  have hα : ((DerivedArrowOver.cartesianArrow x' K').comp φ x.x 0 hx' (add_zero 0)).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree x' K') hφc hx' (add_zero 0)
  have h2 : (β.comp (DerivedArrowOver.cartesianArrow x.x P) x.x 0 (Category.id_comp _) (add_zero 0)).IsCartesianOfDegree := hβ.symm ▸ hα
  have hb : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h2 (DerivedArrowOver.cart_isCartesianOfDegree x.x P)
  apply res_of_comp_left hb
  rw [← DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow x.x P) ρ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0), hβ, DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x' K') φ ρ hx' (Category.comp_id i) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0), w]
  exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree x' K') hχ _ _
theorem IsRes.exists_push {Z : SmallScheme₂} (i : Z ⟶ Y) [IsClosedImmersion i] {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (h : IsRes (Set.range i) ρ) {K' : D Λ Z} {χ : DerivedArrowOver i 0 K' K} (hχ : χ.IsCartesianOfDegree) :
    ∃ φ : DerivedArrowOver i 0 K' P, φ.IsPush ∧ φ.IsCartesianOfDegree ∧ φ.comp ρ i 0 = χ := by
  have c0 : ((DerivedArrowOver.cartesianArrow i P).comp ρ i 0).IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
    have c1 : ((DerivedArrowOver.cartesianArrow (x.x ≫ i) P).comp ρ (x.x ≫ i) 0).IsCartesianOfDegree := h.2 (x.map i) ⟨x.pt, rfl⟩
    rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x _) (DerivedArrowOver.cartesianArrow i P) ρ rfl (Category.comp_id i) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0)]
    exact (res_comp_iff c1 _).1 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _)
  obtain ⟨a, ha⟩ := (c0.bij (𝟙 Z) i (Category.id_comp i) 0 0 (add_zero 0) K').2 χ
  simp only at ha
  have hac : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha ▸ hχ) c0
  have hc : (a.comp (DerivedArrowOver.cartesianArrow i P) i 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp hac (DerivedArrowOver.cart_isCartesianOfDegree i P) _ _
  exact ⟨_, hc.isPush_closed h.1, hc, by
    rw [DerivedArrowOver.comp_assoc a (DerivedArrowOver.cartesianArrow i P) ρ (Category.id_comp i) (Category.comp_id i) (Category.comp_id i) (add_zero 0)
      (add_zero 0) (add_zero 0)]
    exact ha⟩
theorem IsSub.isExt0 {U : SmallScheme₂} (j : U ⟶ Y) [IsOpenImmersion j] {K J : D Λ Y} {ι : DerivedArrowOver (𝟙 Y) 0 K J}
    (h : IsSub (Set.range j)ᶜ ι) {K' : D Λ U} {χ : DerivedArrowOver j 0 K' K} (hχ : χ.IsCartesianOfDegree) :
    (χ.comp ι j 0).IsExt0 := by
  refine ⟨DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_, h.1⟩
  have c1 : ((DerivedArrowOver.cartesianArrow (x.x ≫ j) K).comp ι (x.x ≫ j) 0).IsCartesianOfDegree := h.2 (x.map j) (fun hh => hh ⟨x.pt, rfl⟩)
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x K') χ ι rfl (Category.comp_id j) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0)]
  exact (res_comp_iff c1 _).1 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ _ _)
theorem excision {g : Y' ⟶ Y} [Etale g] {T : Set Y} (hT : IsClosed T)
    (hg : ∀ x : GPt Y, x.pt ∈ T → ∃! y : Sp x.Ω ⟶ Y', y ≫ g = x.x)
    {P K : D Λ Y} (hP : VanOn P Tᶜ) (hK : Bdd K) {P' K' : D Λ Y'} {ψ : DerivedArrowOver g 0 P' P} {φ : DerivedArrowOver g 0 K' K} (hψ : ψ.IsCartesianOfDegree)
    (hφ : φ.IsCartesianOfDegree) (m : ℤ) (b' : DerivedArrowOver (𝟙 Y') m K' P') :
    ∃! b : DerivedArrowOver (𝟙 Y) m K P, φ.comp b g m = b'.comp ψ g m :=
  res_excision hT hg hP hK hφ m _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem isClosed_zer {ι : Type} (t : ι → Γ(Y, ⊤)) : IsClosed (Zer t) := by
  have : Zer t = ⋂ i, ((Y.basicOpen (t i) : Set Y))ᶜ := by ext; simp [Zer]
  rw [this]
  exact isClosed_iInter fun i => (Y.basicOpen (t i)).isOpen.isClosed_compl
theorem isClosed_sectionZeroSet (t : Γ(Y, ⊤)) : IsClosed (SectionZeroSet t) := (Y.basicOpen t).isOpen.isClosed_compl
theorem sectionZeroSet_subset_preimage {g : Y' ⟶ Y} {t : Γ(Y, ⊤)} {t' : Γ(Y', ⊤)} (e : t' = fn g t) : SectionZeroSet t' ⊆ g ⁻¹' SectionZeroSet t := by
  intro y hy hy2
  apply hy
  rw [e, ← Scheme.preimage_basicOpen_top]
  exact hy2
theorem isCartesianOfDegree_of_isZero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) (hK : IsZero K)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : φ.IsCartesianOfDegree := by
  have h2 : IsZero (K⟦n⟧) := (shiftFunctor (D Λ X) n).map_isZero hK
  unfold DerivedArrowOver.IsCartesianOfDegree
  exact ⟨0, hL.eq_of_src _ _, h2.eq_of_src _ _⟩
theorem isCartesianOfDegree_comp_congr {W : SmallScheme₂} {f : W ⟶ X} {g : X ⟶ Y} {a b c : ℤ} {A : D Λ W} {B : D Λ X} {C : D Λ Y} (φ : DerivedArrowOver f a A B)
    (ψ : DerivedArrowOver g b B C) {fg fg' : W ⟶ Y} (e : fg = fg') (h : f ≫ g = fg) (h' : f ≫ g = fg') (hk : a + b = c)
    (H : (φ.comp ψ fg c h hk).IsCartesianOfDegree) : (φ.comp ψ fg' c h' hk).IsCartesianOfDegree := by
  subst e; exact H
theorem isCartesianOfDegree_of_isRes_univ {T : Set Y} (hT : ∀ y, y ∈ T) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (hρ : IsRes T ρ) : ρ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small ρ fun x _ => ?_
  exact isCartesianOfDegree_comp_congr _ _ (by simp) _ _ _ (hρ.2 x (hT _))
theorem exists_inverse_of_isRes_zer (t : Fin 0 → Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (hρ : IsRes (Zer t) ρ) :
    ∃ b : DerivedArrowOver (𝟙 Y) (2 * ((0 : ℕ) : ℤ)) K P, b.comp ρ (𝟙 Y) 0 = DerivedArrowOver.id K ∧ ρ.comp b (𝟙 Y) 0 = DerivedArrowOver.id P := by
  have hc : ρ.IsCartesianOfDegree := isCartesianOfDegree_of_isRes_univ (fun y i => i.elim0) hρ
  obtain ⟨b, hb⟩ := (hc.bij (𝟙 Y) (𝟙 Y) (by simp) (2 * ((0 : ℕ) : ℤ)) 0 (by omega) K).2 (DerivedArrowOver.id K)
  simp only at hb
  refine ⟨b, hb, (hc.bij (𝟙 Y) (𝟙 Y) (by simp) 0 0 (by omega) P).1 ?_⟩
  simp only
  rw [DerivedArrowOver.comp_assoc ρ b ρ (ef := 𝟙 Y) (fg := 𝟙 Y) (efg := 𝟙 Y) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
    (by simp) (by omega) (by omega) (by omega), hb, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
structure zeroSetRestrictionSteps {d : ℕ} (t : Fin (d + 1) → Γ(Y, ⊤)) {K P : D Λ Y} (ρ : DerivedArrowOver (𝟙 Y) 0 P K) where
  P₁ : D Λ Y
  ρ₁ : DerivedArrowOver (𝟙 Y) 0 P₁ K
  ρ₂ : DerivedArrowOver (𝟙 Y) 0 P P₁
  h₁ : IsRes (SectionZeroSet (t 0)) ρ₁
  h₂ : IsRes (Zer (Fin.tail t)) ρ₂
  w : ρ₂.comp ρ₁ (𝟙 Y) 0 = ρ
theorem nonempty_zeroSetRestrictionSteps {d : ℕ} (t : Fin (d + 1) → Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (hρ : IsRes (Zer t) ρ) :
    Nonempty (zeroSetRestrictionSteps t ρ) := by
  obtain ⟨J, P₁, R, -, hr, -, -⟩ := exists_res_tri (isClosed_sectionZeroSet (t 0)) K
  have hsub : Zer t ⊆ SectionZeroSet (t 0) := fun y hy => hy 0
  obtain ⟨ρ₂, hw, -⟩ := IsRes.lift (g := 𝟙 Y) (m := 0) (DerivedArrowOver.id K) hρ hr (isClosed_zer t)
    (by intro y hy; simpa using hsub hy)
  rw [DerivedArrowOver.comp_id] at hw
  have h₂ : IsRes (Zer (Fin.tail t)) ρ₂ := by
    refine ⟨fun x hx => hρ.1 x fun hxt => hx fun i => hxt i.succ, fun x hx => ?_⟩
    by_cases h0 : x.pt ∈ SectionZeroSet (t 0)
    · have hxt : x.pt ∈ Zer t := fun i => Fin.cases h0 (fun i => hx i) i
      obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x P₁).bij (𝟙 _) x.x (by simp) 0 0 (by omega) _).2
        ((DerivedArrowOver.cartesianArrow x.x P).comp ρ₂ x.x 0)
      simp only at hβ
      have h3 : β.comp ((DerivedArrowOver.cartesianArrow x.x P₁).comp R.b x.x 0) x.x 0 = (DerivedArrowOver.cartesianArrow x.x P).comp ρ x.x 0 :=
        calc β.comp ((DerivedArrowOver.cartesianArrow x.x P₁).comp R.b x.x 0) x.x 0
            = (β.comp (DerivedArrowOver.cartesianArrow x.x P₁) x.x 0).comp R.b x.x 0 := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
          _ = ((DerivedArrowOver.cartesianArrow x.x P).comp ρ₂ x.x 0).comp R.b x.x 0 := by rw [hβ]
          _ = (DerivedArrowOver.cartesianArrow x.x P).comp (ρ₂.comp R.b (𝟙 Y) 0) x.x 0 := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
          _ = _ := by rw [hw]
      have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (h3 ▸ hρ.2 x hxt) (hr.2 x h0)
      rw [← hβ]
      exact hβc.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
    · exact isCartesianOfDegree_of_isZero _ (hρ.1 x fun hm => h0 (hm 0)) (hr.1 x h0)
  exact ⟨⟨P₁, R.b, ρ₂, hr, h₂, hw⟩⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
section geo
variable {U T : SmallScheme₂} (j : U ⟶ X) (q : X ⟶ T) (h : U ⟶ T) (hh : j ≫ q = h)
def trδ : U ⟶ pullback h q := pullback.lift (𝟙 U) j (by rw [Category.id_comp, hh])
@[reassoc (attr := simp)] theorem trδ_fst : trδ j q h hh ≫ pullback.fst h q = 𝟙 U := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] theorem trδ_snd : trδ j q h hh ≫ pullback.snd h q = j := pullback.lift_snd _ _ _
instance trOpenPost : MorphismProperty.HasOfPostcompProperty (C := SmallScheme₂) @IsOpenImmersion @Etale := by
  refine MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.2 ?_
  intro X Y f hf
  exact inferInstanceAs <| IsOpenImmersion (pullback.diagonal f)
theorem trδ_open [IsOpenImmersion j] [Etale h] : IsOpenImmersion (trδ j q h hh) :=
  MorphismProperty.of_postcomp (W' := @Etale) @IsOpenImmersion (trδ j q h hh) (pullback.snd h q)
    (inferInstance : Etale (pullback.snd h q)) (by rw [trδ_snd]; infer_instance)
theorem trδ_closed [IsSeparated q] : IsClosedImmersion (trδ j q h hh) := by
  have : IsClosedImmersion (trδ j q h hh ≫ pullback.fst h q) := by rw [trδ_fst]; infer_instance
  exact IsClosedImmersion.of_comp (f := trδ j q h hh) (g := pullback.fst h q)
def trR (ho : IsOpenImmersion (trδ j q h hh)) (hc : IsClosedImmersion (trδ j q h hh)) : (pullback h q).Opens :=
  ⟨(Set.range (trδ j q h hh))ᶜ, (trδ j q h hh).isClosedEmbedding.isClosed_range.isOpen_compl⟩
theorem range_trR_eq_compl (ho hc) : Set.range (trR j q h hh ho hc).ι = (Set.range (trδ j q h hh))ᶜ := by
  rw [Scheme.Opens.range_ι]; rfl
theorem isClosedImmersion_trR (ho hc) : IsClosedImmersion (trR j q h hh ho hc).ι :=
  .of_isPreimmersion _ (by rw [range_trR_eq_compl]; exact (trδ j q h hh).isOpenEmbedding.isOpen_range.isClosed_compl)
theorem tr_pt_sub {Ω : Type} [Field Ω] (z : Sp Ω) : z = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
theorem tr_off_pt [IsOpenImmersion (trδ j q h hh)] {T' : SmallScheme₂} (t : T' ⟶ pullback h q) (x : GPt T')
    (hx : t x.pt ∈ Set.range (trδ j q h hh)) :
    x.x ≫ t ≫ pullback.fst h q ≫ j = x.x ≫ t ≫ pullback.snd h q := by
  have H : Set.range (x.x ≫ t) ⊆ Set.range (trδ j q h hh) := by
    rintro _ ⟨z, rfl⟩
    rw [tr_pt_sub z]; exact hx
  have e := IsOpenImmersion.lift_fac (trδ j q h hh) (x.x ≫ t) H
  calc x.x ≫ t ≫ pullback.fst h q ≫ j = (x.x ≫ t) ≫ pullback.fst h q ≫ j := (Category.assoc _ _ _).symm
    _ = (IsOpenImmersion.lift (trδ j q h hh) (x.x ≫ t) H ≫ trδ j q h hh) ≫ pullback.fst h q ≫ j := by rw [e]
    _ = (IsOpenImmersion.lift (trδ j q h hh) (x.x ≫ t) H ≫ trδ j q h hh) ≫ pullback.snd h q := by
        simp only [Category.assoc, trδ_fst_assoc, trδ_snd, Category.comp_id]
    _ = (x.x ≫ t) ≫ pullback.snd h q := by rw [e]
    _ = _ := Category.assoc _ _ _
theorem tr_on_graph {T' : SmallScheme₂} (t : T' ⟶ pullback h q) (x : GPt T')
    (hx : x.x ≫ t ≫ pullback.fst h q ≫ j = x.x ≫ t ≫ pullback.snd h q) : t x.pt ∈ Set.range (trδ j q h hh) := by
  have e : x.x ≫ t = (x.x ≫ t ≫ pullback.fst h q) ≫ trδ j q h hh := by
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, trδ_snd]; exact hx.symm
  refine ⟨(t ≫ pullback.fst h q) x.pt, ?_⟩
  have e2 := congrArg (fun f : Sp x.Ω ⟶ pullback h q => f (IsLocalRing.closedPoint x.Ω)) e
  simp only at e2
  exact e2.symm
end geo
section dec
variable {Z S R : SmallScheme₂} (δ : X ⟶ Z) [IsOpenImmersion δ] [IsClosedImmersion δ] (r : R ⟶ Z) [IsClosedImmersion r]
theorem tr_dec_inj (hr : Set.range r = (Set.range δ)ᶜ) {g : Z ⟶ S} {n : ℤ} {K : D Λ Z} {M : D Λ S}
    (x : DerivedArrowOver g n K M) (h1 : (DerivedArrowOver.cartesianArrow δ K).comp x (δ ≫ g) n = 0) (h2 : (DerivedArrowOver.cartesianArrow r K).comp x (r ≫ g) n = 0) :
    x = 0 := by
  have hT : IsClosed (Set.range r) := r.isClosedEmbedding.isClosed_range
  obtain ⟨J, P, Rt, hsub, hres, -, -⟩ := exists_res_tri hT K
  obtain ⟨φr, hpush, -, hφr⟩ := hres.exists_push r (DerivedArrowOver.cart_isCartesianOfDegree r K)
  have s1 : Rt.b.comp x g n = 0 := by
    apply (hpush.bij g (r ≫ g) rfl n n (zero_add n) M).1
    simp only
    rw [← DerivedArrowOver.comp_assoc φr Rt.b x (Category.comp_id r) (Category.id_comp g) rfl (add_zero 0) (zero_add n) (zero_add n),
      hφr, h2, DerivedArrowOver.comp_zero]
  obtain ⟨y, rfl⟩ := Rt.ex₂ n M x s1
  rw [hr] at hsub
  have he := hsub.isExt0 δ (DerivedArrowOver.cart_isCartesianOfDegree δ K)
  have hp : ((DerivedArrowOver.cartesianArrow δ K).comp Rt.a δ 0).IsPush := DerivedArrowOver.IsCartesianOfDegree.isPush_closed he.1 he.2
  have : y = 0 := by
    apply (hp.bij g (δ ≫ g) rfl n n (zero_add n) M).1
    simp only
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow δ K) Rt.a y (Category.comp_id δ) (Category.id_comp g) rfl (add_zero 0) (zero_add n)
      (zero_add n), h1, DerivedArrowOver.comp_zero]
  rw [this, DerivedArrowOver.comp_zero]
end dec
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem tr_cancel {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {ef : W ⟶ Y} (hef : e ≫ f = ef) {n m k : ℤ}
    (hk : m + n = k) {J : D Λ W} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) {α β : DerivedArrowOver e m J K}
    (H : α.comp φ ef k hef hk = β.comp φ ef k hef hk) : α = β := (hφ.bij e ef hef m k hk J).1 H
theorem tr_cancelL {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {ef : W ⟶ Y} (hef : e ≫ f = ef) {n m k : ℤ}
    (hk : n + m = k) {J : D Λ W} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver e n J K} (hφ : φ.IsPush) {α β : DerivedArrowOver f m K L}
    (H : φ.comp α ef k hef hk = φ.comp β ef k hef hk) : α = β := (hφ.bij f ef hef m k hk L).1 H
theorem tr_comp_sub {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {ef : W ⟶ Y} (hef : e ≫ f = ef) {n m k : ℤ}
    (hk : n + m = k) {J : D Λ W} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver e n J K) (α β : DerivedArrowOver f m K L) :
    φ.comp (α - β) ef k hef hk = φ.comp α ef k hef hk - φ.comp β ef k hef hk :=
  map_sub (AddMonoidHom.mk' (fun ψ : DerivedArrowOver f m K L => φ.comp ψ ef k hef hk) (fun a b => DerivedArrowOver.comp_add φ a b hef hk)) α β
theorem viaEta_comp_cart {U T : SmallScheme₂} {h : U ⟶ T} {B K' : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) {n : ℤ}
    (ρ : DerivedArrowOver (𝟙 U) n K' ((derivedEtalePullback Λ h).obj L)) :
    DerivedArrowOver.viaEta η (ρ.comp (DerivedArrowOver.cartesianArrow h L) h n) = ρ.comp (DerivedArrowOver.ofD₀ η) (𝟙 U) n := by
  rw [tr_viaEta_eq]
  congr 1
  apply tr_cancel (Category.id_comp h) (add_zero n) (DerivedArrowOver.cart_isCartesianOfDegree h L)
  rw [ofD_hom_comp_cart]
section setting
variable {U T : SmallScheme₂} {j : U ⟶ X} {q : X ⟶ T} {h : U ⟶ T} (hh : j ≫ q = h) {B : D Λ U} {B' : D Λ X} {L : D Λ T}
  {K' : D Λ (pullback h q)} {e : DerivedArrowOver j 0 B B'} {φ : DerivedArrowOver q 0 B' L} {ψ : DerivedArrowOver (pullback.snd h q) 0 K' B'}
  {φ' : DerivedArrowOver (pullback.fst h q) 0 K' ((derivedEtalePullback Λ h).obj L)}
  (hw : φ'.comp (DerivedArrowOver.cartesianArrow h L) (pullback.snd h q ≫ q) 0 pullback.condition = ψ.comp φ (pullback.snd h q ≫ q) 0)
include hw
theorem tr_diag {κ : DerivedArrowOver (trδ j q h hh) 0 B K'} (hκ : κ.comp ψ j 0 (trδ_snd j q h hh) = e) (η : B ⟶ (derivedEtalePullback Λ h).obj L) :
    DerivedArrowOver.viaEta η (e.comp φ h 0 hh) = (κ.comp φ' (𝟙 U) 0 (trδ_fst j q h hh)).comp (DerivedArrowOver.ofD₀ η) (𝟙 U) 0 := by
  rw [← viaEta_comp_cart]
  congr 1
  rw [DerivedArrowOver.comp_assoc κ φ' (DerivedArrowOver.cartesianArrow h L) (trδ_fst j q h hh) pullback.condition (by rw [Category.id_comp])
    (add_zero 0) (add_zero 0) (add_zero 0), hw,
    ← DerivedArrowOver.comp_assoc κ ψ φ (trδ_snd j q h hh) rfl hh (add_zero 0) (add_zero 0) (add_zero 0), hκ]
theorem tr_off {η : B ⟶ (derivedEtalePullback Λ h).obj L} (o : OffDiag j η φ) {T' : SmallScheme₂} (t : T' ⟶ pullback h q)
    (ht : ∀ x : GPt T', t x.pt ∉ Set.range (trδ j q h hh)) :
    ((DerivedArrowOver.cartesianArrow t K').comp φ' (t ≫ pullback.fst h q) 0).comp (DerivedArrowOver.ofD₀ η) (t ≫ pullback.fst h q) 0 = 0 := by
  have w : (t ≫ pullback.fst h q) ≫ h = (t ≫ pullback.snd h q) ≫ q := by
    simp only [Category.assoc, pullback.condition]
  have hx : ∀ x : GPt T', x.x ≫ (t ≫ pullback.fst h q) ≫ j ≠ x.x ≫ (t ≫ pullback.snd h q) := fun x hx =>
    ht x (tr_on_graph j q h hh t x (by simpa only [Category.assoc] using hx))
  have H := o (t ≫ pullback.fst h q) (t ≫ pullback.snd h q) w hx
  have H2 := tr_offExpr η w ((DerivedArrowOver.cartesianArrow (t ≫ pullback.snd h q) B').comp φ ((t ≫ pullback.snd h q) ≫ q) 0)
  rw [H] at H2
  obtain ⟨s, hs⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (t ≫ pullback.snd h q) B').bij (𝟙 T') (t ≫ pullback.snd h q)
    (Category.id_comp _) 0 0 (add_zero 0) _).2 ((DerivedArrowOver.cartesianArrow t K').comp ψ (t ≫ pullback.snd h q) 0)
  simp only at hs
  have e1 : (DerivedArrowOver.cartesianArrow t K').comp φ' (t ≫ pullback.fst h q) 0 =
      s.comp (DerivedArrowOver.mk ((derivedPullbackCompIso Λ (t ≫ pullback.fst h q) h ((t ≫ pullback.snd h q) ≫ q) w).hom.app L ≫
        ((DerivedArrowOver.cartesianArrow (t ≫ pullback.snd h q) B').comp φ ((t ≫ pullback.snd h q) ≫ q) 0).hom)) (t ≫ pullback.fst h q) 0 := by
    apply tr_cancel w (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree h L)
    rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) w w (add_zero 0) (add_zero 0) (add_zero 0), mk_derivedPullbackCompIso_comp_cart,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow t K') φ' (DerivedArrowOver.cartesianArrow h L) rfl pullback.condition (by rw [w]) (add_zero 0) (add_zero 0)
        (add_zero 0), hw,
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow t K') ψ φ rfl rfl (by rw [Category.assoc]) (add_zero 0) (add_zero 0) (add_zero 0), ← hs,
      DerivedArrowOver.comp_assoc s _ φ (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0)]
  rw [e1, DerivedArrowOver.comp_assoc s _ (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0), ← H2]
  exact DerivedArrowOver.comp_zero _ _ _
end setting
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem tr_ofD₀_surj {U : SmallScheme₂} {K L : D Λ U} (θ : DerivedArrowOver (𝟙 U) 0 K L) : ∃ η : L ⟶ K, DerivedArrowOver.ofD₀ η = θ := by
  obtain ⟨s, rfl⟩ := (DerivedArrowOver.ofDEquiv K L 0).surjective θ
  refine ⟨(ShiftedHom.homEquiv 0 rfl).symm s, ?_⟩
  unfold DerivedArrowOver.ofD₀
  have : ShiftedHom.mk₀ (0 : ℤ) rfl ((ShiftedHom.homEquiv 0 rfl).symm s) = s :=
    (ShiftedHom.homEquiv (0 : ℤ) rfl).apply_symm_apply s
  rw [this]; rfl
theorem comp_eq_comp_of_base_eq {W X X' Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {e' : W ⟶ X'} {f' : X' ⟶ Y} {g₁ g₂ : W ⟶ Y}
    (H : g₁ = g₂) {n m n' m' k : ℤ} {J : D Λ W} {K : D Λ X} {K' : D Λ X'} {L : D Λ Y} (α : DerivedArrowOver e n J K)
    (φ : DerivedArrowOver f m K L) (α' : DerivedArrowOver e' n' J K') (φ' : DerivedArrowOver f' m' K' L) (h₁ : e ≫ f = g₁) (h₁' : e' ≫ f' = g₁)
    (hk : n + m = k) (hk' : n' + m' = k) (E : α.comp φ g₁ k h₁ hk = α'.comp φ' g₁ k h₁' hk') :
    α.comp φ g₂ k (h₁.trans H) hk = α'.comp φ' g₂ k (h₁'.trans H) hk' := by
  subst H; exact E
theorem tr_exists_eta {U T : SmallScheme₂} {j : U ⟶ X} [IsOpenImmersion j] {q : X ⟶ T} [IsSeparated q] {h : U ⟶ T} [Etale h]
    (hh : j ≫ q = h) {B : D Λ U} {B' : D Λ X} {L : D Λ T} (hB : Bdd B') {e : DerivedArrowOver j 0 B B'} (he : e.IsCartesianOfDegree)
    {φ : DerivedArrowOver q 0 B' L} (hφ : φ.IsPush) :
    ∃ η : B ⟶ (derivedEtalePullback Λ h).obj L, DerivedArrowOver.viaEta η (e.comp φ h 0) = DerivedArrowOver.id B ∧ OffDiag j η φ := by
  have ho := trδ_open j q h hh
  have hc := trδ_closed j q h hh
  have sqPB : IsPullback (pullback.snd h q) (pullback.fst h q) q h := (IsPullback.of_hasPullback h q).flip
  obtain ⟨φ', hBC⟩ := exists_isBC sqPB φ (DerivedArrowOver.cartesianArrow (pullback.snd h q) B') (DerivedArrowOver.cartesianArrow h L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_etale q h φ' φ _ _ hBC hB hφ
  have hw := hBC.w
  obtain ⟨E, eδ, hpush, -, -⟩ := exists_push_integral (Λ := Λ) (trδ j q h hh) B
  have heδc : eδ.IsCartesianOfDegree := hpush.isCartesianOfDegree_closed
  have hvan : VanOn E (Set.range (trδ j q h hh))ᶜ := hpush.vanOn_closed
  obtain ⟨κ, hκ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.snd h q) B').bij (trδ j q h hh) j (trδ_snd j q h hh) 0 0
    (add_zero 0) B).2 e
  simp only at hκ
  have hκc : κ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hκ ▸ he) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have sq : IsPullback (trδ j q h hh) (𝟙 U) (𝟙 _) (trδ j q h hh) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨a₁, ha₁, -⟩ := DerivedArrowOver.IsExt0.bij ⟨heδc, hvan⟩ sq κ hκc 0 (DerivedArrowOver.id B)
  have ha₁' : κ.comp a₁ (trδ j q h hh) 0 = eδ := by
    have := comp_eq_comp_of_base_eq (Category.comp_id (trδ j q h hh)) _ _ _ _ _ _ _ _ ha₁
    rw [DerivedArrowOver.id_comp] at this
    exact this
  obtain ⟨a₂, ha₂⟩ := (hpush.bij (pullback.fst h q) (𝟙 U) (trδ_fst j q h hh) 0 0 (add_zero 0) B).2 (DerivedArrowOver.id B)
  simp only at ha₂
  obtain ⟨θ, hθ⟩ := (hp.bij (𝟙 U) (pullback.fst h q) (Category.comp_id _) 0 0 (add_zero 0) B).2
    (a₁.comp a₂ (pullback.fst h q) 0)
  simp only at hθ
  obtain ⟨η, hη⟩ := tr_ofD₀_surj θ
  refine ⟨η, ?_, ?_⟩
  · rw [tr_diag hh hw hκ η, hη, DerivedArrowOver.comp_assoc κ φ' θ (trδ_fst j q h hh) (Category.comp_id _) (Category.id_comp _)
      (add_zero 0) (add_zero 0) (add_zero 0), hθ,
      ← DerivedArrowOver.comp_assoc κ a₁ a₂ (Category.comp_id _) (Category.id_comp _) (trδ_fst j q h hh) (add_zero 0) (add_zero 0)
      (add_zero 0), ha₁', ha₂]
  · intro T' a b w hx
    have hg : ∀ x : GPt T', pullback.lift a b w x.pt ∉ Set.range (trδ j q h hh) := by
      intro x hm
      have := tr_off_pt j q h hh (pullback.lift a b w) x hm
      simp only [pullback.lift_fst_assoc, pullback.lift_snd] at this
      exact hx x this
    obtain ⟨ζ, hζ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.snd h q) B').bij (pullback.lift a b w) b (pullback.lift_snd _ _ _) 0 0
      (add_zero 0) _).2 (DerivedArrowOver.cartesianArrow b B')
    simp only at hζ
    have e1 : ζ.comp φ' a 0 (pullback.lift_fst _ _ _) = DerivedArrowOver.mk ((derivedPullbackCompIso Λ a h (b ≫ q) w).hom.app L ≫
        ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom) := by
      apply tr_cancel w (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree h L)
      rw [mk_derivedPullbackCompIso_comp_cart, DerivedArrowOver.comp_assoc ζ φ' (DerivedArrowOver.cartesianArrow h L) (pullback.lift_fst _ _ _) pullback.condition w (add_zero 0)
        (add_zero 0) (add_zero 0), hw,
        ← DerivedArrowOver.comp_assoc ζ _ φ (pullback.lift_snd _ _ _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), hζ]
    have z : ζ.comp a₁ (pullback.lift a b w) 0 = 0 :=
      DerivedArrowOver.eq_zero_of_van _ isClosed_univ (fun x hx => by simp at hx) hvan (fun t _ => by
        obtain ⟨x, hxpt, -⟩ := exists_small t
        rw [← hxpt]; exact hg x)
    have H2 := tr_offExpr η w ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0)
    have : DerivedArrowOver.mk ((derivedEtalePullback Λ a).map η ≫ (derivedPullbackCompIso Λ a h (b ≫ q) w).hom.app L ≫ ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom) =
        (0 : DerivedArrowOver a 0 ((derivedEtalePullback Λ b).obj B') B) := by
      rw [H2, ← e1, hη, DerivedArrowOver.comp_assoc ζ φ' θ (pullback.lift_fst _ _ _) (Category.comp_id _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hθ,
        ← DerivedArrowOver.comp_assoc ζ a₁ a₂ (Category.comp_id _) (Category.id_comp _) (pullback.lift_fst _ _ _) (add_zero 0)
        (add_zero 0) (add_zero 0), z, DerivedArrowOver.zero_comp]
    exact this
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem tr_dec_ext {Z S R U : SmallScheme₂} (δ : U ⟶ Z) [IsOpenImmersion δ] [IsClosedImmersion δ] (r : R ⟶ Z)
    [IsClosedImmersion r] (hr : Set.range r = (Set.range δ)ᶜ) {g : Z ⟶ S} {dg : U ⟶ S} (hd : δ ≫ g = dg) {n : ℤ}
    {K : D Λ Z} {M : D Λ S} {A : D Λ U} {κ : DerivedArrowOver δ 0 A K} (hκ : κ.IsCartesianOfDegree) (x y : DerivedArrowOver g n K M)
    (h1 : κ.comp x dg n hd (zero_add n) = κ.comp y dg n hd (zero_add n))
    (h2 : (DerivedArrowOver.cartesianArrow r K).comp x (r ≫ g) n = (DerivedArrowOver.cartesianArrow r K).comp y (r ≫ g) n) : x = y := by
  subst hd
  obtain ⟨s, rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree δ K).bij (𝟙 U) δ (Category.id_comp δ) 0 0 (add_zero 0) A).2 κ
  have hs : s.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hκ (DerivedArrowOver.cart_isCartesianOfDegree δ K)
  rw [← sub_eq_zero]
  apply tr_dec_inj δ r hr
  · rw [tr_comp_sub, sub_eq_zero]
    rw [DerivedArrowOver.comp_assoc s (DerivedArrowOver.cartesianArrow δ K) x (Category.id_comp δ) rfl rfl (add_zero 0) (zero_add n)
      (zero_add n), DerivedArrowOver.comp_assoc s (DerivedArrowOver.cartesianArrow δ K) y (Category.id_comp δ) rfl rfl (add_zero 0)
      (zero_add n) (zero_add n)] at h1
    exact tr_cancelL (Category.id_comp _) (zero_add n) ((DerivedArrowOver.isPush_iff_isCartesianOfDegree s).2 hs) h1
  · rw [tr_comp_sub, sub_eq_zero]; exact h2
theorem tr_eta_nat {U T : SmallScheme₂} {j : U ⟶ X} [IsOpenImmersion j] {q : X ⟶ T} [IsSeparated q] {h : U ⟶ T} [Etale h]
    (hh : j ≫ q = h) {B₁ B₂ : D Λ U} {B₁' B₂' : D Λ X} {L₁ L₂ : D Λ T} (hB : Bdd B₂') {e₁ : DerivedArrowOver j 0 B₁ B₁'}
    {e₂ : DerivedArrowOver j 0 B₂ B₂'} (he₂ : e₂.IsCartesianOfDegree) {φ₁ : DerivedArrowOver q 0 B₁' L₁} {φ₂ : DerivedArrowOver q 0 B₂' L₂} (hφ₂ : φ₂.IsPush)
    {η₁ : B₁ ⟶ (derivedEtalePullback Λ h).obj L₁} {η₂ : B₂ ⟶ (derivedEtalePullback Λ h).obj L₂}
    (d₁ : DerivedArrowOver.viaEta η₁ (e₁.comp φ₁ h 0) = DerivedArrowOver.id B₁) (d₂ : DerivedArrowOver.viaEta η₂ (e₂.comp φ₂ h 0) = DerivedArrowOver.id B₂)
    (o₁ : OffDiag j η₁ φ₁) (o₂ : OffDiag j η₂ φ₂) {m : ℤ} (v : DerivedArrowOver (𝟙 U) m B₂ B₁) (v' : DerivedArrowOver (𝟙 X) m B₂' B₁')
    (w : DerivedArrowOver (𝟙 T) m L₂ L₁) (hv : e₂.comp v' j m = v.comp e₁ j m) (hw : φ₂.comp w q m = v'.comp φ₁ q m)
    {K : D Λ U} {n : ℤ} (χ : DerivedArrowOver h n K L₂) :
    DerivedArrowOver.viaEta η₁ (χ.comp w h (n + m)) = (DerivedArrowOver.viaEta η₂ χ).comp v (𝟙 U) (n + m) := by
  have := trδ_open j q h hh
  have := trδ_closed j q h hh
  have sqPB : IsPullback (pullback.snd h q) (pullback.fst h q) q h := (IsPullback.of_hasPullback h q).flip
  obtain ⟨φ₂', hBC₂⟩ := exists_isBC sqPB φ₂ (DerivedArrowOver.cartesianArrow (pullback.snd h q) B₂') (DerivedArrowOver.cartesianArrow h L₂) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp₂ : φ₂'.IsPush := baseChangeAlong_etale q h φ₂' φ₂ _ _ hBC₂ hB hφ₂
  obtain ⟨φ₁', hBC₁⟩ := exists_isBC sqPB φ₁ (DerivedArrowOver.cartesianArrow (pullback.snd h q) B₁') (DerivedArrowOver.cartesianArrow h L₁) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hw₂ := hBC₂.w
  have hw₁ := hBC₁.w
  obtain ⟨κ₂, hκ₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.snd h q) B₂').bij (trδ j q h hh) j (trδ_snd j q h hh) 0 0
    (add_zero 0) B₂).2 e₂
  obtain ⟨κ₁, hκ₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.snd h q) B₁').bij (trδ j q h hh) j (trδ_snd j q h hh) 0 0
    (add_zero 0) B₁).2 e₁
  simp only at hκ₁ hκ₂
  have hκ₂c : κ₂.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hκ₂ ▸ he₂) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨w', hw'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree h L₁).bij (𝟙 U) h (Category.id_comp h) m m (add_zero m) _).2
    ((DerivedArrowOver.cartesianArrow h L₂).comp w h m)
  obtain ⟨v'', hv''⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.snd h q) B₁').bij (𝟙 _) (pullback.snd h q) (Category.id_comp _)
    m m (add_zero m) _).2 ((DerivedArrowOver.cartesianArrow (pullback.snd h q) B₂').comp v' (pullback.snd h q) m)
  simp only at hw' hv''
  have D₂ := (tr_diag hh hw₂ hκ₂ η₂).symm.trans d₂
  have D₁ := (tr_diag hh hw₁ hκ₁ η₁).symm.trans d₁
  have C1 : φ₂'.comp w' (pullback.fst h q) m = v''.comp φ₁' (pullback.fst h q) m := by
    apply tr_cancel pullback.condition (add_zero m) (DerivedArrowOver.cart_isCartesianOfDegree h L₁)
    rw [DerivedArrowOver.comp_assoc φ₂' w' (DerivedArrowOver.cartesianArrow h L₁) (Category.comp_id _) (Category.id_comp h) pullback.condition (zero_add m)
        (add_zero m) (add_zero m), hw',
      ← DerivedArrowOver.comp_assoc φ₂' (DerivedArrowOver.cartesianArrow h L₂) w pullback.condition (Category.comp_id h) (Category.comp_id _) (add_zero 0)
        (zero_add m) (zero_add m), hw₂,
      DerivedArrowOver.comp_assoc _ φ₂ w rfl (Category.comp_id q) (Category.comp_id _) (add_zero 0) (zero_add m) (zero_add m), hw,
      ← DerivedArrowOver.comp_assoc _ v' φ₁ (Category.comp_id _) (Category.id_comp q) rfl (zero_add m) (add_zero m) (add_zero m),
      ← hv'', DerivedArrowOver.comp_assoc v'' _ φ₁ (Category.id_comp _) rfl rfl (add_zero m) (add_zero 0) (add_zero m), ← hw₁,
      ← DerivedArrowOver.comp_assoc v'' φ₁' (DerivedArrowOver.cartesianArrow h L₁) (Category.id_comp _) pullback.condition pullback.condition (add_zero m)
        (add_zero 0) (add_zero m)]
  have C2 : κ₂.comp v'' (trδ j q h hh) m = v.comp κ₁ (trδ j q h hh) m := by
    apply tr_cancel (trδ_snd j q h hh) (add_zero m) (DerivedArrowOver.cart_isCartesianOfDegree (pullback.snd h q) B₁')
    rw [DerivedArrowOver.comp_assoc κ₂ v'' _ (Category.comp_id _) (Category.id_comp _) (trδ_snd j q h hh) (zero_add m) (add_zero m)
        (add_zero m), hv'',
      ← DerivedArrowOver.comp_assoc κ₂ _ v' (trδ_snd j q h hh) (Category.comp_id _) (Category.comp_id j) (add_zero 0) (zero_add m)
        (zero_add m), hκ₂, hv,
      DerivedArrowOver.comp_assoc v κ₁ _ (Category.id_comp _) (trδ_snd j q h hh) (trδ_snd j q h hh) (add_zero m) (add_zero 0)
        (add_zero m), hκ₁]
  have ho := trδ_open j q h hh
  have hc := trδ_closed j q h hh
  have := isClosedImmersion_trR j q h hh ho hc
  have hR : ∀ x : GPt (trR j q h hh ho hc).toScheme, (trR j q h hh ho hc).ι x.pt ∉ Set.range (trδ j q h hh) := by
    intro x hx
    have : (trR j q h hh ho hc).ι x.pt ∈ Set.range (trR j q h hh ho hc).ι := ⟨_, rfl⟩
    rw [range_trR_eq_compl] at this
    exact this hx
  have Z₂ := tr_off hh hw₂ o₂ (trR j q h hh ho hc).ι hR
  have Z₁ := tr_off hh hw₁ o₁ (trR j q h hh ho hc).ι hR
  obtain ⟨u, hu⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (trR j q h hh ho hc).ι (derivedEtalePullback Λ (pullback.snd h q) |>.obj B₁')).bij (𝟙 _)
    (trR j q h hh ho hc).ι (Category.id_comp _) m m (add_zero m) _).2
      ((DerivedArrowOver.cartesianArrow (trR j q h hh ho hc).ι _).comp v'' (trR j q h hh ho hc).ι m)
  simp only at hu
  have N : (DerivedArrowOver.ofD₀ η₂).comp v (𝟙 U) m = w'.comp (DerivedArrowOver.ofD₀ η₁) (𝟙 U) m := by
    apply tr_cancelL (Category.comp_id (pullback.fst h q)) (zero_add m) hp₂
    refine tr_dec_ext (trδ j q h hh) (trR j q h hh ho hc).ι (range_trR_eq_compl j q h hh ho hc) (trδ_fst j q h hh) hκ₂c _ _
      ?_ ?_
    · rw [← DerivedArrowOver.comp_assoc κ₂ φ₂' _ (trδ_fst j q h hh) (Category.comp_id _) (Category.id_comp _) (add_zero 0) (zero_add m)
          (zero_add m),
        ← DerivedArrowOver.comp_assoc _ _ v (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (zero_add m)
          (zero_add m), D₂, DerivedArrowOver.id_comp,
        ← DerivedArrowOver.comp_assoc φ₂' w' _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (zero_add m) (add_zero m)
          (add_zero m), C1,
        DerivedArrowOver.comp_assoc v'' φ₁' _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero m) (add_zero 0)
          (add_zero m),
        ← DerivedArrowOver.comp_assoc κ₂ v'' _ (Category.comp_id _) (Category.id_comp _) (trδ_fst j q h hh) (zero_add m) (add_zero m)
          (add_zero m), C2,
        DerivedArrowOver.comp_assoc v κ₁ _ (Category.id_comp _) (trδ_fst j q h hh) (trδ_fst j q h hh) (add_zero m) (add_zero 0)
          (add_zero m),
        ← DerivedArrowOver.comp_assoc κ₁ φ₁' _ (trδ_fst j q h hh) (Category.comp_id _) (Category.id_comp _) (add_zero 0) (add_zero 0)
          (add_zero 0), D₁, DerivedArrowOver.comp_id]
    · rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow _ _) φ₂' _ rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add m)
          (zero_add m),
        ← DerivedArrowOver.comp_assoc _ _ v (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (add_zero 0) (zero_add m)
          (zero_add m), Z₂, DerivedArrowOver.zero_comp,
        ← DerivedArrowOver.comp_assoc φ₂' w' _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (zero_add m) (add_zero m)
          (add_zero m), C1,
        DerivedArrowOver.comp_assoc v'' φ₁' _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero m) (add_zero 0)
          (add_zero m),
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow _ _) v'' _ (Category.comp_id _) (Category.id_comp _) rfl (zero_add m) (add_zero m)
          (add_zero m), ← hu,
        DerivedArrowOver.comp_assoc u (DerivedArrowOver.cartesianArrow _ _) _ (Category.id_comp _) rfl rfl (add_zero m) (add_zero 0) (add_zero m),
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow _ _) φ₁' _ rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
          (add_zero 0), Z₁, DerivedArrowOver.comp_zero]
  have hχ := ofD_hom_comp_cart χ
  have key : χ.comp w h (n + m) = ((DerivedArrowOver.ofD χ.hom).comp w' (𝟙 U) (n + m)).comp (DerivedArrowOver.cartesianArrow h L₁) h (n + m) := by
    conv_lhs => rw [← hχ]
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD χ.hom) (DerivedArrowOver.cartesianArrow h L₂) w (Category.id_comp h) (Category.comp_id h) (Category.comp_id h)
        (add_zero n) (zero_add m) rfl, ← hw',
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD χ.hom) w' (DerivedArrowOver.cartesianArrow h L₁) (Category.id_comp _) (Category.id_comp h) (Category.id_comp h)
        rfl (add_zero m) (add_zero _)]
  rw [key, viaEta_comp_cart, tr_viaEta_eq η₂ χ,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD χ.hom) w' (DerivedArrowOver.ofD₀ η₁) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) rfl
      (add_zero m) (add_zero _), ← N,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD χ.hom) (DerivedArrowOver.ofD₀ η₂) v (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (add_zero n) (zero_add m) rfl]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
section restr
variable {c : X ⟶ Y} {V XV : SmallScheme₂} {v : V ⟶ Y} {v' : XV ⟶ X} {cV : XV ⟶ V} (sq : IsPullback v' cV c v) [Mono v']
  {B : D Λ X} {P : D Λ Y} {φ : DerivedArrowOver c 0 B P} {η : B ⟶ (derivedEtalePullback Λ c).obj P}
  {BV : D Λ XV} {PV : D Λ V} {ψB : DerivedArrowOver v' 0 BV B} (hψB : ψB.IsCartesianOfDegree) {χP : DerivedArrowOver v 0 PV P} {φV : DerivedArrowOver cV 0 BV PV}
  (hw : φV.comp χP (v' ≫ c) 0 sq.w.symm = ψB.comp φ (v' ≫ c) 0)
  {κ : DerivedArrowOver v' 0 ((derivedEtalePullback Λ cV).obj PV) ((derivedEtalePullback Λ c).obj P)}
  (hκ : κ.comp (DerivedArrowOver.cartesianArrow c P) (v' ≫ c) 0 = (DerivedArrowOver.cartesianArrow cV PV).comp χP (v' ≫ c) 0 sq.w.symm)
  {ηr : BV ⟶ (derivedEtalePullback Λ cV).obj PV} (hr : (DerivedArrowOver.ofD₀ ηr).comp ψB v' 0 = κ.comp (DerivedArrowOver.ofD₀ η) v' 0)
include hψB hw hκ hr
omit [Mono v'] in
theorem tr_restr_via (d : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id B) : DerivedArrowOver.viaEta ηr φV = DerivedArrowOver.id BV := by
  have K1 : (DerivedArrowOver.ofD φV.hom).comp κ v' 0 = ψB.comp (DerivedArrowOver.ofD φ.hom) v' 0 := by
    apply tr_cancel rfl (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree c P)
    rw [DerivedArrowOver.comp_assoc _ κ (DerivedArrowOver.cartesianArrow c P) (Category.id_comp v') rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), hκ,
      ← DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow cV PV) χP (Category.id_comp cV) sq.w.symm sq.w.symm (add_zero 0) (add_zero 0)
        (add_zero 0), ofD_hom_comp_cart, hw,
      DerivedArrowOver.comp_assoc ψB _ (DerivedArrowOver.cartesianArrow c P) (Category.comp_id v') (Category.id_comp c) rfl (add_zero 0) (add_zero 0)
        (add_zero 0), ofD_hom_comp_cart]
  rw [tr_viaEta_eq ηr φV]
  apply tr_cancel (Category.id_comp v') (add_zero 0) hψB
  rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_assoc _ _ ψB (Category.id_comp _) (Category.id_comp v') (Category.id_comp v') (add_zero 0)
      (add_zero 0) (add_zero 0), hr,
    ← DerivedArrowOver.comp_assoc _ κ _ (Category.id_comp v') (Category.comp_id v') (Category.comp_id v') (add_zero 0) (add_zero 0)
      (add_zero 0), K1,
    DerivedArrowOver.comp_assoc ψB _ _ (Category.comp_id v') (Category.id_comp _) (Category.comp_id v') (add_zero 0) (add_zero 0)
      (add_zero 0), ← tr_viaEta_eq, d, DerivedArrowOver.comp_id]
theorem tr_restr_off (o : OffDiag (𝟙 X) η φ) : OffDiag (𝟙 XV) ηr φV := by
  intro T' a b w hx
  have w' : (a ≫ v') ≫ c = (b ≫ v') ≫ c := by
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, w, Category.assoc]
  have hx' : ∀ x : GPt T', x.x ≫ (a ≫ v') ≫ 𝟙 X ≠ x.x ≫ (b ≫ v') := by
    intro x hxe
    apply hx x
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc] at hxe
    rw [Category.comp_id]
    exact (cancel_mono v').1 (by simpa only [Category.assoc] using hxe)
  have Hg := o (a ≫ v') (b ≫ v') w' hx'
  have H2' := tr_offExpr η w' ((DerivedArrowOver.cartesianArrow (b ≫ v') B).comp φ ((b ≫ v') ≫ c) 0)
  rw [Hg] at H2'
  have H2 := tr_offExpr ηr w ((DerivedArrowOver.cartesianArrow b BV).comp φV (b ≫ cV) 0)
  obtain ⟨s, hs⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (b ≫ v') B).bij (𝟙 T') (b ≫ v') (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow b BV).comp ψB (b ≫ v') 0)
  simp only at hs
  have hbc : (b ≫ cV) ≫ v = (b ≫ v') ≫ c := by rw [Category.assoc, Category.assoc, sq.w]
  have H2'' : (DerivedArrowOver.mk ((derivedPullbackCompIso Λ (a ≫ v') c ((b ≫ v') ≫ c) w').hom.app P ≫
      ((DerivedArrowOver.cartesianArrow (b ≫ v') B).comp φ ((b ≫ v') ≫ c) 0).hom) : DerivedArrowOver (a ≫ v') 0 _ ((derivedEtalePullback Λ c).obj P)).comp
        (DerivedArrowOver.ofD₀ η) (a ≫ v') 0 = 0 := H2'.symm
  have K2 : (DerivedArrowOver.mk ((derivedPullbackCompIso Λ a cV (b ≫ cV) w).hom.app PV ≫ ((DerivedArrowOver.cartesianArrow b BV).comp φV (b ≫ cV) 0).hom) :
      DerivedArrowOver a 0 _ ((derivedEtalePullback Λ cV).obj PV)).comp κ (a ≫ v') 0 =
      s.comp (DerivedArrowOver.mk ((derivedPullbackCompIso Λ (a ≫ v') c ((b ≫ v') ≫ c) w').hom.app P ≫
        ((DerivedArrowOver.cartesianArrow (b ≫ v') B).comp φ ((b ≫ v') ≫ c) 0).hom)) (a ≫ v') 0 := by
    apply tr_cancel w' (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree c P)
    rw [DerivedArrowOver.comp_assoc _ κ (DerivedArrowOver.cartesianArrow c P) rfl rfl w' (add_zero 0) (add_zero 0) (add_zero 0), hκ,
      ← DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow cV PV) χP w sq.w.symm hbc (add_zero 0) (add_zero 0) (add_zero 0), mk_derivedPullbackCompIso_comp_cart,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow b BV) φV χP rfl sq.w.symm hbc (add_zero 0) (add_zero 0) (add_zero 0), hw,
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow b BV) ψB φ rfl rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), ← hs,
      DerivedArrowOver.comp_assoc s (DerivedArrowOver.cartesianArrow (b ≫ v') B) φ (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.comp_assoc s _ (DerivedArrowOver.cartesianArrow c P) (Category.id_comp _) w' w' (add_zero 0) (add_zero 0) (add_zero 0),
      mk_derivedPullbackCompIso_comp_cart]
  have Z : (DerivedArrowOver.mk ((derivedPullbackCompIso Λ a cV (b ≫ cV) w).hom.app PV ≫ ((DerivedArrowOver.cartesianArrow b BV).comp φV (b ≫ cV) 0).hom) :
      DerivedArrowOver a 0 _ ((derivedEtalePullback Λ cV).obj PV)).comp (DerivedArrowOver.ofD₀ ηr) a 0 = 0 := by
    apply tr_cancel (rfl : a ≫ v' = a ≫ v') (add_zero 0) hψB
    rw [DerivedArrowOver.zero_comp, DerivedArrowOver.comp_assoc _ (DerivedArrowOver.ofD₀ ηr) ψB (Category.comp_id a) (Category.id_comp v') rfl (add_zero 0)
        (add_zero 0) (add_zero 0), hr,
      ← DerivedArrowOver.comp_assoc _ κ (DerivedArrowOver.ofD₀ η) rfl (Category.comp_id v') (Category.comp_id _) (add_zero 0) (add_zero 0)
        (add_zero 0), K2,
      DerivedArrowOver.comp_assoc s _ (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
        (add_zero 0) (add_zero 0), H2'', DerivedArrowOver.comp_zero]
  have : DerivedArrowOver.mk ((derivedEtalePullback Λ a).map ηr ≫ (derivedPullbackCompIso Λ a cV (b ≫ cV) w).hom.app PV ≫
      ((DerivedArrowOver.cartesianArrow b BV).comp φV (b ≫ cV) 0).hom) = (0 : DerivedArrowOver a 0 ((derivedEtalePullback Λ b).obj BV) BV) := H2.trans Z
  exact this
end restr
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
section test
variable {c : X ⟶ Y} {V XV : SmallScheme₂} {v : V ⟶ Y} {v' : XV ⟶ X} {cV : XV ⟶ V} (sq : IsPullback v' cV c v)
  {B : D Λ X} {P : D Λ Y} {φ : DerivedArrowOver c 0 B P} {η : B ⟶ (derivedEtalePullback Λ c).obj P}
  {BV : D Λ XV} {PV : D Λ V} {ψB : DerivedArrowOver v' 0 BV B} (hψB : ψB.IsCartesianOfDegree) {χP : DerivedArrowOver v 0 PV P} (hχP : χP.IsCartesianOfDegree)
  {κ : DerivedArrowOver v' 0 ((derivedEtalePullback Λ cV).obj PV) ((derivedEtalePullback Λ c).obj P)}
  (hκ : κ.comp (DerivedArrowOver.cartesianArrow c P) (v' ≫ c) 0 = (DerivedArrowOver.cartesianArrow cV PV).comp χP (v' ≫ c) 0 sq.w.symm)
  {ηr : BV ⟶ (derivedEtalePullback Λ cV).obj PV} (hr : (DerivedArrowOver.ofD₀ ηr).comp ψB v' 0 = κ.comp (DerivedArrowOver.ofD₀ η) v' 0)
  {N : D Λ V} {Nv : D Λ Y} {πN : DerivedArrowOver v 0 N Nv} {NX : D Λ X} {πN' : DerivedArrowOver v' 0 ((derivedEtalePullback Λ cV).obj N) NX}
  {χN : DerivedArrowOver c 0 NX Nv} (hχN : χN.IsCartesianOfDegree)
  (hwN : πN'.comp χN (cV ≫ v) 0 sq.w = (DerivedArrowOver.cartesianArrow cV N).comp πN (cV ≫ v) 0)
include hκ hr hwN
theorem tr_key (z : DerivedArrowOver (𝟙 Y) 0 Nv P) (y : DerivedArrowOver (𝟙 V) 0 N PV) (hy : y.comp χP v 0 = πN.comp z v 0) :
    (DerivedArrowOver.viaEta ηr ((DerivedArrowOver.cartesianArrow cV N).comp y cV 0)).comp ψB v' 0 = πN'.comp (DerivedArrowOver.viaEta η (χN.comp z c 0)) v' 0 := by
  obtain ⟨yh, hyh⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree cV PV).bij (𝟙 XV) cV (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow cV N).comp y cV 0)
  obtain ⟨zh, hzh⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree c P).bij (𝟙 X) c (Category.id_comp _) 0 0 (add_zero 0) _).2 (χN.comp z c 0)
  simp only at hyh hzh
  rw [← hyh, ← hzh, viaEta_comp_cart, viaEta_comp_cart,
    DerivedArrowOver.comp_assoc yh _ ψB (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
      (add_zero 0), hr,
    ← DerivedArrowOver.comp_assoc yh κ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0),
    ← DerivedArrowOver.comp_assoc πN' zh _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0)]
  congr 1
  apply tr_cancel sq.w (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree c P)
  rw [DerivedArrowOver.comp_assoc yh κ (DerivedArrowOver.cartesianArrow c P) (Category.id_comp _) rfl sq.w (add_zero 0) (add_zero 0) (add_zero 0), hκ,
    ← DerivedArrowOver.comp_assoc yh (DerivedArrowOver.cartesianArrow cV PV) χP (Category.id_comp _) sq.w.symm rfl (add_zero 0) (add_zero 0) (add_zero 0),
    hyh, DerivedArrowOver.comp_assoc _ y χP (Category.comp_id _) (Category.id_comp _) rfl (add_zero 0) (add_zero 0) (add_zero 0), hy,
    ← DerivedArrowOver.comp_assoc _ πN z rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.comp_assoc πN' zh (DerivedArrowOver.cartesianArrow c P) (Category.comp_id _) (Category.id_comp _) sq.w (add_zero 0) (add_zero 0)
      (add_zero 0), hzh,
    ← DerivedArrowOver.comp_assoc πN' χN z sq.w (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    hwN]
include hψB hχP in
theorem tr_F_bij (hηr : IsEtaleShriek ηr) (hπN : πN.IsPush) (hπN' : πN'.IsPush) :
    Function.Bijective fun z : DerivedArrowOver (𝟙 Y) 0 Nv P => DerivedArrowOver.viaEta η (χN.comp z c 0) := by
  have hH := bijective_viaEta_comp hηr (DerivedArrowOver.cart_isCartesianOfDegree cV N) 0
  constructor
  · intro z₁ z₂ he
    obtain ⟨y₁, hy₁⟩ := (hχP.bij (𝟙 V) v (Category.id_comp _) 0 0 (add_zero 0) N).2 (πN.comp z₁ v 0)
    obtain ⟨y₂, hy₂⟩ := (hχP.bij (𝟙 V) v (Category.id_comp _) 0 0 (add_zero 0) N).2 (πN.comp z₂ v 0)
    simp only at hy₁ hy₂ he
    have k₁ := tr_key sq hκ hr hwN z₁ y₁ hy₁
    have k₂ := tr_key sq hκ hr hwN z₂ y₂ hy₂
    have e1 := tr_cancel (Category.id_comp v') (add_zero 0) hψB (k₁.trans (he ▸ k₂.symm))
    have e2 : y₁ = y₂ := hH.1 e1
    apply tr_cancelL (Category.comp_id v) (add_zero 0) hπN
    rw [← hy₁, ← hy₂, e2]
  · intro t
    obtain ⟨tV, htV⟩ := (hψB.bij (𝟙 XV) v' (Category.id_comp _) 0 0 (add_zero 0) _).2 (πN'.comp t v' 0)
    obtain ⟨y, hy⟩ := hH.2 tV
    obtain ⟨z, hz⟩ := (hπN.bij (𝟙 Y) v (Category.comp_id v) 0 0 (add_zero 0) P).2 (y.comp χP v 0)
    simp only at htV hy hz
    refine ⟨z, ?_⟩
    apply tr_cancelL (Category.comp_id v') (add_zero 0) hπN'
    rw [← tr_key sq hκ hr hwN z y hz.symm, hy, htV]
end test
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
section cmp
variable {c : X ⟶ Y} {B : D Λ X} {P L : D Λ Y} {η : B ⟶ (derivedEtalePullback Λ c).obj P} {η₀ : B ⟶ (derivedEtalePullback Λ c).obj L}
  {θ'' : DerivedArrowOver (𝟙 Y) 0 P L} (hθ : DerivedArrowOver.viaEta η₀ ((DerivedArrowOver.cartesianArrow c P).comp θ'' c 0) = DerivedArrowOver.ofD₀ η)
include hθ
theorem tr_G {n : ℤ} {M : D Λ Y} {MX : D Λ X} (χ : DerivedArrowOver c 0 MX M) (z : DerivedArrowOver (𝟙 Y) n M P) :
    DerivedArrowOver.viaEta η (χ.comp z c n) = DerivedArrowOver.viaEta η₀ (χ.comp (z.comp θ'' (𝟙 Y) n) c n) := by
  obtain ⟨zh, hzh⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree c P).bij (𝟙 X) c (Category.id_comp c) n n (add_zero n) MX).2 (χ.comp z c n)
  simp only at hzh
  rw [← DerivedArrowOver.comp_assoc χ z θ'' (Category.comp_id c) (Category.id_comp _) (Category.comp_id c) (zero_add n) (add_zero n)
      (add_zero n), ← hzh, viaEta_comp_cart,
    DerivedArrowOver.comp_assoc zh (DerivedArrowOver.cartesianArrow c P) θ'' (Category.id_comp c) (Category.comp_id c) (Category.comp_id c) (add_zero n)
      (add_zero 0) (add_zero n), tr_viaEta_comp η₀ zh _ (add_zero n), hθ]
theorem isEtaleShriek_of_isCartesianOfDegree (hη₀ : IsEtaleShriek η₀) (hθc : θ''.IsCartesianOfDegree) : IsEtaleShriek η := by
  rw [isEtaleShriek_iff_bijective_viaEta]
  intro n M
  have e : (fun a : DerivedArrowOver (𝟙 Y) n M P => DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow c M).comp a c n)) =
      (fun a' => DerivedArrowOver.viaEta η₀ ((DerivedArrowOver.cartesianArrow c M).comp a' c n)) ∘ (fun a => a.comp θ'' (𝟙 Y) n) :=
    funext fun a => tr_G hθ (DerivedArrowOver.cartesianArrow c M) a
  rw [e]
  exact ((isEtaleShriek_iff_bijective_viaEta η₀).1 hη₀ n M).comp (hθc.bij (𝟙 Y) (𝟙 Y) (Category.id_comp _) n n (add_zero n) M)
theorem tr_c2 (hη₀ : IsEtaleShriek η₀) {Nv : D Λ Y} {NX : D Λ X} {χN : DerivedArrowOver c 0 NX Nv} (hχN : χN.IsCartesianOfDegree)
    (hF : Function.Bijective fun z : DerivedArrowOver (𝟙 Y) 0 Nv P => DerivedArrowOver.viaEta η (χN.comp z c 0)) :
    Function.Bijective fun z : DerivedArrowOver (𝟙 Y) 0 Nv P => z.comp θ'' (𝟙 Y) 0 := by
  have hA := bijective_viaEta_comp hη₀ hχN 0
  have e : (fun z : DerivedArrowOver (𝟙 Y) 0 Nv P => DerivedArrowOver.viaEta η (χN.comp z c 0)) =
      (fun a => DerivedArrowOver.viaEta η₀ (χN.comp a c 0)) ∘ (fun z => z.comp θ'' (𝟙 Y) 0) :=
    funext fun z => tr_G hθ χN z
  rw [e] at hF
  refine ⟨fun x y h => hF.1 (by simp only [Function.comp_apply] at h ⊢; rw [h]), fun t => ?_⟩
  obtain ⟨x, hx⟩ := hF.2 (DerivedArrowOver.viaEta η₀ (χN.comp t c 0))
  exact ⟨x, hA.1 hx⟩
end cmp
theorem tr_c3 {V : SmallScheme₂} {v : V ⟶ Y} {P L Nv : D Λ Y} {θ'' : DerivedArrowOver (𝟙 Y) 0 P L} {PV LV N : D Λ V}
    {χP : DerivedArrowOver v 0 PV P} (hχP : χP.IsCartesianOfDegree) {χL : DerivedArrowOver v 0 LV L} (hχL : χL.IsCartesianOfDegree) {θV : DerivedArrowOver (𝟙 V) 0 PV LV}
    (hθV : θV.comp χL v 0 = χP.comp θ'' v 0) {πN : DerivedArrowOver v 0 N Nv} (hπN : πN.IsPush)
    (hg : Function.Bijective fun z : DerivedArrowOver (𝟙 Y) 0 Nv P => z.comp θ'' (𝟙 Y) 0) :
    Function.Bijective fun y : DerivedArrowOver (𝟙 V) 0 N PV => y.comp θV (𝟙 V) 0 := by
  have rel : ∀ (z : DerivedArrowOver (𝟙 Y) 0 Nv P) (y : DerivedArrowOver (𝟙 V) 0 N PV), y.comp χP v 0 = πN.comp z v 0 → (y.comp θV (𝟙 V) 0).comp χL v 0 = πN.comp (z.comp θ'' (𝟙 Y) 0) v 0 := by
    intro z y H
    rw [DerivedArrowOver.comp_assoc y θV χL (Category.id_comp _) (Category.id_comp v) (Category.id_comp v) (add_zero 0) (add_zero 0)
        (add_zero 0), hθV,
      ← DerivedArrowOver.comp_assoc y χP θ'' (Category.id_comp v) (Category.comp_id v) (Category.comp_id v) (add_zero 0) (add_zero 0)
        (add_zero 0), H,
      DerivedArrowOver.comp_assoc πN z θ'' (Category.comp_id v) (Category.id_comp _) (Category.comp_id v) (add_zero 0) (add_zero 0)
        (add_zero 0)]
  constructor
  · intro y₁ y₂ he
    obtain ⟨z₁, hz₁⟩ := (hπN.bij (𝟙 Y) v (Category.comp_id v) 0 0 (add_zero 0) P).2 (y₁.comp χP v 0)
    obtain ⟨z₂, hz₂⟩ := (hπN.bij (𝟙 Y) v (Category.comp_id v) 0 0 (add_zero 0) P).2 (y₂.comp χP v 0)
    simp only at hz₁ hz₂ he
    have r₁ := rel z₁ y₁ hz₁.symm
    have r₂ := rel z₂ y₂ hz₂.symm
    rw [he] at r₁
    have e1 := tr_cancelL (Category.comp_id v) (add_zero 0) hπN (r₁.symm.trans r₂)
    have e2 := hg.1 e1
    apply tr_cancel (Category.id_comp v) (add_zero 0) hχP
    rw [← hz₁, ← hz₂, e2]
  · intro u
    obtain ⟨z', hz'⟩ := (hπN.bij (𝟙 Y) v (Category.comp_id v) 0 0 (add_zero 0) L).2 (u.comp χL v 0)
    obtain ⟨z, hz⟩ := hg.2 z'
    obtain ⟨y, hy⟩ := (hχP.bij (𝟙 V) v (Category.id_comp v) 0 0 (add_zero 0) N).2 (πN.comp z v 0)
    simp only at hz' hz hy
    exact ⟨y, tr_cancel (Category.id_comp v) (add_zero 0) hχL (by rw [rel z y hy, hz, hz'])⟩
theorem tr_c4 {V : SmallScheme₂} {PV LV : D Λ V} {θV : DerivedArrowOver (𝟙 V) 0 PV LV}
    (hL : Function.Bijective fun y : DerivedArrowOver (𝟙 V) 0 LV PV => y.comp θV (𝟙 V) 0)
    (hP : Function.Bijective fun y : DerivedArrowOver (𝟙 V) 0 PV PV => y.comp θV (𝟙 V) 0) : θV.IsCartesianOfDegree := by
  obtain ⟨σ, hσ⟩ := hL.2 (DerivedArrowOver.id LV)
  simp only at hσ
  have h2 : θV.comp σ (𝟙 V) 0 = DerivedArrowOver.id PV := hP.1 (by
    simp only
    rw [DerivedArrowOver.comp_assoc θV σ θV (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
      (add_zero 0), hσ, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp])
  apply DerivedArrowOver.isCartesianOfDegree_of_bij
  intro m k hk J
  refine Function.bijective_iff_has_inverse.2 ⟨fun β => β.comp σ (𝟙 V) m (Category.id_comp _) (by omega), ?_, ?_⟩
  · intro α
    simp only
    rw [DerivedArrowOver.comp_assoc α θV σ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) hk (add_zero 0) (by omega),
      h2, DerivedArrowOver.comp_id]
  · intro β
    simp only
    rw [DerivedArrowOver.comp_assoc β σ θV (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (add_zero 0) (by omega),
      hσ]
    subst hk
    exact DerivedArrowOver.comp_id β
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem comp_act_eq_fintype_card_smul {T : SmallScheme₂} {S : Type} [Fintype S] [DecidableEq S] {M Q : D Λ T} {A : S → D Λ T}
    (pr : ∀ s, DerivedArrowOver (𝟙 T) 0 (A s) Q) (e : ∀ s, DerivedArrowOver (𝟙 T) 0 Q (A s)) (ι : ∀ s, DerivedArrowOver (𝟙 T) 0 (A s) M)
    (a : DerivedArrowOver (𝟙 T) 0 Q M) (τ : DerivedArrowOver (𝟙 T) 0 M Q) (n : ℤ)
    (inj : ∀ v v' : EtaleHypercohomology Q n, (∀ s, (pr s).act v n = (pr s).act v' n) → v = v')
    (h1 : ∀ s, (pr s).comp (e s) (𝟙 T) 0 = DerivedArrowOver.id (A s))
    (h0 : ∀ s s', s ≠ s' → (pr s').comp (e s) (𝟙 T) 0 = 0)
    (h2 : ∀ s, (pr s).comp a (𝟙 T) 0 = ι s)
    (h3 : ∀ s, (τ.comp (e s) (𝟙 T) 0).comp (ι s) (𝟙 T) 0 = DerivedArrowOver.id M) (w : EtaleHypercohomology M n) :
    (τ.comp a (𝟙 T) 0).act w n = Fintype.card S • w := by
  have ii : 𝟙 T ≫ 𝟙 T = 𝟙 T := Category.id_comp _
  have hv : a.act w n = ∑ s, (e s).act ((ι s).act w n) n := by
    apply inj
    intro s'
    have : (pr s').act (∑ s, (e s).act ((ι s).act w n) n) n =
        ∑ s, (pr s').act ((e s).act ((ι s).act w n) n) n :=
      map_sum ((pr s').actLinearMap n n (zero_add n)) _ _
    rw [this, DerivedArrowOver.act_act (pr s') a w ii (zero_add n) (zero_add n) (add_zero 0), h2]
    rw [Finset.sum_eq_single s']
    · rw [DerivedArrowOver.act_act (pr s') (e s') _ ii (zero_add n) (zero_add n) (add_zero 0), h1,
        DerivedArrowOver.act_id_map (DerivedArrowOver.id _) _ (zero_add n), DerivedArrowOver.id_comp]
    · intro s _ hs
      rw [DerivedArrowOver.act_act (pr s') (e s) _ ii (zero_add n) (zero_add n) (add_zero 0), h0 s s' hs,
        DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.zero_comp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← DerivedArrowOver.act_act τ a w ii (zero_add n) (zero_add n) (add_zero 0), hv]
  have : τ.act (∑ s, (e s).act ((ι s).act w n) n) n = ∑ s, τ.act ((e s).act ((ι s).act w n) n) n :=
    map_sum (τ.actLinearMap n n (zero_add n)) _ _
  rw [this]
  have : ∀ s, τ.act ((e s).act ((ι s).act w n) n) n = w := by
    intro s
    rw [DerivedArrowOver.act_act τ (e s) _ ii (zero_add n) (zero_add n) (add_zero 0),
      DerivedArrowOver.act_act _ (ι s) w ii (zero_add n) (zero_add n) (add_zero 0), h3,
      DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.id_comp]
  simp only [this, Finset.sum_const, Finset.card_univ]
variable {U T W : SmallScheme₂}
theorem comp_unit_eq_of_diagonal {h : U ⟶ T} {B : D Λ U} {L : D Λ T} {η : B ⟶ (derivedEtalePullback Λ h).obj L} {ζ : DerivedArrowOver h 0 B L}
    (hζ : DerivedArrowOver.viaEta η ζ = DerivedArrowOver.id B) {e : W ⟶ U} {eh : W ⟶ T} (he : e ≫ h = eh) {J : D Λ W} (u : DerivedArrowOver e 0 J B)
    (z : DerivedArrowOver e 0 J ((derivedEtalePullback Λ h).obj L)) (hz : z.comp (DerivedArrowOver.cartesianArrow h L) eh 0 he = u.comp ζ eh 0 he) :
    z.comp (DerivedArrowOver.ofD₀ η) e 0 (Category.comp_id e) = u := by
  have z1 : z = u.comp (DerivedArrowOver.ofD ζ.hom) e 0 (Category.comp_id e) := by
    apply tr_cancel he (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree h L)
    rw [hz, DerivedArrowOver.comp_assoc u (DerivedArrowOver.ofD ζ.hom) (DerivedArrowOver.cartesianArrow h L) (Category.comp_id e) (Category.id_comp h) he (add_zero 0)
      (add_zero 0) (add_zero 0), ofD_hom_comp_cart]
  rw [tr_viaEta_eq] at hζ
  rw [z1, DerivedArrowOver.comp_assoc u (DerivedArrowOver.ofD ζ.hom) (DerivedArrowOver.ofD₀ η) (Category.comp_id e) (Category.id_comp _) (Category.comp_id e)
    (add_zero 0) (add_zero 0) (add_zero 0), hζ, DerivedArrowOver.comp_id]
theorem comp_unit_eq_zero_of_offDiagonal {q : X ⟶ Y} {B : D Λ X} {L : D Λ Y} {η : B ⟶ (derivedEtalePullback Λ q).obj L} {φ : DerivedArrowOver q 0 B L}
    (o : OffDiag (𝟙 X) η φ) {x₁ x₂ : W ⟶ X} {y : W ⟶ Y} (h₁ : x₁ ≫ q = y) (h₂ : x₂ ≫ q = y)
    (hx : ∀ t : GPt W, t.x ≫ x₁ ≠ t.x ≫ x₂) {J : D Λ W} (u : DerivedArrowOver x₂ 0 J B)
    (z : DerivedArrowOver x₁ 0 J ((derivedEtalePullback Λ q).obj L)) (hz : z.comp (DerivedArrowOver.cartesianArrow q L) y 0 h₁ = u.comp φ y 0 h₂) :
    z.comp (DerivedArrowOver.ofD₀ η) x₁ 0 (Category.comp_id _) = 0 := by
  subst h₂
  have H := o x₁ x₂ h₁ (fun t => by simpa only [Category.comp_id] using hx t)
  have H2 := tr_offExpr η h₁ ((DerivedArrowOver.cartesianArrow x₂ B).comp φ (x₂ ≫ q) 0)
  rw [H] at H2
  obtain ⟨t, ht⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x₂ B).bij (𝟙 W) x₂ (Category.id_comp _) 0 0 (add_zero 0) J).2 u
  simp only at ht
  have e1 : z = t.comp (DerivedArrowOver.mk ((derivedPullbackCompIso Λ x₁ q (x₂ ≫ q) h₁).hom.app L ≫
      ((DerivedArrowOver.cartesianArrow x₂ B).comp φ (x₂ ≫ q) 0).hom)) x₁ 0 (Category.id_comp _) := by
    apply tr_cancel h₁ (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree q L)
    rw [DerivedArrowOver.comp_assoc t _ _ (Category.id_comp _) h₁ h₁ (add_zero 0) (add_zero 0) (add_zero 0), mk_derivedPullbackCompIso_comp_cart, hz,
      ← DerivedArrowOver.comp_assoc t (DerivedArrowOver.cartesianArrow x₂ B) φ (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), ht]
  rw [e1, DerivedArrowOver.comp_assoc t _ (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0), ← H2]
  exact DerivedArrowOver.comp_zero _ _ _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem eq_of_geometricPoint_comp_eq {Ω : Type} [Field Ω] [IsAlgClosed Ω] {c : X ⟶ Y} [IsSeparated c] [Etale c] {x₁ x₂ : Sp Ω ⟶ X}
    (w : x₁ ≫ c = x₂ ≫ c) (t : GPt (Sp Ω)) (h : t.x ≫ x₁ = t.x ≫ x₂) : x₁ = x₂ := by
  have hh : 𝟙 X ≫ c = c := Category.id_comp c
  have := trδ_open (𝟙 X) c c hh
  have f₁ : pullback.lift x₁ x₂ w ≫ pullback.fst c c = x₁ := pullback.lift_fst _ _ _
  have f₂ : pullback.lift x₁ x₂ w ≫ pullback.snd c c = x₂ := pullback.lift_snd _ _ _
  have g := tr_on_graph (𝟙 X) c c hh (pullback.lift x₁ x₂ w) t (by
    rw [Category.comp_id, f₁, f₂]; exact h)
  have e : t.pt = (⟨Ω, 𝟙 _⟩ : GPt (Sp Ω)).pt := (tr_pt_sub _).trans (tr_pt_sub _).symm
  rw [e] at g
  have g2 := tr_off_pt (𝟙 X) c c hh (pullback.lift x₁ x₂ w) ⟨Ω, 𝟙 _⟩ g
  simp only [Category.comp_id, Category.id_comp] at g2
  rw [f₁, f₂] at g2
  exact g2
section sheet
variable {T : SmallScheme₂} {c : X ⟶ Y} {y : T ⟶ Y} {B : D Λ X} {L : D Λ Y} {η : B ⟶ (derivedEtalePullback Λ c).obj L} {x : T ⟶ X}
  {A C : D Λ T} {ρ : DerivedArrowOver x 0 A B} {e : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ y).obj L) A}
theorem comp_eq_comp_tr_comp_unit (hx : x ≫ c = y)
    (he : e.comp ρ x 0 (Category.id_comp x) =
      (DerivedArrowOver.tr L x c y hx).comp (DerivedArrowOver.ofD₀ η) x 0 (Category.comp_id x)) (v : DerivedArrowOver (𝟙 T) 0 C ((derivedEtalePullback Λ y).obj L)) :
    (v.comp e (𝟙 T) 0 (Category.id_comp _)).comp ρ x 0 (Category.id_comp x) =
      (v.comp (DerivedArrowOver.tr L x c y hx) x 0 (Category.id_comp x)).comp (DerivedArrowOver.ofD₀ η) x 0 (Category.comp_id x) := by
  rw [DerivedArrowOver.comp_assoc v e ρ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
    (add_zero 0), he, ← DerivedArrowOver.comp_assoc v (DerivedArrowOver.tr L x c y hx) (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _)
    (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
theorem comp_tr_comp_cart (hx : x ≫ c = y) (v : DerivedArrowOver (𝟙 T) 0 C ((derivedEtalePullback Λ y).obj L)) :
    (v.comp (DerivedArrowOver.tr L x c y hx) x 0 (Category.id_comp x)).comp (DerivedArrowOver.cartesianArrow c L) y 0 hx =
      v.comp (DerivedArrowOver.cartesianArrow y L) y 0 (Category.id_comp y) := by
  rw [DerivedArrowOver.comp_assoc v (DerivedArrowOver.tr L x c y hx) (DerivedArrowOver.cartesianArrow c L) (Category.id_comp _) hx hx (add_zero 0) (add_zero 0)
    (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart]
theorem comp_eq_id_of_comp_cart_eq {ζ : DerivedArrowOver c 0 B L} (hζ : DerivedArrowOver.viaEta η ζ = DerivedArrowOver.id B) (hx : x ≫ c = y)
    (he : e.comp ρ x 0 (Category.id_comp x) =
      (DerivedArrowOver.tr L x c y hx).comp (DerivedArrowOver.ofD₀ η) x 0 (Category.comp_id x)) (hρ : ρ.IsCartesianOfDegree)
    (v : DerivedArrowOver (𝟙 T) 0 A ((derivedEtalePullback Λ y).obj L))
    (hv : v.comp (DerivedArrowOver.cartesianArrow y L) y 0 (Category.id_comp y) = ρ.comp ζ y 0 hx) :
    v.comp e (𝟙 T) 0 (Category.id_comp _) = DerivedArrowOver.id A := by
  apply tr_cancel (Category.id_comp x) (add_zero 0) hρ
  rw [comp_eq_comp_tr_comp_unit hx he, DerivedArrowOver.id_comp]
  exact comp_unit_eq_of_diagonal hζ hx ρ _ ((comp_tr_comp_cart hx v).trans hv)
theorem sheet_off {x₂ : T ⟶ X} {φ : DerivedArrowOver c 0 B L} (o : OffDiag (𝟙 X) η φ) (hx : x ≫ c = y) (hx₂ : x₂ ≫ c = y)
    (hs : ∀ t : GPt T, t.x ≫ x ≠ t.x ≫ x₂)
    (he : e.comp ρ x 0 (Category.id_comp x) =
      (DerivedArrowOver.tr L x c y hx).comp (DerivedArrowOver.ofD₀ η) x 0 (Category.comp_id x)) (hρ : ρ.IsCartesianOfDegree) (ρ₂ : DerivedArrowOver x₂ 0 C B)
    (v : DerivedArrowOver (𝟙 T) 0 C ((derivedEtalePullback Λ y).obj L))
    (hv : v.comp (DerivedArrowOver.cartesianArrow y L) y 0 (Category.id_comp y) = ρ₂.comp φ y 0 hx₂) :
    v.comp e (𝟙 T) 0 (Category.id_comp _) = 0 := by
  apply tr_cancel (Category.id_comp x) (add_zero 0) hρ
  rw [comp_eq_comp_tr_comp_unit hx he, DerivedArrowOver.zero_comp]
  exact comp_unit_eq_zero_of_offDiagonal o hx hx₂ hs ρ₂ _ ((comp_tr_comp_cart hx v).trans hv)
end sheet
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem exists_pullback_unit_diagonal_offDiagonal {T : SmallScheme₂} {c : X ⟶ Y} {b : T ⟶ X} {g : T ⟶ Y} (hb : b ≫ c = g) {B : D Λ X} {P : D Λ Y}
    (η : B ⟶ (derivedEtalePullback Λ c).obj P) {K P' : D Λ T} (χ : DerivedArrowOver g 0 P' P) (κ : DerivedArrowOver b 0 K B) (hκ : κ.IsCartesianOfDegree) :
    ∃ ι : DerivedArrowOver (𝟙 T) 0 P' K,
      (∀ {L₀ : D Λ T} {K₀ : D Λ X} (ψ' : DerivedArrowOver (𝟙 T) 0 L₀ P') (ψ : DerivedArrowOver c 0 K₀ P) (s : DerivedArrowOver b 0 L₀ K₀),
        s.comp ψ g 0 hb = ψ'.comp χ g 0 →
        (ψ'.comp ι (𝟙 T) 0).comp κ b 0 = s.comp (DerivedArrowOver.viaEta η ψ) b 0) ∧
      (∀ {L₀ : D Λ T} {B' : D Λ X} {φ : DerivedArrowOver c 0 B' P} (ψ' : DerivedArrowOver (𝟙 T) 0 L₀ P') (b₂ : T ⟶ X) (h₂ : b₂ ≫ c = g)
        (s : DerivedArrowOver b₂ 0 L₀ B'), OffDiag (𝟙 X) η φ → (∀ x : GPt T, x.x ≫ b ≫ 𝟙 X ≠ x.x ≫ b₂) →
        s.comp φ g 0 h₂ = ψ'.comp χ g 0 → ψ'.comp ι (𝟙 T) 0 = 0) := by
  obtain ⟨σ, hσ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree c P).bij b g hb 0 0 (add_zero 0) P').2 χ
  simp only at hσ
  obtain ⟨ι, hι⟩ := (hκ.bij (𝟙 T) b (Category.id_comp b) 0 0 (add_zero 0) P').2 (σ.comp (DerivedArrowOver.ofD₀ η) b 0)
  simp only at hι
  have key : ∀ {L₀ : D Λ T} (ψ' : DerivedArrowOver (𝟙 T) 0 L₀ P'),
      (ψ'.comp ι (𝟙 T) 0).comp κ b 0 = (ψ'.comp σ b 0).comp (DerivedArrowOver.ofD₀ η) b 0 := by
    intro L₀ ψ'
    rw [DerivedArrowOver.comp_assoc ψ' ι κ (Category.id_comp _) (Category.id_comp b) (Category.id_comp b) (add_zero 0)
        (add_zero 0) (add_zero 0), hι,
      DerivedArrowOver.comp_assoc ψ' σ (DerivedArrowOver.ofD₀ η) (Category.id_comp b) (Category.comp_id b) (Category.comp_id b) (add_zero 0)
        (add_zero 0) (add_zero 0)]
  refine ⟨ι, ?_, ?_⟩
  · intro L₀ K₀ ψ' ψ s H
    rw [key ψ']
    have e1 : ψ'.comp σ b 0 = s.comp (DerivedArrowOver.ofD ψ.hom) b 0 := by
      apply tr_cancel hb (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree c P)
      rw [DerivedArrowOver.comp_assoc ψ' σ (DerivedArrowOver.cartesianArrow c P) (Category.id_comp b) hb hb (add_zero 0) (add_zero 0)
          (add_zero 0), hσ, ← H,
        DerivedArrowOver.comp_assoc s (DerivedArrowOver.ofD ψ.hom) (DerivedArrowOver.cartesianArrow c P) (Category.comp_id b) (Category.id_comp c) hb (add_zero 0)
          (add_zero 0) (add_zero 0), ofD_hom_comp_cart]
    rw [e1, DerivedArrowOver.comp_assoc s (DerivedArrowOver.ofD ψ.hom) (DerivedArrowOver.ofD₀ η) (Category.comp_id b) (Category.comp_id _)
      (Category.comp_id b) (add_zero 0) (add_zero 0) (add_zero 0), ← tr_viaEta_eq]
  · intro L₀ B' φ ψ' b₂ h₂ s o hx H
    subst h₂
    have Hz := o b b₂ hb hx
    have H2 := tr_offExpr η hb ((DerivedArrowOver.cartesianArrow b₂ B').comp φ (b₂ ≫ c) 0)
    rw [Hz] at H2
    obtain ⟨s', hs'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree b₂ B').bij (𝟙 T) b₂ (Category.id_comp _) 0 0 (add_zero 0) L₀).2 s
    simp only at hs'
    have e1 : ψ'.comp σ b 0 = s'.comp (DerivedArrowOver.mk ((derivedPullbackCompIso Λ b c (b₂ ≫ c) hb).hom.app P ≫
        ((DerivedArrowOver.cartesianArrow b₂ B').comp φ (b₂ ≫ c) 0).hom)) b 0 := by
      apply tr_cancel hb (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree c P)
      rw [DerivedArrowOver.comp_assoc ψ' σ (DerivedArrowOver.cartesianArrow c P) (Category.id_comp b) hb hb (add_zero 0) (add_zero 0)
          (add_zero 0), hσ, ← H, ← hs',
        DerivedArrowOver.comp_assoc s' _ (DerivedArrowOver.cartesianArrow c P) (Category.id_comp b) hb hb (add_zero 0) (add_zero 0)
          (add_zero 0), mk_derivedPullbackCompIso_comp_cart,
        DerivedArrowOver.comp_assoc s' (DerivedArrowOver.cartesianArrow b₂ B') φ (Category.id_comp b₂) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0)]
    apply tr_cancel (Category.id_comp b) (add_zero 0) hκ
    rw [key ψ', e1, DerivedArrowOver.comp_assoc s' _ (DerivedArrowOver.ofD₀ η) (Category.id_comp b) (Category.comp_id b) (Category.comp_id b)
      (add_zero 0) (add_zero 0) (add_zero 0), ← H2, DerivedArrowOver.zero_comp]
    exact DerivedArrowOver.comp_zero _ _ _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem exists_sheet_inclusion {c : X ⟶ Y} {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P}
    (w : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id _) (o : OffDiag (𝟙 X) η φ)
    {T X' : SmallScheme₂} {g : T ⟶ Y} {g' : X' ⟶ X} {c' : X' ⟶ T} {P' : D Λ T} {φ' : DerivedArrowOver c' 0 (done Λ X') P'}
    {χ : DerivedArrowOver g 0 P' P} (hBC : IsBC φ' φ (DerivedArrowOver.u g') χ) (a : T ⟶ X') (ha : a ≫ c' = 𝟙 T) :
    ∃ ι : DerivedArrowOver (𝟙 T) 0 P' (done Λ T),
      ((DerivedArrowOver.u a).comp φ' (𝟙 T) 0 ha).comp ι (𝟙 T) 0 = DerivedArrowOver.id _ ∧
      (∀ (a₂ : T ⟶ X') (h₂ : a₂ ≫ c' = 𝟙 T), (∀ x : GPt T, x.x ≫ a ≠ x.x ≫ a₂) →
        ((DerivedArrowOver.u a₂).comp φ' (𝟙 T) 0 h₂).comp ι (𝟙 T) 0 = 0) ∧
      (∀ (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P) (τ' : DerivedArrowOver (𝟙 T) 0 (done Λ T) P'), τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0 →
        (τ'.comp ι (𝟙 T) 0).comp (DerivedArrowOver.u (a ≫ g')) (a ≫ g') 0 =
          (DerivedArrowOver.u (a ≫ g')).comp (DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0)) (a ≫ g') 0) := by
  have sq := hBC.sq
  have hbc : ∀ {a₂ : T ⟶ X'} (_ : a₂ ≫ c' = 𝟙 T), (a₂ ≫ g') ≫ c = g := by
    intro a₂ h₂
    rw [Category.assoc, sq.w, ← Category.assoc, h₂, Category.id_comp]
  obtain ⟨ι, p1, p2⟩ := exists_pullback_unit_diagonal_offDiagonal (hbc ha) η χ (DerivedArrowOver.u (a ≫ g')) (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hs : ∀ {a₂ : T ⟶ X'} (h₂ : a₂ ≫ c' = 𝟙 T), (DerivedArrowOver.u (a₂ ≫ g')).comp φ g 0 (hbc h₂) =
      ((DerivedArrowOver.u a₂).comp φ' (𝟙 T) 0 h₂).comp χ g 0 := by
    intro a₂ h₂
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u a₂) φ' χ h₂ sq.w.symm (Category.id_comp g) (add_zero 0) (add_zero 0) (add_zero 0),
      hBC.w, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u a₂) (DerivedArrowOver.u g') φ rfl rfl (hbc h₂) (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.cst_comp]
  refine ⟨ι, ?_, ?_, ?_⟩
  · apply tr_cancel (Category.id_comp (a ≫ g')) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := a ≫ g') _)
    rw [p1 _ φ _ (hs ha), w, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  · intro a₂ h₂ hx
    refine p2 _ (a₂ ≫ g') (hbc h₂) (DerivedArrowOver.u (a₂ ≫ g')) o ?_ (hs h₂)
    intro x e
    refine hx x (sq.hom_ext ?_ ?_)
    · simpa [Category.assoc] using e
    · simp [Category.assoc, ha, h₂]
  · intro τ τ' hτ
    refine p1 τ' ((DerivedArrowOver.u c).comp τ c 0) (DerivedArrowOver.u (a ≫ g')) ?_
    rw [hτ, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (a ≫ g')) (DerivedArrowOver.u c) τ (hbc ha) (Category.comp_id c) (Category.comp_id g)
      (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.cst_comp]
theorem act_act_eq_comp_act {T : SmallScheme₂} {K M L : D Λ T} {n : ℤ} (α : DerivedArrowOver (𝟙 T) 0 K M) (β : DerivedArrowOver (𝟙 T) 0 M L) (y : EtaleHypercohomology L n) :
    α.act (β.act y n) n = (α.comp β (𝟙 T) 0).act y n :=
  DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0)
theorem id_act_eq_self {T : SmallScheme₂} {K : D Λ T} {n : ℤ} (y : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act y n = y := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.id_comp]
theorem zero_act_eq_zero {T : SmallScheme₂} {K L : D Λ T} {n : ℤ} (y : EtaleHypercohomology L n) : (0 : DerivedArrowOver (𝟙 T) 0 K L).act y n = 0 := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.zero_comp]
theorem geomPoint_comp_ne_of_disjoint_sections {ι : Type} {T X' : SmallScheme₂} (a : ι → (T ⟶ X')) (cov : ∀ x, ∃! j, x ∈ Set.range (a j)) {i j : ι}
    (hij : i ≠ j) (x : GPt T) : x.x ≫ a j ≠ x.x ≫ a i := by
  intro e
  obtain ⟨k, -, hk⟩ := cov ((x.x ≫ a i) (IsLocalRing.closedPoint x.Ω))
  have h1 : (x.x ≫ a i) (IsLocalRing.closedPoint x.Ω) ∈ Set.range (a i) :=
    ⟨x.x (IsLocalRing.closedPoint x.Ω), (Scheme.Hom.comp_apply _ _ _).symm⟩
  have h2 : (x.x ≫ a i) (IsLocalRing.closedPoint x.Ω) ∈ Set.range (a j) := by
    rw [← e]
    exact ⟨x.x (IsLocalRing.closedPoint x.Ω), (Scheme.Hom.comp_apply _ _ _).symm⟩
  exact hij ((hk i h1).trans (hk j h2).symm)
theorem cart_act_eq_of_u_act_eq {T X' : SmallScheme₂} (a : T ⟶ X') (n : ℤ) (v v' : EtaleHypercohomology (done Λ X') n)
    (h : (DerivedArrowOver.u a).act v n = (DerivedArrowOver.u a).act v' n) :
    (DerivedArrowOver.cartesianArrow a (done Λ X')).act v n = (DerivedArrowOver.cartesianArrow a (done Λ X')).act v' n := by
  obtain ⟨t, ht⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a (done Λ X')).bij (𝟙 T) a (Category.id_comp a) 0 0 (add_zero 0)
    (done Λ T)).2 (DerivedArrowOver.u a)
  simp only at ht
  have hc : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp a) (add_zero 0) (by rw [ht]; exact DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree a _)
  have hac : t.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree t).2 hc).acyc
  apply (hac n n (zero_add n)).1
  simp only
  rw [DerivedArrowOver.act_act t _ v (Category.id_comp a) (zero_add n) (zero_add n) (add_zero 0),
    DerivedArrowOver.act_act t _ v' (Category.id_comp a) (zero_add n) (zero_add n) (add_zero 0), ht]
  exact h
theorem eq_of_act_eq_on_sheets {T X' : SmallScheme₂} {c' : X' ⟶ T} [Etale c'] {P' : D Λ T} {φ' : DerivedArrowOver c' 0 (done Λ X') P'} (hp : φ'.Acyc)
    {ι : Type} [Finite ι] (a : ι → (T ⟶ X')) (ha : ∀ j, a j ≫ c' = 𝟙 T) (cov : ∀ x, ∃! j, x ∈ Set.range (a j))
    (n : ℤ) (w w' : EtaleHypercohomology P' n) (h : ∀ i, (DerivedArrowOver.u (a i)).act (φ'.act w n) n = (DerivedArrowOver.u (a i)).act (φ'.act w' n) n) :
    w = w' := by
  have : ∀ i, IsOpenImmersion (a i) := fun i =>
    MorphismProperty.of_postcomp (W' := @Etale) @IsOpenImmersion (a i) c' inferInstance (by rw [ha]; infer_instance)
  apply (hp n n (zero_add n)).1
  apply (HH_disjoint_union_bijective a cov (done Λ X') n).1
  funext i
  exact cart_act_eq_of_u_act_eq (a i) n _ _ (h i)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem card_lifts_eq_card_sections₂ {T : SmallScheme₂} (c : X ⟶ Y) (y : T ⟶ Y) :
    Nat.card {x : T ⟶ X // x ≫ c = y} = Nat.card {s : T ⟶ pullback c y // s ≫ pullback.snd c y = 𝟙 _} :=
  Nat.card_congr
    { toFun := fun x => ⟨pullback.lift x.1 (𝟙 _) (by rw [x.2, Category.id_comp]), pullback.lift_snd _ _ _⟩
      invFun := fun s => ⟨s.1 ≫ pullback.fst c y, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, s.2, Category.id_comp]⟩
      left_inv := fun x => Subtype.ext (pullback.lift_fst _ _ _)
      right_inv := fun s => Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans s.2.symm)) }
theorem act_eq_card_lifts_smul {c : X ⟶ Y} [IsFinite c] [Etale c] {K P : D Λ Y} (hB : Bdd ((derivedEtalePullback Λ c).obj K))
    {φ : DerivedArrowOver c 0 ((derivedEtalePullback Λ c).obj K) P} (hφ : φ.IsPush) {η : (derivedEtalePullback Λ c).obj K ⟶ (derivedEtalePullback Λ c).obj P}
    (d : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id _) (o : OffDiag (𝟙 X) η φ) {a : DerivedArrowOver (𝟙 Y) 0 P K}
    (ha : φ.comp a c 0 (Category.comp_id c) = DerivedArrowOver.cartesianArrow c K) {τ : DerivedArrowOver (𝟙 Y) 0 K P}
    (ht : DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow c K).comp τ c 0 (Category.comp_id c)) = DerivedArrowOver.id _) (y : GPt Y) {M : D Λ (Sp y.Ω)}
    {ψ₀ : DerivedArrowOver y.x 0 M K} (hψ₀ : ψ₀.IsCartesianOfDegree) (n : ℤ) (w : EtaleHypercohomology M n) (θ : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 M M)
    (hθ : θ.comp ψ₀ y.x 0 (Category.id_comp _) =
      ψ₀.comp (τ.comp a (𝟙 Y) 0 (Category.id_comp _)) y.x 0 (Category.comp_id _)) :
    θ.act w n = Nat.card {x : Sp y.Ω ⟶ X // x ≫ c = y.x} • w := by
  classical
  have sq := IsPullback.of_hasPullback c y.x
  obtain ⟨φ', hBC⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst c y.x) _) (DerivedArrowOver.cartesianArrow y.x P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_integral c y.x φ' φ _ _ hBC hB hφ
  have hw := hBC.w
  obtain ⟨hfin, hbij⟩ := HH_finite_scheme_bijective_points (pullback.snd c y.x) ((derivedEtalePullback Λ (pullback.fst c y.x)).obj ((derivedEtalePullback Λ c).obj K)) n
  let := Fintype.ofFinite {s : Sp y.Ω ⟶ pullback c y.x // s ≫ pullback.snd c y.x = 𝟙 _}
  have hx : ∀ s : {s : Sp y.Ω ⟶ pullback c y.x // s ≫ pullback.snd c y.x = 𝟙 _},
      (s.1 ≫ pullback.fst c y.x) ≫ c = y.x := fun s => by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.2, Category.id_comp]
  let ρ := fun s : {s : Sp y.Ω ⟶ pullback c y.x // s ≫ pullback.snd c y.x = 𝟙 _} =>
    (DerivedArrowOver.cartesianArrow s.1 _).comp (DerivedArrowOver.cartesianArrow (pullback.fst c y.x) ((derivedEtalePullback Λ c).obj K)) (s.1 ≫ pullback.fst c y.x) 0 rfl
  have hρ : ∀ s, (ρ s).IsCartesianOfDegree := fun s => (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  let pr := fun s : {s : Sp y.Ω ⟶ pullback c y.x // s ≫ pullback.snd c y.x = 𝟙 _} =>
    (DerivedArrowOver.cartesianArrow s.1 _).comp φ' (𝟙 _) 0 s.2
  have h1 : ∀ s, (pr s).comp (DerivedArrowOver.cartesianArrow y.x P) y.x 0 (Category.id_comp _) = (ρ s).comp φ y.x 0 (hx s) := fun s => by
    simp only [pr, ρ]
    rw [DerivedArrowOver.comp_assoc _ φ' (DerivedArrowOver.cartesianArrow y.x P) s.2 sq.w.symm (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0),
      hw, DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow (pullback.fst c y.x) _) φ rfl rfl (hx s) (add_zero 0) (add_zero 0) (add_zero 0)]
  have exE : ∀ s, ∃ e : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ y.x).obj P) _, e.comp (ρ s) (s.1 ≫ pullback.fst c y.x) 0 (Category.id_comp _) =
      (DerivedArrowOver.tr P (s.1 ≫ pullback.fst c y.x) c y.x (hx s)).comp (DerivedArrowOver.ofD₀ η) (s.1 ≫ pullback.fst c y.x) 0
        (Category.comp_id _) := fun s =>
    ((hρ s).bij (𝟙 _) _ (Category.id_comp _) 0 0 (add_zero 0) _).2 _
  choose e he using exE
  obtain ⟨ay, hay⟩ := (hψ₀.bij (𝟙 _) y.x (Category.id_comp _) 0 0 (add_zero 0) ((derivedEtalePullback Λ y.x).obj P)).2
    ((DerivedArrowOver.cartesianArrow y.x P).comp a y.x 0 (Category.comp_id _))
  obtain ⟨τy, hτy⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree y.x P).bij (𝟙 _) y.x (Category.id_comp _) 0 0 (add_zero 0) M).2
    (ψ₀.comp τ y.x 0 (Category.comp_id _))
  simp only at hay hτy
  have exι : ∀ s, ∃ i : DerivedArrowOver (𝟙 _) 0 _ M, i.comp ψ₀ y.x 0 (Category.id_comp _) =
      (ρ s).comp (DerivedArrowOver.cartesianArrow c K) y.x 0 (hx s) := fun s =>
    (hψ₀.bij (𝟙 _) y.x (Category.id_comp _) 0 0 (add_zero 0) _).2 _
  choose ι hι using exι
  have hθ' : θ = τy.comp ay (𝟙 _) 0 (Category.id_comp _) := by
    apply tr_cancel (Category.id_comp _) (add_zero 0) hψ₀
    rw [hθ, DerivedArrowOver.comp_assoc τy ay ψ₀ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
        (add_zero 0), hay,
      ← DerivedArrowOver.comp_assoc τy (DerivedArrowOver.cartesianArrow y.x P) a (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
        (add_zero 0) (add_zero 0), hτy,
      DerivedArrowOver.comp_assoc ψ₀ τ a (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (add_zero 0) (add_zero 0)
        (add_zero 0)]
  rw [hθ', card_lifts_eq_card_sections₂, Nat.card_eq_fintype_card]
  refine comp_act_eq_fintype_card_smul pr e ι ay τy n ?_ (fun s => comp_eq_id_of_comp_cart_eq d (hx s) (he s) (hρ s) (pr s) (h1 s))
    (fun s s' hs => ?_) (fun s => ?_) (fun s => ?_) w
  · intro v v' H
    apply (hp.acyc n n (zero_add n)).1
    apply hbij.1
    funext s
    simp only
    rw [DerivedArrowOver.act_act _ φ' v s.2 (zero_add n) (zero_add n) (add_zero 0),
      DerivedArrowOver.act_act _ φ' v' s.2 (zero_add n) (zero_add n) (add_zero 0)]
    exact H s
  · refine sheet_off o (hx s) (hx s') (fun t ht => hs ?_) (he s) (hρ s) (ρ s') (pr s') (h1 s')
    have e1 := eq_of_geometricPoint_comp_eq ((hx s).trans (hx s').symm) t ht
    exact Subtype.ext (pullback.hom_ext e1 (s.2.trans s'.2.symm))
  · apply tr_cancel (Category.id_comp _) (add_zero 0) hψ₀
    rw [hι s, DerivedArrowOver.comp_assoc (pr s) ay ψ₀ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
        (add_zero 0) (add_zero 0), hay,
      ← DerivedArrowOver.comp_assoc (pr s) (DerivedArrowOver.cartesianArrow y.x P) a (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
        (add_zero 0) (add_zero 0), h1 s,
      DerivedArrowOver.comp_assoc (ρ s) φ a (hx s) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), ha]
  · have A1 : ((ι s).comp τy (𝟙 _) 0 (Category.id_comp _)).comp (e s) (𝟙 _) 0 (Category.id_comp _) = DerivedArrowOver.id _ := by
      refine comp_eq_id_of_comp_cart_eq ht (hx s) (he s) (hρ s) _ ?_
      rw [DerivedArrowOver.comp_assoc (ι s) τy (DerivedArrowOver.cartesianArrow y.x P) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
          (add_zero 0) (add_zero 0), hτy,
        ← DerivedArrowOver.comp_assoc (ι s) ψ₀ τ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
          (add_zero 0), hι s,
        DerivedArrowOver.comp_assoc (ρ s) (DerivedArrowOver.cartesianArrow c K) τ (hx s) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
          (add_zero 0)]
    have hιc : (ι s).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0)
      ((hι s) ▸ (hρ s).comp (DerivedArrowOver.cart_isCartesianOfDegree c K) (hx s) (add_zero 0)) hψ₀
    apply tr_cancelL (Category.id_comp _) (add_zero 0) ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 hιc)
    rw [DerivedArrowOver.comp_id,
      ← DerivedArrowOver.comp_assoc (ι s) _ (ι s) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
        (add_zero 0),
      ← DerivedArrowOver.comp_assoc (ι s) τy (e s) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
        (add_zero 0), A1, DerivedArrowOver.id_comp]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z V : SmallScheme₂}

theorem ind_bdd (g : V ⟶ X) [IsOpenImmersion g] {T : Set X} (hr : T ⊆ Set.range g) {P : D Λ V} {P' : D Λ X}
    {e' : DerivedArrowOver g 0 P P'} (he : e'.IsCartesianOfDegree) (hv : VanOn P' Tᶜ) (hP : Bdd P) : Bdd P' := by
  obtain ⟨a, ha⟩ := hP
  exact ⟨a, ind_isGE_open g he (fun x hx => hv x fun h => hx (hr h)) a⟩

theorem ind_c_inj (g : V ⟶ X) [IsOpenImmersion g] {TX : Set X} (hTX : IsClosed TX) (hr : TX ⊆ Set.range g)
    {P : D Λ V} {P' : D Λ X} {e' : DerivedArrowOver g 0 P P'} (he : e'.IsCartesianOfDegree) (hv : VanOn P' TXᶜ) (hP : Bdd P')
    {c₁ c₂ : EtaleHypercohomology P' 0} (h : e'.act c₁ 0 = e'.act c₂ 0) : c₁ = c₂ := by
  have hg : ∀ x : GPt X, x.pt ∈ TX → ∃! y : Sp x.Ω ⟶ V, y ≫ g = x.x := fun x hx => ind_lift_open g x (hr hx)
  obtain ⟨J0, Q, R, -, hR, -⟩ := exists_res_tri hTX (done Λ X)
  have hid : IsRes TX (DerivedArrowOver.id P') := ind_isRes_id hv
  have hidV : IsRes (g ⁻¹' TX) (DerivedArrowOver.id P) := ind_isRes_id (VanOn.pull he hv)
  obtain ⟨c₁', hc₁, -⟩ := IsRes.lift c₁ hid hR hTX (fun _ h => h)
  obtain ⟨c₂', hc₂, -⟩ := IsRes.lift c₂ hid hR hTX (fun _ h => h)
  rw [DerivedArrowOver.id_comp] at hc₁ hc₂
  have he12 : e'.comp c₁ g 0 = e'.comp c₂ g 0 := by
    rw [← DerivedArrowOver.act_comp_u e' c₁ (by simp), ← DerivedArrowOver.act_comp_u e' c₂ (by simp), h]
  obtain ⟨_, -, hu⟩ := IsRes.lift (e'.comp c₁ g 0) hidV hR (hTX.preimage g.continuous) (fun _ h => h)
  have k₁ : e'.comp c₁' g 0 = e'.comp c₂' g 0 := by
    have a₁ := hu (e'.comp c₁' g 0) (by
      beta_reduce; try rw [DerivedArrowOver.id_comp]
      rw [DerivedArrowOver.comp_assoc e' c₁' R.b (ef := g) (fg := 𝟙 X) (efg := g) (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hc₁])
    have a₂ := hu (e'.comp c₂' g 0) (by
      beta_reduce; try rw [DerivedArrowOver.id_comp]
      rw [DerivedArrowOver.comp_assoc e' c₂' R.b (ef := g) (fg := 𝟙 X) (efg := g) (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hc₂, he12])
    rw [a₁, a₂]
  obtain ⟨b', hb'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g Q).bij (𝟙 V) g (by simp) 0 0 (by simp) P).2 (e'.comp c₁' g 0)
  obtain ⟨_, -, hu'⟩ := excision hTX hg hR.1 hP (DerivedArrowOver.cart_isCartesianOfDegree g Q) he 0 b'
  have : c₁' = c₂' := by
    rw [hu' c₁' hb'.symm, hu' c₂' (by beta_reduce; rw [← k₁]; exact hb'.symm)]
  rw [← hc₁, ← hc₂, this]

theorem ind_uniq (g : V ⟶ X) [IsOpenImmersion g] {T : Set V} {TX : Set X} (hT : IsClosed T)
    (hTX : IsClosed TX) (hr : TX ⊆ Set.range g) {J : D Λ X} (E : DerivedArrowOver g 0 (done Λ V) J) (hE : E.IsCartesianOfDegree) (hJ : Bdd J)
    {m : ℤ} {P₁ P₂ : D Λ V} {ρ₁ : DerivedArrowOver (𝟙 V) 0 P₁ (done Λ V)} {ρ₂ : DerivedArrowOver (𝟙 V) 0 P₂ (done Λ V)} (h₁ : IsRes T ρ₁)
    (h₂ : IsRes T ρ₂) (θ₁ : DerivedArrowOver (𝟙 V) m (done Λ V) P₁) (θ₂ : DerivedArrowOver (𝟙 V) m (done Λ V) P₂)
    (hθ : ∀ ψ : DerivedArrowOver (𝟙 V) 0 P₂ P₁, ψ.comp ρ₁ (𝟙 V) 0 = ρ₂ → θ₂.comp ψ (𝟙 V) m = θ₁)
    {P'₁ P'₂ : D Λ X} {e'₁ : DerivedArrowOver g 0 P₁ P'₁} {e'₂ : DerivedArrowOver g 0 P₂ P'₂} (he₁ : e'₁.IsCartesianOfDegree) (he₂ : e'₂.IsCartesianOfDegree)
    (hv₁ : VanOn P'₁ TXᶜ) (hv₂ : VanOn P'₂ TXᶜ) {b₁ : DerivedArrowOver (𝟙 X) m J P'₁} {b₂ : DerivedArrowOver (𝟙 X) m J P'₂}
    {c₁ : EtaleHypercohomology P'₁ 0} {c₂ : EtaleHypercohomology P'₂ 0} (hb₁ : E.comp b₁ g m = θ₁.comp e'₁ g m) (hb₂ : E.comp b₂ g m = θ₂.comp e'₂ g m)
    (hc₁ : e'₁.act c₁ 0 = ρ₁) (hc₂ : e'₂.act c₂ 0 = ρ₂) : b₁.act c₁ m = b₂.act c₂ m := by
  have hg : ∀ x : GPt X, x.pt ∈ TX → ∃! y : Sp x.Ω ⟶ V, y ≫ g = x.x := fun x hx => ind_lift_open g x (hr hx)
  have hB₁ : Bdd P'₁ := ind_bdd g hr he₁ hv₁ ⟨0, IsRes.isGE h₁ 0⟩
  have hB₂ : Bdd P'₂ := ind_bdd g hr he₂ hv₂ ⟨0, IsRes.isGE h₂ 0⟩
  obtain ⟨ψ, hψ, -⟩ := IsRes.lift (DerivedArrowOver.id (done Λ V)) h₂ h₁ hT (fun _ h => h)
  rw [DerivedArrowOver.comp_id] at hψ
  obtain ⟨χ, hχ, -⟩ := excision hTX hg hv₁ hB₂ he₁ he₂ 0 ψ
  have hb : b₁ = b₂.comp χ (𝟙 X) m := by
    obtain ⟨b, -, hu⟩ := excision hTX hg hv₁ hJ he₁ hE m θ₁
    rw [hu b₁ hb₁, hu (b₂.comp χ (𝟙 X) m) ?_]
    beta_reduce
    rw [← DerivedArrowOver.comp_assoc E b₂ χ (ef := g) (fg := 𝟙 X) (efg := g) (a := m) (b := m) (c := m) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hb₂,
      DerivedArrowOver.comp_assoc θ₂ e'₂ χ (ef := g) (fg := g) (efg := g) (a := m) (b := 0) (c := m) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hχ,
      ← DerivedArrowOver.comp_assoc θ₂ ψ e'₁ (ef := 𝟙 V) (fg := g) (efg := g) (a := m) (b := 0) (c := m) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hθ ψ hψ]
  have hc : χ.act c₁ 0 = c₂ := by
    apply ind_c_inj g hTX hr he₂ hv₂ hB₂
    rw [hc₂, DerivedArrowOver.act_act e'₂ χ c₁ (ef := g) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp) (by simp), hχ,
      ← DerivedArrowOver.act_act ψ e'₁ c₁ (ef := g) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp) (by simp), hc₁, DerivedArrowOver.act_id_map ψ ρ₁ (by simp), hψ]
  rw [hb, ← hc]
  exact (DerivedArrowOver.act_act b₂ χ c₁ (ef := 𝟙 X) (a := 0) (b := m) (d := m) (by simp) (by simp) (by simp) (by simp)).symm

end EtaleCohomologyTheory
end
end
