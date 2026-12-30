import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}

theorem ext_c3 {φ ψ : DerivedArrowOver f n K L} (h : φ.hom = ψ.hom) : φ = ψ := h

theorem cart_hom_eq_mk_id (f : X ⟶ Y) (L : D Λ Y) : (cartesianArrow f L).hom = ShiftedHom.mk₀ 0 rfl (𝟙 _) := rfl

theorem eq_zero_of_isZero_c3 (φ : DerivedArrowOver f n K L) (h : IsZero ((derivedEtalePullback Λ f).obj L)) : φ = 0 :=
  h.eq_of_src (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) 0

theorem IsCartesianOfDegree.inj_c3 {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) {e : W ⟶ X} {ef : W ⟶ Y} (h : e ≫ f = ef) {m k : ℤ}
    (hk : m + n = k) {J : D Λ W} {α β : DerivedArrowOver e m J K} (H : α.comp φ ef k h hk = β.comp φ ef k h hk) : α = β :=
  (hφ.bij e ef h m k hk J).1 H

theorem IsCartesianOfDegree.ex_c3 {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) {e : W ⟶ X} {ef : W ⟶ Y} (h : e ≫ f = ef) {m k : ℤ}
    (hk : m + n = k) {J : D Λ W} (γ : DerivedArrowOver ef k J L) : ∃ α : DerivedArrowOver e m J K, α.comp φ ef k h hk = γ :=
  (hφ.bij e ef h m k hk J).2 γ

theorem IsPush.inj_c3 {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush) {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {m k : ℤ}
    (hk : n + m = k) {M : D Λ Z} {α β : DerivedArrowOver g m L M} (H : φ.comp α fg k h hk = φ.comp β fg k h hk) : α = β :=
  (hφ.bij g fg h m k hk M).1 H

theorem IsPush.ex_c3 {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush) {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {m k : ℤ}
    (hk : n + m = k) {M : D Λ Z} (γ : DerivedArrowOver fg k K M) : ∃ α : DerivedArrowOver g m L M, φ.comp α fg k h hk = γ :=
  (hφ.bij g fg h m k hk M).2 γ

theorem comp_sum_c3 {ι : Type*} (s : Finset ι) (φ : DerivedArrowOver f n K L) (ψ : ι → DerivedArrowOver g m L M) {fg : X ⟶ Z} {k : ℤ}
    (h : f ≫ g = fg) (hk : n + m = k) :
    φ.comp (∑ i ∈ s, ψ i) fg k h hk = ∑ i ∈ s, φ.comp (ψ i) fg k h hk := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, comp_add, ih]

theorem sum_comp_c3 {ι : Type*} (s : Finset ι) (φ : ι → DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg : X ⟶ Z} {k : ℤ}
    (h : f ≫ g = fg) (hk : n + m = k) :
    (∑ i ∈ s, φ i).comp ψ fg k h hk = ∑ i ∈ s, (φ i).comp ψ fg k h hk := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comp, ih]

theorem zero_act_c3 (c : EtaleHypercohomology L n) {k : ℤ} (h : m + n = k) : (0 : DerivedArrowOver f m K L).act c k = 0 := by
  have := add_act (0 : DerivedArrowOver f m K L) 0 c h
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem act_add_c3 (φ : DerivedArrowOver f m K L) (c c' : EtaleHypercohomology L n) {k : ℤ} (h : m + n = k) :
    φ.act (c + c') k = φ.act c k + φ.act c' k := map_add (φ.actLinearMap n k h) c c'

theorem act_sum_c3 {ι : Type*} (s : Finset ι) (φ : DerivedArrowOver f m K L) (c : ι → EtaleHypercohomology L n) {k : ℤ} (h : m + n = k) :
    φ.act (∑ i ∈ s, c i) k = ∑ i ∈ s, φ.act (c i) k := map_sum (φ.actLinearMap n k h) c s

theorem sum_act_c3 {ι : Type*} (s : Finset ι) (φ : ι → DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) {k : ℤ} (h : m + n = k) :
    (∑ i ∈ s, φ i).act c k = ∑ i ∈ s, (φ i).act c k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_act_c3]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_act, ih]

theorem id_act_c3 (c : EtaleHypercohomology K n) : (id K).act c n = c := by
  rw [act_id_map (id K) c (by omega)]; exact id_comp c

end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem mk₀_id_eq_c3 (K : D Λ X) : ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 K) = (shiftFunctorZero _ ℤ).inv.app K := by
  simp [ShiftedHom.mk₀, shiftFunctorZero']

theorem ofD_comp_cart_eq_mk {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (x : ShiftedHom ((derivedEtalePullback Λ f).obj L) K 0) :
    (DerivedArrowOver.ofD x).comp (DerivedArrowOver.cartesianArrow f L) f 0 = DerivedArrowOver.mk x :=
  DerivedArrowOver.ext_c3 (by rw [DerivedArrowOver.ofD_comp_hom]; exact ShiftedHom.mk₀_id_comp _ _ _)

theorem norm_of_diag_c3 {U : SmallScheme₂} {j : U ⟶ X} {q : X ⟶ Y} {B : D Λ U} {B' : D Λ X} {L : D Λ Y} {e : DerivedArrowOver j 0 B B'}
    (he : e.IsCartesianOfDegree) {φ : DerivedArrowOver q 0 B' L} (η : B ⟶ (derivedEtalePullback Λ (j ≫ q)).obj L)
    (H : ∀ Γ : DerivedArrowOver (𝟙 U) 0 B ((derivedEtalePullback Λ (j ≫ q)).obj L),
      Γ.comp (DerivedArrowOver.cartesianArrow (j ≫ q) L) (j ≫ q) 0 = e.comp φ (j ≫ q) 0 → (Γ.comp (DerivedArrowOver.ofD₀ η) (𝟙 U) 0).comp e j 0 = e) :
    η ≫ (e.comp φ (j ≫ q) 0).hom = (shiftFunctorZero _ ℤ).inv.app B := by
  have h1 := H (DerivedArrowOver.ofD (e.comp φ (j ≫ q) 0).hom) (ofD_comp_cart_eq_mk _)
  have h2 : (DerivedArrowOver.ofD (e.comp φ (j ≫ q) 0).hom).comp (DerivedArrowOver.ofD₀ η) (𝟙 U) 0 = DerivedArrowOver.id B :=
    he.inj_c3 (m := 0) (k := 0) (Category.id_comp j) (by omega) (h1.trans (DerivedArrowOver.id_comp e).symm)
  have h3 : DerivedArrowOver.ofD ((ShiftedHom.mk₀ 0 rfl η).comp (e.comp φ (j ≫ q) 0).hom (add_zero 0)) =
      DerivedArrowOver.ofD (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 B)) := by
    rw [← DerivedArrowOver.ofD_comp]; exact h2
  have h4 := (DerivedArrowOver.ofDEquiv _ _ 0).injective h3
  rw [ShiftedHom.mk₀_comp] at h4
  rw [h4, mk₀_id_eq_c3]

theorem clause_of_off_c3 {U T' : SmallScheme₂} {j : U ⟶ X} {q : X ⟶ Y} {B : D Λ U} {B' : D Λ X} {L : D Λ Y}
    {φ : DerivedArrowOver q 0 B' L} (η : B ⟶ (derivedEtalePullback Λ (j ≫ q)).obj L) (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ j ≫ q = b ≫ q)
    (H : ∀ Γ : DerivedArrowOver a 0 ((derivedEtalePullback Λ b).obj B') ((derivedEtalePullback Λ (j ≫ q)).obj L),
      Γ.comp (DerivedArrowOver.cartesianArrow (j ≫ q) L) (b ≫ q) 0 w = (DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0 → Γ.comp (DerivedArrowOver.ofD₀ η) a 0 = 0) :
    (derivedEtalePullback Λ a).map η ≫ (derivedPullbackCompIso Λ a (j ≫ q) (b ≫ q) w).hom.app L ≫ ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom = 0 := by
  have hΓ : ((DerivedArrowOver.ofD ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom).comp (DerivedArrowOver.tr L a (j ≫ q) (b ≫ q) w) a 0).comp
      (DerivedArrowOver.cartesianArrow (j ≫ q) L) (b ≫ q) 0 w = (DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0 := by
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ (Category.id_comp a) w w (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart,
      ofD_comp_cart_eq_mk]; rfl
  have h1 := H _ hΓ
  change ((DerivedArrowOver.ofD ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom).comp (DerivedArrowOver.tr L a (j ≫ q) (b ≫ q) w) a 0).comp
    (DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl η)) a 0 = 0 at h1
  have h2 := congrArg DerivedArrowOver.hom h1
  have htr : (DerivedArrowOver.tr L a (j ≫ q) (b ≫ q) w).hom =
      ShiftedHom.mk₀ 0 rfl ((derivedPullbackCompIso Λ a (j ≫ q) (b ≫ q) w).hom.app L) := rfl
  rw [DerivedArrowOver.comp_ofD_hom, DerivedArrowOver.ofD_comp_hom, htr, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp] at h2
  exact h2

theorem isEtaleShriek_of_c3 {h : X ⟶ Y} {B : D Λ X} {L₀ L : D Λ Y} {η₀ : B ⟶ (derivedEtalePullback Λ h).obj L₀} (hη₀ : IsEtaleShriek η₀)
    (η : B ⟶ (derivedEtalePullback Λ h).obj L) (a : ShiftedHom L₀ L 0)
    (ha : (ShiftedHom.mk₀ 0 rfl η₀).comp (a.map (derivedEtalePullback Λ h)) (add_zero 0) = ShiftedHom.mk₀ 0 rfl η)
    (hc : (DerivedArrowOver.ofD a).IsCartesianOfDegree) : IsEtaleShriek η := by
  intro n M
  have hG : Function.Bijective fun b : ShiftedHom L M n => a.comp b (add_zero n) := by
    rw [← Function.Bijective.of_comp_iff' (DerivedArrowOver.ofDEquiv M L₀ n).bijective]
    have : (⇑(DerivedArrowOver.ofDEquiv M L₀ n) ∘ fun b : ShiftedHom L M n => a.comp b (add_zero n)) =
        (fun α : DerivedArrowOver (𝟙 Y) n M L => α.comp (DerivedArrowOver.ofD a) (𝟙 Y) n) ∘ ⇑(DerivedArrowOver.ofDEquiv M L n) := by
      funext b
      exact (DerivedArrowOver.ofD_comp b a (add_zero n)).symm
    rw [this]
    exact (hc.bij (𝟙 Y) (𝟙 Y) (Category.comp_id _) n n (add_zero n) M).comp (DerivedArrowOver.ofDEquiv M L n).bijective
  have : (fun b : ShiftedHom L M n => (ShiftedHom.mk₀ 0 rfl η).comp (b.map (derivedEtalePullback Λ h)) (add_zero n)) =
      (fun c : ShiftedHom L₀ M n => (ShiftedHom.mk₀ 0 rfl η₀).comp (c.map (derivedEtalePullback Λ h)) (add_zero n)) ∘
        fun b : ShiftedHom L M n => a.comp b (add_zero n) := by
    funext b
    simp only [Function.comp_apply, ← ha, ShiftedHom.map_comp]
    exact ShiftedHom.comp_assoc _ _ _ _ _ (by omega)
  rw [this]
  exact (hη₀ n M).comp hG

end EtaleCohomologyTheory
end
end
