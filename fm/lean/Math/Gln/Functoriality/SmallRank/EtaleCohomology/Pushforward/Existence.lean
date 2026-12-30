import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem subsingleton_derivedArrowOver_of_isZero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (h : IsZero K) :
    Subsingleton (DerivedArrowOver f n K L) :=
  ⟨fun a b => ((shiftFunctor (D Λ X) n).map_isZero h).eq_of_tgt
    (show (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧ from a) b⟩

instance (X : SmallScheme₂) : (done Λ X).IsLE 0 :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Sh Λ X) 0).obj (one Λ X)).IsLE 0)

theorem sub_of_isGE {f : X ⟶ Y} (K : D Λ X) (n a : ℤ) (ha : n < a) [K.IsGE a] {L : D Λ Y} [L.IsLE 0] :
    Subsingleton (DerivedArrowOver f n K L) :=
  ⟨fun x y => (DerivedArrowOver.eq_zero_of_le x a 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le y a 0 (by omega)).symm⟩

theorem zero_of_all_ge (C : D Λ X) (h : ∀ m : ℤ, C.IsGE m) : IsZero C := by
  have : C.IsLE 0 := (DerivedCategory.isLE_iff C 0).2 fun i _ =>
    DerivedCategory.isZero_of_isGE C (i + 1) i (by omega) (hX := h _)
  have := h 1
  exact DerivedCategory.TStructure.t.isZero C 0 1

namespace DerivedArrowOver
theorem cancel {e : W ⟶ X} {f : X ⟶ Y} {m n : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
    {φ₁ φ₂ : DerivedArrowOver e m J K} {χ : DerivedArrowOver f n K L} (hχ : χ.IsCartesianOfDegree) {ef : W ⟶ Y} {k : ℤ} (h : e ≫ f = ef)
    (hk : m + n = k) (H : φ₁.comp χ ef k h hk = φ₂.comp χ ef k h hk) : φ₁ = φ₂ :=
  (hχ.bij e ef h m k hk J).1 H

theorem act_nat {X₁ Y₁ : SmallScheme₂} {a : X₁ ⟶ X} {b : Y₁ ⟶ Y} {f : X ⟶ Y} {f₁ : X₁ ⟶ Y₁} {n : ℤ}
    {K : D Λ X} {K₁ : D Λ X₁} {L : D Λ Y} {L₁ : D Λ Y₁} (φ : DerivedArrowOver f n K L) (φ₁ : DerivedArrowOver f₁ n K₁ L₁)
    (α : DerivedArrowOver a 0 K₁ K) (β : DerivedArrowOver b 0 L₁ L) (sq : f₁ ≫ b = a ≫ f)
    (H : φ₁.comp β (a ≫ f) n sq = α.comp φ (a ≫ f) n) (m k : ℤ) (hk : n + m = k) (c : EtaleHypercohomology L m) :
    φ₁.act (β.act c m) k = α.act (φ.act c k) k := by
  rw [act_act φ₁ β c (ef := a ≫ f) (d := n) sq (by omega) hk (by omega),
    act_act α φ c (ef := a ≫ f) (d := n) rfl hk (by omega) (by omega)]
  exact congrArg (fun ψ => ψ.act c k) H
end DerivedArrowOver

theorem Tri.subsingleton_HH_obj3_of_bijective {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)
    (hb : ∀ m : ℤ, Function.Bijective fun c : EtaleHypercohomology K₁ m => T.a.comp c (𝟙 X) m) (m : ℤ) :
    Subsingleton (EtaleHypercohomology K₃ m) := by
  suffices h : ∀ x : EtaleHypercohomology K₃ m, x = 0 from ⟨fun x y => by rw [h x, h y]⟩
  intro x
  have h1 : T.c.comp x (𝟙 X) (1 + m) = 0 := by
    apply (hb (1 + m)).1
    show T.a.comp (T.c.comp x (𝟙 X) (1 + m)) (𝟙 X) (1 + m) = T.a.comp 0 (𝟙 X) (1 + m)
    rw [← DerivedArrowOver.comp_assoc T.a T.c x (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 1) (b := 1 + m) (c := 1 + m)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), T.a_c, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
  obtain ⟨y, hy⟩ := T.ex₃ m (1 + m) rfl _ x h1
  obtain ⟨z, rfl⟩ := (hb m).2 y
  rw [← hy]
  rw [← DerivedArrowOver.comp_assoc T.b T.a z (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := m) (c := m)
    (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), T.b_a, DerivedArrowOver.zero_comp]

theorem exists_push_n (p : X ⟶ Y) (K : D Λ X) (hK : Bdd K) (n : ℤ) :
    ∃ (L₀ : D Λ Y) (φ₀ : DerivedArrowOver p n K L₀), φ₀.IsPush ∧ Bdd L₀ := by
  obtain ⟨a, ha⟩ := hK
  have : (K⟦n⟧).IsGE (a - n) := DerivedCategory.TStructure.t.isGE_shift K a n (a - n) (by omega)
  obtain ⟨L₀, φ₁, hL, hφ⟩ := DerivedArrowOver.exists_push p (K⟦n⟧) (a - n)
  let β : DerivedArrowOver (𝟙 X) n K (K⟦n⟧) := DerivedArrowOver.ofD (show ShiftedHom (K⟦n⟧) K n from 𝟙 (K⟦n⟧))
  have hβ : β.IsCartesianOfDegree := by
    show IsIso ((ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app (K⟦n⟧))).comp _ (add_zero n))
    rw [ShiftedHom.mk₀_comp]
    exact IsIso.comp_isIso' inferInstance (inferInstanceAs (IsIso (𝟙 (K⟦n⟧))))
  exact ⟨L₀, β.comp φ₁ p n, DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree β).2 hβ) hφ (fg := p) (k := n) (by simp) (by omega),
    ⟨_, hL⟩⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem push_cone {p : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver p n K L) (hK : Bdd K) (hL : Bdd L) :
    ∃ (L₀ C : D Λ Y) (T : Tri L L₀ C) (φ₀ : DerivedArrowOver p n K L₀), φ₀.IsPush ∧ φ₀.comp T.a p n = φ ∧ Bdd C ∧
      (IsZero C → φ.IsPush) := by
  obtain ⟨L₀, φ₀, hφ₀, hL₀⟩ := exists_push_n p K hK n
  obtain ⟨ψ, hψ⟩ := (hφ₀ 0 n (by omega) L).2 φ
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone ψ
  refine ⟨L₀, C, T, φ₀, hφ₀, hψ, T.bdd₃ hL hL₀, fun hC => ?_⟩
  have h1 : T.a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree T.a).2 (T.isCartesianOfDegree_a_iff.2 hC)
  rw [← hψ]
  exact DerivedArrowOver.IsPush.comp hφ₀ h1 _ _

theorem subsingleton_HP_cone_of_acyc {p : X ⟶ Y} {n : ℤ} {K : D Λ X} {L L₀ C : D Λ Y} (T : Tri L L₀ C) (φ : DerivedArrowOver p n K L)
    (φ₀ : DerivedArrowOver p n K L₀) (h0 : φ₀.comp T.a p n = φ) {U XU : SmallScheme₂} (t : U ⟶ Y) (x : XU ⟶ X) (pU : XU ⟶ U)
    (sq : pU ≫ t = x ≫ p) {KU : D Λ XU} (ψ : DerivedArrowOver x 0 KU K)
    (φU : DerivedArrowOver pU n KU ((derivedEtalePullback Λ t).obj L)) (φ₀U : DerivedArrowOver pU n KU ((derivedEtalePullback Λ t).obj L₀))
    (hU : φU.comp (DerivedArrowOver.cartesianArrow t L) (x ≫ p) n sq = ψ.comp φ (x ≫ p) n)
    (h₀U : φ₀U.comp (DerivedArrowOver.cartesianArrow t L₀) (x ≫ p) n sq = ψ.comp φ₀ (x ≫ p) n)
    (a1 : φU.Acyc) (a2 : φ₀U.Acyc) (m : ℤ) : Subsingleton (PullbackHypercohomologyAlong C t m) := by
  obtain ⟨TU, hA⟩ := Tri.exists_pull (T' := T) t (DerivedArrowOver.cartesianArrow t L) (DerivedArrowOver.cartesianArrow t L₀) (DerivedArrowOver.cartesianArrow t C)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have key : φ₀U.comp TU.a pU n = φU := by
    apply DerivedArrowOver.cancel (DerivedArrowOver.cart_isCartesianOfDegree t L) (ef := x ≫ p) (k := n) sq (by omega)
    rw [hU, DerivedArrowOver.comp_assoc φ₀U TU.a (DerivedArrowOver.cartesianArrow t L) (ef := pU) (fg := t) (efg := x ≫ p) (a := n) (b := 0) (c := n)
      (by simp) (by simp) sq (by omega) (by omega) (by omega), hA.a,
      ← DerivedArrowOver.comp_assoc φ₀U (DerivedArrowOver.cartesianArrow t L₀) T.a (ef := x ≫ p) (fg := t) (efg := x ≫ p) (a := n) (b := 0) (c := n)
      sq (by simp) (by simp) (by omega) (by omega) (by omega), h₀U,
      DerivedArrowOver.comp_assoc ψ φ₀ T.a (ef := x ≫ p) (fg := p) (efg := x ≫ p) (a := n) (b := n) (c := n)
      rfl (by simp) (by simp) (by omega) (by omega) (by omega), h0]
  have a3 : TU.a.Acyc := DerivedArrowOver.Acyc.of_comp_left (α := φ₀U) (ef := pU) (d := n) (by simp) (by omega)
    (by rw [key]; exact a1) a2
  refine Tri.subsingleton_HH_obj3_of_bijective TU (fun k => ?_) m
  have := a3 k k (by omega)
  convert this using 1
  funext c
  exact (DerivedArrowOver.act_id_map _ c _).symm
end EtaleCohomologyTheory
end
end
