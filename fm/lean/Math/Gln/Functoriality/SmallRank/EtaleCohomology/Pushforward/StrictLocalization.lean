import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem DerivedArrowOver.cancel4g {e : W ⟶ X} {f : X ⟶ Y} {m n : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
    {φ₁ φ₂ : DerivedArrowOver e m J K} {χ : DerivedArrowOver f n K L} (hχ : χ.IsCartesianOfDegree) {ef : W ⟶ Y} {k : ℤ} (h : e ≫ f = ef)
    (hk : m + n = k) (H : φ₁.comp χ ef k h hk = φ₂.comp χ ef k h hk) : φ₁ = φ₂ :=
  (hχ.bij e ef h m k hk J).1 H

theorem Tri.subsingleton_HH_cone_of_bijective {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)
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

theorem exists_isPush_and_bdd (p : X ⟶ Y) (K : D Λ X) (hK : Bdd K) (n : ℤ) :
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

theorem push_cone4g {p : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver p n K L) (hK : Bdd K) (hL : Bdd L) :
    ∃ (L₀ C : D Λ Y) (T : Tri L L₀ C) (φ₀ : DerivedArrowOver p n K L₀), φ₀.IsPush ∧ φ₀.comp T.a p n = φ ∧ Bdd C ∧
      (IsZero C → φ.IsPush) := by
  obtain ⟨L₀, φ₀, hφ₀, hL₀⟩ := exists_isPush_and_bdd p K hK n
  obtain ⟨ψ, hψ⟩ := (hφ₀ 0 n (by omega) L).2 φ
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone ψ
  refine ⟨L₀, C, T, φ₀, hφ₀, hψ, T.bdd₃ hL hL₀, fun hC => ?_⟩
  have h1 : T.a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree T.a).2 (T.isCartesianOfDegree_a_iff.2 hC)
  rw [← hψ]
  exact DerivedArrowOver.IsPush.comp hφ₀ h1 _ _

theorem subsingleton_HP_cone_of_acyc_strict_localization {p : X ⟶ Y} {n : ℤ} {K : D Λ X} {L L₀ C : D Λ Y} (T : Tri L L₀ C) (φ : DerivedArrowOver p n K L)
    (φ₀ : DerivedArrowOver p n K L₀) (h0 : φ₀.comp T.a p n = φ) {U XU : SmallScheme₂} (t : U ⟶ Y) (x : XU ⟶ X) (pU : XU ⟶ U)
    (sq : pU ≫ t = x ≫ p) {KU : D Λ XU} (ψ : DerivedArrowOver x 0 KU K)
    (φU : DerivedArrowOver pU n KU ((derivedEtalePullback Λ t).obj L)) (φ₀U : DerivedArrowOver pU n KU ((derivedEtalePullback Λ t).obj L₀))
    (hU : φU.comp (DerivedArrowOver.cartesianArrow t L) (x ≫ p) n sq = ψ.comp φ (x ≫ p) n)
    (h₀U : φ₀U.comp (DerivedArrowOver.cartesianArrow t L₀) (x ≫ p) n sq = ψ.comp φ₀ (x ≫ p) n)
    (a1 : φU.Acyc) (a2 : φ₀U.Acyc) (m : ℤ) : Subsingleton (PullbackHypercohomologyAlong C t m) := by
  obtain ⟨TU, hA⟩ := Tri.exists_pull (T' := T) t (DerivedArrowOver.cartesianArrow t L) (DerivedArrowOver.cartesianArrow t L₀) (DerivedArrowOver.cartesianArrow t C)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have key : φ₀U.comp TU.a pU n = φU := by
    apply DerivedArrowOver.cancel4g (DerivedArrowOver.cart_isCartesianOfDegree t L) (ef := x ≫ p) (k := n) sq (by omega)
    rw [hU, DerivedArrowOver.comp_assoc φ₀U TU.a (DerivedArrowOver.cartesianArrow t L) (ef := pU) (fg := t) (efg := x ≫ p) (a := n) (b := 0) (c := n)
      (by simp) (by simp) sq (by omega) (by omega) (by omega), hA.a,
      ← DerivedArrowOver.comp_assoc φ₀U (DerivedArrowOver.cartesianArrow t L₀) T.a (ef := x ≫ p) (fg := t) (efg := x ≫ p) (a := n) (b := 0) (c := n)
      sq (by simp) (by simp) (by omega) (by omega) (by omega), h₀U,
      DerivedArrowOver.comp_assoc ψ φ₀ T.a (ef := x ≫ p) (fg := p) (efg := x ≫ p) (a := n) (b := n) (c := n)
      rfl (by simp) (by simp) (by omega) (by omega) (by omega), h0]
  have a3 : TU.a.Acyc := DerivedArrowOver.Acyc.of_comp_left (α := φ₀U) (ef := pU) (d := n) (by simp) (by omega)
    (by rw [key]; exact a1) a2
  refine Tri.subsingleton_HH_cone_of_bijective TU (fun k => ?_) m
  have := a3 k k (by omega)
  convert this using 1
  funext c
  exact (DerivedArrowOver.act_id_map _ c _).symm

theorem DerivedArrowOver.isPush_of_strLoc {S : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] {p : X ⟶ S} {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L)
    (hK : Bdd K) (hL : Bdd L) (P : GPt S → Prop)
    (hP : ∀ M : D Λ S, (∀ x, P x → IsZero ((derivedEtalePullback Λ x.x).obj M)) → IsZero M)
    (h : ∀ (x : GPt S), P x → ∀ (A : Type) [CommRing A] [SH A] (g : Sp A ⟶ S) (r : IsLocalRing.ResidueField A →+* x.Ω),
      IsProEt g → specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ g = x.x → (x.Small → r.IsIntegral) →
      ∀ ⦃X' : SmallScheme₂⦄ ⦃p' : X' ⟶ Sp A⦄ ⦃g' : X' ⟶ X⦄ ⦃K' L'⦄ (φ' : DerivedArrowOver p' n K' L') (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver g 0 L' L),
        IsBC φ' φ ψ χ → φ'.Acyc) : φ.IsPush := by
  obtain ⟨L₀, C, T, φ₀, hφ₀, h0, hC, hz⟩ := push_cone4g φ hK hL
  refine hz (hP C fun x hx => ?_)
  obtain ⟨A, _, _, g, r, hg, hgx, hsm⟩ := exists_strLoc x
  have sq : IsPullback (pullback.fst p g) (pullback.snd p g) p g := IsPullback.of_hasPullback p g
  obtain ⟨φU, bU⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p g) K) (DerivedArrowOver.cartesianArrow g L)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨φ₀U, b₀⟩ := exists_isBC sq φ₀ (DerivedArrowOver.cartesianArrow (pullback.fst p g) K) (DerivedArrowOver.cartesianArrow g L₀)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have a1 : φU.Acyc := h x hx A g r hg hgx hsm φU _ _ bU
  have a2 : φ₀U.Acyc := (bcAlong_of_isProEt p g hg φ₀U φ₀ _ _ b₀ hK hφ₀).acyc
  have van : ∀ m, Subsingleton (PullbackHypercohomologyAlong C g m) := fun m =>
    subsingleton_HP_cone_of_acyc_strict_localization T φ φ₀ h0 g (pullback.fst p g) (pullback.snd p g) sq.w.symm _ φU φ₀U bU.w b₀.w a1 a2 m
  have hCg : Bdd ((derivedEtalePullback Λ g).obj C) := (DerivedArrowOver.cart_isCartesianOfDegree g C).bdd hC
  have ac : (DerivedArrowOver.tr C (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))) g x.x hgx).Acyc :=
    (acycMap_sh A r).acyc (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) hCg
  refine (isZero_iff_hypercohomology _).2 fun m => ?_
  have := van m
  exact (ac m m (by omega)).2.subsingleton
end EtaleCohomologyTheory
