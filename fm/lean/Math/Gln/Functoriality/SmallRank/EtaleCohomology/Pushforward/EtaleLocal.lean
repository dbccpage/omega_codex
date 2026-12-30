import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.NeighbourhoodBase
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem push_cone3d {p : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver p n K L) (hK : Bdd K) :
    ∃ (L₀ C : D Λ Y) (T : Tri L L₀ C) (φ₀ : DerivedArrowOver p n K L₀), φ₀.IsPush ∧ φ₀.comp T.a p n = φ ∧
      (Bdd L → Bdd C) ∧ (IsZero C → φ.IsPush) := by
  obtain ⟨L₀, φ₀, hφ₀, hL₀⟩ := exists_isPush_bdd p K hK n
  obtain ⟨ψ, hψ⟩ := (hφ₀ 0 n (by omega) L).2 φ
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone ψ
  refine ⟨L₀, C, T, φ₀, hφ₀, hψ, fun hL => T.bdd₃ hL hL₀, fun hC => ?_⟩
  have h1 : T.a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree T.a).2 (T.isCartesianOfDegree_a_iff.2 hC)
  rw [← hψ]
  exact DerivedArrowOver.IsPush.comp hφ₀ h1 _ _

theorem exists_pullback_comparison_triangle {p : X ⟶ Y} {n : ℤ} {K : D Λ X} {L L₀ C : D Λ Y} (T : Tri L L₀ C) (φ : DerivedArrowOver p n K L)
    (φ₀ : DerivedArrowOver p n K L₀) (h0 : φ₀.comp T.a p n = φ) {U XU : SmallScheme₂} (t : U ⟶ Y) (x : XU ⟶ X) (pU : XU ⟶ U)
    (sq : pU ≫ t = x ≫ p) {KU : D Λ XU} {LU : D Λ U} (ψ : DerivedArrowOver x 0 KU K) (χ : DerivedArrowOver t 0 LU L) (hχ : χ.IsCartesianOfDegree)
    (φU : DerivedArrowOver pU n KU LU) (φ₀U : DerivedArrowOver pU n KU ((derivedEtalePullback Λ t).obj L₀))
    (hU : φU.comp χ (x ≫ p) n sq = ψ.comp φ (x ≫ p) n)
    (h₀U : φ₀U.comp (DerivedArrowOver.cartesianArrow t L₀) (x ≫ p) n sq = ψ.comp φ₀ (x ≫ p) n) :
    ∃ TU : Tri LU ((derivedEtalePullback Λ t).obj L₀) ((derivedEtalePullback Λ t).obj C), φ₀U.comp TU.a pU n = φU := by
  obtain ⟨TU, hA⟩ := Tri.exists_pull (T' := T) t χ (DerivedArrowOver.cartesianArrow t L₀) (DerivedArrowOver.cartesianArrow t C)
    hχ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine ⟨TU, ?_⟩
  apply DerivedArrowOver.cancel3d hχ (ef := x ≫ p) (k := n) sq (by omega)
  rw [hU, DerivedArrowOver.comp_assoc φ₀U TU.a χ (ef := pU) (fg := t) (efg := x ≫ p) (a := n) (b := 0) (c := n)
    (by simp) (by simp) sq (by omega) (by omega) (by omega), hA.a,
    ← DerivedArrowOver.comp_assoc φ₀U (DerivedArrowOver.cartesianArrow t L₀) T.a (ef := x ≫ p) (fg := t) (efg := x ≫ p) (a := n) (b := 0) (c := n)
    sq (by simp) (by simp) (by omega) (by omega) (by omega), h₀U,
    DerivedArrowOver.comp_assoc ψ φ₀ T.a (ef := x ≫ p) (fg := p) (efg := x ≫ p) (a := n) (b := n) (c := n)
    rfl (by simp) (by simp) (by omega) (by omega) (by omega), h0]

theorem subsingleton_HP_cone_of_acyc_etale_local {p : X ⟶ Y} {n : ℤ} {K : D Λ X} {L L₀ C : D Λ Y} (T : Tri L L₀ C) (φ : DerivedArrowOver p n K L)
    (φ₀ : DerivedArrowOver p n K L₀) (h0 : φ₀.comp T.a p n = φ) {U XU : SmallScheme₂} (t : U ⟶ Y) (x : XU ⟶ X) (pU : XU ⟶ U)
    (sq : pU ≫ t = x ≫ p) {KU : D Λ XU} (ψ : DerivedArrowOver x 0 KU K)
    (φU : DerivedArrowOver pU n KU ((derivedEtalePullback Λ t).obj L)) (φ₀U : DerivedArrowOver pU n KU ((derivedEtalePullback Λ t).obj L₀))
    (hU : φU.comp (DerivedArrowOver.cartesianArrow t L) (x ≫ p) n sq = ψ.comp φ (x ≫ p) n)
    (h₀U : φ₀U.comp (DerivedArrowOver.cartesianArrow t L₀) (x ≫ p) n sq = ψ.comp φ₀ (x ≫ p) n)
    (a1 : φU.Acyc) (a2 : φ₀U.Acyc) (m : ℤ) : Subsingleton (PullbackHypercohomologyAlong C t m) := by
  obtain ⟨TU, key⟩ := exists_pullback_comparison_triangle T φ φ₀ h0 t x pU sq ψ (DerivedArrowOver.cartesianArrow t L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) φU φ₀U hU h₀U
  have a3 : TU.a.Acyc := DerivedArrowOver.Acyc.of_comp_left (α := φ₀U) (ef := pU) (d := n) (by simp) (by omega)
    (by rw [key]; exact a1) a2
  refine Tri.subsingleton_HH_of_bijective TU (fun k => ?_) m
  have := a3 k k (by omega)
  convert this using 1
  funext c
  exact (DerivedArrowOver.act_id_map _ c _).symm

theorem DerivedArrowOver.isPush_of_etale {S : SmallScheme₂} {p : X ⟶ S} {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L) (hK : Bdd K)
    (hL : Bdd L) (h : ∀ ⦃S' X' : SmallScheme₂⦄ (g : S' ⟶ S) [Etale g] [IsAffine S'] ⦃p' : X' ⟶ S'⦄ ⦃g' : X' ⟶ X⦄ ⦃K' L'⦄
      (φ' : DerivedArrowOver p' n K' L') (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver g 0 L' L), IsBC φ' φ ψ χ → φ'.Acyc) : φ.IsPush := by
  obtain ⟨L₀, C, T, φ₀, hφ₀, h0, hC, hz⟩ := push_cone3d φ hK
  refine hz (zero_of_nbhd3d C (hC hL) (fun {U} _ => IsAffine U) (fun V v _ x => ?_) (fun U u _ hU m => ?_))
  · obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := V) (x := x) (U := ⊤) (by simp)
    refine ⟨U, U.ι ≫ v, inferInstance, U.ι, hU, rfl, ?_⟩
    rw [U.range_ι]
    exact hx
  · have : IsAffine U := hU
    have sq : IsPullback (pullback.fst p u) (pullback.snd p u) p u := IsPullback.of_hasPullback _ _
    obtain ⟨φU, bU⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p u) K) (DerivedArrowOver.cartesianArrow u L)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    obtain ⟨φ₀U, b₀U⟩ := exists_isBC sq φ₀ (DerivedArrowOver.cartesianArrow (pullback.fst p u) K) (DerivedArrowOver.cartesianArrow u L₀)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact subsingleton_HP_cone_of_acyc_etale_local T φ φ₀ h0 u _ _ sq.w.symm (DerivedArrowOver.cartesianArrow (pullback.fst p u) K) φU φ₀U bU.w b₀U.w
      (h u φU _ _ bU) (DerivedArrowOver.IsPush.acyc (baseChangeAlong_etale p u φ₀U φ₀ _ _ b₀U hK hφ₀)) m

theorem DerivedArrowOver.isPush_of_cover {S : SmallScheme₂} {p : X ⟶ S} {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L) (hK : Bdd K)
    (h : ∀ s : S, ∃ (S' X' : SmallScheme₂) (g : S' ⟶ S) (_ : Etale g) (p' : X' ⟶ S') (g' : X' ⟶ X) (K' : _) (L' : _)
      (φ' : DerivedArrowOver p' n K' L') (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver g 0 L' L), s ∈ Set.range g ∧ IsBC φ' φ ψ χ ∧ φ'.IsPush) :
    φ.IsPush := by
  obtain ⟨L₀, C, T, φ₀, hφ₀, h0, -, hz⟩ := push_cone3d φ hK
  refine hz (isZero_of_small C fun x _ => ?_)
  obtain ⟨S', X', g, _, p', g', K', L', φ', ψ, χ, ⟨y, hy⟩, bc, hp⟩ := h x.pt
  obtain ⟨φ₀', b₀⟩ := exists_isBC bc.sq φ₀ ψ (DerivedArrowOver.cartesianArrow g L₀) bc.c₁ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p₀ : φ₀'.IsPush := baseChangeAlong_etale p g φ₀' φ₀ _ _ b₀ hK hφ₀
  obtain ⟨TU, key⟩ := exists_pullback_comparison_triangle T φ φ₀ h0 g g' p' bc.sq.w.symm ψ χ bc.c₂ φ' φ₀' bc.w b₀.w
  have hpa : TU.a.IsPush := DerivedArrowOver.IsPush.of_comp (φ := φ₀') (fg := p') (k := n) (by simp) (by omega)
    (by rw [key]; exact hp) p₀
  have hzero : IsZero ((derivedEtalePullback Λ g).obj C) := TU.isCartesianOfDegree_a_iff.1 ((DerivedArrowOver.isPush_iff_isCartesianOfDegree TU.a).1 hpa)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed g x.x y
    (hy.trans (congrArg x.x (Subsingleton.elim _ _)))
  exact IsZero.of_iso ((derivedEtalePullback Λ l).map_isZero hzero) ((derivedPullbackCompIso Λ l g x.x hl).app C).symm
end EtaleCohomologyTheory
