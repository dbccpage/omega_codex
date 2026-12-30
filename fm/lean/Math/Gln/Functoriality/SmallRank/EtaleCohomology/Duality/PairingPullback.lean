import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ComparisonArrowLimit
variable {Λ : Type} [Field Λ] {X Y Z V : SmallScheme₂} {T : DerivedTensorData Λ}

theorem toHom_transfer (h1 : DualityFormalProperties T) {ω₁ E₁ B₁ ω₂ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω₁ (T.ten E₁ B₁))
    (π₂ : DerivedArrowOver (𝟙 X) 0 ω₂ (T.ten E₂ B₂)) (w : DerivedArrowOver (𝟙 X) 0 ω₁ ω₂) (e : DerivedArrowOver (𝟙 X) 0 E₁ E₂) (b : DerivedArrowOver (𝟙 X) 0 B₁ B₂)
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (h : T.PairingLiesOver π₁ π₂ w e b) (m : ℤ)
    (H : Function.Bijective (T.toHom π₂ m)) : Function.Bijective (T.toHom π₁ m) := by
  have hA : Function.Bijective fun x : EtaleHypercohomology E₂ m => e.act x m :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree e).2 he).acyc m m (by omega)
  have hBc : Function.Bijective fun y : DerivedArrowOver (𝟙 X) m ω₁ B₁ => y.comp b (𝟙 X) m :=
    hb.bij (𝟙 X) (𝟙 X) (by simp) m m (by omega) ω₁
  have hCw : Function.Bijective fun y : DerivedArrowOver (𝟙 X) m ω₂ B₂ => w.comp y (𝟙 X) m :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree w).2 hw).bij (𝟙 X) (𝟙 X) (by simp) m m (by omega) B₂
  have key : (fun y : DerivedArrowOver (𝟙 X) m ω₁ B₁ => y.comp b (𝟙 X) m) ∘ (T.toHom π₁ m) ∘ (fun x : EtaleHypercohomology E₂ m => e.act x m) =
      (fun y : DerivedArrowOver (𝟙 X) m ω₂ B₂ => w.comp y (𝟙 X) m) ∘ (T.toHom π₂ m) := by
    funext x
    exact h1.toHomOver π₁ π₂ w e b h m x
  have h3 := hCw.comp H
  rw [← key] at h3
  have h4 := (Function.Bijective.of_comp_iff' hBc _).1 h3
  exact (Function.Bijective.of_comp_iff _ hA).1 h4

theorem pairingOver_of_comp (h1 : DualityFormalProperties T) {g₁ : X ⟶ Z} {g₂ : Y ⟶ Z} {a : X ⟶ Y} (ha : a ≫ g₂ = g₁)
    {ω₁ E₁ B₁ : D Λ X} {ω₂ E₂ B₂ : D Λ Y} {ω E B : D Λ Z}
    (π₁ : DerivedArrowOver (𝟙 X) 0 ω₁ (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 Y) 0 ω₂ (T.ten E₂ B₂)) (π : DerivedArrowOver (𝟙 Z) 0 ω (T.ten E B))
    (w₁ : DerivedArrowOver g₁ 0 ω₁ ω) (e₁ : DerivedArrowOver g₁ 0 E₁ E) (b₁ : DerivedArrowOver g₁ 0 B₁ B) (w₂ : DerivedArrowOver g₂ 0 ω₂ ω) (e₂ : DerivedArrowOver g₂ 0 E₂ E)
    (b₂ : DerivedArrowOver g₂ 0 B₂ B) (w : DerivedArrowOver a 0 ω₁ ω₂) (e : DerivedArrowOver a 0 E₁ E₂) (b : DerivedArrowOver a 0 B₁ B₂)
    (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (he₁ : e₁.IsCartesianOfDegree) (hb₁ : b₁.IsCartesianOfDegree)
    (h₁ : T.PairingLiesOver π₁ π w₁ e₁ b₁) (h₂ : T.PairingLiesOver π₂ π w₂ e₂ b₂)
    (cw : w.comp w₂ g₁ 0 = w₁) (ce : e.comp e₂ g₁ 0 = e₁) (cb : b.comp b₂ g₁ 0 = b₁) : T.PairingLiesOver π₁ π₂ w e b := by
  obtain ⟨π'', hO, -⟩ := h1.overExists π₂ w e b he hb
  have h3 := h1.overComp₂ ha π'' π₂ π w e b w₂ e₂ b₂ hO h₂
  rw [cw, ce, cb] at h3
  have : π'' = π₁ := (h1.overExists π w₁ e₁ b₁ he₁ hb₁).unique h3 h₁
  exact this ▸ hO

def pc (h1 : DualityFormalProperties T) {ω E B : D Λ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (t : Y ⟶ V) :
    DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ t).obj ω) (T.ten ((derivedEtalePullback Λ t).obj E) ((derivedEtalePullback Λ t).obj B)) :=
  (h1.overExists π (DerivedArrowOver.cartesianArrow t ω) (DerivedArrowOver.cartesianArrow t E) (DerivedArrowOver.cartesianArrow t B) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)).exists.choose

theorem ov_pc_cart (h1 : DualityFormalProperties T) {ω E B : D Λ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (t : Y ⟶ V) :
    T.PairingLiesOver (pc h1 π t) π (DerivedArrowOver.cartesianArrow t ω) (DerivedArrowOver.cartesianArrow t E) (DerivedArrowOver.cartesianArrow t B) :=
  (h1.overExists π (DerivedArrowOver.cartesianArrow t ω) (DerivedArrowOver.cartesianArrow t E) (DerivedArrowOver.cartesianArrow t B) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)).exists.choose_spec

theorem pairingOver_pullbackPairing (h1 : DualityFormalProperties T) {ω E B : D Λ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) {t₁ : X ⟶ V} {t₂ : Y ⟶ V} (a : X ⟶ Y)
    (h : a ≫ t₂ = t₁) : T.PairingLiesOver (pc h1 π t₁) (pc h1 π t₂) (DerivedArrowOver.tr ω a t₂ t₁ h) (DerivedArrowOver.tr E a t₂ t₁ h) (DerivedArrowOver.tr B a t₂ t₁ h) :=
  pairingOver_of_comp h1 h _ _ π _ _ _ _ _ _ _ _ _ (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (ov_pc_cart h1 π t₁) (ov_pc_cart h1 π t₂) (DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _) (DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _)
    (DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _)

def PulledBackPairingHom (h1 : DualityFormalProperties T) {ω E B : D Λ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (t : Y ⟶ V) (m : ℤ) (x : PullbackHypercohomologyAlong E t m) :
    DerivedArrowOver t m ((derivedEtalePullback Λ t).obj ω) B :=
  (T.toHom (pc h1 π t) m x).comp (DerivedArrowOver.cartesianArrow t B) t m

theorem pulledBackPairingHom_zero (h1 : DualityFormalProperties T) {ω E B : D Λ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (t : Y ⟶ V) (m : ℤ) :
    PulledBackPairingHom h1 π t m 0 = 0 := by
  simp [PulledBackPairingHom]

theorem Ph_restriction (h1 : DualityFormalProperties T) {ω E B : D Λ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) {t₁ : X ⟶ V} {t₂ : Y ⟶ V} (a : X ⟶ Y)
    (h : a ≫ t₂ = t₁) (m : ℤ) (x : PullbackHypercohomologyAlong E t₂ m) :
    PulledBackPairingHom h1 π t₁ m (x.res a t₁ h) = (DerivedArrowOver.tr ω a t₂ t₁ h).comp (PulledBackPairingHom h1 π t₂ m x) t₁ m h := by
  have h3 := h1.toHomOver _ _ _ _ _ (pairingOver_pullbackPairing h1 π a h) m x
  unfold PulledBackPairingHom
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr ω a t₂ t₁ h) _ _ (ef := a) (fg := t₂) (efg := t₁) (a := m) (b := m) (c := m)
    (by simp) (by simp) h (by omega) (by omega) (by omega), ← h3, ← DerivedArrowOver.tr_comp_cart_eq_cart B a t₂ t₁ h,
    DerivedArrowOver.comp_assoc _ _ _ (ef := a) (fg := t₁) (efg := t₁) (a := m) (b := 0) (c := m) (by simp) h h
      (by omega) (by omega) (by omega)]
  rfl

theorem bijective_Ph_iff_bijective_toHom (h1 : DualityFormalProperties T) {ω E B : D Λ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (t : Y ⟶ V) (m : ℤ) :
    Function.Bijective (PulledBackPairingHom h1 π t m) ↔ Function.Bijective (T.toHom (pc h1 π t) m) :=
  Function.Bijective.of_comp_iff' (f := fun y : DerivedArrowOver (𝟙 Y) m ((derivedEtalePullback Λ t).obj ω) ((derivedEtalePullback Λ t).obj B) =>
    y.comp (DerivedArrowOver.cartesianArrow t B) t m) ((DerivedArrowOver.cart_isCartesianOfDegree t B).bij (𝟙 Y) t (by simp) m m (by omega) _) _

theorem res_zero {K : D Λ X} {T₁ T₂ : SmallScheme₂} {a : T₁ ⟶ X} {n : ℤ} (b : T₂ ⟶ T₁) (a' : T₂ ⟶ X) (h : b ≫ a = a') :
    PullbackHypercohomologyAlong.res (K := K) (a := a) (n := n) 0 b a' h = 0 :=
  (DerivedArrowOver.actLinearMap (DerivedArrowOver.tr K b a a' h) n n (by omega)).map_zero

theorem res_congr {K : D Λ X} {T₁ T₂ : SmallScheme₂} {a : T₁ ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n) {b b' : T₂ ⟶ T₁} (e : b = b')
    {a' : T₂ ⟶ X} (h : b ≫ a = a') (h' : b' ≫ a = a') : c.res b a' h = c.res b' a' h' := by
  subst e; rfl

theorem lim_canon (h1 : DualityFormalProperties T) (hL : StLimHom Λ) [IsQuasiCompactSeparated V] [IsNoetherian V] {ω E B : D Λ V}
    (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (hd : T.IsDual π) (hB : IsConstructibleComplex B) (hω : Bdd ω) (hE : Bdd E)
    {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over V) (c : Cone F) (hc : IsLimit c)
    [hq : ∀ i, IsQuasiCompactSeparated (F.obj i).left] [ha : ∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    (hF : ∀ i, Etale (F.obj i).hom) (m : ℤ) : Function.Bijective (T.toHom (pc h1 π c.pt.hom) m) := by
  have hi : ∀ i, Function.Bijective (PulledBackPairingHom h1 π (F.obj i).hom m) := fun i => by
    have := hF i
    refine (bijective_Ph_iff_bijective_toHom h1 π _ m).2 (h1.toHom_bij _ m ?_)
    exact T.et (F.obj i).hom _ π _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (ov_pc_cart h1 π _) hd
  have hLm := hL I F c hc hq (fun _ _ a => ha a) B ω hB hω m
  have inj : Function.Injective (T.toHom (pc h1 π c.pt.hom) m) := by
    refine (injective_iff_map_eq_zero (T.toHom (pc h1 π c.pt.hom) m)).2 fun x hx => ?_
    have h0 : PulledBackPairingHom h1 π c.pt.hom m x = 0 := by simp [PulledBackPairingHom, hx]
    obtain ⟨i, y, rfl⟩ := lim_surj F c hc E hE m x
    obtain ⟨j, a, hj⟩ := hLm.2 i (PulledBackPairingHom h1 π _ m y)
      ((Ph_restriction h1 π (t₁ := c.pt.hom) (t₂ := (F.obj i).hom) (c.π.app i).left (Over.w _) m y).symm.trans h0)
    have hj' := (Ph_restriction h1 π (t₁ := (F.obj j).hom) (t₂ := (F.obj i).hom) (F.map a).left (Over.w _) m y).trans hj
    have hz := (hi j).1 (hj'.trans (pulledBackPairingHom_zero h1 π _ m).symm)
    have e : (c.π.app j).left ≫ (F.map a).left = (c.π.app i).left := congrArg CommaMorphism.left (c.w a)
    have e2 : y.res (c.π.app i).left c.pt.hom (Over.w _) =
        (y.res (F.map a).left (F.obj j).hom (Over.w _)).res (c.π.app j).left c.pt.hom (Over.w _) := by
      rw [PullbackHypercohomologyAlong.res_res]
      exact res_congr y e.symm _ _
    exact e2.trans (by rw [hz]; exact res_zero _ _ _)
  have sur : Function.Surjective (PulledBackPairingHom h1 π c.pt.hom m) := fun y => by
    obtain ⟨i, y', hy⟩ := hLm.1 y
    obtain ⟨x, rfl⟩ := (hi i).2 y'
    exact ⟨x.res (c.π.app i).left c.pt.hom (Over.w _), (Ph_restriction h1 π (t₁ := c.pt.hom) (t₂ := (F.obj i).hom) (c.π.app i).left (Over.w _) m x).trans hy⟩
  refine (bijective_Ph_iff_bijective_toHom h1 π _ m).1 ⟨?_, sur⟩
  exact ((DerivedArrowOver.cart_isCartesianOfDegree c.pt.hom B).bij (𝟙 _) c.pt.hom (by simp) m m (by omega) _).1.comp inj
end ComparisonArrowLimit
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace PairingPullbackLimit
variable {Λ : Type} [Field Λ] {X : SmallScheme₂}

theorem card_dual [Finite Λ] (V : Type*) [AddCommGroup V] [Module Λ V] [Finite V] :
    Nat.card (Module.Dual Λ V) = Nat.card V := by
  have : Module.Finite Λ V := Module.Finite.of_finite
  exact (Nat.card_congr (Module.finBasis Λ V).toDualEquiv.toEquiv).symm

theorem vanishesOn_compl_univ (B : D Λ X) : VanOn B (Set.univ : Set X)ᶜ := fun _ hx => absurd (Set.mem_univ _) hx

theorem card_cohomology_eq_of_isDual [Finite Λ] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {ω E B : D Λ X} {e : ℤ} (t : EtaleHypercohomology ω e →ₗ[Λ] Λ)
    (perf : PerfOn Set.univ t) (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (hd : T.IsDual π) (hB : Bd B) (m i : ℤ) (h : m + i = e)
    [Finite (EtaleHypercohomology B i)] : Nat.card (EtaleHypercohomology E m) = Nat.card (EtaleHypercohomology B i) := by
  obtain ⟨a, b, ha, hb⟩ := hB
  have b1 := h1.toHom_bij π m hd
  have b2 := perf B a b (vanishesOn_compl_univ B) i m h
  rw [Nat.card_congr (Equiv.ofBijective _ b1), Nat.card_congr (Equiv.ofBijective _ b2), card_dual]

theorem act_inj (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {ω E B E₂ : D Λ X} {e : ℤ} (t : EtaleHypercohomology ω e →ₗ[Λ] Λ)
    (perf : PerfOn Set.univ t) (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (hd : T.IsDual π) (hB : Bd B)
    (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ E)) (ev : DerivedArrowOver (𝟙 X) 0 E₂ B) (hev : T.Adj π₂ (T.flip π) (DerivedArrowOver.id E) ev) (i : ℤ) :
    Function.Injective fun x : EtaleHypercohomology B i => ev.act x i := by
  obtain ⟨a, b, ha, hb⟩ := hB
  refine (injective_iff_map_eq_zero (ev.actLinearMap i i (by omega))).2 fun x hx => ?_
  have hx' : ev.act x i = 0 := hx
  have k := h1.toHom_adj π₂ (T.flip π) _ _ hev i x
  rw [hx', map_zero, DerivedArrowOver.comp_id] at k
  refine (Module.forall_dual_apply_eq_zero_iff Λ x).1 fun φ => ?_
  obtain ⟨v, rfl⟩ := (perf B a b (vanishesOn_compl_univ B) i (e - i) (by omega)).2 φ
  obtain ⟨z, rfl⟩ := (h1.toHom_bij π (e - i) hd).2 v
  have := h1.toHom_van π i (e - i) e (by omega) x z k.symm
  show t (DerivedArrowOver.act _ x e _) = 0
  rw [this, map_zero]

theorem subsingleton_cohomology_cone_of_bijective {B E₂ C : D Λ X} (R : Tri B E₂ C)
    (hb : ∀ n, Function.Bijective fun x : EtaleHypercohomology B n => R.a.act x n) (n : ℤ) : Subsingleton (EtaleHypercohomology C n) := by
  have z0 : ∀ k : ℤ, R.a.act (0 : EtaleHypercohomology B k) k = 0 := fun k => (R.a.actLinearMap k k (by omega)).map_zero
  have key : ∀ x : EtaleHypercohomology C n, x = 0 := fun x => by
    have h0 : R.a.comp (R.c.comp x (𝟙 X) (1 + n)) (𝟙 X) (1 + n) = 0 :=
      (DerivedArrowOver.comp_assoc R.a R.c x (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (a := 1) (b := 1 + n)
        (c := 1 + n) (by omega) rfl rfl).symm.trans (by rw [R.a_c, DerivedArrowOver.zero_comp])
    have h0' : R.a.act (R.c.comp x (𝟙 X) (1 + n)) (1 + n) = 0 := by rw [DerivedArrowOver.act_id_map]; exact h0
    have h1 : R.c.comp x (𝟙 X) (1 + n) = 0 := (hb (1 + n)).1 (h0'.trans (z0 _).symm)
    obtain ⟨y, rfl⟩ := R.ex₃ n (1 + n) rfl _ x h1
    obtain ⟨z, rfl⟩ := (hb n).2 y
    show R.b.comp (R.a.act z n) (𝟙 X) n = 0
    rw [DerivedArrowOver.act_id_map]
    exact (DerivedArrowOver.comp_assoc R.b R.a z (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (a := 0) (b := n)
      (c := n) (by omega) (by omega) (by omega)).symm.trans (by rw [R.b_a, DerivedArrowOver.zero_comp])
  exact ⟨fun u v => by rw [key u, key v]⟩

end PairingPullbackLimit

theorem stGlob5 {Λ} [Field Λ] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (hCD : ConstructibleComplexCalculus Λ) (hS : ClosedPointSupportedSheaves Λ) (h4 : StGlob4 T) : StGlob5 T := by
  intro hΛ X ω G E B π hd hB
  letI := G.fld
  have := G.cl
  have := G.qs
  have := G.lft
  have hE := h4 hΛ G π hd hB
  refine ⟨hE, ?_⟩
  obtain ⟨E₂, π₂, hd₂⟩ := T.ex ω E G.bdd
  have hE₂ := h4 hΛ G π₂ hd₂ hE
  obtain ⟨ev, hev, -⟩ := h1.adj_ex π₂ (T.flip π) (DerivedArrowOver.id E) hd₂
  refine (h1.adjoint_isCartesian π₂ (T.flip π) _ ev hev (DerivedArrowOver.id_isCartesianOfDegree _) hd₂).2 ?_
  obtain ⟨C, R, rfl⟩ := Tri.exists_cone ev
  refine R.isCartesianOfDegree_a_iff.2 ?_
  have bd : ∀ {K : D Λ X}, IsConstructibleComplex K → Bdd K := fun h => by
    obtain ⟨⟨a, b, ha, -⟩, -⟩ := h
    exact ⟨a, ha⟩
  have hz : ∀ i, IsZero ((derivedEtalePullback Λ (G.g i)).obj C) := by
    intro i
    have := G.qc i
    have cc : ∀ K : D Λ X, (DerivedArrowOver.cartesianArrow (G.g i) K).IsCartesianOfDegree := fun K => DerivedArrowOver.cart_isCartesianOfDegree _ _
    have cB := hCD.cart (G.g i) (DerivedArrowOver.cartesianArrow (G.g i) B) (cc B) hB
    obtain ⟨π', hπ', -⟩ := h1.overExists π (DerivedArrowOver.cartesianArrow (G.g i) ω) (DerivedArrowOver.cartesianArrow (G.g i) E) (DerivedArrowOver.cartesianArrow (G.g i) B) (cc _) (cc _)
    obtain ⟨ρ', hρ', -⟩ := h1.overExists π₂ (DerivedArrowOver.cartesianArrow (G.g i) ω) (DerivedArrowOver.cartesianArrow (G.g i) E₂) (DerivedArrowOver.cartesianArrow (G.g i) E) (cc _) (cc _)
    have d1 : T.IsDual π' := G.dp i π' π _ _ _ (cc _) (cc _) (cc _) hπ' G.bdd hB hd
    have d2 : T.IsDual ρ' := G.dp i ρ' π₂ _ _ _ (cc _) (cc _) (cc _) hρ' G.bdd hE hd₂
    have d3 := (G.auxiliaryComponent₄ i π' d1 cB).2
    obtain ⟨R', hA⟩ := Tri.exists_pull R (G.g i) (DerivedArrowOver.cartesianArrow (G.g i) B) (DerivedArrowOver.cartesianArrow (G.g i) E₂) (DerivedArrowOver.cartesianArrow (G.g i) C) (cc _) (cc _) (cc _)
    have adj : T.Adj ρ' (T.flip π') (DerivedArrowOver.id _) R'.a :=
      h1.over_adj ρ' (T.flip π') π₂ (T.flip π) (DerivedArrowOver.cartesianArrow (G.g i) ω) (DerivedArrowOver.cartesianArrow (G.g i) E₂) (DerivedArrowOver.cartesianArrow (G.g i) E)
        (DerivedArrowOver.cartesianArrow (G.g i) B) (DerivedArrowOver.cartesianArrow (G.g i) E) _ _ _ _ hρ' ((h1.over_flip _ _ _ _ _).1 hπ') (cc _) (cc _) hev
        (by simp) hA.a
    exact R'.isCartesianOfDegree_a_iff.1 ((h1.adjoint_isCartesian _ _ _ _ adj (DerivedArrowOver.id_isCartesianOfDegree _) d2).1 d3)
  have hv : VanOn C {x | ¬ IsClosed ({x} : Set X)} := by
    intro x hx
    obtain ⟨i, y, hy⟩ := G.cov x.pt hx
    obtain ⟨z, hzy, -⟩ := exists_small y
    refine isZero_of_pt_eq C (z.map (G.g i)) x ?_ ?_
    · rw [← hy, ← hzy]
      show (z.x ≫ G.g i) (IsLocalRing.closedPoint z.Ω) = G.g i (z.x (IsLocalRing.closedPoint z.Ω))
      simp
      rfl
    · exact DualityAlongPushforward.isZero_derivedEtalePullback_comp rfl (hz i)
  have hbij : ∀ n, Function.Bijective fun x : EtaleHypercohomology B n => R.a.act x n := by
    intro n
    have := G.fin B hB n
    have := G.fin E₂ hE₂ n
    have := G.fin E hE (G.e - n)
    have c1 := PairingPullbackLimit.card_cohomology_eq_of_isDual T h1 G.t G.perf π₂ hd₂ hE.1 n (G.e - n) (by omega)
    have c2 := PairingPullbackLimit.card_cohomology_eq_of_isDual T h1 G.t G.perf π hd hB.1 (G.e - n) n (by omega)
    exact (PairingPullbackLimit.act_inj T h1 G.t G.perf π hd hB.1 π₂ R.a hev n).bijective_of_nat_card_le (by rw [c1, c2])
  exact isZero_of_skyscraper_acyclic hS G.f C (Tri.bdd₃ R (bd hB) (bd hE₂)) hv (PairingPullbackLimit.subsingleton_cohomology_cone_of_bijective R hbij)

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace OpenDirectImageConstructible
variable {Λ : Type} [Field Λ]

theorem sep_of {X Y : SmallScheme₂} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by
    have : IsSeparated (f ≫ terminal.from Y) := inferInstance
    rwa [terminal.comp_from] at this⟩

theorem quasiSeparated_pp (κ : Type) [Field κ] (N : ℕ) : IsQuasiCompactSeparated (PP κ N) :=
  ⟨(quasiCompact_iff_compactSpace (ProjSpace.π κ N)).1 inferInstance, sep_of (ProjSpace.π κ N)⟩

theorem projectiveSpace_isNoetherian (κ : Type) [Field κ] (N : ℕ) : IsNoetherian (PP κ N) :=
  have := quasiSeparated_pp κ N
  { __ := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π κ N) }

theorem constructible_push_of_biduality (T : DerivedTensorData Λ) (h2 : DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ) (hO : BidualityRestrictsToOpen T) {U X : SmallScheme₂} [IsQuasiCompactSeparated X] [IsNoetherian X]
    {ω : D Λ X} (hω : Bdd ω) (hB : T.Bid ω) (a : U ⟶ X) [IsOpenImmersion a] {K : D Λ U} {L : D Λ X}
    (φ : DerivedArrowOver a 0 K L) (hφ : φ.IsPush) (hK : IsConstructibleComplex K) : IsConstructibleComplex L := by
  have hc := DerivedArrowOver.cart_isCartesianOfDegree a ω
  obtain ⟨G, π, hπ⟩ := T.ex _ K (hc.bdd hω)
  obtain ⟨hG, hf⟩ := hO a _ hc hω hB π hπ hK
  obtain ⟨G', b, hb, -, -⟩ := exists_isExt0 a G
  obtain ⟨π', -, hπ'⟩ := h2.ext0 a (T.flip π) _ φ b hc hφ hb hf
  exact (hB π' hπ' (hCD.ext0 a b hb hG)).1

theorem bdd_done (X : SmallScheme₂) : Bdd (done Λ X) := bounded_single₂ _

theorem biduality_affineSpace {l : ℕ} (T : DerivedTensorData Λ) (hO : BidualityRestrictsToOpen T) (hG : StGeo) (hP : BidualityProjectiveSpace T l) (κ : Type) [Field κ] [IsAlgClosed κ]
    (hl : (l : κ) ≠ 0) (M : ℕ) : T.Bid (done Λ (Sp (MvPolynomial (Fin M) κ))) := by
  obtain ⟨j, hj, -⟩ := (hG κ M).1 _ _ (isAff_spec κ (Fin M))
  have := quasiSeparated_pp κ M
  have := projectiveSpace_isNoetherian κ M
  exact hO j (DerivedArrowOver.u j) (DerivedArrowOver.cst_isCartesianOfDegree _) (bdd_done _) (hP M κ hl _ ⟨0, DerivedArrowOver.id _, DerivedArrowOver.id_isCartesianOfDegree _⟩)

theorem exists_closed {κ R : Type} [Field κ] [CommRing R] (f : Sp R ⟶ Sp κ) [LocallyOfFiniteType f] :
    ∃ (M : ℕ) (i : Sp R ⟶ Sp (MvPolynomial (Fin M) κ)), IsClosedImmersion i := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = f := ⟨Spec.preimage f, Spec.map_preimage f⟩
  have hψ : ψ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 ‹_›
  let _ := ψ.hom.toAlgebra
  have : Algebra.FiniteType κ R := hψ
  obtain ⟨M, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  exact ⟨M, specMapOfRingHom₂ g.toRingHom, IsClosedImmersion.spec_of_surjective _ hg⟩

theorem cons_affine {l : ℕ} (T : DerivedTensorData Λ) (h2 : DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ) (hPF : StPushFin Λ) (hO : BidualityRestrictsToOpen T) (hG : StGeo)
    (hP : BidualityProjectiveSpace T l) (κ : Type) [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {R : Type} [CommRing R] {U : SmallScheme₂}
    (f : Sp R ⟶ Sp κ) [LocallyOfFiniteType f] (a : U ⟶ Sp R) [IsOpenImmersion a] {K : D Λ U} {L : D Λ (Sp R)}
    (φ : DerivedArrowOver a 0 K L) (hφ : φ.IsPush) (hK : IsConstructibleComplex K) : IsConstructibleComplex L := by
  obtain ⟨M, i, hi⟩ := exists_closed f
  have hB := biduality_affineSpace (Λ := Λ) T hO hG hP κ hl M
  obtain ⟨O, hOo, hOe⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.1 a.opensRange.isOpen
  let U' : (Sp (MvPolynomial (Fin M) κ)).Opens := ⟨O, hOo⟩
  have hU' : i ⁻¹ᵁ U' = a.opensRange := TopologicalSpace.Opens.ext hOe
  have hr : Set.range (a ≫ i) ⊆ Set.range U'.ι := by
    rintro _ ⟨x, rfl⟩
    have h : a x ∈ i ⁻¹ᵁ U' := hU' ▸ (⟨x, rfl⟩ : a x ∈ a.opensRange)
    rw [Scheme.Opens.range_ι]
    simpa using h
  let i' := IsOpenImmersion.lift U'.ι (a ≫ i) hr
  have hw : i' ≫ U'.ι = a ≫ i := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback i' a U'.ι i :=
    IsOpenImmersion.isPullback i' a U'.ι i hw.symm (by rw [Scheme.Opens.opensRange_ι, hU'])
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip hi
  have : CompactSpace U'.toScheme := isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact _)
  have : IsQuasiCompactSeparated U'.toScheme := ⟨inferInstance, sep_of U'.ι⟩
  have : IsNoetherian U'.toScheme := { __ := isLocallyNoetherian_of_isOpenImmersion U'.ι }
  obtain ⟨b, c, hb, hc⟩ := hK.1
  obtain ⟨K', φ', hK'b, hφ'⟩ := DerivedArrowOver.exists_push (Λ := Λ) i' K b
  have hK' : IsConstructibleComplex K' := ((hPF i').2 φ' hφ').1 hK
  obtain ⟨L', φ'', -, hφ''⟩ := DerivedArrowOver.exists_push (Λ := Λ) U'.ι K' b
  have hL' : IsConstructibleComplex L' := constructible_push_of_biduality T h2 hCD hO (bdd_done _) hB U'.ι φ'' hφ'' hK'
  obtain ⟨d, hd⟩ := hφ.bdd ⟨b, hb⟩
  obtain ⟨L₂, ψ, -, hψ⟩ := DerivedArrowOver.exists_push (Λ := Λ) i L d
  obtain ⟨e, he, -⟩ := push_unique (hφ.comp hψ (fg := a ≫ i) rfl (add_zero 0)) (hφ'.comp hφ'' hw (add_zero 0))
  exact ((hPF i).2 ψ hψ).2 ((hCD.iso e he).2 hL')
end OpenDirectImageConstructible

theorem openPushforwardConstructible_of_biduality {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (h2 : DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ)
    (hPF : StPushFin Λ) (hG : StGeo) (hO : BidualityRestrictsToOpen T) (hP : BidualityProjectiveSpace T l) : OpenPushforwardConstructible Λ l := by
  intro κ _ _ hl U Y _ f _ a _ K L φ hφ hK
  have cov : ∀ y : Y, ∃ (R : CommRingCat.{0}) (g : Spec R ⟶ Y), IsOpenImmersion g ∧ y ∈ Set.range g := by
    intro y
    obtain ⟨V, hV, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
    exact ⟨_, hV.fromSpec, inferInstance, by rwa [hV.range_fromSpec]⟩
  choose R g hg hy using cov
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => Set.range (g y))
    (fun y _ => (g y).isOpenEmbedding.isOpen_range.mem_nhds (hy y))
  have hKb : Bdd K := by
    obtain ⟨b, c, hb, hc⟩ := hK.1
    exact ⟨b, hb⟩
  have he : ∀ y : t, Etale (g y) := fun y => inferInstance
  refine hCD.loc L t (fun y => Sp (R y)) (fun y => g y) (fun y => ?_) ?_
  · have sq := IsPullback.of_hasPullback a (g y)
    have : QuasiCompact (g y) := inferInstance
    obtain ⟨φ', H⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow _ K) (DerivedArrowOver.cartesianArrow _ L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact OpenDirectImageConstructible.cons_affine T h2 hCD hPF hO hG hP κ hl (g y ≫ f) (pullback.snd a (g y)) φ'
      (baseChangeAlong_etale a (g y) φ' φ _ _ H hKb hφ) (hCD.cart _ (DerivedArrowOver.cartesianArrow _ K) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hK)
  · intro x hx
    exfalso
    apply hx
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x.pt))
    exact Set.mem_iUnion.2 ⟨⟨y, hyt⟩, hxy⟩
end EtaleDuality
end
end
