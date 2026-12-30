import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietorisSquare
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X T : SmallScheme₂}

def compRightLinearMap {X' Y Z : SmallScheme₂} {f : X' ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X'} {L : D Λ Y} {M : D Λ Z}
    (ψ : DerivedArrowOver g m L M) (fg : X' ⟶ Z) (k : ℤ) (h : f ≫ g = fg) (hk : n + m = k) : DerivedArrowOver f n K L →ₗ[Λ] DerivedArrowOver fg k K M where
  toFun x := x.comp ψ fg k h hk
  map_add' x y := DerivedArrowOver.add_comp _ _ _ _ _
  map_smul' r x := DerivedArrowOver.smul_comp _ _ _ _ _

def compLeftLinearMap {X' Y Z : SmallScheme₂} {f : X' ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X'} {L : D Λ Y} {M : D Λ Z}
    (φ : DerivedArrowOver f n K L) (fg : X' ⟶ Z) (k : ℤ) (h : f ≫ g = fg) (hk : n + m = k) : DerivedArrowOver g m L M →ₗ[Λ] DerivedArrowOver fg k K M where
  toFun x := φ.comp x fg k h hk
  map_add' x y := DerivedArrowOver.comp_add _ _ _ _ _
  map_smul' r x := DerivedArrowOver.comp_smul _ _ _ _ _

theorem trBij3e {A : SmallScheme₂} {j : A ⟶ T} [IsOpenImmersion j] {J : D Λ T} {ψ : DerivedArrowOver j 0 (done Λ A) J}
    (hψ : ψ.IsExt0) (K : D Λ X) (t : T ⟶ X) (s : A ⟶ X) (hs : j ≫ t = s) (n : ℤ) :
    Function.Bijective fun x : DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) J => (DerivedArrowOver.tr K j t s hs).comp x j n :=
  hψ.bijective_cartesian_comp_of_ext0 (show IsPullback j (𝟙 A) (𝟙 T) j from IsPullback.of_vert_isIso ⟨by simp⟩) _ (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) n j (by simp)

def theta3e {A : SmallScheme₂} {j : A ⟶ T} [IsOpenImmersion j] {J : D Λ T} {ψ : DerivedArrowOver j 0 (done Λ A) J}
    (hψ : ψ.IsExt0) (K : D Λ X) (t : T ⟶ X) (s : A ⟶ X) (hs : j ≫ t = s) (n : ℤ) :
    PullbackHypercohomologyAlong K s n ≃ₗ[Λ] DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) J :=
  (LinearEquiv.ofBijective (compRightLinearMap ψ j n (by simp) (add_zero n)) (hψ.1.bij (𝟙 A) j (by simp) n n (add_zero n) _)).trans
    (LinearEquiv.ofBijective (compLeftLinearMap (DerivedArrowOver.tr K j t s hs) j n (by simp) (zero_add n)) (trBij3e hψ K t s hs n)).symm

theorem theta_spec3e {A : SmallScheme₂} {j : A ⟶ T} [IsOpenImmersion j] {J : D Λ T} {ψ : DerivedArrowOver j 0 (done Λ A) J}
    (hψ : ψ.IsExt0) (K : D Λ X) (t : T ⟶ X) (s : A ⟶ X) (hs : j ≫ t = s) (n : ℤ) (x : PullbackHypercohomologyAlong K s n) :
    (DerivedArrowOver.tr K j t s hs).comp (theta3e hψ K t s hs n x) j n = x.comp ψ j n :=
  (LinearEquiv.ofBijective (compLeftLinearMap (DerivedArrowOver.tr K j t s hs) j n (by simp) (zero_add n)) (trBij3e hψ K t s hs n)).apply_symm_apply
    (x.comp ψ j n)

theorem theta_eq_of_tr_comp {A : SmallScheme₂} {j : A ⟶ T} [IsOpenImmersion j] {J : D Λ T} {ψ : DerivedArrowOver j 0 (done Λ A) J}
    (hψ : ψ.IsExt0) (K : D Λ X) (t : T ⟶ X) (s : A ⟶ X) (hs : j ≫ t = s) {n : ℤ} {x : PullbackHypercohomologyAlong K s n}
    {y : DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) J} (H : (DerivedArrowOver.tr K j t s hs).comp y j n = x.comp ψ j n) :
    theta3e hψ K t s hs n x = y :=
  (trBij3e hψ K t s hs n).1 ((theta_spec3e hψ K t s hs n x).trans H.symm)

theorem tr_comp_tr₂ (K : D Λ X) {A₁ A₂ : SmallScheme₂} (g : A₂ ⟶ A₁) (j₁ : A₁ ⟶ T) (t : T ⟶ X) (s₁ : A₁ ⟶ X)
    (s₂ : A₂ ⟶ X) (j₂ : A₂ ⟶ T) (hs₁ : j₁ ≫ t = s₁) (hs₂ : g ≫ s₁ = s₂) (hj : g ≫ j₁ = j₂) (hs : j₂ ≫ t = s₂) :
    (DerivedArrowOver.tr K g s₁ s₂ hs₂).comp (DerivedArrowOver.tr K j₁ t s₁ hs₁) j₂ 0 hj = DerivedArrowOver.tr K j₂ t s₂ hs := by
  apply ((DerivedArrowOver.cart_isCartesianOfDegree t K).bij j₂ s₂ hs 0 0 (add_zero 0) _).1
  beta_reduce
  rw [DerivedArrowOver.comp_assoc _ _ _ (fg := s₁) hj hs₁ hs (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart,
    DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.tr_comp_cart_eq_cart]

theorem tr_comp_comp_eq_res_comp (K : D Λ X) (t : T ⟶ X) {A₁ A₂ : SmallScheme₂} {j₁ : A₁ ⟶ T} {s₁ : A₁ ⟶ X} (hs₁ : j₁ ≫ t = s₁)
    {J₁ J₂ : D Λ T} {ψ₁ : DerivedArrowOver j₁ 0 (done Λ A₁) J₁} {n : ℤ} {y : DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) J₁} {x : PullbackHypercohomologyAlong K s₁ n}
    (R : (DerivedArrowOver.tr K j₁ t s₁ hs₁).comp y j₁ n = x.comp ψ₁ j₁ n) (g : A₂ ⟶ A₁) {j₂ : A₂ ⟶ T} (hj : g ≫ j₁ = j₂)
    {s₂ : A₂ ⟶ X} (hs₂ : g ≫ s₁ = s₂) (hs : j₂ ≫ t = s₂) {ψ₂ : DerivedArrowOver j₂ 0 (done Λ A₂) J₂}
    {κ : DerivedArrowOver (𝟙 T) 0 J₁ J₂} (hκ : ((DerivedArrowOver.u g).comp ψ₁ j₂ 0 hj).comp κ j₂ 0 = ψ₂) :
    (DerivedArrowOver.tr K j₂ t s₂ hs).comp (y.comp κ (𝟙 T) n) j₂ n = (x.res g s₂ hs₂).comp ψ₂ j₂ n := by
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K j₂ t s₂ hs) y κ (ef := j₂) (by simp) (by simp) (by simp) (zero_add n)
      (add_zero n) (add_zero n), ← tr_comp_tr₂ K g j₁ t s₁ s₂ j₂ hs₁ hs₂ hj hs,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K g s₁ s₂ hs₂) (DerivedArrowOver.tr K j₁ t s₁ hs₁) y (fg := j₁) hj (by simp) (by simp) (add_zero 0)
      (zero_add n) (zero_add n), R,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K g s₁ s₂ hs₂) x ψ₁ (ef := g) (by simp) (by simp) hj (zero_add n) (add_zero n)
      (add_zero n), ← DerivedArrowOver.act_comp_u _ x (zero_add n),
    DerivedArrowOver.comp_assoc _ (DerivedArrowOver.u g) ψ₁ (fg := j₂) (by simp) hj hj (add_zero n) (add_zero 0) (add_zero n),
    DerivedArrowOver.comp_assoc _ _ κ (fg := j₂) (by simp) (by simp) (by simp) (add_zero n) (add_zero 0) (add_zero n), hκ]
  rfl

theorem tr_comp_comp_eq_res_comp_base (K : D Λ X) (t : T ⟶ X) {A : SmallScheme₂} {j : A ⟶ T} {s : A ⟶ X} (hs : j ≫ t = s) {J : D Λ T}
    {ψ : DerivedArrowOver j 0 (done Λ A) J} {ι : DerivedArrowOver (𝟙 T) 0 (done Λ T) J} (hι : (DerivedArrowOver.u j).comp ι j 0 = ψ) {n : ℤ}
    (c : PullbackHypercohomologyAlong K t n) : (DerivedArrowOver.tr K j t s hs).comp (c.comp ι (𝟙 T) n) j n = (c.res j s hs).comp ψ j n := by
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K j t s hs) c ι (ef := j) (by simp) (by simp) (by simp) (zero_add n) (add_zero n)
      (add_zero n), ← DerivedArrowOver.act_comp_u _ c (zero_add n),
    DerivedArrowOver.comp_assoc _ (DerivedArrowOver.u j) ι (fg := j) (by simp) (by simp) (by simp) (add_zero n) (add_zero 0) (add_zero n), hι]
  rfl
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem comp_assoc_over_id {T : SmallScheme₂} {M A B C : D Λ T} {n p q : ℤ} (x : DerivedArrowOver (𝟙 T) n M A) (φ : DerivedArrowOver (𝟙 T) p A B)
    (ψ : DerivedArrowOver (𝟙 T) q B C) (i j k : ℤ) (k₁ : n + p = i := by omega) (k₂ : p + q = j := by omega)
    (k₃ : i + q = k := by omega) :
    (x.comp φ (𝟙 T) i).comp ψ (𝟙 T) k = x.comp (φ.comp ψ (𝟙 T) j) (𝟙 T) k (by simp) (by omega) :=
  DerivedArrowOver.comp_assoc _ _ _ (by simp) (by simp) (by simp) k₁ k₂ k₃

theorem sub_comp3e {X' Y' Z' : SmallScheme₂} {f : X' ⟶ Y'} {g : Y' ⟶ Z'} {n m : ℤ} {K : D Λ X'} {L : D Λ Y'} {M : D Λ Z'}
    (φ φ' : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg : X' ⟶ Z'} {k : ℤ} (h : f ≫ g = fg) (hk : n + m = k) :
    (φ - φ').comp ψ fg k h hk = φ.comp ψ fg k h hk - φ'.comp ψ fg k h hk :=
  (compRightLinearMap ψ fg k h hk).map_sub φ φ'

theorem neg_comp3e {X' Y' Z' : SmallScheme₂} {f : X' ⟶ Y'} {g : Y' ⟶ Z'} {n m : ℤ} {K : D Λ X'} {L : D Λ Y'} {M : D Λ Z'}
    (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg : X' ⟶ Z'} {k : ℤ} (h : f ≫ g = fg) (hk : n + m = k) :
    (-φ).comp ψ fg k h hk = -φ.comp ψ fg k h hk :=
  (compRightLinearMap ψ fg k h hk).map_neg φ

theorem mayerVietoris {T U V W : SmallScheme₂} {u : U ⟶ T} {v : V ⟶ T} {a : W ⟶ U} {b : W ⟶ V} (h : MayerVietorisSquare₂ u v a b)
    (K : D Λ X) (hK : Bdd K) (t : T ⟶ X) : ∃ δ : ∀ n : ℤ, PullbackHypercohomologyAlong K (a ≫ u ≫ t) n →ₗ[Λ] PullbackHypercohomologyAlong K t (n + 1),
    (∀ n (c : PullbackHypercohomologyAlong K t (n + 1)), (c.res u (u ≫ t) = 0 ∧ c.res v (v ≫ t) = 0) ↔ ∃ w, δ n w = c) ∧
    (∀ n (w : PullbackHypercohomologyAlong K (a ≫ u ≫ t) n), δ n w = 0 ↔ ∃ (x : PullbackHypercohomologyAlong K (u ≫ t) n) (y : PullbackHypercohomologyAlong K (v ≫ t) n),
      w = x.res a _ - y.res b _ (by rw [← Category.assoc, ← h.sq.w, Category.assoc])) ∧
    ∀ n (x : PullbackHypercohomologyAlong K (u ≫ t) n) (y : PullbackHypercohomologyAlong K (v ≫ t) n),
      x.res a (a ≫ u ≫ t) = y.res b _ (by rw [← Category.assoc, ← h.sq.w, Category.assoc]) →
      ∃ c : PullbackHypercohomologyAlong K t n, c.res u _ = x ∧ c.res v _ = y := by
  haveI := h.ou; haveI := h.ov; haveI := mayerVietorisSquare_isOpenImmersion h
  obtain ⟨d⟩ := nonempty_mayerVietorisConeData Λ h
  have hw : b ≫ v = a ≫ u := h.sq.w.symm
  let ΘU := fun n => theta3e d.eu K t (u ≫ t) rfl n
  let ΘV := fun n => theta3e d.ev K t (v ≫ t) rfl n
  let ΘW := fun n => theta3e d.ew K t (a ≫ u ≫ t) (Category.assoc _ _ _) n
  have E3 : ∀ n, Function.Bijective fun g : DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) d.C₂ => g.comp d.φ₃ (𝟙 T) n :=
    fun n => d.c₃.bij (𝟙 T) (𝟙 T) (by simp) n n (add_zero n) _
  let E : ∀ n, DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) d.C₂ ≃ₗ[Λ] DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) d.C₁ := fun n =>
    LinearEquiv.ofBijective (compRightLinearMap d.φ₃ (𝟙 T) n (by simp) (add_zero n)) (E3 n)
  let δ : ∀ n : ℤ, PullbackHypercohomologyAlong K (a ≫ u ≫ t) n →ₗ[Λ] PullbackHypercohomologyAlong K t (n + 1) := fun n =>
    (compRightLinearMap d.T₂.b (𝟙 T) (n + 1) (by simp) (add_zero _)) ∘ₗ (E (n + 1)).symm.toLinearMap ∘ₗ
      (compRightLinearMap d.T₁.c (𝟙 T) (n + 1) (by simp) rfl) ∘ₗ (ΘW n).toLinearMap
  have hδ : ∀ n w, δ n w = ((E (n + 1)).symm ((ΘW n w).comp d.T₁.c (𝟙 T) (n + 1))).comp d.T₂.b (𝟙 T) (n + 1) :=
    fun n w => rfl
  have hE : ∀ n g, ((E n).symm g).comp d.φ₃ (𝟙 T) n = g := fun n g => (E n).apply_symm_apply g
  have hE' : ∀ n g, (E n).symm (g.comp d.φ₃ (𝟙 T) n) = g := fun n g => (E n).symm_apply_apply g
  have resU : ∀ n (c : PullbackHypercohomologyAlong K t n), ΘU n (c.res u (u ≫ t)) = c.comp d.ιu (𝟙 T) n := fun n c =>
    theta_eq_of_tr_comp _ _ _ _ _ (tr_comp_comp_eq_res_comp_base K t rfl d.hιu c)
  have resV : ∀ n (c : PullbackHypercohomologyAlong K t n), ΘV n (c.res v (v ≫ t)) = c.comp d.ιv (𝟙 T) n := fun n c =>
    theta_eq_of_tr_comp _ _ _ _ _ (tr_comp_comp_eq_res_comp_base K t rfl d.hιv c)
  have resA : ∀ n (x : PullbackHypercohomologyAlong K (u ≫ t) n), ΘW n (x.res a (a ≫ u ≫ t)) = (ΘU n x).comp d.κu (𝟙 T) n := fun n x =>
    theta_eq_of_tr_comp _ _ _ _ _ (tr_comp_comp_eq_res_comp K t rfl (theta_spec3e d.eu K t (u ≫ t) rfl n x) a rfl rfl
      (Category.assoc _ _ _) d.hκu)
  have resB : ∀ n (y : PullbackHypercohomologyAlong K (v ≫ t) n) (hy : b ≫ v ≫ t = a ≫ u ≫ t),
      ΘW n (y.res b (a ≫ u ≫ t) hy) = (ΘV n y).comp d.κv (𝟙 T) n := fun n y hy =>
    theta_eq_of_tr_comp _ _ _ _ _ (tr_comp_comp_eq_res_comp K t rfl (theta_spec3e d.ev K t (v ≫ t) rfl n y) b hw hy
      (Category.assoc _ _ _) d.hκv)
  have zU : ∀ n (c : PullbackHypercohomologyAlong K t n), c.res u (u ≫ t) = 0 ↔ c.comp d.ιu (𝟙 T) n = 0 := fun n c => by
    rw [← resU]; exact (LinearEquiv.map_eq_zero_iff (ΘU n)).symm
  have zV : ∀ n (c : PullbackHypercohomologyAlong K t n), c.res v (v ≫ t) = 0 ↔ c.comp d.ιv (𝟙 T) n = 0 := fun n c => by
    rw [← resV]; exact (LinearEquiv.map_eq_zero_iff (ΘV n)).symm
  have Aa : d.ιv.comp d.κv (𝟙 T) 0 = d.ιu.comp d.κu (𝟙 T) 0 := by
    have := d.A.a; rwa [d.hT₁, d.hT₂] at this
  have Ab : d.T₂.b.comp d.ιu (𝟙 T) 0 = d.φ₃.comp d.T₁.b (𝟙 T) 0 := d.A.b
  have Ac : d.T₂.c.comp d.φ₃ (𝟙 T) 1 = d.κv.comp d.T₁.c (𝟙 T) 1 := d.A.c
  refine ⟨δ, fun n c => ?_, fun n w => ?_, fun n x y hxy => ?_⟩
  · rw [zU, zV]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← d.hT₂] at h2
      obtain ⟨g, hg⟩ := d.T₂.hom_pullback_exact_two (𝟙 T) (n + 1) _ c h2
      have h3 : (g.comp d.φ₃ (𝟙 T) (n + 1)).comp d.T₁.b (𝟙 T) (n + 1) = 0 := by
        rw [comp_assoc_over_id g d.φ₃ d.T₁.b (n + 1) 0 (n + 1), ← Ab, ← comp_assoc_over_id g d.T₂.b d.ιu (n + 1) 0 (n + 1), hg]; exact h1
      obtain ⟨wh, hwh⟩ := d.T₁.triangle_coexact_third (𝟙 T) n (n + 1) rfl _ _ h3
      refine ⟨(ΘW n).symm wh, ?_⟩
      rw [hδ, LinearEquiv.apply_symm_apply, hwh, hE', hg]
    · rintro ⟨w, rfl⟩
      rw [hδ]
      constructor
      · rw [comp_assoc_over_id _ d.T₂.b d.ιu (n + 1) 0 (n + 1), Ab, ← comp_assoc_over_id _ d.φ₃ d.T₁.b (n + 1) 0 (n + 1), hE,
          comp_assoc_over_id _ d.T₁.c d.T₁.b (n + 1) 1 (n + 1), d.T₁.c_b, DerivedArrowOver.comp_zero]
      · rw [← d.hT₂, comp_assoc_over_id _ d.T₂.b d.T₂.a (n + 1) 0 (n + 1), d.T₂.b_a, DerivedArrowOver.comp_zero]
  · constructor
    · intro H
      rw [hδ] at H
      obtain ⟨yh, hyh⟩ := d.T₂.triangle_coexact_third (𝟙 T) n (n + 1) rfl _ _ H
      have h1 : (ΘW n w - yh.comp d.κv (𝟙 T) n).comp d.T₁.c (𝟙 T) (n + 1) = 0 := by
        rw [sub_comp3e, sub_eq_zero, ← hE (n + 1) ((ΘW n w).comp d.T₁.c (𝟙 T) (n + 1)), ← hyh,
          comp_assoc_over_id yh d.T₂.c d.φ₃ (n + 1) 1 (n + 1), Ac, ← comp_assoc_over_id yh d.κv d.T₁.c n 1 (n + 1)]
      obtain ⟨xh, hxh⟩ := d.T₁.hom_pullback_exact_one (𝟙 T) n (n + 1) rfl _ _ h1
      refine ⟨(ΘU n).symm xh, (ΘV n).symm (-yh), (ΘW n).injective ?_⟩
      rw [map_sub, resA, resB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, neg_comp3e,
        sub_neg_eq_add, ← d.hT₁, hxh, sub_add_cancel]
    · rintro ⟨x, y, rfl⟩
      have e1 : (ΘW n (x.res a (a ≫ u ≫ t) - y.res b (a ≫ u ≫ t) (by rw [← Category.assoc, ← h.sq.w,
          Category.assoc]))).comp d.T₁.c (𝟙 T) (n + 1) = (-((ΘV n y).comp d.T₂.c (𝟙 T) (n + 1))).comp d.φ₃ (𝟙 T) (n + 1) := by
        rw [map_sub, resA, resB, sub_comp3e, neg_comp3e, comp_assoc_over_id _ d.κu d.T₁.c n 1 (n + 1), ← d.hT₁, d.T₁.a_c,
          DerivedArrowOver.comp_zero, comp_assoc_over_id _ d.T₂.c d.φ₃ (n + 1) 1 (n + 1), Ac, ← comp_assoc_over_id _ d.κv d.T₁.c n 1 (n + 1), zero_sub]
      rw [hδ, e1, hE', neg_comp3e, comp_assoc_over_id _ d.T₂.c d.T₂.b (n + 1) 1 (n + 1), d.T₂.c_b, DerivedArrowOver.comp_zero, neg_zero]
  · have e0 : (ΘU n x).comp d.κu (𝟙 T) n = (ΘV n y).comp d.κv (𝟙 T) n := by
      rw [← resA, ← resB n y (by rw [← Category.assoc, ← h.sq.w, Category.assoc]), hxy]
    have h1 : (ΘV n y).comp d.T₂.c (𝟙 T) (n + 1) = 0 := by
      apply (E3 (n + 1)).1
      show ((ΘV n y).comp d.T₂.c (𝟙 T) (n + 1)).comp d.φ₃ (𝟙 T) (n + 1) = (0 : DerivedArrowOver (𝟙 T) (n + 1) _ _).comp d.φ₃ (𝟙 T) (n + 1)
      rw [DerivedArrowOver.zero_comp, comp_assoc_over_id _ d.T₂.c d.φ₃ (n + 1) 1 (n + 1), Ac, ← comp_assoc_over_id _ d.κv d.T₁.c n 1 (n + 1), ← e0,
        comp_assoc_over_id _ d.κu d.T₁.c n 1 (n + 1), ← d.hT₁, d.T₁.a_c, DerivedArrowOver.comp_zero]
    obtain ⟨c₀, hc₀⟩ := d.T₂.hom_pullback_exact_one (𝟙 T) n (n + 1) rfl _ _ h1
    rw [d.hT₂] at hc₀
    have h2 : (ΘU n x - c₀.comp d.ιu (𝟙 T) n).comp d.T₁.a (𝟙 T) n = 0 := by
      rw [d.hT₁, sub_comp3e, e0, ← hc₀, comp_assoc_over_id c₀ d.ιv d.κv n 0 n, Aa, ← comp_assoc_over_id c₀ d.ιu d.κu n 0 n, sub_self]
    obtain ⟨g', hg'⟩ := d.T₁.hom_pullback_exact_two (𝟙 T) n _ _ h2
    obtain ⟨g, hg⟩ := (E3 n).2 g'
    beta_reduce at hg
    refine ⟨c₀ + g.comp d.T₂.b (𝟙 T) n, (ΘU n).injective ?_, (ΘV n).injective ?_⟩
    · rw [resU, DerivedArrowOver.add_comp, comp_assoc_over_id g d.T₂.b d.ιu n 0 n, Ab, ← comp_assoc_over_id g d.φ₃ d.T₁.b n 0 n, hg, hg']
      abel
    · rw [resV, DerivedArrowOver.add_comp, ← d.hT₂, comp_assoc_over_id g d.T₂.b d.T₂.a n 0 n, d.T₂.b_a, DerivedArrowOver.comp_zero, add_zero, d.hT₂]
      exact hc₀
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem isZero_empty4h {T : SmallScheme₂} [IsEmpty T] (K : D Λ T) : IsZero K :=
  isZero_of_small K fun x _ => (IsEmpty.false x.pt).elim

theorem subsingleton_HP_of_isEmpty {T : SmallScheme₂} [IsEmpty T] (K : D Λ X) (t : T ⟶ X) (n : ℤ) : Subsingleton (PullbackHypercohomologyAlong K t n) :=
  ⟨fun a b => (isZero_empty4h ((derivedEtalePullback Λ (𝟙 T)).obj (done Λ T))).eq_of_src (show _ ⟶ _ from a) b⟩

theorem res_zero4h {K : D Λ X} {T T' : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (b : T' ⟶ T) (a' : T' ⟶ X) (h : b ≫ a = a') :
    PullbackHypercohomologyAlong.res (0 : PullbackHypercohomologyAlong K a n) b a' h = 0 :=
  (DerivedArrowOver.actLinearMap (DerivedArrowOver.tr K b a a' h) n n).map_zero

theorem res_eq_zero_of_factor {K : D Λ X} {T T' T'' : SmallScheme₂} {a : T ⟶ X} {a' : T' ⟶ X} {a'' : T'' ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n)
    (b : T' ⟶ T) (b' : T'' ⟶ T) (l : T'' ⟶ T') (hl : l ≫ b = b') (h : b ≫ a = a') (h' : b' ≫ a = a'')
    (hz : c.res b a' h = 0) : c.res b' a'' h' = 0 := by
  subst hl
  have e := PullbackHypercohomologyAlong.res_res c b a' l a'' h (by rw [← h', Category.assoc, h])
  rw [hz, res_zero4h] at e
  exact e.symm

def clopenComplement {T : SmallScheme₂} (U : T.Opens) (hU : IsClopen (U : Set T)) : T.Opens := ⟨(U : Set T)ᶜ, hU.compl.isOpen⟩

theorem clopen_zero4h {T : SmallScheme₂} (t : T ⟶ X) (K : D Λ X) (hK : Bdd K) (U : T.Opens) (hU : IsClopen (U : Set T)) {n : ℤ}
    (c : PullbackHypercohomologyAlong K t n) (h1 : c.res U.ι (U.ι ≫ t) = 0) (h2 : c.res (clopenComplement U hU).ι ((clopenComplement U hU).ι ≫ t) = 0) : c = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have sq : MayerVietorisSquare₂ U.ι (clopenComplement U hU).ι (pullback.fst U.ι (clopenComplement U hU).ι) (pullback.snd U.ι (clopenComplement U hU).ι) := by
    refine ⟨inferInstance, inferInstance, IsPullback.of_hasPullback _ _, fun x => ?_⟩
    by_cases hx : x ∈ (U : Set T)
    · left; rw [Scheme.Opens.range_ι]; exact hx
    · right; rw [Scheme.Opens.range_ι]; exact hx
  obtain ⟨δ, h, -⟩ := mayerVietoris sq K hK t
  obtain ⟨w, rfl⟩ := (h m c).1 ⟨h1, h2⟩
  have : IsEmpty ↑(pullback U.ι (clopenComplement U hU).ι) := ⟨fun (z : ↑(pullback U.ι (clopenComplement U hU).ι)) => by
    have e : U.ι (pullback.fst U.ι (clopenComplement U hU).ι z) = (clopenComplement U hU).ι (pullback.snd U.ι (clopenComplement U hU).ι z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    have a := (pullback.fst U.ι (clopenComplement U hU).ι z).2
    have b := (pullback.snd U.ι (clopenComplement U hU).ι z).2
    have e' : ((pullback.fst U.ι (clopenComplement U hU).ι z).1 : T) = (pullback.snd U.ι (clopenComplement U hU).ι z).1 := e
    rw [SetLike.mem_coe.symm, e'] at a
    exact b a⟩
  haveI := subsingleton_HP_of_isEmpty K (pullback.fst U.ι (clopenComplement U hU).ι ≫ U.ι ≫ t) m
  rw [Subsingleton.elim w 0, map_zero]

theorem union_zero4h {T : SmallScheme₂} (t : T ⟶ X) (K : D Λ X) (hK : Bdd K) (U V : T.Opens) (hU : IsClopen (U : Set T))
    {n : ℤ} (c : PullbackHypercohomologyAlong K t n) (h1 : c.res U.ι (U.ι ≫ t) = 0)
    (h2 : c.res V.ι (V.ι ≫ t) = 0) : c.res (U ⊔ V).ι ((U ⊔ V).ι ≫ t) = 0 := by
  set Y := U ⊔ V with hY
  let U₁ : Y.toScheme.Opens := Y.ι ⁻¹ᵁ U
  have hU₁ : IsClopen (U₁ : Set Y.toScheme) := hU.preimage Y.ι.continuous
  refine clopen_zero4h (Y.ι ≫ t) K hK U₁ hU₁ _ ?_ ?_
  · rw [PullbackHypercohomologyAlong.res_res]
    refine res_eq_zero_of_factor c U.ι _ (IsOpenImmersion.lift U.ι (U₁.ι ≫ Y.ι) ?_) (IsOpenImmersion.lift_fac _ _ _) rfl _ h1
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2
  · rw [PullbackHypercohomologyAlong.res_res]
    refine res_eq_zero_of_factor c V.ι _ (IsOpenImmersion.lift V.ι ((clopenComplement U₁ hU₁).ι ≫ Y.ι) ?_) (IsOpenImmersion.lift_fac _ _ _) rfl _ h2
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hz : (z.1 : Y.toScheme).1 ∈ (U ⊔ V : T.Opens) := z.1.2
    have hz2 : (z.1 : Y.toScheme).1 ∉ (U : Set T) := z.2
    exact (hz.elim (fun h => (hz2 h).elim) id)

theorem compact_zero4h {T : SmallScheme₂} [CompactSpace T] (t : T ⟶ X) (K : D Λ X) (hK : Bdd K) {n : ℤ} (c : PullbackHypercohomologyAlong K t n)
    (H : ∀ x : T, ∃ U : T.Opens, IsClopen (U : Set T) ∧ x ∈ U ∧ c.res U.ι (U.ι ≫ t) = 0) : c = 0 := by
  obtain ⟨U, hU, hs, hz⟩ : ∃ U : T.Opens, IsClopen (U : Set T) ∧ Set.univ ⊆ (U : Set T) ∧ c.res U.ι (U.ι ≫ t) = 0 := by
    refine isCompact_univ.induction_on
      (p := fun A => ∃ U : T.Opens, IsClopen (U : Set T) ∧ A ⊆ (U : Set T) ∧ c.res U.ι (U.ι ≫ t) = 0) ?_ ?_ ?_ ?_
    · haveI : IsEmpty (⊥ : T.Opens) := ⟨fun z => z.2⟩
      haveI := subsingleton_HP_of_isEmpty K ((⊥ : T.Opens).ι ≫ t) n
      exact ⟨⊥, isClopen_empty, Set.empty_subset _, Subsingleton.elim _ _⟩
    · rintro s s' hss ⟨U, h1, h2, h3⟩
      exact ⟨U, h1, hss.trans h2, h3⟩
    · rintro s s' ⟨U, h1, h2, h3⟩ ⟨V, h1', h2', h3'⟩
      exact ⟨U ⊔ V, h1.union h1', Set.union_subset_union h2 h2', union_zero4h t K hK U V h1 c h3 h3'⟩
    · intro x _
      obtain ⟨U, h1, h2, h3⟩ := H x
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (h1.isOpen.mem_nhds h2), U, h1, subset_rfl, h3⟩
  haveI : IsEmpty (clopenComplement U hU) := ⟨fun z => z.2 (hs trivial)⟩
  haveI := subsingleton_HP_of_isEmpty K ((clopenComplement U hU).ι ≫ t) n
  exact clopen_zero4h t K hK U hU c hz (Subsingleton.elim _ _)

end EtaleCohomologyTheory
end
end
