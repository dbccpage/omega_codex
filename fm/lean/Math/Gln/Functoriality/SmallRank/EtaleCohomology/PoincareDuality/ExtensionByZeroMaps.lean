import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem isPullback_id_id {W : SmallScheme₂} (j : W ⟶ X) : IsPullback j (𝟙 W) (𝟙 X) j :=
  IsPullback.of_vert_isIso_mono ⟨by simp⟩

theorem u_comp_u₂ {W₁ W₂ W₃ : SmallScheme₂} (g₁ : W₁ ⟶ W₂) (g₂ : W₂ ⟶ W₃) :
    (DerivedArrowOver.u (Λ := Λ) g₁).comp (DerivedArrowOver.u g₂) (g₁ ≫ g₂) 0 = DerivedArrowOver.u (g₁ ≫ g₂) := DerivedArrowOver.cst_comp _ rfl

theorem u_id₂ (W : SmallScheme₂) : DerivedArrowOver.u (Λ := Λ) (𝟙 W) = DerivedArrowOver.id (done Λ W) := DerivedArrowOver.cst_id _

def IsKap {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} (g : W ⟶ W') (hg : g ≫ jW' = jW) {J J' : D Λ X}
    (e' : DerivedArrowOver jW' 0 (done Λ W') J') (e : DerivedArrowOver jW 0 (done Λ W) J) (κ : DerivedArrowOver (𝟙 X) 0 J' J) : Prop :=
  ((DerivedArrowOver.u g).comp e' jW 0 hg).comp κ jW 0 = e

theorem existsUnique_comp_eq_of_isExt0 {W : SmallScheme₂} {jW : W ⟶ X} [IsOpenImmersion jW] {J : D Λ X} {e : DerivedArrowOver jW 0 (done Λ W) J}
    (he : e.IsExt0) {M : D Λ X} (χ : DerivedArrowOver jW 0 (done Λ W) M) (hχ : χ.IsCartesianOfDegree) :
    ∃! a : DerivedArrowOver (𝟙 X) 0 M J, χ.comp a jW 0 = e := by
  obtain ⟨a, ha, hu⟩ := he.bij (isPullback_id_id jW) χ hχ 0 (DerivedArrowOver.id _)
  have key : ∀ (g₀ : W ⟶ X) (_ : g₀ = jW) (a : DerivedArrowOver (𝟙 X) 0 M J) h1 h2 h3,
      χ.comp a g₀ 0 h1 h3 = (DerivedArrowOver.id _).comp e g₀ 0 h2 ↔ χ.comp a jW 0 = e := by
    intro g₀ h₀; subst h₀; intro a h1 h2 h3; simp
  exact ⟨a, (key _ (Category.comp_id _) a _ _ _).1 ha, fun b hb => hu b ((key _ (Category.comp_id _) b _ _ _).2 hb)⟩

theorem existsUnique_isKap {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} [IsOpenImmersion jW] (g : W ⟶ W')
    (hg : g ≫ jW' = jW) {J J' : D Λ X} {e' : DerivedArrowOver jW' 0 (done Λ W') J'} (he' : e'.IsCartesianOfDegree)
    {e : DerivedArrowOver jW 0 (done Λ W) J} (he : e.IsExt0) : ∃! κ, IsKap g hg e' e κ :=
  existsUnique_comp_eq_of_isExt0 he _ ((DerivedArrowOver.cst_isCartesianOfDegree _).comp he' _ _)

theorem IsKap.comp {W₁ W₂ W₃ : SmallScheme₂} {j₁ : W₁ ⟶ X} {j₂ : W₂ ⟶ X} {j₃ : W₃ ⟶ X} {g₁ : W₁ ⟶ W₂} {g₂ : W₂ ⟶ W₃}
    {h₁ : g₁ ≫ j₂ = j₁} {h₂ : g₂ ≫ j₃ = j₂} {J₁ J₂ J₃ : D Λ X} {e₁ : DerivedArrowOver j₁ 0 (done Λ W₁) J₁}
    {e₂ : DerivedArrowOver j₂ 0 (done Λ W₂) J₂} {e₃ : DerivedArrowOver j₃ 0 (done Λ W₃) J₃} {κ₁ : DerivedArrowOver (𝟙 X) 0 J₂ J₁} {κ₂ : DerivedArrowOver (𝟙 X) 0 J₃ J₂}
    (k₁ : IsKap g₁ h₁ e₂ e₁ κ₁) (k₂ : IsKap g₂ h₂ e₃ e₂ κ₂) :
    IsKap (g₁ ≫ g₂) (by rw [Category.assoc, h₂, h₁]) e₃ e₁ (κ₂.comp κ₁ (𝟙 X) 0) := by
  unfold IsKap at *
  rw [← u_comp_u₂]
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u g₁) (DerivedArrowOver.u g₂) e₃ rfl h₂ (by rw [Category.assoc, h₂, h₁]) (zero_add 0) (zero_add 0)
    (zero_add 0)]
  rw [← DerivedArrowOver.comp_assoc _ κ₂ κ₁ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (zero_add 0)
    (zero_add 0) (zero_add 0)]
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u g₁) ((DerivedArrowOver.u g₂).comp e₃ j₂ 0 h₂) κ₂ h₁ (Category.comp_id _) (Category.comp_id _)
    (zero_add 0) (zero_add 0) (zero_add 0), k₂, k₁]

theorem IsKap.unique {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} [IsOpenImmersion jW] {g : W ⟶ W'}
    {hg : g ≫ jW' = jW} {J J' : D Λ X} {e' : DerivedArrowOver jW' 0 (done Λ W') J'} (he' : e'.IsCartesianOfDegree)
    {e : DerivedArrowOver jW 0 (done Λ W) J} (he : e.IsExt0) {κ κ' : DerivedArrowOver (𝟙 X) 0 J' J} (h : IsKap g hg e' e κ)
    (h' : IsKap g hg e' e κ') : κ = κ' :=
  (existsUnique_isKap g hg he' he).unique h h'

theorem IsKap.congr {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} {g g' : W ⟶ W'} (hgg : g = g')
    {hg : g ≫ jW' = jW} {hg' : g' ≫ jW' = jW} {J J' : D Λ X} {e' : DerivedArrowOver jW' 0 (done Λ W') J'}
    {e : DerivedArrowOver jW 0 (done Λ W) J} {κ : DerivedArrowOver (𝟙 X) 0 J' J} (h : IsKap g hg e' e κ) : IsKap g' hg' e' e κ := by
  subst hgg; exact h

theorem IsKap.id {W : SmallScheme₂} {jW : W ⟶ X} {J : D Λ X} (e : DerivedArrowOver jW 0 (done Λ W) J) :
    IsKap (𝟙 W) (Category.id_comp _) e e (DerivedArrowOver.id J) := by
  unfold IsKap; rw [DerivedArrowOver.comp_id, u_id₂, DerivedArrowOver.id_comp]

theorem hasPerfectNormalisedTrace_isCartesianOfDegree_of_inv {K L : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K L) (ψ : DerivedArrowOver (𝟙 X) 0 L K)
    (h1 : φ.comp ψ (𝟙 X) 0 = DerivedArrowOver.id K) (h2 : ψ.comp φ (𝟙 X) 0 = DerivedArrowOver.id L) : φ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_bij φ fun m k hk J => ⟨fun a b hab => ?_, fun c => ?_⟩
  · have e : ∀ α : DerivedArrowOver (𝟙 X) m J K, (α.comp φ (𝟙 X) k).comp ψ (𝟙 X) m (by simp) (by omega) = α := by
      intro α
      rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (b := 0) α φ ψ (by simp) (by simp) (by simp) hk (zero_add 0) (by omega), h1, DerivedArrowOver.comp_id]
    simp only at hab
    rw [← e a, ← e b, hab]
  · refine ⟨c.comp ψ (𝟙 X) m (by simp) (by omega), ?_⟩
    simp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (b := 0) c ψ φ (by simp) (by simp) (by simp) (by omega) (zero_add 0) (by omega), h2, DerivedArrowOver.comp_id]

theorem isCartesianOfDegree_of_isKap_id {W : SmallScheme₂} {jW : W ⟶ X} [IsOpenImmersion jW] {J J' : D Λ X} {e : DerivedArrowOver jW 0 (done Λ W) J}
    {e' : DerivedArrowOver jW 0 (done Λ W) J'} (he : e.IsExt0) (he' : e'.IsExt0) {κ : DerivedArrowOver (𝟙 X) 0 J' J}
    (h : IsKap (𝟙 W) (Category.id_comp _) e' e κ) : κ.IsCartesianOfDegree := by
  obtain ⟨κ', hκ'⟩ := (existsUnique_isKap (𝟙 W) (Category.id_comp _) he.1 he').exists
  have a1 := (hκ'.comp h).congr (Category.id_comp _) (hg' := Category.id_comp _)
  have a2 := (h.comp hκ').congr (Category.id_comp _) (hg' := Category.id_comp _)
  exact hasPerfectNormalisedTrace_isCartesianOfDegree_of_inv κ κ' ((IsKap.id e').unique he'.1 he' a1 |>.symm)
    ((IsKap.id e).unique he.1 he a2 |>.symm)

theorem isGE_and_isLE_of_isExt0 {W : SmallScheme₂} {jW : W ⟶ X} [IsOpenImmersion jW] {J : D Λ X} {e : DerivedArrowOver jW 0 (done Λ W) J}
    (he : e.IsExt0) : J.IsGE 0 ∧ J.IsLE 0 := by
  obtain ⟨J₀, e₀, he₀, hg, hl⟩ := exists_isExt0 (Λ := Λ) jW (done Λ W)
  obtain ⟨κ, hκ⟩ := (existsUnique_isKap (𝟙 W) (Category.id_comp _) he.1 he₀).exists
  have hc := isCartesianOfDegree_of_isKap_id he₀ he hκ
  have := hg 0 inferInstance
  have := hl 0 inferInstance
  exact ⟨IsCartesianOfDegree.isGE hc 0 0 (add_zero 0), IsCartesianOfDegree.isLE hc 0 0 (add_zero 0)⟩

theorem comp_eq_comp_of_isKap {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} {g : W ⟶ W'} {hg : g ≫ jW' = jW} {J J' : D Λ X}
    {e' : DerivedArrowOver jW' 0 (done Λ W') J'} {e : DerivedArrowOver jW 0 (done Λ W) J} {κ : DerivedArrowOver (𝟙 X) 0 J' J} (hκ : IsKap g hg e' e κ)
    {B : D Λ X} {m : ℤ} (v : DerivedArrowOver (𝟙 X) m J B) :
    e.comp v jW m (by simp) (by omega) = ((DerivedArrowOver.u g).comp e' jW 0 hg).comp (κ.comp v (𝟙 X) m (by simp) (by omega)) jW m
      (by simp) (by omega) := by
  rw [← hκ, DerivedArrowOver.comp_assoc (fg := 𝟙 X) (b := m) _ κ v (Category.comp_id _) (Category.comp_id _) (by simp) (zero_add 0) (by omega)
    (by omega)]

theorem bijective_comp_of_isKap_of_vanOn {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} [IsOpenImmersion jW] {g : W ⟶ W'}
    {hg : g ≫ jW' = jW} {J J' : D Λ X} {e' : DerivedArrowOver jW' 0 (done Λ W') J'} (he' : e'.IsCartesianOfDegree)
    {e : DerivedArrowOver jW 0 (done Λ W) J} (he : e.IsExt0) {κ : DerivedArrowOver (𝟙 X) 0 J' J} (hκ : IsKap g hg e' e κ)
    {B : D Λ X} (hB : VanOn B (Set.range jW)ᶜ) (m : ℤ) :
    Function.Bijective fun v : DerivedArrowOver (𝟙 X) m J B => κ.comp v (𝟙 X) m (by simp) (by omega) := by
  have hφ : (DerivedArrowOver.cartesianArrow jW B).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, hB⟩
  have hχ' : ((DerivedArrowOver.u g).comp e' jW 0 hg).IsCartesianOfDegree := (DerivedArrowOver.cst_isCartesianOfDegree _).comp he' _ _
  have key : ∀ {M : D Λ X} (χ : DerivedArrowOver jW 0 (done Λ W) M), χ.IsCartesianOfDegree → ∀ (v : DerivedArrowOver (𝟙 X) m M B),
      ∃ b : DerivedArrowOver (𝟙 W) m (done Λ W) ((derivedEtalePullback Λ jW).obj B),
        χ.comp v jW m (by simp) (by omega) = b.comp (DerivedArrowOver.cartesianArrow jW B) jW m (by simp) (by omega) ∧
        ∀ a : DerivedArrowOver (𝟙 X) m M B, χ.comp a jW m (by simp) (by omega) =
          b.comp (DerivedArrowOver.cartesianArrow jW B) jW m (by simp) (by omega) → a = v := by
    intro M χ hχ v
    obtain ⟨b, hb⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree jW B).bij (𝟙 W) jW (by simp) m m (by omega) (done Λ W)).2
      (χ.comp v jW m (by simp) (by omega))
    obtain ⟨a, ha, hu⟩ := hφ.bij (isPullback_id_id jW) χ hχ m b
    have c : ∀ (g₀ : W ⟶ X) (_ : g₀ = jW) (a : DerivedArrowOver (𝟙 X) m M B) h1 h2 h3 h4,
        χ.comp a g₀ m h1 h3 = b.comp (DerivedArrowOver.cartesianArrow jW B) g₀ m h2 h4 ↔
        χ.comp a jW m (by simp) (by omega) = b.comp (DerivedArrowOver.cartesianArrow jW B) jW m (by simp) (by omega) := by
      intro g₀ h₀; subst h₀; intro a h1 h2 h3 h4; rfl
    refine ⟨b, hb.symm, fun a' ha' => ?_⟩
    have e1 := hu a' ((c _ (Category.comp_id _) a' _ _ _ _).2 ha')
    have e2 := hu v ((c _ (Category.comp_id _) v _ _ _ _).2 hb.symm)
    rw [e1, e2]
  have key2 : ∀ {M : D Λ X} (χ : DerivedArrowOver jW 0 (done Λ W) M), χ.IsCartesianOfDegree →
      ∀ b : DerivedArrowOver (𝟙 W) m (done Λ W) ((derivedEtalePullback Λ jW).obj B), ∃ a : DerivedArrowOver (𝟙 X) m M B,
        χ.comp a jW m (by simp) (by omega) = b.comp (DerivedArrowOver.cartesianArrow jW B) jW m (by simp) (by omega) := by
    intro M χ hχ b
    obtain ⟨a, ha, -⟩ := hφ.bij (isPullback_id_id jW) χ hχ m b
    have c : ∀ (g₀ : W ⟶ X) (_ : g₀ = jW) (a : DerivedArrowOver (𝟙 X) m M B) h1 h2 h3 h4,
        χ.comp a g₀ m h1 h3 = b.comp (DerivedArrowOver.cartesianArrow jW B) g₀ m h2 h4 ↔
        χ.comp a jW m (by simp) (by omega) = b.comp (DerivedArrowOver.cartesianArrow jW B) jW m (by simp) (by omega) := by
      intro g₀ h₀; subst h₀; intro a h1 h2 h3 h4; rfl
    exact ⟨a, (c _ (Category.comp_id _) a _ _ _ _).1 ha⟩
  constructor
  · intro v₁ v₂ h
    simp only at h
    obtain ⟨b, hb, hu⟩ := key e he.1 v₂
    refine hu v₁ ?_
    rw [comp_eq_comp_of_isKap hκ v₁, h, ← comp_eq_comp_of_isKap hκ v₂, hb]
  · intro v'
    obtain ⟨b, hb, hu⟩ := key _ hχ' v'
    obtain ⟨a, ha⟩ := key2 e he.1 b
    exact ⟨a, hu _ (by rw [← comp_eq_comp_of_isKap hκ a, ha])⟩

end EtaleCohomologyTheory
