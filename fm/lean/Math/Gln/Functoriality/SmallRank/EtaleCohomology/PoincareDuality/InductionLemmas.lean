import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z V : SmallScheme₂}

theorem isClosed_zer₂ {ι : Type} (t : ι → Γ(Y, ⊤)) : IsClosed (Zer t) := by
  have : Zer t = ⋂ i, ((Y.basicOpen (t i) : Set Y))ᶜ := by ext y; simp [Zer]
  rw [this]; exact isClosed_iInter fun i => (Y.basicOpen (t i)).isOpen.isClosed_compl

theorem ind_lift_open {U : SmallScheme₂} (g : U ⟶ Y) [IsOpenImmersion g] (x : GPt Y) (hx : x.pt ∈ Set.range g) :
    ∃! y : Sp x.Ω ⟶ U, y ≫ g = x.x := by
  have hr : Set.range x.x ⊆ Set.range g := by
    rintro _ ⟨p, rfl⟩
    have : p = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
    subst this; exact hx
  refine ⟨IsOpenImmersion.lift g x.x hr, IsOpenImmersion.lift_fac _ _ _, fun y hy => ?_⟩
  rw [← cancel_mono g, hy, IsOpenImmersion.lift_fac]

theorem ind_isPullback_mono {A B C : SmallScheme₂} (x : A ⟶ B) (g : B ⟶ C) [Mono g] :
    IsPullback (𝟙 A) x (x ≫ g) g :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp) (fun s => s.fst) (fun s => by simp)
    (fun s => by rw [← cancel_mono g, Category.assoc]; exact s.condition) (fun s m h1 _ => by simpa using h1))

theorem ind_isGE_of_isZero {K : D Λ X} (h : IsZero K) (a : ℤ) : K.IsGE a := by
  rw [DerivedCategory.isGE_iff]; intro i _; exact (DerivedCategory.homologyFunctor _ i).map_isZero h

theorem ind_isGE_open {U : SmallScheme₂} (g : U ⟶ Y) [IsOpenImmersion g] {K' : D Λ U} {K : D Λ Y} {φ : DerivedArrowOver g 0 K' K}
    (hφ : φ.IsCartesianOfDegree) (hv : VanOn K (Set.range g)ᶜ) (a : ℤ) [K'.IsGE a] : K.IsGE a := by
  apply isGE_of_small
  intro x _
  by_cases hx : x.pt ∈ Set.range g
  · obtain ⟨y, hy, -⟩ := ind_lift_open g x hx
    obtain ⟨α, hα⟩ := (hφ.bij y x.x hy 0 0 (by simp) _).2 (DerivedArrowOver.cartesianArrow x.x K)
    have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x.x) (k := 0) hy (by simp) (by simp only at hα; rw [hα]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ
    exact IsCartesianOfDegree.isGE hαc a a (by simp)
  · exact ind_isGE_of_isZero (hv x hx) a

theorem ind_comp_congr {X' Y₁ Y₂ Z' : SmallScheme₂} {f₁ : X' ⟶ Y₁} {g₁ : Y₁ ⟶ Z'} {f₂ : X' ⟶ Y₂} {g₂ : Y₂ ⟶ Z'}
    {n₁ m₁ n₂ m₂ k k' : ℤ} {K : D Λ X'} {L₁ : D Λ Y₁} {L₂ : D Λ Y₂} {M : D Λ Z'}
    (φ₁ : DerivedArrowOver f₁ n₁ K L₁) (ψ₁ : DerivedArrowOver g₁ m₁ L₁ M) (φ₂ : DerivedArrowOver f₂ n₂ K L₂) (ψ₂ : DerivedArrowOver g₂ m₂ L₂ M) {fg fg' : X' ⟶ Z'}
    (e : fg = fg') (ek : k = k') (h₁ h₂ hk₁ hk₂ h₁' h₂' hk₁' hk₂') (H : φ₁.comp ψ₁ fg k h₁ hk₁ = φ₂.comp ψ₂ fg k h₂ hk₂) :
    φ₁.comp ψ₁ fg' k' h₁' hk₁' = φ₂.comp ψ₂ fg' k' h₂' hk₂' := by subst e ek; exact H

theorem ind_isRes_id {T : Set X} {P : D Λ X} (h : VanOn P Tᶜ) : IsRes T (DerivedArrowOver.id P) :=
  ⟨h, fun x _ => by rw [DerivedArrowOver.comp_id]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _⟩

end EtaleCohomologyTheory
