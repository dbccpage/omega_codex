import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

structure schemeComplexPair (Λ : Type) [CommRing Λ] where
  X : SmallScheme₂
  K : D Λ X

structure schemeComplexArrow (a b : schemeComplexPair Λ) where
  f : a.X ⟶ b.X
  n : ℤ
  φ : DerivedArrowOver f n a.K b.K

theorem schemeComplexArrow_mk_comp_congr {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (φ : DerivedArrowOver f n K L)
    (ψ : DerivedArrowOver g m L M) {fg fg' k k'} (h hk h' hk') :
    (⟨fg, k, φ.comp ψ fg k h hk⟩ : schemeComplexArrow ⟨X, K⟩ ⟨Z, M⟩) = ⟨fg', k', φ.comp ψ fg' k' h' hk'⟩ := by
  subst h hk h' hk'; rfl

instance : Category (schemeComplexPair Λ) where
  Hom := schemeComplexArrow
  id a := ⟨𝟙 _, 0, DerivedArrowOver.id _⟩
  comp x y := ⟨x.f ≫ y.f, x.n + y.n, x.φ.comp y.φ _ _ rfl rfl⟩
  id_comp x := (schemeComplexArrow_mk_comp_congr (DerivedArrowOver.id _) x.φ _ _ (Category.id_comp _) (zero_add _)).trans (by rw [DerivedArrowOver.id_comp])
  comp_id x := (schemeComplexArrow_mk_comp_congr x.φ (DerivedArrowOver.id _) _ _ (Category.comp_id _) (add_zero _)).trans (by rw [DerivedArrowOver.comp_id])
  assoc x y z := by
    rw [DerivedArrowOver.comp_assoc x.φ y.φ z.φ rfl rfl rfl rfl rfl rfl]
    exact schemeComplexArrow_mk_comp_congr _ _ _ _ _ _

namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
def ce (φ : DerivedArrowOver f n K L) : (⟨X, K⟩ : schemeComplexPair Λ) ⟶ ⟨Y, L⟩ := ⟨f, n, φ⟩
theorem eq_of_ce_eq {φ φ' : DerivedArrowOver f n K L} (h : φ.ce = φ'.ce) : φ = φ' := by
  injection h with _ _ h
theorem comp_ce (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) : (φ.comp ψ fg k h hk).ce = φ.ce ≫ ψ.ce :=
  schemeComplexArrow_mk_comp_congr _ _ _ _ _ _
theorem ce_id_eq_id (K : D Λ X) : (DerivedArrowOver.id K).ce = 𝟙 _ := rfl
theorem ce_u_id_eq (X : SmallScheme₂) : (DerivedArrowOver.u (Λ := Λ) (𝟙 X)).ce = 𝟙 _ := by rw [DerivedArrowOver.u, cst_id, ce_id_eq_id]
theorem ce_u_comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) {fg} (h : f ≫ g = fg) :
    (DerivedArrowOver.u (Λ := Λ) f).ce ≫ (DerivedArrowOver.u g).ce = (DerivedArrowOver.u fg).ce := by
  rw [← comp_ce _ _ h (add_zero 0), cst_comp]
theorem ce_act_comp_ce_u (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (h : m + n = k) :
    (φ.act c k h).ce ≫ (u f).ce = φ.ce ≫ c.ce := by
  rw [← comp_ce _ _ (Category.id_comp f) (add_zero k), act_comp_u _ _ h, comp_ce]
theorem ce_act_eq_ce_comp {K' : D Λ X} (φ : DerivedArrowOver (𝟙 X) m K K') (c : EtaleHypercohomology K' n) (h : m + n = k) :
    (φ.act c k h).ce = φ.ce ≫ c.ce := by rw [act_id_map _ _ h, comp_ce]
theorem IsCartesianOfDegree.cancel {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) {α α' : DerivedArrowOver e m J K} (h : α.ce ≫ φ.ce = α'.ce ≫ φ.ce) :
    α = α' :=
  (hφ.bij e _ rfl m _ rfl J).1 (eq_of_ce_eq (by simpa only [comp_ce] using h))
theorem IsPush.cancel {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush) {ψ ψ' : DerivedArrowOver g m L M} (h : φ.ce ≫ ψ.ce = φ.ce ≫ ψ'.ce) :
    ψ = ψ' :=
  (hφ.bij g _ rfl m _ rfl M).1 (eq_of_ce_eq (by simpa only [comp_ce] using h))
theorem IsCartesianOfDegree.ex {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) (e : W ⟶ X) (m : ℤ) {ef : W ⟶ Y} (y : DerivedArrowOver ef k J L)
    (h : e ≫ f = ef) (hk : m + n = k := by omega) : ∃ α : DerivedArrowOver e m J K, α.ce ≫ φ.ce = y.ce := by
  obtain ⟨α, hα⟩ := (hφ.bij e ef h m k hk J).2 y
  exact ⟨α, by rw [← hα, comp_ce]⟩
theorem IsPush.ex {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush) (g : Y ⟶ Z) (m : ℤ) {fg : X ⟶ Z} (y : DerivedArrowOver fg k K M)
    (h : f ≫ g = fg) (hk : n + m = k := by omega) : ∃ ψ : DerivedArrowOver g m L M, φ.ce ≫ ψ.ce = y.ce := by
  obtain ⟨α, hα⟩ := (hφ.bij g fg h m k hk M).2 y
  exact ⟨α, by rw [← hα, comp_ce]⟩
theorem IsCartesianOfDegree.of_ce_eq {f' : X ⟶ Y} {n' : ℤ} {φ : DerivedArrowOver f n K L} {φ' : DerivedArrowOver f' n' K L} (hφ : φ.IsCartesianOfDegree)
    (h : φ.ce = φ'.ce) : φ'.IsCartesianOfDegree := by
  cases h; exact hφ
theorem IsCartesianOfDegree.of_ce_comp_eq {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} {fg : X ⟶ Z} {y : DerivedArrowOver fg k K M} (h₁ : φ.IsCartesianOfDegree)
    (h₂ : ψ.IsCartesianOfDegree) (h : φ.ce ≫ ψ.ce = y.ce) : y.IsCartesianOfDegree :=
  (h₁.comp h₂ rfl rfl).of_ce_eq (by rw [DerivedArrowOver.comp_ce, h])
theorem IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} {fg : X ⟶ Z} {y : DerivedArrowOver fg k K M} (h₁ : y.IsCartesianOfDegree)
    (h₂ : ψ.IsCartesianOfDegree) (h : φ.ce ≫ ψ.ce = y.ce) : φ.IsCartesianOfDegree :=
  IsCartesianOfDegree.of_comp rfl rfl (h₁.of_ce_eq (by rw [DerivedArrowOver.comp_ce, h])) h₂
theorem act_eq_cpt {φ : DerivedArrowOver f m K L} {c : EtaleHypercohomology L n} (h : m + n = k) {w : EtaleHypercohomology K k}
    (H : w.ce ≫ (u f).ce = φ.ce ≫ c.ce) : w = φ.act c k h :=
  (cst_isCartesianOfDegree _).cancel (H.trans (ce_act_comp_ce_u φ c h).symm)
end DerivedArrowOver

theorem cpt_transfer {V V' H H' : Type*} [AddCommGroup H] [Module Λ H] [AddCommGroup H'] [Module Λ H']
    (F : V → Module.Dual Λ H) (G : V' → Module.Dual Λ H') (β : V → V') (hβ : Function.Bijective β)
    (α : H' →ₗ[Λ] H) (hα : Function.Bijective α) (h : ∀ v c, F v (α c) = G (β v) c) :
    Function.Bijective F ↔ Function.Bijective G := by
  have e : (LinearEquiv.ofBijective α hα).dualMap ∘ F = G ∘ β := by
    ext v c; exact h v c
  rw [← Function.Bijective.of_comp_iff' (LinearEquiv.ofBijective α hα).dualMap.bijective F, e,
    Function.Bijective.of_comp_iff G hβ]

theorem cpt_isRes_comp {T₁ T₂ : Set X} {K P₁ P : D Λ X} {ρ₁ : DerivedArrowOver (𝟙 X) 0 P₁ K} {ρ₂ : DerivedArrowOver (𝟙 X) 0 P P₁}
    (h₁ : IsRes T₁ ρ₁) (h₂ : IsRes T₂ ρ₂) : IsRes (T₁ ∩ T₂) (ρ₂.comp ρ₁ (𝟙 X) 0) := by
  constructor
  · intro x hx
    by_cases h : x.pt ∈ T₂
    · exact isZero_of_isCartesianOfDegree_of_isZero_pullback (h₂.2 x h) (h₁.1 x fun h' => hx ⟨h', h⟩)
    · exact h₂.1 x h
  · intro x hx
    obtain ⟨β, hβ⟩ := (DerivedArrowOver.cart_isCartesianOfDegree x.x P₁).ex (𝟙 _) 0 ((DerivedArrowOver.cartesianArrow x.x P).comp ρ₂ x.x 0) (by simp)
    have hc : β.IsCartesianOfDegree := (h₂.2 x hx.2).isCartesianOfDegree_of_ce_comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hβ
    refine hc.of_ce_comp_eq (h₁.2 x hx.1) ?_
    simp only [DerivedArrowOver.comp_ce] at hβ ⊢
    rw [reassoc_of% hβ]

theorem cpt_isRes_push {U : SmallScheme₂} {i : U ⟶ X}
    (hlift : ∀ x : GPt X, x.pt ∈ Set.range i → ∃ y : Sp x.Ω ⟶ U, y ≫ i = x.x)
    {K P : D Λ X} {K' P' : D Λ U} {φ : DerivedArrowOver i 0 K' K} {ψ : DerivedArrowOver i 0 P' P} (hφ : φ.IsCartesianOfDegree) (hψ : ψ.IsCartesianOfDegree)
    (hK : VanOn K (Set.range i)ᶜ) (hP : VanOn P (Set.range i)ᶜ) {ρ' : DerivedArrowOver (𝟙 U) 0 P' K'} {ρ : DerivedArrowOver (𝟙 X) 0 P K}
    (w : ψ.ce ≫ ρ.ce = ρ'.ce ≫ φ.ce) {T : Set X} (h : IsRes (i ⁻¹' T) ρ') : IsRes T ρ := by
  constructor
  · intro x hx
    by_cases hr : x.pt ∈ Set.range i
    · obtain ⟨y, hy⟩ := hlift x hr
      have e : i (GPt.pt ⟨x.Ω, y⟩) = x.pt := by
        show (y ≫ i) _ = x.pt
        rw [hy]; rfl
      exact cpt_isZero_of_isCartesianOfDegree ((DerivedArrowOver.cart_isCartesianOfDegree y P').comp hψ hy rfl)
        (h.1 ⟨x.Ω, y⟩ fun h' => hx (e ▸ h'))
    · exact hP x hr
  · intro x hx
    by_cases hr : x.pt ∈ Set.range i
    · obtain ⟨y, hy⟩ := hlift x hr
      have e : i (GPt.pt ⟨x.Ω, y⟩) = x.pt := by
        show (y ≫ i) _ = x.pt
        rw [hy]; rfl
      have h1 := (DerivedArrowOver.cart_isCartesianOfDegree y P').comp hψ hy (add_zero 0)
      obtain ⟨β, hβ⟩ := h1.ex (𝟙 _) 0 (DerivedArrowOver.cartesianArrow x.x P) (by simp)
      have hc : β.IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).isCartesianOfDegree_of_ce_comp h1 hβ
      have h2 := (h.2 ⟨x.Ω, y⟩ (show i _ ∈ T from e ▸ hx)).comp hφ hy (add_zero 0)
      refine hc.of_ce_comp_eq h2 ?_
      simp only [DerivedArrowOver.comp_ce, Category.assoc] at hβ ⊢
      rw [← hβ, ← w]; simp only [Category.assoc]
    · exact cpt_isCartesianOfDegree_of_isZero _ (hP x hr) (hK x hr)

end EtaleCohomologyTheory
