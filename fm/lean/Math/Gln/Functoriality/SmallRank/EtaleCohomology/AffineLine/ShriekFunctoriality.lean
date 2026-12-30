import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekCalculus
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z S S' S'' : SmallScheme₂}
variable {Q'' : P1 S''} {Q' : P1 S'} {Q : P1 S} {g : S' ⟶ S}

theorem ProjLineCartesianSquare.map_unique (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} {x : ShriekPushforward Q' C} {y : ShriekPushforward Q B} {m : ℤ}
    {v : DerivedArrowOver d.a m C B} {w w' : DerivedArrowOver g m x.L y.L} (h : d.Map x y v w) (h' : d.Map x y v w') : w = w' :=
  (d.exists_map x y v).unique h h'

theorem ProjLineCartesianSquare.map_add (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} {x : ShriekPushforward Q' C} {y : ShriekPushforward Q B} {m : ℤ}
    {v v₂ : DerivedArrowOver d.a m C B} {w w₂ : DerivedArrowOver g m x.L y.L} (h : d.Map x y v w) (h₂ : d.Map x y v₂ w₂) :
    d.Map x y (v + v₂) (w + w₂) := by
  obtain ⟨v', a1, a2⟩ := h; obtain ⟨v₂', b1, b2⟩ := h₂
  exact ⟨v' + v₂', by rw [DerivedArrowOver.comp_add, DerivedArrowOver.add_comp, a1, b1], by rw [DerivedArrowOver.comp_add, DerivedArrowOver.add_comp, a2, b2]⟩

theorem ProjLineCartesianSquare.map_smul (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} {x : ShriekPushforward Q' C} {y : ShriekPushforward Q B} {m : ℤ}
    {v : DerivedArrowOver d.a m C B} {w : DerivedArrowOver g m x.L y.L} (h : d.Map x y v w) (r : Λ) : d.Map x y (r • v) (r • w) := by
  obtain ⟨v', a1, a2⟩ := h
  exact ⟨r • v', by rw [DerivedArrowOver.comp_smul, DerivedArrowOver.smul_comp, a1], by rw [DerivedArrowOver.comp_smul, DerivedArrowOver.smul_comp, a2]⟩

theorem ProjLineCartesianSquare.map_neg (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} {x : ShriekPushforward Q' C} {y : ShriekPushforward Q B} {m : ℤ}
    {v : DerivedArrowOver d.a m C B} {w : DerivedArrowOver g m x.L y.L} (h : d.Map x y v w) : d.Map x y (-v) (-w) := by
  simpa only [neg_one_smul] using d.map_smul h (-1)

theorem ProjLineCartesianSquare.map_zero (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} (x : ShriekPushforward Q' C) (y : ShriekPushforward Q B) (m : ℤ) :
    d.Map x y (0 : DerivedArrowOver d.a m C B) 0 :=
  ⟨0, by rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp], by rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]⟩

theorem ShriekPushforward.map_id {C : D Λ Q.A} (x : ShriekPushforward Q C) : x.Map x (DerivedArrowOver.id C) (DerivedArrowOver.id x.L) :=
  ⟨DerivedArrowOver.id x.B', by rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp], by rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]⟩

theorem ProjLineCartesianSquare.map_comp {g₁ : S'' ⟶ S'} {g₂ : S' ⟶ S} {g₃ : S'' ⟶ S} (d₁ : ProjLineCartesianSquare Q'' Q' g₁) (d₂ : ProjLineCartesianSquare Q' Q g₂)
    (d : ProjLineCartesianSquare Q'' Q g₃) (hG : d₁.G ≫ d₂.G = d.G) (ha : d₁.a ≫ d₂.a = d.a) (hg : g₁ ≫ g₂ = g₃) {C₁ : D Λ Q''.A} {C₂ : D Λ Q'.A} {C₃ : D Λ Q.A}
    {x : ShriekPushforward Q'' C₁} {y : ShriekPushforward Q' C₂} {z : ShriekPushforward Q C₃} {m₁ m₂ : ℤ} {v₁ : DerivedArrowOver d₁.a m₁ C₁ C₂} {v₂ : DerivedArrowOver d₂.a m₂ C₂ C₃}
    {w₁ : DerivedArrowOver g₁ m₁ x.L y.L} {w₂ : DerivedArrowOver g₂ m₂ y.L z.L} (h₁ : d₁.Map x y v₁ w₁) (h₂ : d₂.Map y z v₂ w₂) :
    d.Map x z (v₁.comp v₂ d.a (m₁ + m₂) ha) (w₁.comp w₂ g₃ (m₁ + m₂) hg) := by
  obtain ⟨v₁', a1, a2⟩ := h₁; obtain ⟨v₂', b1, b2⟩ := h₂
  have eja : d₁.ja ≫ d₂.G = d.ja := by rw [← d₁.h₁, Category.assoc, hG, d.h₁]
  have epg : d₁.pg ≫ g₂ = d.pg := by rw [← d₁.h₄, Category.assoc, hg, d.h₄]
  refine ⟨v₁'.comp v₂' d.G (m₁ + m₂) hG, ?_, ?_⟩
  · have A := DerivedArrowOver.comp_assoc x.e v₁' v₂' d₁.h₁ hG eja (zero_add m₁) rfl rfl
    have B := DerivedArrowOver.comp_assoc v₁ y.e v₂' d₁.h₂ d₂.h₁ eja (add_zero m₁) (zero_add m₂) rfl
    have C := DerivedArrowOver.comp_assoc v₁ v₂ z.e ha d₂.h₂ d.h₂ rfl (add_zero m₂) (add_zero (m₁ + m₂))
    rw [← A, a1, B, b1, ← C]
  · have A := DerivedArrowOver.comp_assoc x.φ w₁ w₂ d₁.h₄ hg epg (zero_add m₁) rfl rfl
    have B := DerivedArrowOver.comp_assoc v₁' y.φ w₂ d₁.h₃ d₂.h₄ epg (add_zero m₁) (zero_add m₂) rfl
    have C := DerivedArrowOver.comp_assoc v₁' v₂' z.φ hG d₂.h₃ d.h₃ rfl (add_zero m₂) (add_zero (m₁ + m₂))
    rw [← A, a2, B, b2, ← C]

theorem ShriekPushforward.map_comp {C₁ C₂ C₃ : D Λ Q.A} {x : ShriekPushforward Q C₁} {y : ShriekPushforward Q C₂} {z : ShriekPushforward Q C₃} {m₁ m₂ : ℤ}
    {v₁ : DerivedArrowOver (𝟙 Q.A) m₁ C₁ C₂} {v₂ : DerivedArrowOver (𝟙 Q.A) m₂ C₂ C₃} {w₁ : DerivedArrowOver (𝟙 S) m₁ x.L y.L} {w₂ : DerivedArrowOver (𝟙 S) m₂ y.L z.L}
    (h₁ : x.Map y v₁ w₁) (h₂ : y.Map z v₂ w₂) : x.Map z (v₁.comp v₂ (𝟙 _) (m₁ + m₂)) (w₁.comp w₂ (𝟙 _) (m₁ + m₂)) :=
  ProjLineCartesianSquare.map_comp (ProjLineCartesianSquare.id Q) (ProjLineCartesianSquare.id Q) (ProjLineCartesianSquare.id Q) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) h₁ h₂

theorem ShriekPushforward.isCartesianOfDegree_of_map {C B : D Λ Q.A} (x : ShriekPushforward Q C) (y : ShriekPushforward Q B) (hB : Bdd B) {m : ℤ} {v : DerivedArrowOver (𝟙 Q.A) m C B}
    (hv : v.IsCartesianOfDegree) {w : DerivedArrowOver (𝟙 S) m x.L y.L} (hw : x.Map y v w) : w.IsCartesianOfDegree :=
  (ProjLineCartesianSquare.id Q).isCartesianOfDegree_of_map_baseChange (baseChangeAlong_etale Q.p (𝟙 S)) x y hB hv hw

theorem isZero_dpb_of_isCartesianOfDegree_zero {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) (hK : IsZero K) :
    IsZero ((derivedEtalePullback Λ f).obj L) := by
  have : IsIso φ.hom := hφ
  exact IsZero.of_iso (Functor.map_isZero _ hK) (asIso φ.hom)

theorem isCartesianOfDegree_shriek_of_section (Q : P1 S) {σ : S ⟶ Q.A} (hσ : σ ≫ Q.j ≫ Q.p = 𝟙 S) {M : D Λ S} {P : D Λ Q.A} {ψ : DerivedArrowOver σ 0 M P}
    (hψ : ψ.IsPush) (y : ShriekPushforward Q P) :
    ((ψ.comp y.e (σ ≫ Q.j) 0).comp y.φ (𝟙 S) 0 (by rw [Category.assoc, hσ])).IsCartesianOfDegree := by
  have : IsClosedImmersion ((σ ≫ Q.j) ≫ Q.p) := by rw [Category.assoc, hσ]; infer_instance
  have h1 : IsClosedImmersion (σ ≫ Q.j) := IsClosedImmersion.of_comp (σ ≫ Q.j) Q.p
  have h2 : IsClosedImmersion σ := IsClosedImmersion.of_comp σ Q.j
  have hc : (ψ.comp y.e (σ ≫ Q.j) 0).IsCartesianOfDegree := hψ.isCartesianOfDegree_closed.comp y.he.1 _ _
  have hv : VanOn y.B' (Set.range (σ ≫ Q.j))ᶜ := by
    intro z hz
    by_cases hj : z.pt ∈ Set.range Q.j
    · obtain ⟨y₀, hy₀⟩ := exists_lift_geomPoint_of_isOpenImmersion z hj
      have hc0 : ((DerivedArrowOver.cartesianArrow y₀ P).comp y.e z.x 0 hy₀).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp y.he.1 _ _
      refine isZero_dpb_of_isCartesianOfDegree_zero hc0 (hψ.vanOn_closed ⟨z.Ω, y₀⟩ fun ⟨s, hs⟩ => hz ⟨s, ?_⟩)
      have := congrArg (fun φ => φ.base (IsLocalRing.closedPoint z.Ω)) hy₀
      simp only [Scheme.Hom.comp_base] at this
      show (σ ≫ Q.j).base s = z.x.base _
      rw [Scheme.Hom.comp_base, TopCat.comp_app, ← this]
      exact congrArg Q.j.base hs
    · exact y.he.2 z hj
  exact (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 ((hc.isPush_closed hv).comp y.hφ _ _)

end EtaleCohomologyTheory
