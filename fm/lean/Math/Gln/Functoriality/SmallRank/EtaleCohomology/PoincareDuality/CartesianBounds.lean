import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem cpt_isCartesianOfDegree_of_isZero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) (hK : IsZero K)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : φ.IsCartesianOfDegree := by
  have h' : IsZero (K⟦n⟧) := (shiftFunctor (D Λ X) n).map_isZero hK
  show IsIso φ.hom
  exact ⟨⟨h'.to_ _, hL.eq_of_src _ _, h'.eq_of_src _ _⟩⟩

theorem cpt_isZero_of_isCartesianOfDegree {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree)
    (hK : IsZero K) : IsZero ((derivedEtalePullback Λ f).obj L) := by
  have : IsIso φ.hom := h
  exact IsZero.of_iso ((shiftFunctor (D Λ X) n).map_isZero hK) (asIso φ.hom)

theorem isZero_of_isCartesianOfDegree_of_isZero_pullback {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso φ.hom := h
  have h1 : IsZero (K⟦n⟧) := IsZero.of_iso hL (asIso φ.hom).symm
  exact IsZero.of_iso ((shiftFunctor (D Λ X) (-n)).map_isZero h1)
    ((shiftFunctorCompIsoId (D Λ X) n (-n) (by omega)).app K).symm

theorem cpt_isZero_of_id {K : D Λ X} (h : DerivedArrowOver.id K = 0) : IsZero K := by
  have hc := DerivedArrowOver.id_isCartesianOfDegree K
  rw [h] at hc
  have : IsIso (0 : (derivedEtalePullback Λ (𝟙 X)).obj K ⟶ K⟦(0:ℤ)⟧) := hc
  have h0 : IsZero (K⟦(0:ℤ)⟧) := IsZero.of_epi_zero ((derivedEtalePullback Λ (𝟙 X)).obj K) _
  exact IsZero.of_iso h0 ((shiftFunctorZero (D Λ X) ℤ).app K).symm

theorem cpt_fn_comp (a : X ⟶ Y) (b : Y ⟶ Z) (u : Γ(Z, ⊤)) : fn (a ≫ b) u = fn a (fn b u) := rfl

theorem cpt_lift_pt (j : W ⟶ X) [IsOpenImmersion j] (x : GPt X) (hx : x.pt ∈ Set.range j) :
    ∃ y : Sp x.Ω ⟶ W, y ≫ j = x.x := by
  refine ⟨IsOpenImmersion.lift j x.x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨z, rfl⟩
  have : z = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
  rw [this]; exact hx

theorem isCartesianOfDegree_of_open_of_vanOn {g : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (χ : DerivedArrowOver g n K L) {U : SmallScheme₂} (j : U ⟶ X)
    [IsOpenImmersion j] {K' : D Λ U} (φ' : DerivedArrowOver j 0 K' K) (hφ' : φ'.IsCartesianOfDegree)
    (h1 : (φ'.comp χ (j ≫ g) n).IsCartesianOfDegree) (hK : VanOn K (Set.range j)ᶜ) {T : Set Y} (hL : VanOn L T)
    (hT : ∀ x, x ∉ Set.range j → g x ∈ T) : χ.IsCartesianOfDegree := by
  apply DerivedArrowOver.isCartesianOfDegree_of_small
  intro x _
  by_cases hx : x.pt ∈ Set.range j
  · obtain ⟨y, hy⟩ := cpt_lift_pt j x hx
    have hα : ((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hφ' _ _
    obtain ⟨β, hβ⟩ := (hα.bij (𝟙 _) x.x (Category.id_comp _) 0 0 (by omega) ((derivedEtalePullback Λ x.x).obj K)).2
      (DerivedArrowOver.cartesianArrow x.x K)
    have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) hα
    have e1 : (β.comp ((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0) x.x 0).comp χ (x.x ≫ g) n =
        β.comp (((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0).comp χ (x.x ≫ g) n) (x.x ≫ g) n :=
      DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) rfl rfl (by omega) (by omega) (by omega)
    have e2 : ((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0).comp χ (x.x ≫ g) n =
        (DerivedArrowOver.cartesianArrow y K').comp (φ'.comp χ (j ≫ g) n) (x.x ≫ g) n (by rw [← Category.assoc, hy]) :=
      DerivedArrowOver.comp_assoc _ _ _ hy rfl rfl (by omega) (by omega) (by omega)
    rw [← hβ, e1, e2]
    exact hβc.comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp h1 _ _) _ _
  · apply cpt_isCartesianOfDegree_of_isZero
    · exact hK x hx
    · exact hL ⟨x.Ω, x.x ≫ g⟩ (hT _ hx)

theorem vanOn_image_union_compl_of_isExt0 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (h : φ.IsExt0) {T : Set X} (hK : VanOn K T) : VanOn L (j '' T ∪ (Set.range j)ᶜ) := by
  intro x hx
  rcases hx with ⟨z, hz, hzx⟩ | hx
  · obtain ⟨y, hy⟩ := cpt_lift_pt j x ⟨z, hzx⟩
    have hc : ((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp h.1 _ _
    have hyz : y (IsLocalRing.closedPoint x.Ω) = z := j.isOpenEmbedding.injective (by
      have e : (y ≫ j) (IsLocalRing.closedPoint x.Ω) = x.pt := by rw [hy]; rfl
      exact e.trans hzx.symm)
    have h0 : IsZero ((derivedEtalePullback Λ y).obj K) := hK ⟨x.Ω, y⟩ (by show y (IsLocalRing.closedPoint x.Ω) ∈ T; rw [hyz]; exact hz)
    exact cpt_isZero_of_isCartesianOfDegree hc h0
  · exact h.2 x hx

theorem cpt_isLE_of_hom (K : D Λ X) (n : ℤ)
    (h : ∀ M : D Λ X, M.IsGE (n + 1) → ∀ v : DerivedArrowOver (𝟙 X) 0 M K, v = 0) : K.IsLE n := by
  obtain ⟨K₁, K₃, T, h1, h3, -, -⟩ := exists_trunc K n
  have := h1; have := h3
  have hb : T.b = 0 := h K₃ h3 T.b
  obtain ⟨y, hy⟩ := T.triangle_coexact_third (𝟙 X) (-1) 0 (by omega) K₃ (DerivedArrowOver.id K₃) (by rw [DerivedArrowOver.id_comp, hb])
  have hy0 : y = 0 := DerivedArrowOver.eq_zero_of_le y (n + 1) n (by omega)
  have hz : IsZero K₃ := cpt_isZero_of_id (by rw [← hy, hy0, DerivedArrowOver.zero_comp])
  have ha : T.a.IsCartesianOfDegree := T.isCartesianOfDegree_a_iff.2 hz
  exact IsCartesianOfDegree.isLE ha n n (by omega)

theorem cpt_fn_sub (p : X ⟶ Y) (a b : Γ(Y, ⊤)) : fn p (a - b) = fn p a - fn p b := map_sub p.appTop.hom a b

theorem cpt_fn_zero (p : X ⟶ Y) : fn p (0 : Γ(Y, ⊤)) = 0 := map_zero p.appTop.hom

theorem cpt_fn_eq_zero {T A : SmallScheme₂} [IsReduced T] (p : T ⟶ A) (u : Γ(A, ⊤)) (h : ∀ z, p z ∉ A.basicOpen u) :
    fn p u = 0 := by
  have e : p ⁻¹ᵁ A.basicOpen u = ⊥ := by ext z; exact ⟨fun hz => (h z hz).elim, fun hz => by simp at hz⟩
  rw [Scheme.preimage_basicOpen_top] at e
  exact (AlgebraicGeometry.basicOpen_eq_bot_iff _).1 e

theorem cpt_section {A S : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (s : ι → Γ(S, ⊤)) :
    ∃ σ : S ⟶ A, σ ≫ f = 𝟙 S ∧ ∀ i, fn σ (t i) = s i := (h S (𝟙 S) s).exists

theorem zer_sub_fn_eq_range {A S : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (σ : S ⟶ A)
    (hσ : σ ≫ f = 𝟙 S) (s : ι → Γ(S, ⊤)) (hs : ∀ i, fn σ (t i) = s i) :
    Zer (fun i => t i - fn f (s i)) = Set.range σ := by
  ext y; constructor
  · intro hy
    let p := A.fromSpecResidueField y
    have h0 : ∀ i, fn p (t i - fn f (s i)) = 0 := fun i =>
      cpt_fn_eq_zero p _ (fun z => by rw [Scheme.fromSpecResidueField_apply]; exact hy i)
    obtain ⟨a, -, ha⟩ := h _ (p ≫ f) (fun i => fn (p ≫ f) (s i))
    have e1 : p = a := ha p ⟨rfl, fun i => by
      have := h0 i; rw [cpt_fn_sub, sub_eq_zero] at this; rw [this, cpt_fn_comp]⟩
    have e2 : (p ≫ f) ≫ σ = a := ha _ ⟨by rw [Category.assoc, hσ, Category.comp_id], fun i => by
      rw [cpt_fn_comp, hs, cpt_fn_comp]⟩
    refine ⟨(p ≫ f) (IsLocalRing.closedPoint _), ?_⟩
    show ((p ≫ f) ≫ σ) (IsLocalRing.closedPoint _) = y
    rw [e2, ← e1]; exact Scheme.fromSpecResidueField_apply y _
  · rintro ⟨z, rfl⟩ i hz
    have : z ∈ σ ⁻¹ᵁ A.basicOpen (t i - fn f (s i)) := hz
    rw [Scheme.preimage_basicOpen_top] at this
    have e : σ.appTop (t i - fn f (s i)) = 0 := by
      show fn σ (t i - fn f (s i)) = 0
      rw [cpt_fn_sub, hs, ← cpt_fn_comp, hσ]; show s i - (𝟙 S : S ⟶ S).appTop (s i) = 0; simp
    rw [e, Scheme.basicOpen_zero] at this
    exact this

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem cpt_vanOn_mono {K : D Λ X} {T T' : Set X} (h : VanOn K T) (hT : T' ⊆ T) : VanOn K T' :=
  fun x hx => h x (hT hx)

theorem cpt_comp_fg {X' Y₁ Y₂ Z' : SmallScheme₂} {f₁ : X' ⟶ Y₁} {g₁ : Y₁ ⟶ Z'} {f₂ : X' ⟶ Y₂} {g₂ : Y₂ ⟶ Z'}
    {n₁ m₁ n₂ m₂ k : ℤ} {K : D Λ X'} {L₁ : D Λ Y₁} {L₂ : D Λ Y₂} {M : D Λ Z'}
    {φ₁ : DerivedArrowOver f₁ n₁ K L₁} {ψ₁ : DerivedArrowOver g₁ m₁ L₁ M} {φ₂ : DerivedArrowOver f₂ n₂ K L₂} {ψ₂ : DerivedArrowOver g₂ m₂ L₂ M} {fg fg' : X' ⟶ Z'}
    (e : fg = fg') {h₁ h₂ hk₁ hk₂} (h₁' : f₁ ≫ g₁ = fg') (h₂' : f₂ ≫ g₂ = fg')
    (H : φ₁.comp ψ₁ fg k h₁ hk₁ = φ₂.comp ψ₂ fg k h₂ hk₂) :
    φ₁.comp ψ₁ fg' k h₁' hk₁ = φ₂.comp ψ₂ fg' k h₂' hk₂ := by
  subst e; exact H

theorem cpt_subsingleton {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (hK : IsZero K) :
    Subsingleton (DerivedArrowOver f n K L) :=
  ⟨fun a b => ((shiftFunctor (D Λ X) n).map_isZero hK).eq_of_tgt (DerivedArrowOver.hom a) (DerivedArrowOver.hom b)⟩

theorem cpt_isGE_zero {Ω : Type} [Field Ω] [IsAlgClosed Ω] {K : D Λ (Sp Ω)} (hK : IsZero K) (a : ℤ) :
    K.IsGE a := (isGE_iff_hypercohomology K a).2 fun n _ => cpt_subsingleton hK

theorem cpt_isLE_zero {Ω : Type} [Field Ω] [IsAlgClosed Ω] {K : D Λ (Sp Ω)} (hK : IsZero K) (a : ℤ) :
    K.IsLE a := (isLE_iff_hypercohomology K a).2 fun n _ => cpt_subsingleton hK

theorem isCartesianOfDegree_of_geomPoint_lift_of_vanOn {g : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (χ : DerivedArrowOver g n K L) {U : SmallScheme₂} (i : U ⟶ X)
    (hlift : ∀ x : GPt X, x.pt ∈ Set.range i → ∃ y : Sp x.Ω ⟶ U, y ≫ i = x.x)
    {K' : D Λ U} (φ' : DerivedArrowOver i 0 K' K) (hφ' : φ'.IsCartesianOfDegree)
    (h1 : (φ'.comp χ (i ≫ g) n).IsCartesianOfDegree) (hK : VanOn K (Set.range i)ᶜ) {T : Set Y} (hL : VanOn L T)
    (hT : ∀ x, x ∉ Set.range i → g x ∈ T) : χ.IsCartesianOfDegree := by
  apply DerivedArrowOver.isCartesianOfDegree_of_small
  intro x _
  by_cases hx : x.pt ∈ Set.range i
  · obtain ⟨y, hy⟩ := hlift x hx
    have hα : ((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hφ' _ _
    obtain ⟨β, hβ⟩ := (hα.bij (𝟙 _) x.x (Category.id_comp _) 0 0 (by omega) ((derivedEtalePullback Λ x.x).obj K)).2
      (DerivedArrowOver.cartesianArrow x.x K)
    have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) hα
    have e1 : (β.comp ((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0) x.x 0).comp χ (x.x ≫ g) n =
        β.comp (((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0).comp χ (x.x ≫ g) n) (x.x ≫ g) n :=
      DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) rfl rfl (by omega) (by omega) (by omega)
    have e2 : ((DerivedArrowOver.cartesianArrow y K').comp φ' x.x 0).comp χ (x.x ≫ g) n =
        (DerivedArrowOver.cartesianArrow y K').comp (φ'.comp χ (i ≫ g) n) (x.x ≫ g) n (by rw [← Category.assoc, hy]) :=
      DerivedArrowOver.comp_assoc _ _ _ hy rfl rfl (by omega) (by omega) (by omega)
    rw [← hβ, e1, e2]
    exact hβc.comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp h1 _ _) _ _
  · apply cpt_isCartesianOfDegree_of_isZero
    · exact hK x hx
    · exact hL ⟨x.Ω, x.x ≫ g⟩ (hT _ hx)

theorem cpt_van_lift {i : X ⟶ Y} (hlift : ∀ x : GPt Y, x.pt ∈ Set.range i → ∃ y : Sp x.Ω ⟶ X, y ≫ i = x.x)
    {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver i 0 K L} (hφ : φ.IsCartesianOfDegree) (hL : VanOn L (Set.range i)ᶜ) {T : Set X}
    (hK : VanOn K T) (hinj : Function.Injective i) : VanOn L (i '' T ∪ (Set.range i)ᶜ) := by
  intro x hx
  rcases hx with ⟨z, hz, hzx⟩ | hx
  · obtain ⟨y, hy⟩ := hlift x ⟨z, hzx⟩
    have hc : ((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hφ _ _
    have hyz : y (IsLocalRing.closedPoint x.Ω) = z := hinj (by
      have e : (y ≫ i) (IsLocalRing.closedPoint x.Ω) = x.pt := by rw [hy]; rfl
      exact e.trans hzx.symm)
    have h0 : IsZero ((derivedEtalePullback Λ y).obj K) := hK ⟨x.Ω, y⟩ (by
      show y (IsLocalRing.closedPoint x.Ω) ∈ T; rw [hyz]; exact hz)
    exact cpt_isZero_of_isCartesianOfDegree hc h0
  · exact hL x hx

theorem cpt_lift_open (j : W ⟶ X) [IsOpenImmersion j] :
    ∀ x : GPt X, x.pt ∈ Set.range j → ∃ y : Sp x.Ω ⟶ W, y ≫ j = x.x := cpt_lift_pt j

theorem cpt_lift_section {A S : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (σ : S ⟶ A)
    (hσ : σ ≫ f = 𝟙 S) (s : ι → Γ(S, ⊤)) (hs : ∀ i, fn σ (t i) = s i) :
    ∀ x : GPt A, x.pt ∈ Set.range σ → ∃ y : Sp x.Ω ⟶ S, y ≫ σ = x.x := by
  intro x hx
  rw [← zer_sub_fn_eq_range h σ hσ s hs] at hx
  have h0 : ∀ i, fn x.x (t i - fn f (s i)) = 0 := fun i => cpt_fn_eq_zero x.x _ (fun z => by
    have : z = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
    rw [this]; exact hx i)
  obtain ⟨a, -, ha⟩ := h _ (x.x ≫ f) (fun i => fn (x.x ≫ f) (s i))
  have e1 : x.x = a := ha _ ⟨rfl, fun i => by
    have := h0 i; rw [cpt_fn_sub, sub_eq_zero] at this; rw [this, cpt_fn_comp]⟩
  have e2 : (x.x ≫ f) ≫ σ = a := ha _ ⟨by rw [Category.assoc, hσ, Category.comp_id], fun i => by
    rw [cpt_fn_comp, hs, cpt_fn_comp]⟩
  exact ⟨x.x ≫ f, e2.trans e1.symm⟩

theorem cpt_sectionZeroSet {A : SmallScheme₂} (u : Γ(A, ⊤)) : SectionZeroSet u = Zer (fun _ : Unit => u) := by
  ext y; simp [Zer, SectionZeroSet]

theorem isGE_of_isExt0 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (h : φ.IsExt0) (a : ℤ) [K.IsGE a] : L.IsGE a := by
  apply isGE_of_small
  intro x _
  by_cases hx : x.pt ∈ Set.range j
  · obtain ⟨y, hy⟩ := cpt_lift_pt j x hx
    have hα : ((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp h.1 _ _
    obtain ⟨β, hβ⟩ := (hα.bij (𝟙 _) x.x (Category.id_comp _) 0 0 (by omega) ((derivedEtalePullback Λ x.x).obj L)).2
      (DerivedArrowOver.cartesianArrow x.x L)
    have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) hα
    have : ((derivedEtalePullback Λ y).obj K).IsGE a := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree y K) a a (by omega)
    exact IsCartesianOfDegree.isGE hβc a a (by omega)
  · exact cpt_isGE_zero (h.2 x hx) a

theorem isLE_of_isExt0 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (h : φ.IsExt0) (a : ℤ) [K.IsLE a] : L.IsLE a := by
  apply isLE_of_small
  intro x _
  by_cases hx : x.pt ∈ Set.range j
  · obtain ⟨y, hy⟩ := cpt_lift_pt j x hx
    have hα : ((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp h.1 _ _
    obtain ⟨β, hβ⟩ := (hα.bij (𝟙 _) x.x (Category.id_comp _) 0 0 (by omega) ((derivedEtalePullback Λ x.x).obj L)).2
      (DerivedArrowOver.cartesianArrow x.x L)
    have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) hα
    have : ((derivedEtalePullback Λ y).obj K).IsLE a := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree y K) a a (by omega)
    exact IsCartesianOfDegree.isLE hβc a a (by omega)
  · exact cpt_isLE_zero (h.2 x hx) a

theorem bdd_of_isExt0_of_bdd {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (h : φ.IsExt0) (hK : Bdd K) : Bdd L := by
  obtain ⟨a, ha⟩ := hK
  exact ⟨a, isGE_of_isExt0 h a⟩

theorem cpt_id_isPush (K : D Λ X) : (DerivedArrowOver.id K).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.id_isCartesianOfDegree K)

theorem isPush_of_isCartesianOfDegree_id {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) 0 K L} (h : φ.IsCartesianOfDegree) : φ.IsPush :=
  (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 h

end EtaleCohomologyTheory
end
end
