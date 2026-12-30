import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.ModelExistence

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

def BoundaryOrderFromReduction : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y →
  ∀ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (R E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E]
    (Λ : LineExpansionData O k₁ R E) (W : Type) [CommRing W] [Algebra O W] [Algebra R W] [IsScalarTower O R W] (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'})
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}), S ⊆ S' → Transcendental ka t → Λ.IsValidLineExpansion → Λ.π = π → Λ.p = p → Λ.f = f → Λ.r = r → Cu.IsValidLineCover Λ cu → IsReductionToLiftedPlaneModel c S' Λ cu t ρ →
    ∃ C₁ : ℕ, ∀ (s : L) (h : W) (a : ℤ), ρ s = Ideal.Quotient.mk _ h →
      (∀ b ∈ cu.β, ∀ b₀ : k, algebraMap k k₁ b₀ = b → (∀ x : PadicSections.B.HPlace k L, algebraMap K L t ∈ x.1 → vl x (algebraMap K L t) = b₀ →
          Og x (s * (algebraMap K L t - algebraMap k L b₀) ^ (-(a + C₁))) 0) → ∀ i, ∀ n < a, Λ.π ∣ Λ.co n (Λ.lb (some b) (cu.pb.basis.repr h i))) ∧
      ((∀ x : PadicSections.B.HPlace k L, algebraMap K L t ∉ x.1 → Og x (s * algebraMap K L t ^ (a + C₁)) 0) → ∀ i, ∀ n < a, Λ.π ∣ Λ.co n (Λ.lb none (cu.pb.basis.repr h i)))
def BoundedPoleFunctionLifts : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y →
  ∀ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (R E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E]
    (Λ : LineExpansionData O k₁ R E) (W : Type) [CommRing W] [Algebra O W] [Algebra R W] [IsScalarTower O R W] (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'})
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}), S ⊆ S' → Transcendental ka t → Λ.IsValidLineExpansion → Λ.π = π → Λ.p = p → Λ.f = f → Λ.r = r → Cu.IsValidLineCover Λ cu → IsReductionToLiftedPlaneModel c S' Λ cu t ρ →
    ∃ C : ℕ, ∀ (s : L) (a : ℕ), s ≠ 0 → (∀ x : PadicSections.B.HPlace k L, Og x s (-(a : ℤ))) → ∃ (h : W) (β' : Finset k₁), ρ s = Ideal.Quotient.mk _ h ∧
      Cu.HasPoleBoundsOnCover Λ cu β' 0 (C * (a + 1)) h ∧ ((∀ z : {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}, s ∈ z.1.1) → β' = cu.β) ∧ ∀ (h₂ : W) (β₂ : Finset k₁) (e d : ℕ), ρ s = Ideal.Quotient.mk _ h₂ → Cu.HasPoleBoundsOnCover Λ cu β₂ e d h₂ →
        ∃ (h' : W) (β'' : Finset k₁) (e' d' : ℕ), Cu.HasPoleBoundsOnCover Λ cu β'' e' d' h' ∧ h₂ * h' = 1
def BoundedOrderOfFunctions : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ t : K, Transcendental ka t → ∃ e₀ : ℕ,
  (∀ (x : PadicSections.B.HPlace k L) (b₀ : k), Og x (algebraMap K L t - algebraMap k L b₀) (-(e₀ : ℤ)) ∧ Og x (algebraMap K L t - algebraMap k L b₀)⁻¹ (-(e₀ : ℤ))) ∧
  ∀ (s : L) (a : ℕ), s ≠ 0 → (∀ x : PadicSections.B.HPlace k L, algebraMap K L t ∈ x.1 → Og x s 0) → (∀ x : PadicSections.B.HPlace k L, algebraMap K L t ∉ x.1 → Og x (s / algebraMap K L t ^ a) 0) →
    ∀ x : PadicSections.B.HPlace k L, Og x s (-((e₀ * a : ℕ) : ℤ)) ∧ Og x s⁻¹ (-((e₀ * a : ℕ) : ℤ))
def TwistedCurveFiniteClassGroup : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y →
  ∀ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (R E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E]
    (Λ : LineExpansionData O k₁ R E) (W : Type) [CommRing W] [Algebra O W] [Algebra R W] [IsScalarTower O R W] (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'})
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}), S ⊆ S' → Transcendental ka t → Λ.IsValidLineExpansion → Λ.π = π → Λ.p = p → Λ.f = f → Λ.r = r → Cu.IsValidLineCover Λ cu → IsReductionToLiftedPlaneModel c S' Λ cu t ρ →
    ∀ (B : Subalgebra O W) (M : TwistedRootModel O {x : PadicSections.B.HPlace k L | c.bl x ∉ S'} B), IsModelOfLineCover Λ cu B M → M.N = N →
    ∀ (n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka' k] [Algebra K' L] (c' : GeometricCurveData ka' K' k L), 0 < n → Nat.card ka' = p ^ (f * n) → PadicSections.B.IsFunField ka' K' →
      (∀ a : ka', algebraMap K' L (algebraMap ka' K' a) = algebraMap k L (algebraMap ka' k a)) → Subfield.closure (Set.range (algebraMap K' L) ∪ Set.range (algebraMap k L)) = ⊤ →
      (∀ a : K', c.φ^[n] (algebraMap K' L a) = algebraMap K' L a ^ Nat.card ka') → (∀ x, (c'.bl x).1 = x.1.comap (algebraMap K' L)) →
      (∀ a : K, algebraMap K L a ∈ (algebraMap K' L).range) →
      ∀ (T₁ : Finset {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}) (C' : ℕ), ∃ (b Cφ : ℕ), ∀ (X : Finset {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}) (E : PadicSections.B.HDiv ka' K'), 0 ≤ E.deg → (X = ∅ ∨ ∃ z, ∀ y, y ∈ X ↔ ∃ i, M.fr^[n * i] z = y) →
        (∃ (φ : L) (NE : ℕ), φ ≠ 0 ∧ NE ≤ E.deg.toNat + Cφ ∧ (∀ x : PadicSections.B.HPlace k L, algebraMap K L t ∈ x.1 → Og x φ (E (c'.bl x))) ∧
          ∀ x : PadicSections.B.HPlace k L, algebraMap K L t ∉ x.1 → Og x (φ / algebraMap K L t ^ NE) (E (c'.bl x))) ∧
        ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (cl : PadicSections.B.LSp E →+ Q), (Nat.card Q : O) ∣ π ^ (N * n * X.card + b) ∧ ∀ s s₀ : PadicSections.B.LSp E, cl s = cl s₀ →
          (((s : K') ≠ 0 ∧ ∀ x, (dvF ka' (s : K') + E) (c'.bl x) ≠ 0 → ∃ hx : c.bl x ∉ S', (⟨x, hx⟩ : {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}) ∉ (T₁ ∪ X)) ↔ ((s₀ : K') ≠ 0 ∧ ∀ x, (dvF ka' (s₀ : K') + E) (c'.bl x) ≠ 0 → ∃ hx : c.bl x ∉ S', (⟨x, hx⟩ : {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}) ∉ (T₁ ∪ X))) ∧ (((s₀ : K') ≠ 0 ∧ ∀ x, (dvF ka' (s₀ : K') + E) (c'.bl x) ≠ 0 → ∃ hx : c.bl x ∉ S', (⟨x, hx⟩ : {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}) ∉ (T₁ ∪ X)) → (∀ x : PadicSections.B.HPlace k L, c.bl x ∈ S' →
            Og x (algebraMap K' L (s : K') / algebraMap K' L (s₀ : K') - 1) C') ∧ ∀ z ∈ T₁ ∪ X, Og z.1 (algebraMap K' L (s : K') / algebraMap K' L (s₀ : K') - 1) 1)
def TwistIsFlat : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y →
  ∀ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (R E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E]
    (Λ : LineExpansionData O k₁ R E) (W : Type) [CommRing W] [Algebra O W] [Algebra R W] [IsScalarTower O R W] (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'})
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}), S ⊆ S' → Transcendental ka t → Λ.IsValidLineExpansion → Λ.π = π → Λ.p = p → Λ.f = f → Λ.r = r → Cu.IsValidLineCover Λ cu → IsReductionToLiftedPlaneModel c S' Λ cu t ρ →
    ∀ (B : Subalgebra O W) (M : TwistedRootModel O {x : PadicSections.B.HPlace k L | c.bl x ∉ S'} B), IsModelOfLineCover Λ cu B M → M.N = N →
    ∀ (n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka' k] [Algebra K' L] (c' : GeometricCurveData ka' K' k L), 0 < n → Nat.card ka' = p ^ (f * n) → PadicSections.B.IsFunField ka' K' →
      (∀ a : ka', algebraMap K' L (algebraMap ka' K' a) = algebraMap k L (algebraMap ka' k a)) → Subfield.closure (Set.range (algebraMap K' L) ∪ Set.range (algebraMap k L)) = ⊤ →
      (∀ a : K', c.φ^[n] (algebraMap K' L a) = algebraMap K' L a ^ Nat.card ka') → (∀ x, (c'.bl x).1 = x.1.comap (algebraMap K' L)) →
      (∀ a : K, algebraMap K L a ∈ (algebraMap K' L).range) →
      ∃ b : ℕ, ∀ E : PadicSections.B.HDiv ka' K', 0 ≤ E.deg → IsIntegralCharacterCombination M.π b (onD {x : PadicSections.B.HPlace k L | c.bl x ∉ S'} c' ∅ E fun D =>
        ∏ᶠ z, (∏ i ∈ Finset.range n, Λ.τ (cu.x (M.fr^[i] z) - y)) ^ D z)
def PowerSumsAreFlat : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y →
  ∀ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (R E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E]
    (Λ : LineExpansionData O k₁ R E) (W : Type) [CommRing W] [Algebra O W] [Algebra R W] [IsScalarTower O R W] (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'})
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}), S ⊆ S' → Transcendental ka t → Λ.IsValidLineExpansion → Λ.π = π → Λ.p = p → Λ.f = f → Λ.r = r → Cu.IsValidLineCover Λ cu → IsReductionToLiftedPlaneModel c S' Λ cu t ρ →
    ∀ (B : Subalgebra O W) (M : TwistedRootModel O {x : PadicSections.B.HPlace k L | c.bl x ∉ S'} B), IsModelOfLineCover Λ cu B M → M.N = N →
    ∀ (n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka' k] [Algebra K' L] (c' : GeometricCurveData ka' K' k L), 0 < n → Nat.card ka' = p ^ (f * n) → PadicSections.B.IsFunField ka' K' →
      (∀ a : ka', algebraMap K' L (algebraMap ka' K' a) = algebraMap k L (algebraMap ka' k a)) → Subfield.closure (Set.range (algebraMap K' L) ∪ Set.range (algebraMap k L)) = ⊤ →
      (∀ a : K', c.φ^[n] (algebraMap K' L a) = algebraMap K' L a ^ Nat.card ka') → (∀ x, (c'.bl x).1 = x.1.comap (algebraMap K' L)) →
      (∀ a : K, algebraMap K L a ∈ (algebraMap K' L).range) →
      ∀ (η : ℚ) (T₁ : Finset {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}), 0 < η → (∀ z ∈ T₁, M.pe z ∣ n) → ∃ b : ℕ, ∀ (X : Finset {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}) (E : PadicSections.B.HDiv ka' K'), 0 ≤ E.deg →
        (X = ∅ ∨ ∃ z, ∀ y, y ∈ X ↔ ∃ i, M.fr^[n * i] z = y) → ∀ h (e d m j : ℕ), (∀ z ∉ T₁ ∪ X, h ∈ M.rg z) → M.HasLinearDegreeGrowthModUniformizer e d h → d + e ≤ (M.p ^ M.f) ^ m → j ≤ M.N * n * E.deg.toNat →
          ∃ g, IsIntegralCharacterCombination M.π (M.N * (m + n * X.card) + 2 * j + ⌈η * E.deg⌉₊ + b) g ∧ ∀ s, M.π ^ j ∣ g s - onD {x : PadicSections.B.HPlace k L | c.bl x ∉ S'} c' (T₁ ∪ X) E (fun D => ∑ᶠ z, (D z : O) * M.ev z h) s

theorem qFo_mono {A O : Type} [AddCommGroup A] [CommRing O] {π : O} {c c' : ℕ} {f : A → O} (h : IsIntegralCharacterCombination π c f) (hc : c ≤ c') : IsIntegralCharacterCombination π c' f := by
  have : (fun x => π ^ c' * f x) = π ^ (c' - c) • fun x => π ^ c * f x := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hc]
  unfold IsIntegralCharacterCombination at h ⊢
  rw [this]; exact Submodule.smul_mem _ _ h

theorem powerSumsAndTwistFlat_of (hT : TwistIsFlat) (hP : PowerSumsAreFlat) : PowerSumsAndTwistFlat := by
  intro ka K k L _ _ _ _ _ _ _ _ _ _ _ c g K0 om pi hK hW hpi hok S p f N O K₀ k₁ _ _ _ _ _ _ _ _ _ π ζ _ r y hp hcard hπ hrπ hrs hζ hN hy
    S' t R E _ _ _ _ _ _ Λ W _ _ _ _ cu ρ hS ht hΛ hΛπ hΛp hΛf hΛr hcu hbr B M hMk hMN n ka' K' _ _ _ _ _ c' hn hc' hff h1 h2 h3 h4 h5
  obtain ⟨bt, hbt⟩ := hT ka K k L c g K0 om pi hK hW hpi hok S p f N O K₀ k₁ π ζ r y hp hcard hπ hrπ hrs hζ hN hy
    S' t R E Λ W cu ρ hS ht hΛ hΛπ hΛp hΛf hΛr hcu hbr B M hMk hMN n ka' K' c' hn hc' hff h1 h2 h3 h4 h5
  intro η T₁ hη hT₁
  obtain ⟨bs, hbs⟩ := hP ka K k L c g K0 om pi hK hW hpi hok S p f N O K₀ k₁ π ζ r y hp hcard hπ hrπ hrs hζ hN hy
    S' t R E Λ W cu ρ hS ht hΛ hΛπ hΛp hΛf hΛr hcu hbr B M hMk hMN n ka' K' c' hn hc' hff h1 h2 h3 h4 h5 η T₁ hη hT₁
  refine ⟨bt + bs, fun X E' hE hX => ⟨qFo_mono (hbt E' hE) (Nat.le_add_right _ _), fun h e d m j hh hL hd hj => ?_⟩⟩
  obtain ⟨g', hg, hg'⟩ := hbs X E' hE hX h e d m j hh hL hd hj
  exact ⟨g', qFo_mono hg (by omega), hg'⟩
