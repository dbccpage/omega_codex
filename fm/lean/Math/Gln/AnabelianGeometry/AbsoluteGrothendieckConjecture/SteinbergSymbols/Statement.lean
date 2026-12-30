import Mathlib
namespace AbsoluteGrothendieck.LocalSteinbergForms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev UnitsModPowers (E : Type) [Field E] (m : ℕ) : Type := Additive (Eˣ ⧸ (powMonoidHom m : Eˣ →* Eˣ).range)
def cls {E : Type} [Field E] (m : ℕ) (x : Eˣ) : UnitsModPowers E m := Additive.ofMul (QuotientGroup.mk x)
def Steinberg {E : Type} [Field E] (b : UnitsModPowers E p →+ UnitsModPowers E p →+ ZMod p) : Prop :=
  ∀ u v : Eˣ, (u : E) + v = 1 → b (cls p u) (cls p v) = 0
def IsPlace (L : Type) {F E : Type} [Field L] [Field F] [Field E] [Algebra L F] [Algebra L E]
    (O : ValuationSubring F) (y : O →+* E) : Prop :=
  (∀ x : O, ¬ IsUnit x → y x = 0) ∧ ∀ c : L, ∃ h : algebraMap L F c ∈ O, y ⟨_, h⟩ = algebraMap L E c
def Induces {F E : Type} [Field F] [Field E] (m : ℕ) (κ : Fˣ → UnitsModPowers E m) (O : ValuationSubring F)
    (y : O →+* E) : Prop := ∀ (f : Fˣ) (h : (f : F) ∈ O) (z : Eˣ), y ⟨f, h⟩ = z → κ f = cls m z
def IsPowerClassHomOverSubfield (L : Type) {F E : Type} [Field L] [Field F] [Field E] [Algebra L F] [Algebra L E] (m : ℕ)
    (κ : Fˣ → UnitsModPowers E m) : Prop := (∀ f g, κ (f * g) = κ f + κ g) ∧
  ∀ c : Lˣ, κ (Units.map (algebraMap L F : L →* F) c) = cls m (Units.map (algebraMap L E : L →* E) c)

def MooreSteinbergUniqueness : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (ζ : E), IsPrimitiveRoot ζ p →
  ∀ b, Steinberg p b → b ≠ 0 → (∀ x : UnitsModPowers E p, (∀ y, b x y = 0) → x = 0) ∧
    ∀ b', Steinberg p b' → ∃ c : ZMod p, ∀ x y, b' x y = c * b x y

def LocalSteinbergTheorem : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (ζ : E), IsPrimitiveRoot ζ p →
  ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [Algebra L E], DenseRange (algebraMap L E) →
  ∀ b, Steinberg p b → b ≠ 0 → ∀ κ : Fˣ → UnitsModPowers E p, IsPowerClassHomOverSubfield L p κ →
    (∀ f g : Fˣ, (f : F) + g = 1 → b (κ f) (κ g) = 0) →
    ∃ O y, IsPlace L O y ∧ Induces p κ O y ∧ ∀ O' y', IsPlace L O' y' → Induces p κ O' y' →
      O' = O ∧ ∀ x h h', y' ⟨x, h'⟩ = y ⟨x, h⟩

def CupZero (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ) (ζ : E) (x y : UnitsModPowers E m) : Prop :=
  ∃ (x' y' : Eˣ) (α β : PadicAlgCl p) (a c T : E.fixingSubgroup → ZMod m),
    cls m x' = x ∧ cls m y' = y ∧ α ^ m = ((x' : E) : PadicAlgCl p) ∧ β ^ m = ((y' : E) : PadicAlgCl p) ∧
    (∀ σ, σ.1 α = (ζ : PadicAlgCl p) ^ (a σ).val * α) ∧ (∀ σ, σ.1 β = (ζ : PadicAlgCl p) ^ (c σ).val * β) ∧
    IsLocallyConstant T ∧ ∀ σ τ, T (σ * τ) = T σ + T τ + a σ * c τ

def SymAuxiliaryStatement : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (ζ : E), IsPrimitiveRoot ζ p →
  ∃ b, Steinberg p b ∧ b ≠ 0 ∧ ∀ x y, b x y = 0 ↔ CupZero p E p ζ x y

def LocalSteinbergModPrimePower : Prop := p ≠ 2 → ∀ (a : ℕ), 1 ≤ a → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (ζ : E), IsPrimitiveRoot ζ (p ^ a) →
  ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [Algebra L E], DenseRange (algebraMap L E) →
  ∀ (κ : Fˣ → UnitsModPowers E (p ^ a)) (κ1 : Fˣ → UnitsModPowers E p), IsPowerClassHomOverSubfield L (p ^ a) κ →
    (∀ f x, κ f = cls (p ^ a) x → κ1 f = cls p x) →
    (∀ f g : Fˣ, (f : F) + g = 1 → CupZero p E p (ζ ^ p ^ (a - 1)) (κ1 f) (κ1 g)) →
    ∃ O y, IsPlace L O y ∧ Induces p κ1 O y ∧
      ((∀ (f g : Fˣ) (h : (f : F) ∈ O), (f : F) + g = 1 → y ⟨f, h⟩ ≠ 0 → y ⟨f, h⟩ ≠ 1 →
        CupZero p E (p ^ a) ζ (κ f) (κ g)) → Induces (p ^ a) κ O y)

def PlacesRestrict : Prop := p ≠ 2 → ∀ (E E' : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
  [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E') (L L' F F' : Type) [Field L] [Field L'] [Field F] [Field F']
  [Algebra L F] [Algebra L E] [Algebra L' F'] [Algebra L' E'] (i : L →+* L') (j : F →+* F'),
  DenseRange (algebraMap L E) → DenseRange (algebraMap L' E') →
  (∀ c, j (algebraMap L F c) = algebraMap L' F' (i c)) →
  (∀ c, IntermediateField.inclusion hE (algebraMap L E c) = algebraMap L' E' (i c)) →
  (∃ x : Eˣ, cls p (Units.map (IntermediateField.inclusion hE : E →* E') x) ≠ 0) →
  ∀ (κ : Fˣ → UnitsModPowers E p) (κ' : F'ˣ → UnitsModPowers E' p) O y O' y', IsPlace L O y → Induces p κ O y → IsPlace L' O' y' →
    Induces p κ' O' y' → (∀ f g, κ' (f * g) = κ' f + κ' g) → (∀ f x, κ f = cls p x → κ' (Units.map (j : F →* F') f) =
      cls p (Units.map (IntermediateField.inclusion hE : E →* E') x)) →
    ∀ f : F, (f ∈ O ↔ j f ∈ O') ∧ ∀ h h', y' ⟨j f, h'⟩ = IntermediateField.inclusion hE (y ⟨f, h⟩)
end

def GlobalPointOfRationalNorms : Prop := ∀ (k : Type) [Field k] [NumberField k] (B : Set k) (α : k → ℚ)
  (ξ : ∀ p : Nat.Primes, haveI := Fact.mk p.2; (k →+* PadicAlgCl p) → Option (PadicAlgCl p)),
  (∀ P : MvPolynomial (Fin (Module.finrank ℚ k)) ℚ,
    (∀ b ∈ B, MvPolynomial.eval (fun i => (Module.finBasis ℚ k).repr b i) P = 0) → P = 0) →
  (∀ b ∈ B, α b ≠ 0) →
  (∀ p : Nat.Primes, haveI := Fact.mk p.2; (p : ℕ) ≠ 2 → ∃ γ : PadicAlgCl p, ∀ b ∈ B,
    (∀ σ, ξ p σ ≠ some (σ b)) → ((α b : ℚ) : PadicAlgCl p) ^ ((p : ℕ) - 1) =
      γ * ∏ σ : k →+* PadicAlgCl p, ((ξ p σ).elim 1 fun z => z - σ b) ^ ((p : ℕ) - 1)) →
  (∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ∀ σ, ξ p σ = none) ∨
    ∃ y : k, ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ∀ σ, ξ p σ = some (σ y)
end AbsoluteGrothendieck.LocalSteinbergForms
