import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE
def Rst : Prop := ∀ (ka kb A B : Type) [Field ka] [Field kb] [Algebra ka kb] [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B] (f : A →ₐ[ka] B),
  Function.Injective f → (∃ e : FractionFieldClosure A →+* FractionFieldClosure B, ∀ x, e (algebraMap A _ x) = algebraMap B _ (f x)) ∧ ∀ e : FractionFieldClosure A →+* FractionFieldClosure B, (∀ x, e (algebraMap A _ x) = algebraMap B _ (f x)) →
    ∃ r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A, Continuous r ∧ (∀ g x, g (e x) = e (r g x)) ∧ (∀ g, (Geo g ↔ Geo (r g)) ∧ ∀ n, (Deg ka g n ↔ Deg ka (r g) n) ∧ ∀ z : B →ₐ[ka] kb, Frb z n g → Frb (z.comp f) n (r g)) ∧
      ((∀ y : B, ∃ (m : ℕ) (x x' : A), x' ≠ 0 ∧ y ^ ringExpChar B ^ m * f x' = f x) → Function.Bijective r)
def ChebotarevPositiveProportion : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (d : ℕ) (U : Subgroup (FractionFieldGaloisGroup A)), Base ka kb l → Nice ka A a → Algebra.trdeg ka A = d → IsOpen (U : Set (FractionFieldGaloisGroup A)) →
  ∃ (n₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n g, n₀ ≤ n → Deg ka g n → δ * ((Nat.card ka : ℝ) ^ n) ^ d ≤ {z ∈ RationalPointsOfBasicOpen ka kb a n | ∃ g', Frb z n g' ∧ g⁻¹ * g' ∈ U}.ncard
def Cli : Prop := ∀ (E G : Type) [Field E] [CharZero E] [IsAlgClosed E] [Group G] (H : Subgroup G) [H.Normal] (F : G) (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) E),
  H.index ≠ 0 → H ⊔ Subgroup.zpowers F = ⊤ → 1 ≤ d → Submodule.span E (Set.range ρ) = ⊤ → ∃ (c e : ℕ) (P : Matrix (Fin d) (Fin e) E) (P' : Matrix (Fin e) (Fin d) E),
    c ∣ H.index ∧ c * e = d ∧ P' * P = 1 ∧ (∀ g ∈ H ⊔ Subgroup.zpowers (F ^ c), ρ g * P = P * (P' * ρ g * P) ∧
      (ρ g).trace = ∑ i ∈ Finset.range c, (P' * ρ (F ^ i * g * (F ^ i)⁻¹) * P).trace) ∧ (∀ g ∉ H ⊔ Subgroup.zpowers (F ^ c), (ρ g).trace = 0) ∧
    Submodule.span E ((fun g => P' * ρ g * P) '' H) = ⊤ ∧ Function.Injective fun (i : Fin c) (g : H) => (P' * ρ (F ^ (i : ℕ) * g * (F ^ (i : ℕ))⁻¹) * P).trace
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
