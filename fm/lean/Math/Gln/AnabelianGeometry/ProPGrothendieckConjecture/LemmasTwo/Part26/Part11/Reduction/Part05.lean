import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (L : IntermediateField (Qb p) F)
def Kv (n : ℕ) (f : F) : Prop := f ∈ L ∧ f ≠ 0 ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ u ∈ L, V.valuation f = V.valuation u ^ n
def DeepMembersAreFixed (q : ℕ) : Prop := ∀ f, Kv L q f → ∀ (J : Finset L) (c : Qb p), c ≠ 0 → ‖c‖ < 1 → ∃ (θ : RingAut F) (σ : padicAbsGaloisGroup p) (n : ℕ), ∃ g ∈ L, (∀ x, θ (algebraMap _ F x) = algebraMap _ F (σ x)) ∧ (∀ z ∈ J, θ z = z) ∧ n ≠ 0 ∧
  Kv L n (f * g ^ q) ∧ θ (f * g ^ q) = f * g ^ q ∧ ∀ (a : ℤ) d, σ d = d → ‖c‖ ^ a = ‖d‖ ^ n → (q : ℤ) ∣ a
def PowersOrthonormalBasis (v : AbsoluteValue F ℝ) (x : F) : Prop := ∃ b : Fin (relfinrank (Qb p)⟮x⟯ L) → L, (∀ i, v (b i) ≤ 1) ∧ ∀ a ∈ L, ∃ r : _ → (Qb p)⟮x⟯, a = ∑ i, (r i).1 * (b i).1 ^ p ∧ ∀ i, v (r i) ≤ v a
def HasGoodModel₂ (x : F) : Prop := x ∈ L ∧ Transcendental (Qb p) x ∧ ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) → (∀ c : Qb p, v (x - algebraMap _ F c) = max 1 ‖c‖) → PowersOrthonormalBasis L v x ∧
  (∀ y, y = x ∨ y = x⁻¹ → ∀ a ∈ CurveTowers.G.ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ CurveTowers.G.ModelChart L y) ∧ ∀ W, CurveTowers.G.IsSpecialFibrePoint₂ p v W → ∀ a ∈ L, a ∈ W → ∃ b ∈ CurveTowers.G.ModelLocalRing L x W, v (a - b) < 1
end
def FixedClassesGiveGoodModel : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (L : IntermediateField (Qb p) F) (l l' : ℕ), ∀ t ∈ L, Cv L ∅ → Transcendental (Qb p) t → l.Prime → l'.Prime → l ≠ p → l' ≠ p →
  relfinrank (Qb p)⟮t⟯ L < l → l * relfinrank (Qb p)⟮t⟯ L < l' → DeepMembersAreFixed L l → (∀ y, Kv L l (y ^ l) → DeepMembersAreFixed (L ⊔ (Qb p)⟮y⟯) l') → ∃ x, HasGoodModel₂ L x
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
