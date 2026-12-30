import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain Filter RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

section
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
def Bdd (f : Form F) (δ : ℝ) : Prop := ∀ᶠ u in cofinite, ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ
def FirstUEigenvalueBound : Prop := ∀ (f : Form F) (δ : ℝ) (c : ℂ), 1 < f.n → Bdd f δ →
  (∀ t : (v.adicCompletion F)ˣ, Valued.v t.val = 1 → ∀ y, f.φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = f.φ y) → IsUOperatorEigenfunction v 1 f.φ c → ‖c‖ ≤ √(q v) ^ (f.n - 1) * q v ^ δ
def HasIwahoriExponents (f : Form F) (α : List ℂ) : Prop := α.length = f.n ∧ 0 ∉ α ∧ ∃ g : Form F, (∀ᶠ w in cofinite, ∃ a, Sat w f.φ a ∧ Sat w g.φ a) ∧
  (∀ x ∈ KO v g.n, (∀ a b, b < a → Valued.v (x.val a b) < 1) → ∀ y, g.φ (y * finitePlaceEmbedding v x) = g.φ y) ∧
  ∀ i, 0 < i → i ≤ g.n → IsUOperatorEigenfunction v i g.φ ((√(q v) ^ (i * (g.n - i)) : ℝ) * (α.take i).prod)
def IsWeakProduct (c d : Form F) (W : RealIsobaricSum F) : Prop := ∀ᶠ u in cofinite, ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b)
def WeakProductExponents : Prop := ∀ (c d : Form F) (W : RealIsobaricSum F) (α β : List ℂ), IsWeakProduct c d W → HasIwahoriExponents v c α → HasIwahoriExponents v d β → ∃ γ : Fin W.r → List ℂ, (∀ i, HasIwahoriExponents v (W.f i) (γ i)) ∧
  ∑ i, ((γ i : Multiset ℂ).map (· * ((q v ^ (-W.x i) : ℝ) : ℂ))) = ten α β
end

end GeneralLinearForms.SatakeSystemBackground
