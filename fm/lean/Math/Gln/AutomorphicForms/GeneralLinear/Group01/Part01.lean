import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement
import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Rq
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis
section
variable {k : Type} [Field k] [NumberField k]
def ordv (v : Pl k) (x : v.adicCompletion k) : ℤ := -WithZero.log (Valued.v x)
def One (S : Finset (Pl k)) (M : (Ad k)ˣ) (ξ : k) : Prop := ξ ≠ 0 ∧ IsSquare (mixedEmbedding k ξ) ∧
  ∀ v ∈ S, ‖algebraMap k (v.adicCompletion k) ξ - 1‖ ≤ ‖pv v M.val‖
def Big (D a L : (Ad k)ˣ) : Prop := ∀ v, ‖pv v D.val‖ ≤ ‖pv v (4 * a.val * L.val ^ 2)‖
def Gf [AdeleTopologyProperties k] (a L : (Ad k)ˣ) : ℂ :=
  ∫ x in {x | IsIntegralAdele₂ ((L⁻¹).val * x) ∧ ‖pinf x‖ ≤ 1}, psi ((a.val - infiniteInclusion (pinf a.val)) * x ^ 2) ∂muA k
def ru (ξ : kˣ) : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom ξ
end
def Group01Def1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (M : (Ad k)ˣ) (e : Pl k → ℂ), (∀ v ∉ S, ‖e v‖ = 1) →
  (∀ v ∈ S, ‖pv v M.val‖ < 1) → (∀ ξ, One S M ξ → ∏ᶠ v ∉ S, e v ^ ordv v (algebraMap k _ ξ) = 1) → satakeSystemTheory.Cusp S (ch e)
def St_g1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (D a L : (Ad k)ˣ), IsDif D → Big D a L → (∀ L', Big D a L' → Gf a L' = Gf a L) ∧
  (∀ u : (Ad k)ˣ, pinf u.val = 1 → Gf (a * u ^ 2) (L * u⁻¹) = Real.exp (-ln u) * Gf a L) ∧
  ∀ y : Ad k, ∫ x in {x | IsIntegralAdele₂ ((L⁻¹).val * x) ∧ ‖pinf x‖ ≤ 1}, psi ((a.val - infiniteInclusion (pinf a.val)) * (x - y) ^ 2) ∂muA k =
    if IsIntegralAdele₂ ((L⁻¹).val * y) then Gf a L else 0
def St_g2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (S : Set (Pl k)) (a b c d L : (Ad k)ˣ), (∀ v ∈ S, pv v c.val = pv v a.val ∧ pv v d.val = pv v b.val) →
  (∀ v ∉ S, pv v c.val = pv v b.val ∧ pv v d.val = pv v a.val) → Gf c L * Gf d L = Gf a L * Gf b L
def St_g3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (S : Finset (Pl k)) (α : 𝓞 k) (D a b L : (Ad k)ˣ), IsDif D → Big D a L → (∀ v ∉ S, 2 * α ∉ v.asIdeal) →
  (∀ v ∈ S, pv v b.val = pv v a.val) → (∀ v ∉ S, pv v b.val = algebraMap k _ (α : k) * pv v a.val) →
  Gf b L = (∏ᶠ v ∉ S, leg α v ^ ordv v (pv v (a * D⁻¹).val)) * Gf a L
def RiemannGroup01Def2 : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ c : ℝ, 0 < c ∧ ∀ f : EE k → ℂ, Continuous f → (∀ N : ℕ, ∃ C, ∀ x, ‖f x‖ * (1 + ‖x‖) ^ N ≤ C) →
  (∀ t : ℝ, 0 < t → Summable fun o : 𝓞 k => ‖f (t • mixedEmbedding k o)‖) ∧
  Tendsto (fun t : ℝ => (t : ℂ) ^ Module.finrank ℚ k * ∑' o : 𝓞 k, f (t • mixedEmbedding k o)) (𝓝[>] 0) (𝓝 (c * ∫ x, f x))
def St_g4 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k], ∃ c : ℝ, ∀ (D L : (Ad k)ˣ) (a : kˣ) (Φ : EE k → ℂ), IsDif D → Big D (ru a) L → ContDiff ℝ ∞ Φ →
  HasCompactSupport Φ → ∫ x, Φ x = c * Gf (ru a) L * ∫ y, ∫ x, Φ x * ee (mixedEmbedding k a * (x - y) ^ 2)
def St_g5 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (D L : (Ad k)ˣ) (a ξ : kˣ), IsDif D → Big D (ru a) L → Big D (ru (a * ξ)) L →
  IsSquare (mixedEmbedding k ξ) → Gf (ru a) L ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ Gf (ru (a * ξ)) L = r * Gf (ru a) L
def St_leg : Prop := ∀ (k : Type) [Field k] [NumberField k] (α : 𝓞 k) (S : Finset (Pl k)), (∀ v ∉ S, 2 * α ∉ v.asIdeal) → satakeSystemTheory.Cusp S (ch (leg α))
def St_dir : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (χ : DirichletCharacter ℂ m) (S : Finset (Pl k)), m ≠ 0 →
  (∀ v ∉ S, (m : 𝓞 k) ∉ v.asIdeal) → satakeSystemTheory.Cusp S (ch fun v => χ (Ideal.absNorm v.asIdeal))
def St_sig : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (σ : Gal(K/k))
  (S S' : Finset (Pl K)) (a : Sys K), (∀ w ∉ S', Hk.gal σ w ∉ S) → satakeSystemTheory.Cusp S a → satakeSystemTheory.Cusp S' fun w => a (Hk.gal σ w)

end GeneralLinearForms.Rq
