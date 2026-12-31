import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFunctionalDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k)
def CharactersOfLevelTrivialAt (ϖ : (v.adicCompletion k)ˣ) (t : v.adicCompletion k) : Subgroup ((v.adicCompletion k)ˣ →* ℂˣ) where
  carrier := {ξ | ξ ϖ = 1 ∧ ∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], fun x hx => by simp [h2 x hx, h4 x hx]⟩
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨by simp [h1], fun x hx => by simp [h2 x hx]⟩
def cx (ξ : (v.adicCompletion k)ˣ →* ℂˣ) : (v.adicCompletion k)ˣ →* ℂ := (Units.coeHom ℂ).comp ξ
variable {v} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}
def chL (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) : ℕ → (v.adicCompletion k)ˣ → ℂ := LocalZetaFunction.chX v (fun i => cx v (L.getD i (1, 1)).1.1) (L.map Prod.snd)
def HasFullPrincipalSeriesRelations (f : Form k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) : Prop := L.length = f.n ∧ (∀ x ∈ L, x.2 ≠ 0) ∧ ∃ (φ : G k f.n → ℂ) (F : GL (Fin f.n) (v.adicCompletion k) → ℂ),
  InCuspidalClass f φ ∧ F ≠ 0 ∧ LocalZetaFunction.IsInducedModelOf v (chL L) φ F ∧ ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, LocalZetaFunction.aJ v m φ = 0 → act m F = 0
def Twf (f : Form k) (θ : (Ad k)ˣ →* ℂ) (f' : Form k) : Prop := ∀ᶠ u in cofinite, ∃ a e, Sat u f.φ a ∧ IsUnramifiedWithValueAt θ u e ∧ Sat u f'.φ (a.map (· * e))
def GivesTwistPoleOrders [AdeleTopologyProperties k] (f : Form k) (ξ : CharactersOfLevelTrivialAt v ϖ t) (o : ℂ → ℤ) : Prop := ∃ (θ : (Ad k)ˣ →* ℂ) (f' : Form k), IsChar θ ∧ (∀ x, cu θ v x = ((ξ.1 x)⁻¹ : ℂˣ)) ∧ Twf f θ f' ∧ HasRationalZetaIntegral v f' o
end

end GeneralLinearForms.LabelledPrincipalSeries
