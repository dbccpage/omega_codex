import Gln.GaussianModel.ArthurParameters.Arithmetic.Translations
import Gln.GaussianModel.ArthurParameters.Arithmetic.LatticePair

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Chevalley
open GaussianFoundations.Ideles Arithmetic
variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : Cartan ι} (G : Chevalley C n) (v : Place E)

abbrev translations {Γ} (le : Γ ≤ G.points (v.adicCompletion E)) : MulAction Γ (G.Space E) := .compHom _ ((G.place v).comp (Subgroup.inclusion le))

theorem exists_adelic_lattice {c : v.adicCompletionIntegers E} (ne : c ≠ 0) :
    ∃ (Γ : Subgroup (GL n (v.adicCompletion E))) (h : G.IsLattice (v.adicCompletionIntegers E) Γ), IsDeep c Γ ∧
      letI := G.translations v h.le
      (G.colours E).Invariant Γ ∧ IsSymmetric (G.colours E) Γ ∧ RamanujanBound.IsAdelic Γ (G.Space E) := by
  obtain ⟨p, prime, m⟩ := exists_below v
  have := Fact.mk prime
  obtain ⟨_, _⟩ := exists_algebra m
  obtain ⟨Γ, h, d⟩ := G.exists_lattice _ (v.adicCompletion E) p ne
  let := G.translations v h.le
  have := (Group.fg_iff_subgroup_fg Γ).2 h.fg
  let τ := Subgroup.inclusion h.le
  exact ⟨Γ, h, d, G.invariant v τ fun _ _ => rfl, G.isSymmetric v τ fun _ _ => rfl, G.isAdelic v τ (fun _ _ => rfl) fun γ => h.algebraic γ γ.2⟩

end ArthurParameters.Chevalley
