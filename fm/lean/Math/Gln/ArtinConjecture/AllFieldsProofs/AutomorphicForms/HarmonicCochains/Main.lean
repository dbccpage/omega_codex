import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.IntertwinerStatement
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
noncomputable section
namespace ThetaMeasures

theorem classOf2_holds : ThetaMeasures.ClassOf2 := by
  unfold ThetaMeasures.ClassOf2 ThetaMeasures.BettiClassBound
  intro hE hC hL
  intro E _ _ n _ _ wt V _ _ ρ p m S T _ _ a θ Pi v x hb M s nn g hg hi
  obtain ⟨X, hX, hbd⟩ := hE E n wt V ρ p m S T a θ Pi v x hb M
  have h1 := hbd s nn g hg hi
  have h2 := hC E n wt V ρ p m S T a θ Pi v x hb M X hX
  have h3 := hL E n wt V ρ p m S T a θ Pi v x hb M X hX
  have h4 := h1.trans (mul_le_mul' h2 h3)
  rw [mul_one] at h4
  exact_mod_cast h4

end ThetaMeasures
