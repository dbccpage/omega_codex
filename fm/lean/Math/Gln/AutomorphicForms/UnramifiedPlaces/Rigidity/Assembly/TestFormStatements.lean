import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements

open NumberField IsDedekindDomain Filter RamanujanSelberg

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

def classes (r : ℕ) (T : Form ℚ → Prop) : Set (Class r) := {τ | ∃ (φ : Fn r) (pos : 0 < r) (h : RamanujanSelberg.IsCuspForm φ), τ.Has φ ∧ T ⟨r, pos, φ, h⟩}
def St_continued : Prop := ∀ r ≥ (1 : ℕ), ∀ (S : Finset (Pl ℚ)) c T, S.Nonempty → PotentialAutomorphy.Off S c → PotentialAutomorphy.Hyp c (r + 1) T → Continued S c (classes r T)
def TestKernelsExist : Prop := ∀ r ≥ (1 : ℕ), ∀ (h : ℕ) (v₀ v₁ : Pl ℚ), v₀ ≠ v₁ → ∃ P : Probe r, P.v₀ = v₀ ∧ P.v₁ = v₁ ∧ P.Into (classes r fun f => f.n = r ∧ (2 ≤ r → Special h v₀ v₁ f))

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
