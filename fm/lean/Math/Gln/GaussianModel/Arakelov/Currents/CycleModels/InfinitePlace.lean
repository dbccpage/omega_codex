import Gln.GaussianModel.Arakelov.HermitianLineBundles.SmallForms
import Gln.GaussianModel.Arakelov.MatrixModules.MatrixEntries
import Gln.GaussianModel.Arakelov.MatrixModules.Realisation
import Gln.GaussianModel.Cohomology.Rank.Matrix
import Gln.GaussianModel.QuaternionForms.Length.Theorems

noncomputable section
namespace Arakelov.Current
open Filter GaussianVarieties GaussianFoundations.Laurent QuaternionForms
open scoped GaussianCohomology
open GaussianFoundations (Site)
open Maass (Scale)
variable {τ : Scale}

def AtMost (c : ℝ) (x : τ → ℂ) : Prop := ∀ ε > 0, ∀ᶠ i in τ.𝒰, ‖x i‖ ≤ Real.exp ((c + ε) * τ.N i)

def Moderate (x : τ → ℂ) : Prop := ∃ c : ℕ, ∀ᶠ i in τ.𝒰, ‖x i‖ ≤ Real.exp (c * τ.N i)

theorem Moderate.uniform {V : τ → Type} [∀ i, Finite (V i)] {x : ∀ i, V i → ℂ} (h : Each Moderate x) : ∃ c : ℕ, ∀ᶠ i in τ.𝒰, ∀ u, ‖x i u‖ ≤ Real.exp (c * τ.N i) := by
  obtain e | e := τ.𝒰.em fun i => Nonempty (V i)
  · obtain ⟨y, k⟩ := (skolem (P := fun i (y : ℂ) => (∃ u, x i u = y) ∧ ∀ u, ‖x i u‖ ≤ ‖y‖)).1 (e.mono fun i _ => by simpa using Finite.exists_max (‖x i ·‖))
    exact (h y (k.mono fun _ => And.left)).imp fun _ h => (h.and k).mono fun _ h u => (h.2.2 u).trans h.1
  · exact ⟨0, e.mono fun _ h u => (h ⟨u⟩).elim⟩

instance : RingClosed (Moderate (τ := τ)) where
  congr := fun ⟨c, h⟩ e => ⟨c, (h.and e).mono fun _ h => h.2 ▸ h.1⟩
  neg := by simp [Moderate]
  one := ⟨0, by simp⟩
  mul := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c + d, (h.and k).mono fun _ h => (norm_mul_le_of_le h.1 h.2).trans (by simp [add_mul, Real.exp_add])⟩
  long_sum p h := (Moderate.uniform h).imp' (1 + ·) fun c h => ((p.le_exp one_pos).and h).mono fun i h => by
    grw [norm_sum_le_of_le _ fun u _ => h.2 u, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, h.1]; simp [add_mul, Real.exp_add]

structure Infinite (τ : Scale) {F R : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] (γ : Germs F R) (E : Type) [VField E] [Algebra Qbar ℂ] where
  real : Realisation τ γ Eᵐᵒᵖ
  legs : Action E (Moderate (τ := τ))
  legs_eq {Λ : Type} [Fintype Λ] [DecidableEq Λ] (l : Λ ↪ Site) {f} : Entries RankTwoForms.Planes.Adm f →
    (real.legs.op (.ofMatrix l f)).unop = legs.op (.ofMatrix l fun i => (f i).transpose.map (algebraMap Qbar ℂ))
  le_v {Λ : Type} [Fintype Λ] [DecidableEq Λ] (l : Λ ↪ Site) {f} {c : ℝ} : Entries (AtMost (-c)) f → c ≤ v (legs.op (.ofMatrix l f))
  commute (m x) : Commute (legs.op m) (real.coef x).unop
  const (t) : 0 ≤ v (real.coef (γ.const t)).unop
  owner : Site → Site
  fibre (s) : (owner ⁻¹' {s}).Countable ∧ (owner ⁻¹' {s}).Nonempty
  legs_lie {U m} : m ∈ Legs.sized Moderate U → Lies (owner ⁻¹' U) (legs.op m)
  coef_lie {U x} : Lies U x → Lies (owner ⁻¹' U) (real.coef x).unop

end Arakelov.Current
