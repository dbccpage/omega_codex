import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.LeadingTerm

noncomputable section
namespace ArthurParameters.Cut.Special
open RamanujanBound Variety
variable {k : Type} [Field k] {X : Variety k} [IsDomain X.A] {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T}

structure Leads (R : 𝒦.Rees) (c : 𝒦.Sites) where
  val : R.M.A →ₐ[k] Sec X
  val_ring (a : X.A) : val (R.ring a) = toSec X a
  val_t (d : 𝒦.Sites) : val (R.t d) = 1
  val_mem (f : R.M.Form) : val f.val ∈ sec X f.deg.1
  val_fil (f : R.M.Form) : val f.val ∈ (𝒦.chart c.2).fil (f.deg.2 c)
  val_inj (f : R.M.Form) : val f.val = 0 → f.val = 0
  lead : R.M.A →ₐ[k] (T c.1).Sec
  lead_eq (f : R.M.Form) : lead f.val = (𝒦.chart c.2).coeff (f.deg.2 c) (val f.val)
  relevant (z : (T c.1).Pt) : ¬ R.M.irr ≤ z.ideal.comap lead
  onto {y : R.M.Point} : y ∈ R.D c → ∃ z : (T c.1).Pt, ∀ s : R.M.Form, s.val ∈ y.ideal ↔ lead s.val ∈ z.ideal
  has (z : (T c.1).Pt) {g : X.G} {n : ℤ} {f : Sec X} : f ∈ sec X g → f ∈ (𝒦.chart c.2).fil n →
    ∃ s a : R.M.Form, lead s.val ∉ z.ideal ∧ a.deg.2 c = s.deg.2 c + n ∧ val a.val = val s.val * f
  inj (z : (T c.1).Pt) (f : R.M.Form) : lead f.val = 0 → ∃ s : R.M.Form, lead s.val ∉ z.ideal ∧ R.t c ∣ s.val * f.val
  surj (z : (T c.1).Pt) (g : R.M.G) : ∀ u ∈ (T c.1).sec ((𝒦.chart c.2).deg g.1, g.2 c),
    ∃ s : R.M.Form, lead s.val ∉ z.ideal ∧ ∃ f ∈ R.M.deg (s.deg + g), lead f = lead s.val * u
  ample (z : (T c.1).Pt) (γ : (T c.1).B.G) : ∃ g n, ∃ u ∈ (T c.1).sec ((𝒦.chart c.2).deg g - γ, n), u ∉ z.ideal

end ArthurParameters.Cut.Special
