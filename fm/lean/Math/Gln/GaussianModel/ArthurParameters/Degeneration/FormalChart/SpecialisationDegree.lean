import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.Main
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.SmoothDivisors

namespace ArthurParameters.Cut.Carrier
open RamanujanBound Variety
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] [X.Integral] [IsDomain X.A] {Γ : Type} [Group Γ] {C : X.Covering Γ}
  [C.Smooth] {T : Bool → Cone k} (𝒦 : Carrier C T)

theorem chi_initial (p : ℕ) [Fact p.Prime] [CharP k p] {i : Bool} (c : 𝒦.Site i) {y : (T i).stack.Point} (h : ∀ l, (T i).π l ∈ y.ideal) (x : X.Point) :
    chi ((𝒦.chart c).pt ((T i).point y)) x.sheaf = chi ((T i).point y) ((T i).B.O.quot ((𝒦.chart c).initial x)) := by
  have : Fact (ringChar k).Prime := by rwa [ringChar.eq k p]
  obtain ⟨R, _, good⟩ := ((Model.eventually_full (𝒦 := 𝒦)).and Model.eventually_good).exists
  have := Fact.mk good
  have core : (T i).point y ∈ (T i).B.zeros (T i).core := Cone.mem_core.2 h
  exact Special.Leads.chi_initial (c := ⟨i, c⟩) (y := ⟨y, Cone.unitForm_notMem core⟩) core (R.leads _) x

end ArthurParameters.Cut.Carrier
