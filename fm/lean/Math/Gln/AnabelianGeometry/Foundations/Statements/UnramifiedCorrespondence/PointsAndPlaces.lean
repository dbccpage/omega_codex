import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Correspondence
import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
section
variable {K : Type} [Field K] (l : ℕ) [Fact l.Prime] (ka : Type) [Field ka] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (sq : PadicAlgCl l)
def PointsAndPlaces : Prop := (∀ n, 1 ≤ n → (RationalChartPoints C S n).Finite ∧ ∀ z ∈ RationalChartPoints C S n, th C 1 z ∈ RationalChartPoints C S n ∧ (∀ i, z ∈ RationalChartPoints C S (n * i)) ∧ ∃! V : P ka K, (∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1) ∧
      V.1 ∉ S ∧ V.deg ∣ n ∧ (Prim C n z ↔ V.deg = n) ∧ ∀ z' ∈ RationalChartPoints C S n, ((∃ s, ValuationLiesOverPoint C s z' ∧ below s = V.1) ↔ ¬ Apart C z z')) ∧
  (∀ V : P ka K, V.1 ∉ S → ∃ z ∈ RationalChartPoints C S V.deg, ∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1) ∧
  (∀ (A : Sat ka K (PadicAlgCl l)) n, 1 ≤ n → A.sn S n = ∑ᶠ z ∈ RationalChartPoints C S n, A.av C n z) ∧
  (∃ c : ℕ, ∀ n, 1 ≤ n → ({z ∈ RationalChartPoints C S n | ¬ Prim C n z}.ncard : ℝ) ≤ c * ((C.p ^ (C.f * n) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ∧
  ∀ R : Sys C l S, (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, (R.c ∣ n → (R.ev n z).card = R.d ∧ 0 ∉ R.ev n z ∧ R.ev n (th C R.c z) = R.ev n z ∧ ∀ i, 1 ≤ i → R.ev (n * i) z = (R.ev n z).map (· ^ i)) ∧
      (¬ R.c ∣ n → R.ev n z = 0)) ∧ (R.c = 1 → ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R.tr n z = (R.sat ka).av C n z)
def Mrg : Prop := (∀ (N : ℕ) (R : Fin N → Sys C l S), (∀ i, (R i).Simple ∧ (R i).Pure) → ∃ (N' : ℕ) (T : Fin N' → Sys C l S) (o : Fin N → Fin N') (κ : Fin N → PadicAlgCl l), IsSimplePureDistinctList T ∧
    ∀ i, (T (o i)).c ∣ (R i).c ∧ (R i).GeoEq (T (o i)) ∧ ∀ n, 1 ≤ n → (R i).c ∣ n → ∀ z ∈ RationalChartPoints C S n, (R i).ev n z = ((T (o i)).ev n z).map (κ i ^ n * ·)) ∧
  (∀ R R' : Sys C l S, R.Simple → R'.Simple → R.GeoEq R' → ∃ κ : PadicAlgCl l, ∀ n, 1 ≤ n → R.c ∣ n → R'.c ∣ n → ∀ z ∈ RationalChartPoints C S n, R.ev n z = (R'.ev n z).map (κ ^ n * ·)) ∧
  ∀ (R : Sys C l S) (u : PadicAlgCl l) (S' : ValuationSubringSet K), ‖u‖ = 1 → S ⊆ S' → ∀ ε : ℤˣ, ∃ R' : Sys C l S', R'.c = R.c ∧ R'.d = R.d ∧ (R.Simple → R'.Simple) ∧
    (∀ g ∈ R.geo, ∀ g' : ConstantExtensionFixingSubgroup C R'.c, (g : GK K) = g' → (R'.ρ g').val.trace = (R.ρ (g ^ (ε : ℤ))).val.trace) ∧
    ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R'.ev n z = (R.ev n z).map fun a => u ^ n * a ^ (ε : ℤ)
def CuspFormOrthogonality : Prop := ∀ k k' (A A' : Sat ka K (PadicAlgCl l)) (io : PadicAlgCl l →+* ℂ), Cusp k sq S A → Cusp k' sq S A' → ∃ (e : ℕ) (c de : ℝ), 0 < de ∧
  (¬ A.IsUnramifiedTwist₂ S A' → e = 0) ∧ (A = A' → 1 ≤ e ∧ (∀ u, (∀ V : P ka K, V.1 ∉ S → A V = A.tw u V) ↔ u ^ e = 1) ∧ ∀ n, ¬ e ∣ n → ∀ z ∈ RationalChartPoints C S n, A.av C n z = 0) ∧
  ((¬ A.IsUnramifiedTwist₂ S A' ∨ A = A') → ∀ n, 1 ≤ n → (A = A' → e ∣ n) → ‖(∑ᶠ z ∈ RationalChartPoints C S n, io (A.av C n z) * (starRingEnd ℂ) (io (A'.av C n z))) - e * io sq ^ (2 * n)‖ ≤ c * ‖io sq‖ ^ (2 * n * (1 - de)))
def Zer : Prop := ∀ (A : Sat ka K (PadicAlgCl l)) (N n₀ : ℕ) (R : Fin N → Sys C l S) (mu : ℕ → Fin N → PadicAlgCl l) (i : Fin N) (io : PadicAlgCl l →+* ℂ), IsSimplePureDistinctList R → (R i).c = 1 →
  (∀ V : P ka K, V.1 ∉ S → ∀ a ∈ A V, ‖io a‖ = 1) → (∀ n, n₀ ≤ n → ∀ x ∈ RationalChartPoints C S n, A.av C n x = ∑ i, mu n i * (R i).tr n x) →
  Filter.Tendsto (fun n => io (mu n i)) Filter.atTop (nhds 0) → ∃ n₁, ∀ n, n₁ ≤ n → mu n i = 0
def One : Prop := ∀ T W : Sys C l S, T.Simple → W.c = 1 → (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite →
  (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, W.tr n z = ∑ i ∈ Finset.range T.c, T.tr n (th C i z)) →
  (∀ T' : Sys C l S, T'.Simple → T.GeoEq T' → T.c ∣ T'.c) → ∀ v : P ka K, v.1 ∉ S → v.deg.Prime → W.d < v.deg →
    Cusp W.d sq (insert v.1 S) (W.sat ka) ∧ ∃ S' : ValuationSubringSet K, S'.Finite ∧ ∀ (io : PadicAlgCl l →+* ℂ) (V : P ka K), V.1 ∉ S' → ∀ a ∈ W.sat ka V, ‖io a‖ = 1
def Mono (j : HR.Qb →+* PadicAlgCl l) : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)), IsSupercuspidalEigensystem k sq S A → ∃ (S' : ValuationSubringSet K) (N M n₀ : ℕ) (R : Fin N → Sys C l S') (κ γ : Fin M → HR.Qb) (o : ℕ → Fin N) (m : ℕ → Fin M),
  S ⊆ S' ∧ S'.Finite ∧ IsSimplePureDistinctList R ∧ (∀ i, γ i ≠ 0 ∧ ∀ io : HR.Qb →+* ℂ, ‖io (κ i)‖ = 1) ∧ ∀ n, n₀ ≤ n → (R (o n)).c ∣ n ∧ ∀ x ∈ RationalChartPoints C S' n, A.av C n x = j (κ (m n) * γ (m n) ^ n) * (R (o n)).tr n x
def CuspidalClosureProperties : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)), (Cusp k sq S A → Cusp k sq S A.inv ∧ (∀ u, IsOfFinOrder u → Cusp k sq S (A.tw u)) ∧ ∀ V : P ka K, V.1 ∉ S → IsOfFinOrder (A V).prod) ∧
  ∀ v v' : P ka K, v ≠ v' → Cusp k sq (insert v.1 S) A → Cusp k sq (insert v'.1 S) A → Cusp k sq S A
def AllP : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)) (S' : ValuationSubringSet K) (R : Sys C l S'), Cusp k sq S A → S'.Finite → R.c = 1 → (∀ V : P ka K, V.1 ∉ S' → R.sat ka V = A V) →
  ∃ R' : Sys C l S, R'.c = 1 ∧ R'.d = R.d ∧ HEq R'.ρ R.ρ ∧ ∀ V : P ka K, V.1 ∉ S → R'.sat ka V = A V
end
def HAv := All fun l _ ka _ _ _ _ C _ S _ _ => PointsAndPlaces l ka C S
def MergeForAll := All fun l _ _ _ _ _ _ C _ S _ _ => Mrg l C S
def HOrth2 := All fun l _ ka _ _ _ _ C _ S _ sq => CuspFormOrthogonality l ka C S sq
def ZeroConditionForAll := All fun l _ ka _ _ _ _ C _ S _ _ => Zer l ka C S
def HOne := All fun l _ ka _ _ _ _ C _ S _ sq => One l ka C S sq
def HMono := All fun l _ ka _ _ _ _ C _ S j sq => Mono l ka C S sq j
def CuspidalClosureForAll := All fun l _ ka _ _ _ _ C _ S _ sq => CuspidalClosureProperties l ka S sq
def HAllP := All fun l _ ka _ _ _ _ C _ S _ sq => AllP l ka C S sq
end PadicSections.G.FunctionFieldLanglands
