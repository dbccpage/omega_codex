import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.TrivialCentralFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.AlternatingPowerSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.CompactGroupLaw
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.IrreducibleCovers

open NumberField Filter
open ModelCorollaries.Statement (Corresponds)

namespace GeneralLinearForms.Link.ST.Var

variable {K : Type} [Field K] [NumberField K]

theorem law_of_represents {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} (h : LanglandsGroupTheory.Equipped L)
    {J : Type} [Fintype J] {a : J → NumberFieldPrime K → Multiset ℂ} (r : ∀ i, LanglandsGroupTheory.Represents Θ (a i)) (alg : ∀ i, ∀ᶠ v in cofinite, ∀ z ∈ a i v, IsAlgebraic ℚ z) :
    ∃ (n : J → ℕ) (G : Subgroup (UnitaryGroupProduct₂ n)), LawIn n a G := by
  obtain ⟨Z, N, ab⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h ab i K).1
  choose n ρ e using fun i => ((r i).absolute ab).2 Λ
  have c i : Corresponds Λ (ρ i) (a i) := Λ.eventually_exists.and (e i)
  exact ⟨n, (st_law Λ J n ρ a fun i => ⟨still (st_two Λ h ab) (c i) (alg i), c i⟩).imp fun _ => And.left⟩

theorem algebraic_div {q : ℕ} (hq : 1 < q) {n : ℕ} {A : ℕ → Multiset ℂ} (size : ∀ j, ∀ z ∈ A j, ‖z‖ ^ 2 = (q : ℝ) ^ j)
    (count : ∀ m : ℕ, ∃ r : ℕ, (r : ℂ) = ∑ j ∈ .range (n + 1), (-1) ^ j * ((A j).map (· ^ (m + 1))).sum) {j : ℕ} (hj : j ≤ n) :
    ∀ z ∈ (A j).map fun x : ℂ => x / (√(q : ℝ) ^ j : ℝ), IsAlgebraic ℚ z := by
  refine Multiset.forall_mem_map_iff.2 fun z hz => ?_
  have a := algebraic (q := q) (by exact_mod_cast hq) (fun j _ => size j) (fun m => (count m).elim fun r e => ⟨r, by rw [← e]; simp⟩) (Nat.lt_succ_of_le hj) hz
  have s : IsAlgebraic ℚ ((√(q : ℝ) : ℝ) : ℂ) := IsAlgebraic.of_pow two_pos (by
    rw [← Complex.ofReal_pow, Real.sq_sqrt q.cast_nonneg, Complex.ofReal_natCast]; exact isAlgebraic_nat q)
  rw [div_eq_mul_inv, Complex.ofReal_pow]
  exact a.mul (s.pow j).inv

end GeneralLinearForms.Link.ST.Var
