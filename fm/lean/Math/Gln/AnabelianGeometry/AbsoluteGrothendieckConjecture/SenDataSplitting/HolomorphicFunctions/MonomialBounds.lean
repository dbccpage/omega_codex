import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.TopologicallyNilpotent

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC} {r c : ℝ} {Ξ : Finset (Fin h → ℤ_[p])}

theorem fn_M_eq (β : (Fin h → ℤ_[p]) → CC) (d : Fin h →₀ ℕ) : fn_M β d = ∏ i, fn_Y β i ^ d i :=
  Finsupp.prod_fintype _ _ (fun i => pow_zero _)

theorem fn_Y_dvd (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) : PowerSeries.X ∣ fn_Y β i := by
  rw [PowerSeries.X_dvd_iff, fn_Y, map_sub, AbsoluteGrothendieck.W71.Ch.eigensection_constantCoeff_es, map_one, sub_self]

theorem fn_M_coeff (β : (Fin h → ℤ_[p]) → CC) (d : Fin h →₀ ℕ) (n : ℕ) (hn : n < d.degree) :
    PowerSeries.coeff n (fn_M β d) = 0 := by
  choose Z hZ using fn_Y_dvd β
  have e : fn_M β d = PowerSeries.X ^ d.degree * ∏ i, Z i ^ d i := by
    rw [fn_M_eq, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hZ i, mul_pow]
  rw [e, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

theorem hasBoundedRep_monomial_one (S : fn_Set io β r Ξ) (d : Fin h →₀ ℕ) : hasBoundedRep β r Ξ (fn_M β d) 1 := by
  rw [fn_M_eq]
  exact hasBoundedRep_prod_one S _ _ fun i _ => by simpa using hasBoundedRep_pow S zero_le_one (hasBoundedRep_generator S i) (d i)

theorem hasBoundedRep_generator_pow (S : fn_Set io β r Ξ) {L : ℕ} (hLY : ∀ i, hasBoundedRep β r Ξ (fn_Y β i ^ L) (1 / 2)) (i : Fin h)
    (n : ℕ) : hasBoundedRep β r Ξ (fn_Y β i ^ n) ((1 / 2) ^ (n / L)) := by
  have e : fn_Y β i ^ n = (fn_Y β i ^ L) ^ (n / L) * fn_Y β i ^ (n % L) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  simpa using hasBoundedRep_mul S (by positivity) zero_le_one (hasBoundedRep_pow S (by norm_num) (hLY i) (n / L))
    (by simpa using hasBoundedRep_pow S zero_le_one (hasBoundedRep_generator S i) (n % L))

theorem hasBoundedRep_monomial_coord (S : fn_Set io β r Ξ) {L : ℕ} (hLY : ∀ i, hasBoundedRep β r Ξ (fn_Y β i ^ L) (1 / 2))
    (d : Fin h →₀ ℕ) (i : Fin h) : hasBoundedRep β r Ξ (fn_M β d) ((1 / 2) ^ (d i / L)) := by
  classical
  rw [fn_M_eq, ← Finset.mul_prod_erase Finset.univ (fun j => fn_Y β j ^ d j) (Finset.mem_univ i)]
  simpa using hasBoundedRep_mul S (by positivity) zero_le_one (hasBoundedRep_generator_pow S hLY i (d i))
    (hasBoundedRep_prod_one S _ _ fun j _ => by simpa using hasBoundedRep_pow S zero_le_one (hasBoundedRep_generator S j) (d j))
end
end AbsoluteGrothendieck.W71.Fn
