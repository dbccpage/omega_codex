import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.UnitScalars

open NumberField Filter Complex RamanujanSelberg IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Level
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble GeneralLinearForms.Descent GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Cuspidal.Mem
open GeneralLinearForms.Local (lr Has)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass IsUnramifiedCharacterOff)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank)
open GeneralLinearForms.ProductsFromTransfers (tn)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k]

theorem val_nat (v : Pl k) (M : ℕ) : Valued.v (M : v.adicCompletion k) = v.valuation k M := by
  rw [← map_natCast (algebraMap k _)]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
theorem norm_nat {v : Pl k} {M : ℕ} (h : (M : 𝓞 k) ∉ v.asIdeal) : ‖(M : v.adicCompletion k)‖ = 1 := by
  simpa using (((adelic_analysis_basis_statement k).nrm v M).2.1 0).1 (by
    rw [val_nat, ← map_natCast (algebraMap (𝓞 k) k)]
    exact (v.valuation_le_one _).eq_of_not_lt fun e => h ((v.valuation_lt_one_iff_mem _).1 e))
theorem unif {ℓ : ℕ} (pr : ℓ.Prime) {w : Pl k} (h : q (w.under (𝓞 ℚ)) = ℓ) (e : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    Valued.v (ℓ : w.adicCompletion k) = WithZero.exp (-(1 : ℤ)) := by
  obtain ⟨ϖ, a, b⟩ := (s_ClassicalHecke_St_q3 _ ℓ pr h).1
  have : w.asIdeal.LiesOver (w.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  rw [val_nat, ← map_natCast (algebraMap ℚ k), ← HeightOneSpectrum.valuation_liesOver (K := ℚ) k (w.under (𝓞 ℚ)) w,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 ℚ)).ne_bot, e, pow_one, ← val_nat, ← a]
  exact b

def loc (w : Pl k) (t : (w.adicCompletion k)ˣ) : (Ad k)ˣ := Matrix.GeneralLinearGroup.det (finitePlaceEmbedding w (blockScalarDiagonal 1 t) : G k 1)
theorem loc_val (w : Pl k) (t : (w.adicCompletion k)ˣ) : pinf (loc w t).val = 1 ∧ pv w (loc w t).val = t ∧ ∀ v ≠ w, pv v (loc w t).val = 1 := by
  obtain ⟨a, b, c⟩ := (adelicAnalysis_aux_three_holds k 1).jF w (blockScalarDiagonal 1 t)
  have e : (loc w t).val = (finitePlaceEmbedding w (blockScalarDiagonal 1 t) : G k 1).val 0 0 := Matrix.det_fin_one _
  rw [e]
  exact ⟨congrArg (·.val 0 0) a, (congrArg (·.val 0 0) b).trans (by simp [Scalar.scalarUnit_val_apply]), fun v h => congrArg (·.val 0 0) (c v h)⟩

theorem prod_one [IsTotallyComplex k] [AdeleTopologyProperties k] (E : Setting k) {f : Form k} {τ} (hn : 2 ≤ f.n) (h : E.Test f τ) (p : Pl ℚ)
    (un : ∀ w : Pl k, w.under (𝓞 ℚ) = p → w ≠ E.u ∧ w.asIdeal.ramificationIdx (𝓞 ℚ) = 1) : ∏ w ∈ fib k p, (τ w).prod = 1 := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨ℓ, rfl⟩ := e.surjective p
  have m := (degs k).mem ℓ _ (((he ℓ).2 ℓ).1.2 dvd_rfl)
  obtain ⟨η, -, hη, hv⟩ := (adelic_analysis_character_statement k).1 f
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f.cusp.ne
  have l0 (w : Pl k) : ((ℓ : ℕ) : w.adicCompletion k) ≠ 0 := by
    rw [← map_natCast (algebraMap k _)]; exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 ℓ.2.ne_zero)
  obtain ⟨t, ht⟩ : ∃ t : ∀ w : Pl k, (w.adicCompletion k)ˣ, ∀ w, (t w).val = (ℓ : ℕ) := ⟨fun w => Units.mk0 _ (l0 w), fun _ => rfl⟩
  have s := s_scalar E f τ (∏ w ∈ fib k (e ℓ), loc w (t w)) (ℓ : ℕ) 1 hn h
    (by rw [Units.coe_prod, map_prod, map_one]; exact Finset.prod_eq_one fun w _ => (loc_val _ _).1) (fun v => by
    rw [Rat.cast_natCast, Units.coe_prod, map_prod]
    by_cases hv : v ∈ fib k (e ℓ)
    · rw [Finset.prod_eq_single_of_mem v hv fun w _ n => (loc_val _ _).2.2 v n.symm, (loc_val _ _).2.1, ht]
    · rw [Finset.prod_eq_one fun w hw => (loc_val _ _).2.2 v fun n => hv (n ▸ hw), norm_one, norm_nat fun c => hv (mem_fib.2 ((m v).1 c))]) g
  rw [hη, map_prod] at s
  refine Eq.trans (Finset.prod_congr rfl fun w hw => ?_) ((mul_eq_right₀ hg).1 s)
  have u := un w (mem_fib.1 hw)
  have := (hv w _ (h.2.2 w (by simpa using u.1))).1 (t w) 1 (by rw [ht]; exact unif ℓ.2 (by rw [mem_fib.1 hw, q, (he ℓ).1]) u.2)
  rw [zpow_one] at this
  exact this.symm

theorem prod_roots {f : ℕ} (h : 0 < f) (z : ℂ) : (Polynomial.nthRoots f z).prod = -(-1) ^ f * z := by
  have := (IsAlgClosed.splits (Polynomial.X ^ f - Polynomial.C z)).coeff_zero_eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C z h.ne')
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, h.ne, ite_false, Polynomial.coeff_C_zero, Polynomial.natDegree_X_pow_sub_C] at this
  have s : ((-1 : ℂ) ^ f) * (-1) ^ f = 1 := by rw [← mul_pow]; simp
  rw [Polynomial.nthRoots]
  linear_combination (-(-1 : ℂ) ^ f) * this - (Polynomial.X ^ f - Polynomial.C z).roots.prod * s
theorem prod_mul (c : ℂ) (a : Multiset ℂ) : (a.map (c * ·)).prod = c ^ a.card * a.prod := by
  simpa using Multiset.prod_map_mul (m := a) (f := fun _ => c) (g := id)
theorem prod_tensorMultiset (a b : Multiset ℂ) : (ten a b).prod = a.prod ^ b.card * b.prod ^ a.card := by
  simp [ten, Multiset.prod_bind, prod_mul, Multiset.prod_map_mul, Multiset.prod_map_pow]
def om (n r : ℕ) (b : Sys k) (p : Pl ℚ) : ℂ := ∏ w ∈ fib k p, (-(-1) ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) ^ (n * r) * (b w).prod ^ r
theorem det {n r : ℕ} {b τ : Sys k} {p : Pl ℚ} (h : ∀ w : Pl k, w.under (𝓞 ℚ) = p → (b w).card = n ∧ (τ w).card = r) (o : ∏ w ∈ fib k p, (τ w).prod = 1) :
    (inductionToRat (pair b τ) p).prod = om n r b p := by
  rw [show om n r b p = om n r b p * (∏ w ∈ fib k p, (τ w).prod) ^ n by rw [o, one_pow, mul_one],
    show inductionToRat (pair b τ) p = _ from ai_eq_sum_bind_nthRoots (pair b τ) p, Multiset.prod_sum, om, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨c, d⟩ := h w (mem_fib.1 hw)
  simp only [Multiset.prod_bind, prod_roots (deg_pos (K := ℚ) w), prod_mul, pair, prod_tensorMultiset, NoTransfers.card_tensorMultiset, c, d, mul_assoc]

end GeneralLinearForms.OneLevel.Level
