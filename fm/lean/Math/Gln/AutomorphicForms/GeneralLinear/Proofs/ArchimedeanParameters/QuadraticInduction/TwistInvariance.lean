import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.InducedTrivialSystem
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.QuadraticExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ind_eq)
open GeneralLinearForms.Proofs₂.CharacterQuadraticExtension (q2)

theorem eul_map (a : Multiset ℂ) (d X : ℂ) : eulerFactorPolynomial (a.map (· * d)) X = eulerFactorPolynomial a (d * X) := by
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp, mul_assoc]

theorem eul_sum {ι : Type} (t : Finset ι) (a : ι → Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (∑ i ∈ t, a i) X = ∏ i ∈ t, eulerFactorPolynomial (a i) X := by
  induction t using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; simp [eulerFactorPolynomial]

section
variable {k : Type} [Field k] [NumberField k]

theorem qs_add_real (v : Pl k) (s : ℂ) (x : ℝ) : qs v (s + x) = qs v s * ((q v ^ (-x) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < q v := by linarith [q2 v]
  unfold qs
  rw [ofReal_cpow h0.le, neg_add, cpow_add _ _ (by exact_mod_cast h0.ne')]
  push_cast; rfl

theorem prodE (T : Finset (Pl k)) {r : ℕ} (a : Fin r → Sys k) (x : Fin r → ℝ) (c : Sys k) (d : Pl k → ℂ) (E : Fin r → Pl k → ℂ → ℂ) (H : Fin r → ℂ → ℂ)
    (hc : ∀ v ∉ T, c v = ∑ i, (a i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) (hE : ∀ i, ∀ v ∉ T, ∀ X, E i v X = eulerFactorPolynomial (a i v) (d v * X))
    (hH : ∀ i, IsEuler T (E i) (H i)) (s : ℂ) (hs : ∀ i, 2 < (s + x i).re) : LR T c d s (∏ i, H i (s + x i)) := by
  unfold LR
  have := hasProd_prod (s := Finset.univ) (fun i _ => hH i (s + x i) (hs i))
  refine this.congr_fun ?_ |> fun h => h
  intro u
  rw [hc u.1 u.2, eul_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hE i u.1 u.2, eul_map, qs_add_real]
  congr 2; ring

theorem nz (hcr : RankinSelbergIntegrals.SatakeParameterPowerBound) (heul : EulerProductPoles.St_eul) (f : Form k) (T : Finset (Pl k)) (a : Sys k) (d : Pl k → ℂ) (H : ℂ → ℂ) (hP : Par f T a)
    (hd : ∀ v, ‖d v‖ ≤ 1) (hH : IsEuler T (fun v => eulerFactorPolynomial ((a v).map (· * d v))) H) : ∃ s, H s ≠ 0 := by
  obtain ⟨c, hc⟩ := hcr f.n
  obtain ⟨C, hC⟩ := heul k f.n
  set y : ℝ := max (c - 1) 0 with hy
  have hS : Small T f.n fun v => ((a v).map (· * d v)).map (· * ((q v ^ (-y) : ℝ) : ℂ)) := by
    intro v hv
    refine ⟨by simp [(hP v hv).1], fun z hz => ?_⟩
    simp only [Multiset.mem_map] at hz
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩ := hz
    have h1 : (1 : ℝ) ≤ q v := by linarith [q2 v]
    have h0 : (0 : ℝ) < q v := by linarith
    have hb := hc k f v (a v) rfl (hP v hv) z₀ hz₀
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
    calc ‖z₀‖ * ‖d v‖ * q v ^ (-y) ≤ q v ^ c * 1 * q v ^ (-y) := by
          gcongr
          · exact hd v
      _ = q v ^ (c - y) := by rw [mul_one, ← Real.rpow_add h0]; ring_nf
      _ ≤ q v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by have := le_max_left (c - 1) 0; linarith)
      _ = q v := Real.rpow_one _
  have hE : IsEuler T (fun v => eulerFactorPolynomial (((a v).map (· * d v)).map (· * ((q v ^ (-y) : ℝ) : ℂ)))) fun s => H (s + y) := by
    intro s hs
    have h2 : 2 < (s + y).re := by
      have := le_max_right (c - 1) 0
      simp only [add_re, ofReal_re]; linarith
    have := hH (s + y) h2
    refine this.congr_fun ?_ |> fun h => h
    intro u
    simp only []
    rw [eul_map _ ((q u.1 ^ (-y) : ℝ) : ℂ), qs_add_real, mul_comm (qs u.1 s)]
  exact ⟨_, ((hC T _ _ hS hE).1 3 (by norm_num)).1⟩
end

theorem nth2neg (z : ℂ) : (Polynomial.nthRoots 2 z).map (· * (-1 : ℂ)) = Polynomial.nthRoots 2 z := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  rw [(IsPrimitiveRoot.neg_one 0 (by norm_num)).nthRoots_eq hα]
  simp [Multiset.range_succ]
  exact Multiset.pair_comm _ _

theorem ind_tw {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (κ : Pl k → ℂ) (T : Finset (Pl k)) (hQ : QuadLaw K κ T)
    (b : Sys K) (v : Pl k) (hv : v ∉ T) : (ind K b v).map (· * κ v) = ind K b v := by
  rcases hQ v hv with ⟨h1, -⟩ | ⟨h1, w, hf, h2⟩
  · simp [h1]
  · rw [ind_eq _ v {w} (by intro x; simp [hf]), Finset.sum_singleton, h2, h1, Multiset.map_bind]
    simp only [nth2neg]

end GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
