import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.UnitIdeleValue
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DeepCharacters GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter GeneralLinearForms.Proofs₂.DirichletNormCharacter

variable {k : Type} [Field k] [NumberField k]

theorem int_one (hb : AdeleComponentProperties k) (v : Pl k) (x : 𝓞 k) (hx : x ∉ v.asIdeal) : ‖algebraMap k (v.adicCompletion k) (x : k)‖ = 1 := by
  have h1 : v.valuation k (algebraMap (𝓞 k) k x) = 1 :=
    le_antisymm (v.valuation_le_one x) (not_lt.mp fun hh => hx ((v.valuation_lt_one_iff_mem x).mp hh))
  have := ((hb.nrm v (algebraMap k (v.adicCompletion k) (x : k))).2.1 0).mp (by rw [val_alg]; simpa using h1)
  simpa using this

theorem int_lt (hb : AdeleComponentProperties k) (v : Pl k) (x : 𝓞 k) (hx : x ∈ v.asIdeal) : ‖algebraMap k (v.adicCompletion k) (x : k)‖ < 1 := by
  refine lt_of_le_of_ne (int_le hb x v) fun h => ?_
  have h1 := val_one hb v _ h
  rw [val_alg] at h1
  exact absurd ((v.valuation_lt_one_iff_mem x).mpr hx) (by rw [show v.valuation k (algebraMap (𝓞 k) k x) = 1 from h1]; exact lt_irrefl _)

theorem mkS (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (c : k) (hc : c ≠ 0) :
    ∃ b : (Ad k)ˣ, pinf b.val = 1 ∧ ∀ v, pv v b.val = if v ∈ S then algebraMap k (v.adicCompletion k) c else 1 := by
  obtain ⟨b, h1, h2⟩ := exU hb 1 (fun v => if v ∈ S then Units.mk0 (algebraMap k (v.adicCompletion k) c)
    (by rw [Ne, map_eq_zero]; exact hc) else 1) (by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
      rw [if_neg (by simpa using hv)]; simp)
  refine ⟨b, h1, fun v => ?_⟩
  rw [h2]; split_ifs <;> rfl

theorem chi_val (M j : ℕ) (χ : DirichletCharacter ℂ (M ^ (2 * j))) (t : ℤ)
    (ht : ∀ y : ℤ, χ (1 + M ^ j * y) = exp (2 * Real.pi * I * (t * y / M ^ j))) (w : 𝓞 k) :
    χ ((Algebra.norm ℤ (1 + ((M : ℤ) ^ j) • w) : ℤ) : ZMod (M ^ (2 * j))) =
      exp (2 * Real.pi * I * (t * (Algebra.trace ℤ (𝓞 k) w : ℤ) / M ^ j)) := by
  obtain ⟨d, hd⟩ := norm_lin ((M : ℤ) ^ j) w
  rw [hd, ← ht]
  congr 1
  have hz : ((M : ZMod (M ^ (2 * j))) ^ j) ^ 2 = 0 := by
    rw [← pow_mul, mul_comm j 2, ← Nat.cast_pow, ZMod.natCast_self]
  push_cast
  rw [hz, zero_mul, add_zero]

theorem psi_val (hb : AdeleComponentProperties k) (x : Ad k) (η : k) (h0 : pinf x = 0) (h : IsIntegralAdele₂ (x - algebraMap k _ η)) :
    psi x = exp (2 * Real.pi * I * ((-((Algebra.trace ℚ k η : ℚ) : ℝ) : ℝ) : ℂ)) := by
  rw [GeneralLinearForms.Proofs₂.AdelicAdditiveCharacter₃.psi_eq hb h, map_sub, h0, zero_sub, (hb.alg η).1, ee, map_neg, GeneralLinearForms.Proofs₂.QuadraticExtensionData.trace_mixedEmbedding₂]

theorem ex_place (M : ℕ) (hM : 2 ≤ M) : ∃ v : Pl k, (M : 𝓞 k) ∈ v.asIdeal := by
  have hnu : ¬ IsUnit (M : 𝓞 k) := by
    intro h
    have h1 := h.map (Algebra.norm ℤ)
    have h2 : (M : 𝓞 k) = algebraMap ℤ (𝓞 k) (M : ℤ) := by simp
    haveI := (RingOfIntegers.basis k).index_nonempty
    rw [h2, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis k),
      isUnit_pow_iff Fintype.card_ne_zero, Int.isUnit_iff] at h1
    omega
  obtain ⟨P, hP, hMP⟩ := exists_max_ideal_of_mem_nonunits hnu
  refine ⟨⟨P, hP.isPrime, fun hbot => ?_⟩, hMP⟩
  rw [hbot, Ideal.mem_bot, Nat.cast_eq_zero] at hMP
  omega

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
