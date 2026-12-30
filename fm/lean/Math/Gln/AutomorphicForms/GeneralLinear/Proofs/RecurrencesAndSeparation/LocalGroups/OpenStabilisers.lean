import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LocalZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem unif_ex (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : v.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.exp_ne_zero.symm h
  exact ⟨Units.mk0 _ ne, h⟩

theorem q_gt (v : Pl k) : 1 < q v := by
  unfold q
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)

theorem norm_unit (Bs : AdeleComponentProperties k) {v : Pl k} {t : (v.adicCompletion k)ˣ} (h : Valued.v t.val = 1) : ‖t.val‖ = 1 := by
  have := ((Bs.nrm v t.val).2.1 0).1 (by simpa using h)
  simpa using this

theorem blockScalar_mem_integralGL (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {v : Pl k} {t : (v.adicCompletion k)ˣ} (h : Valued.v t.val = 1) : (blockScalarDiagonal 1 t : GL (Fin n) _) ∈ KO v n := by
  have h' : Valued.v (t⁻¹).val = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]
  have n1 := norm_unit Bs h
  have n2 := norm_unit Bs h'
  refine (C.ko v _).2 fun a b => ⟨?_, ?_⟩
  · show ‖(Matrix.diagonal fun a : Fin n => if a.val < 1 then (t : v.adicCompletion k) else 1) a b‖ ≤ 1
    by_cases e : a = b
    · subst e; rw [Matrix.diagonal_apply_eq]; split_ifs <;> simp [n1]
    · rw [Matrix.diagonal_apply_ne _ e]; simp
  · show ‖(Matrix.diagonal fun a : Fin n => if a.val < 1 then ((t⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) else 1) a b‖ ≤ 1
    by_cases e : a = b
    · subst e; rw [Matrix.diagonal_apply_eq]; split_ifs <;> simp [n1]
    · rw [Matrix.diagonal_apply_ne _ e]; simp

theorem isOpen_integralGL₇ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) : IsOpen (KO v n : Set (GL (Fin n) (v.adicCompletion k))) := by
  have o : IsOpen {x : v.adicCompletion k | ‖x‖ ≤ 1} := by
    have : {x : v.adicCompletion k | ‖x‖ ≤ 1} = (v.adicCompletionIntegers k : Set (v.adicCompletion k)) := by
      ext x; exact (Bs.nrm v x).1
    rw [this]; exact Valued.isOpen_valuationSubring _
  have e : (KO v n : Set (GL (Fin n) (v.adicCompletion k))) = ⋂ a, ⋂ b, ({y | ‖y.val a b‖ ≤ 1} ∩ {y | ‖y.inv a b‖ ≤ 1}) := by
    ext y; simp only [Set.mem_iInter, SetLike.mem_coe]; exact C.ko v y
  rw [e]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
  · have c1 : Continuous fun y : GL (Fin n) (v.adicCompletion k) => y.val a b := Units.continuous_val.matrix_elem a b
    exact o.preimage c1
  · have c2 : Continuous fun y : GL (Fin n) (v.adicCompletion k) => (y⁻¹).val a b := (Units.continuous_val.comp continuous_inv).matrix_elem a b
    exact o.preimage c2

theorem stab_open {H G' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G'] (j : H →* G') (Φ : G' → ℂ) (U : Subgroup H) (hU : IsOpen (U : Set H))
    (h : ∀ x ∈ U, ∀ g, Φ (g * j x) = Φ g) : IsOpen {x | ∀ g, Φ (g * j x) = Φ g} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have : (fun y => x⁻¹ * y) ⁻¹' (U : Set H) ∈ 𝓝 x :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds (by simp [U.one_mem]))
  filter_upwards [this] with y hy g
  have e : y = x * (x⁻¹ * y) := by group
  rw [e, map_mul, ← mul_assoc, h _ hy, hx]

end GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc
