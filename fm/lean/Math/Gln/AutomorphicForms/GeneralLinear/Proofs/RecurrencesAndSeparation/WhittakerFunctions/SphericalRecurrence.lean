import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.SphericalWhittakerRecurrence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem shf_mul_const_sequence (P : ℂ[X]) (a : ℕ → ℂ) (c : ℂ) (j : ℕ) : auxiliaryTransform P (fun i => a i * c) j = auxiliaryTransform P a j * c := by
  unfold auxiliaryTransform
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dg_zpow_e1_eq_dia_one {v : Pl k} (ϖ : (v.adicCompletion k)ˣ) (j : ℕ) : (dg fun i : Fin n => ϖ ^ e1 n (j : ℤ) i) = blockScalarDiagonal 1 (ϖ ^ j) := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext a
  by_cases h : a.val = 0
  · simp [e1, h]
  · have : ¬ a.val < 1 := by omega
    simp [e1, h, this]

theorem rho_e1 (hn : 0 < n) (j : ℕ) : twoRhoPairing (e1 n (j : ℤ)) = ((j * (n - 1) : ℕ) : ℤ) := by
  unfold twoRhoPairing
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [e1]
    rw [Nat.cast_sub hn]; push_cast; ring
  · intro b _ hb
    have : b.val ≠ 0 := fun e => hb (Fin.ext e)
    simp [e1, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → St_lvl → ExistsUnramifiedAdditiveCharacter → SphericalWhittakerShintaniFormula → St_hrec → RecurrencesAndSeparation.St_ext → WhittakerRays.RayIndependentOfCharacter → WhittakerRays.St_sph := by
  intro hb hc lvl unc sphW hrec ext rayc k _ _ _ _ v f b hE hS z hz
  have Bs := hb k
  have C := hc k f.n
  obtain ⟨φ', hCl, -, hSat, -⟩ := lvl k v f hE (stab_open (finitePlaceEmbedding v) f.φ (KO v f.n) (isOpen_integralGL₇ Bs C v) hS.2.1)
  have hS' := hSat b hS
  obtain ⟨c, hc'⟩ := unc k v
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨s, P, s0, hW, y₀, hy₀, hne⟩ := sphW k v c f φ' b ϖ hc' hϖ hCl hS'
  obtain ⟨Q, h1, h2⟩ := hrec f.n b s P s0 z hz
  have z1 : z ≠ 0 := fun e => P.ne (Multiset.prod_eq_zero (e ▸ hz))
  have q0 : (√(q v) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 (lt_trans one_pos (q_gt v))
    exact_mod_cast this.ne'
  have sqe : ∀ y, gv v y = 1 → sq v c ϖ φ' y = fun i : ℕ => s (e1 f.n (i : ℤ)) * co c 0 φ' y := fun y hy => by
    funext j
    unfold RecurrencesAndSeparation.sq
    rw [← dg_zpow_e1_eq_dia_one, hW y hy, rho_e1 f.pos, zpow_natCast]
    field_simp
  refine (rayc k v c f z hc'.1).1 (ext k v c f φ' z ϖ Q z1 hϖ hCl (fun t ht g => hS'.2.1 _ (blockScalar_mem_integralGL Bs C ht) g) (fun y hy j => ?_) ⟨y₀, hy₀, ?_⟩)
  · rw [sqe y hy, shf_mul_const_sequence, h1, zero_mul]
  · rw [sqe y₀ hy₀, shf_mul_const_sequence]; exact mul_ne_zero h2 hne

end GeneralLinearForms.Proofs₂.SphericalWhittakerRecurrence
