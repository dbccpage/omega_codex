import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.RayIntegrals.DeterminantVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RayIntegralEvaluation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def RayDomainShell (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (e : ℕ) : Set (Mx n (v.adicCompletion k)) :=
  {x | x ∈ RayDomain v n t ∧ Valued.v (of x).det = WithZero.exp (-(e : ℤ))}

theorem val_pow {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (e : ℕ) : Valued.v (ϖ.val ^ e) = WithZero.exp (-(e : ℤ)) := by
  rw [map_pow, hϖ, ← WithZero.exp_nsmul]; simp

theorem wz (w : WithZero (Multiplicative ℤ)) (e : ℤ) :
    w = WithZero.exp (-e) ↔ w ≤ WithZero.exp (-e) ∧ ¬ w ≤ WithZero.exp (-(e + 1)) := by
  constructor
  · rintro rfl
    exact ⟨le_rfl, by rw [WithZero.exp_le_exp]; omega⟩
  · rintro ⟨h1, h2⟩
    have hw : w ≠ 0 := by rintro rfl; exact h2 zero_le'
    rw [← WithZero.exp_log hw] at h1 h2 ⊢
    rw [WithZero.exp_le_exp] at h1 h2
    congr 1; omega

theorem Sh_eq (Bs : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (t : v.adicCompletion k) (e : ℕ) :
    RayDomainShell v n t e = RayDomainDetLe v n t (ϖ.val ^ e) \ RayDomainDetLe v n t (ϖ.val ^ (e + 1)) := by
  ext x
  have h1 : ∀ j : ℕ, ‖(of x).det‖ ≤ ‖ϖ.val ^ j‖ ↔ Valued.v (of x).det ≤ WithZero.exp (-(j : ℤ)) := fun j => by
    rw [((Bs.nrm v (of x).det).2.2 (ϖ.val ^ j)).1, val_pow hϖ]
  constructor
  · rintro ⟨hx, h⟩
    have := (wz _ _).1 h
    exact ⟨⟨hx, (h1 e).2 this.1⟩, fun h' => this.2 (by have := (h1 (e + 1)).1 h'.2; push_cast at this; exact this)⟩
  · rintro ⟨⟨hx, h⟩, h'⟩
    exact ⟨hx, (wz _ _).2 ⟨(h1 e).1 h, fun h2 => h' ⟨hx, (h1 (e + 1)).2 (by push_cast; exact h2)⟩⟩⟩

theorem Sh_meas (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (t : v.adicCompletion k) (e : ℕ) :
    MeasurableSet (RayDomainShell v n t e) := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  rw [Sh_eq Bs hϖ]
  exact (isClosed_rayDomain_det_le _ _).measurableSet.diff (isClosed_rayDomain_det_le _ _).measurableSet

theorem Sh_vol (hb : St_bas) (hq : 1 < q v) (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ϖ : (v.adicCompletion k)ˣ}
    (hϖ : Unif v ϖ) {t : v.adicCompletion k} (h00 : t ≠ 0) (ht : ‖t‖ < 1) {i0 : Fin n} (h0 : i0.val = 0) (e : ℕ) :
    (muM μ n n (RayDomainShell v n t e)).toReal = (q v)⁻¹ ^ e * ((1 - (q v)⁻¹) * (muM μ n n (RayDomain v n t)).toReal) := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have Bs := hb k
  have hn : ∀ j : ℕ, ‖ϖ.val ^ j‖ = (q v)⁻¹ ^ j := fun j => by rw [norm_pow, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hb v hϖ]
  have hq0 : 0 ≤ (q v)⁻¹ := inv_nonneg.2 (by linarith)
  have hq1 : (q v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hS : ∀ j : ℕ, muM μ n n (RayDomainDetLe v n t (ϖ.val ^ j)) = ENNReal.ofReal ((q v)⁻¹ ^ j) * muM μ n n (RayDomain v n t) := fun j => by
    rw [measure_SS_eq_norm_mul_measure_Om Bs lcF μ ht (pow_ne_zero _ ϖ.ne_zero) (by rw [hn]; exact pow_le_one₀ hq0 hq1) h0, hn]
  have hV := (measure_Om_ne_zero_and_ne_top Bs lcF μ (n := n) h00 ht).2
  have hsub : RayDomainDetLe v n t (ϖ.val ^ (e + 1)) ⊆ RayDomainDetLe v n t (ϖ.val ^ e) := fun x hx => ⟨hx.1, hx.2.trans (by
    rw [hn, hn, pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 _) hq1)⟩
  rw [Sh_eq Bs hϖ, measure_diff hsub (isClosed_rayDomain_det_le _ _).measurableSet.nullMeasurableSet (by rw [hS]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (by rw [hS]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV), hS, hS,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq0 _), ENNReal.toReal_ofReal (pow_nonneg hq0 _)]
  ring

theorem whittaker_value_on_shell [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hco1 : St_co1) (hcoC : EisensteinSums.MirabolicCoefficientProperties) {φ : G k n → ℂ}
    (h1 : Continuous φ) (h2 : IsInvariantRationalUnipotentFromRow n φ) {t : v.adicCompletion k} (ht : ‖t‖ < 1) (hL : HasLevelAlong v (finitePlaceEmbedding v) t φ) {y : G k n} (hy : gv v y = 1)
    {α : ℂ} (hR : IsWhittakerRayAt v 1 φ α y) {i0 : Fin n} (h0 : i0.val = 0) (hq : 0 < q v) {e : ℕ} {x} (hx : x ∈ RayDomainShell v n t e) :
    ex0 (fun z => co 1 0 φ (y * finitePlaceEmbedding v z)) x = α ^ e * ((√(q v) : ℂ) ^ (e * (n - 1)))⁻¹ * co 1 0 φ y := by
  have Bs := hb k
  have hd : (of x).det ≠ 0 := fun h => by
    have := hx.2; rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm
  have hu : IsUnit (of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
  obtain ⟨β, τ, κ, hβ, hκ, e1⟩ := dec Bs (hc k n) ht h0 hx.1 hu
  have hτ : Valued.v τ.val = WithZero.exp (-(e : ℤ)) := by
    rw [((Bs.nrm v _).2.1 _)]
    have h3 := ((Bs.nrm v _).2.1 _).1 hx.2
    rw [← h3]
    have h4 := congrArg (fun g => ‖(GeneralLinearGroup.det g).val‖) e1
    simp only [map_mul, ((hm _ n).z0 _).2.2.2.2.2.2 (GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance.uni_Uni β), one_mul,
      GeneralLinearForms.Proofs₂.TorusLaurentExpansion.det_partialScalar₃ hm (show 1 ≤ n from i0.pos) τ, pow_one, Units.val_mul, norm_mul,
      GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_det_eq_one_of_mem_maximalCompact₆ hb v hκ.1, mul_one] at h4
    exact h4.symm
  have hs : (√(q v) : ℂ) ^ (e * (n - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
  have h5 := hR τ e hτ
  rw [ex0, dif_pos hu, e1, map_mul, ← mul_assoc, GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance.coefficient_mul_right_of_invariant hco1 1 φ _ (fun g => hL κ hκ g), map_mul, ← mul_assoc,
    GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 hc hy, mul_assoc,
    (hcoC k n 1 φ n h1 h2 0 (Nat.zero_le _)).2.2.1 _ _ ((((hm (Ad k) n).z0 _).2.2.1).1
      (GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.uni_jFin hb hc v (GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance.uni_Uni β))),
    GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.sup_jFin hb hc hm, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.psi_one hb hp v 1 _ (by
      rw [map_one, norm_one, one_mul]; exact GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance.sup_le Bs v β hβ), one_mul]
  rw [eq_comm, mul_right_comm, ← h5]
  field_simp

end GeneralLinearForms.Proofs₂.RayIntegralEvaluation
