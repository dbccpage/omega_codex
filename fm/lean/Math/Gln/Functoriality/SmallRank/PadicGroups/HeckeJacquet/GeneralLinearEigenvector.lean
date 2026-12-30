import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.AbstractEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.IwahoriFactorisation
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
open scoped Classical
open MeasureTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.JacquetHeckeEigenvector
open UnitaryTraceComparison SymplecticTransfer SymplecticTransfer.LB UnitaryBaseChange.ContractingHeckeOperators UnitaryBaseChange.LocalDoubleCosetMatching LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD AdelicSymplecticBasics
open AutomorphicComparison (Rp)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem t_D (μ : ι → ℤ) : (glD v ι).t μ = tG v μ := (glD v ι).φ_t (AddSubgroup.mem_top μ)
theorem HasUnipotentConjFactorisation.mono {G : Type} [Group G] {J U U' : Subgroup G} {t : G} (h : HasUnipotentConjFactorisation J U t) (hU : U ≤ U') : HasUnipotentConjFactorisation J U' t :=
  fun j hj => let ⟨a, ha, e⟩ := h j hj; ⟨a, ⟨ha.1, hU ha.2⟩, e⟩
theorem factorisation_principalCongruenceSubgroupGL {m : ℕ} (hm : 0 < m) (μ : ι → ℤ) : HasUnipotentConjFactorisation (PrincipalCongruenceSubgroupGL v ι m) (unipotentRadicalGL μ (Fv F v)) (tG v μ) := fun j hj => by
  have h := AddSubgroup.mem_top μ
  obtain ⟨u, hu, p, hp, e⟩ := (glD v ι).iwahori (μ := μ) hm (AddSubgroup.mem_top μ) (j := j) hj
  refine ⟨u, ⟨hu.2, hu.1⟩, ?_⟩
  have := (glD v ι).conj_P (ν := -μ) hm (AddSubgroup.mem_top _) hp.1 hp.2
  rw [(glD v ι).t_neg (AddSubgroup.mem_top μ), t_D, inv_inv] at this
  rw [e, inv_mul_cancel_left]
  exact this
theorem jacquet_eigenvalue_of_hecke_eigenvector (ρ : Rp (GL ι (Fv F v))) (hs : Smooth ρ.π) {m : ℕ} (hm : 0 < m) (μ : ι → ℤ) {y : ρ.Y} {c : ℂ}
    (y0 : y ≠ 0) (c0 : c ≠ 0) (hy : y ∈ fx ρ.π (PrincipalCongruenceSubgroupGL v ι m)) (hf : (dc (PrincipalCongruenceSubgroupGL v ι m) (tG v μ)).Finite)
    (h : DoubleCosetOperator₆ ρ.π (PrincipalCongruenceSubgroupGL v ι m) (tG v μ) hf y = c • y) :
    _root_.UnitaryLift.IsJacquetModuleEigenvalue ρ (unipotentRadicalGL μ (Fv F v)) (tG v μ) (c / ((dc (PrincipalCongruenceSubgroupGL v ι m) (tG v μ)).ncard : ℂ)) := by
  let D := glD v ι
  have hJ : IsCompact (D.J m : Set (GL ι (Fv F v))) := D.J_cpt m
  let x : fx ρ.π (D.J m) := ⟨y, hy⟩
  set a : ℂ := ((dc (PrincipalCongruenceSubgroupGL v ι m) (tG v μ)).ncard : ℂ) with ha
  have a0 : a ≠ 0 := Nat.cast_ne_zero.2 (ncard_pos hf).ne'
  have hμ := AddSubgroup.mem_top μ
  have ht : D.t μ = tG v μ := t_D μ
  have u1 : D.Uop hs m μ x = (c / a) • x := Subtype.ext (by
    rw [Uop_val]
    refine ej_eq_of_mem_fx_of_sub_mem_cv hs hJ (e := (c / a) • y) ((fx ρ.π (D.J m)).smul_mem _ hy) ?_
    have h1 := HL_sub_ncard_smul_mem_cv (U := PrincipalCongruenceSubgroupGL v ι m) (π := ρ.π) (t := tG v μ) (fun j hj => ⟨j, ⟨hj, hj⟩, by simp⟩) hf hy
    rw [h] at h1
    have h2 := (cv ρ.π (PrincipalCongruenceSubgroupGL v ι m)).smul_mem a⁻¹ h1
    rw [ht]
    have e : (c / a) • y - ρ.π (tG v μ) y = a⁻¹ • (c • y - a • ρ.π (tG v μ) y) := by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ a0, one_smul, div_eq_inv_mul]
    rw [e]; exact h2)
  have u2 : ∀ k : ℕ, (D.Uop hs m μ ^ k) x = (c / a) ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, u1, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hn : y ∉ cv ρ.π (unipotentRadicalGL μ (Fv F v)) := fun hc => by
    obtain ⟨J', h1, h2, h3⟩ := (D.exh hμ).cv hc
    obtain ⟨k, hk⟩ := D.shrink h2 h1 hm
    have h4 := hk (k • μ) (AddSubgroup.mem_top _) (D.gap_nsmul μ k)
    have h5 : ρ.π (D.t (k • μ)) y ∈ cv ρ.π (D.J m) := action_mem_coinvariantsKer_of_conj (fun u hu => h4 u hu) h3
    have h6 := ej_eq_zero_of_mem_cv hs hJ h5
    have h7 : ((D.Uop hs m μ ^ k) x).1 = 0 := by rw [← D.Uop_pow hs hm hμ k, Uop_val]; exact h6
    rw [u2] at h7
    have h8 : (c / a) ^ k • y = 0 := h7
    exact (smul_ne_zero (pow_ne_zero k (div_ne_zero c0 a0)) y0) h8
  have h9 := D.Uop_sub hs hm hμ hμ le_rfl x
  rw [u1, ht] at h9
  refine ⟨y, hn, ?_⟩
  have := (cv ρ.π (unipotentRadicalGL μ (Fv F v))).neg_mem (cv_mono inf_le_left h9)
  rw [neg_sub] at this
  exact this
theorem cocharElement_eq_diagonal_unif_zpow {N : ℕ} (μ : Fin N → ℤ) : tμ N v μ = dgI (fun a => unif v ^ μ a) := Units.ext rfl
theorem cocharElement_eq_torusElement {N : ℕ} (μ : Fin N → ℤ) : tμ N v μ = tG v μ := Units.ext rfl
theorem cnt_GL {N : ℕ} {μ : Fin N → ℤ} (hμ : Antitone μ) {m : ℕ} (hm : 0 < m) :
    ((dc (PrincipalCongruenceSubgroupGL v (Fin N) m) (tμ N v μ)).ncard : ℝ) * δnh v μ ^ 2 = 1 := by
  obtain ⟨c, h1, h2⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_isModulus_unipotent (v := v) μ
  rw [← h2]
  have hP := contracting_diagonalGL_of_norm_mono (diagonalConjStable_principalCongruence (v := v) (N := N) hm) (τ := fun a => unif v ^ μ a) (fun a b hab => by
    rw [norm_unif_zpow, norm_unif_zpow]
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (neg_le_neg (hμ hab)))
  rw [← cocharElement_eq_diagonal_unif_zpow] at hP
  have hU : unitriangularSubgroup (Fin N) (Fv F v) = unipotentRadicalGL (μ0 N) (Fv F v) := by
    ext g
    rw [mem_unitriangularSubgroup, mem_unipotentRadicalGL]
    exact ⟨fun h a b e => h a b (by simp only [μ0, neg_le_neg_iff, Nat.cast_le] at e; exact e),
      fun h a b e => h a b (by simp only [μ0, neg_le_neg_iff, Nat.cast_le]; exact e)⟩
  refine count (N := unitriangularSubgroup (Fin N) (Fv F v)) isClosed_unitriangularGroup (principalCongruenceSubgroupGL_open m) (principalCongruenceSubgroupGL_compact m) (fun a ha => ?_) (hU ▸ hP.nf) ?_ (UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact (principalCongruenceSubgroupGL_open m) (principalCongruenceSubgroupGL_compact m) _) h1
  · rw [hU] at ha ⊢
    exact inf_comm (unipotentRadicalGL (μ0 N) (Fv F v)) _ ▸ hP.n a (inf_comm (PrincipalCongruenceSubgroupGL v (Fin N) m) _ ▸ ha)
  · rw [cocharElement_eq_torusElement, hU]
    refine (factorisation_principalCongruenceSubgroupGL hm μ).mono fun g hg => mem_unipotentRadicalGL.2 fun a b e => mem_unipotentRadicalGL.1 hg a b (hμ ?_)
    simp only [μ0, neg_le_neg_iff, Nat.cast_le] at e
    exact e
end UnitaryBaseChange.JacquetHeckeEigenvector
