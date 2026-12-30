import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.TemperedCasselmanBound₂
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents
variable {K : Type} [Field K] [NumberField K] {n i N : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)}
def mu (n i N : ℕ) (a : Fin n) : ℤ := if a.val < i then N else 0
theorem jacquetModuleKernel_eq_coinvariantKernel (hN : 0 < N) : JacquetModuleKernel ρ i = cv ρ.π (SymplecticTransfer.unipotentRadicalGL (mu n i N) (Fv K v)) := by
  have k : ∀ a b : Fin n, mu n i N a ≤ mu n i N b ↔ ¬ (a.val < i ∧ i ≤ b.val) := fun a b => by
    simp only [mu]; split_ifs <;> omega
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨u, y, rfl⟩
    exact ⟨_, SymplecticTransfer.mem_unipotentRadicalGL.2 fun a b h => by simp [uni, blk, dif_neg ((k a b).1 h)], y, rfl⟩
  · rintro ⟨u, hu, y, rfl⟩
    refine ⟨fun p => u.val p.1.1 p.1.2, y, ?_⟩
    congr 3
    refine Units.ext (Matrix.ext fun a b => ?_)
    by_cases h : a.val < i ∧ i ≤ b.val
    · have : a ≠ b := by rintro rfl; omega
      simp [uni, blk, h, one_apply_ne this]
    · rw [SymplecticTransfer.mem_unipotentRadicalGL.1 hu a b ((k a b).2 h)]; simp only [uni, blk, Matrix.add_apply, of_apply, dif_neg h, add_zero]
theorem s_mu (hi : i ≤ n) : S (mu n i N) (mu n i N) = N * (i * (n - i) : ℕ) := by
  have e : ∀ a b : Fin n, (if mu n i N b < mu n i N a then mu n i N a - mu n i N b else 0) =
      N * ((if a.val < i then 1 else 0) * (1 - if b.val < i then 1 else 0)) := fun a b => by
    simp only [mu]; split_ifs <;> simp <;> omega
  have c : ∑ a : Fin n, (if a.val < i then (1 : ℤ) else 0) = i := by
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hi]
  simp only [S, e, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, c]
  simp [Nat.cast_sub hi]
theorem pow_fix (hs : SymplecticTransfer.Smooth ρ.π) {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (y : ρ.Y) : ∃ N, 0 < N ∧ ρ.π (k ^ N) y = y := by
  let H : Subgroup (GLv (Fin n) v) :=
    { carrier := {h | ρ.π h y = y}
      mul_mem' := fun {a b} ha hb => by simp_all
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        have : ρ.π a⁻¹ (ρ.π a y) = y := by rw [← Module.End.mul_apply, ← map_mul]; simp
        rwa [show ρ.π a y = y from ha] at this }
  have : CompactSpace (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 SymplecticTransfer.integralGLSubgroup_compact
  have := (H.subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin n))).quotient_finite_of_isOpen ((hs y).preimage continuous_subtype_val)
  obtain ⟨N, a, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := H.subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin n)))
    Subgroup.index_ne_zero_of_finite ⟨k, hk⟩
  exact ⟨N, a, b⟩
theorem blockScalarDiagonal_uniformizerRatio_mem_integralGL {ϖ} (h : Unif v ϖ) : (blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) : GLv (Fin n) v) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  have hu := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif (w := v)
  have : (blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) : GLv (Fin n) v) = SymplecticTransfer.dg fun a => if a.val < i then (SymplecticTransfer.unif v)⁻¹ * ϖ else 1 :=
    Units.ext (by simp only [blockScalarDiagonal, SymplecticTransfer.dg]; congr; ext a; split_ifs <;> simp)
  rw [this, SymplecticTransfer.diagonal_mem_integralGL_iff]
  intro a
  split_ifs
  · refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 ?_) (Valued.toNormedField.one_le_norm_iff.2 ?_) <;>
      simp [hu, show Valued.v ϖ.val = _ from h]
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  · simp
theorem blockScalarDiagonal_pow_eq_mul (ϖ : (Fv K v)ˣ) : (blockScalarDiagonal i ϖ : GLv (Fin n) v) ^ N = tG v (mu n i N) * blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ N :=
  Units.ext (by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, blockScalarDiagonal, uniformizerTorus_val, diagonal_pow, diagonal_mul_diagonal]
    congr; ext a; simp only [mu, Pi.pow_apply]; split_ifs <;> simp [mul_pow])
theorem casselmanExponentBound_of_tempered (g : ρ.Good) (h : LocalHarmonicAnalysis.WhittakerTypeLFactors.SatisfiesTemperedBound ρ 0) : CasselmanExponentBound₂ ρ := fun i i0 hi ϖ hϖ y c hy he => by
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨N, N0, hN⟩ := pow_fix g.1 (blockScalarDiagonal_uniformizerRatio_mem_integralGL (i := i) hϖ) y
  rw [jacquetModuleKernel_eq_coinvariantKernel N0] at hy he
  set μ := mu n i N
  set W := cv ρ.π (SymplecticTransfer.unipotentRadicalGL μ (Fv K v))
  have st : ∀ ν, ∀ w ∈ W, ρ.π (tG v ν) w ∈ W := fun ν w => action_mem_coinvariantsKer_of_conj fun a => par_norm (tG_mem_levGL (ν := μ)).1
  have st' : ∀ w ∈ W, ρ.π (blockScalarDiagonal i ϖ) w ∈ W := fun w => action_mem_coinvariantsKer_of_conj fun a => par_norm (show _ ∈ weightLeviGL v μ from
    mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ (fun e' => e (by rw [e']))).1
  have p : ∀ m : ℕ, ρ.π (blockScalarDiagonal i ϖ ^ m) y - c ^ m • y ∈ W := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (st' _ ih) (W.smul_mem (c ^ m) he) using 1
      rw [pow_succ', map_mul]; simp [smul_sub, smul_smul, pow_succ]
  have p1 := p N
  rw [blockScalarDiagonal_pow_eq_mul, map_mul, Module.End.mul_apply, hN] at p1
  have ex : Ex ρ.π (SymplecticTransfer.unipotentRadicalGL μ _) (tG v μ) (c ^ N) := fun r hr => by
    have := aeval_eig (A := ρ.π (tG v μ)) (T := W.mkQ) (z := c ^ N) (C := W.comap (ρ.π (tG v μ) - c ^ N • 1))
      (fun w hw => by simpa using st μ _ hw) (fun w hw => (Submodule.Quotient.eq W).2 (show ρ.π (tG v μ) w - c ^ N • w ∈ W by simpa using hw)) r y (by simpa using p1)
    rw [show W.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 (hr y)] at this
    exact (smul_eq_zero.1 this.symm).resolve_right fun e => hy ((Submodule.Quotient.mk_eq_zero _).1 e)
  have et : (glD v (Fin n)).t μ = tG v μ := (glD v _).φ_t trivial
  have qe : HasInvariantEigenfunctional ρ.π (SymplecticTransfer.unipotentRadicalGL μ _) (tG v μ) (c ^ N) := et ▸ Ex.qe (glD v (Fin n)) g.1 g.2 (μ := μ) (x := μ) trivial trivial
    (fun a b e => e.2) (et ▸ ex)
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have e1 := Real.rpow_logb q0 q1.ne' (norm_pos_iff.2 (pow_ne_zero N c0))
  have := h μ (-Real.logb (SymplecticTransfer.qv v) ‖c ^ N‖ - S μ μ / 2) ⟨_, qe, by rw [← e1]; congr 1; rw [e1]; ring⟩
  rw [s_mu hi.le] at this
  refine (pow_le_one_iff_of_nonneg (by positivity) N0.ne').1 ?_
  rw [mul_pow, ← norm_pow, ← e1, show q v = SymplecticTransfer.qv v from rfl, Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul q0.le,
    ← Real.rpow_add q0]
  refine Real.rpow_le_one_of_one_le_of_nonpos q1.le ?_
  generalize i * (n - i) = j at *
  push_cast at *
  linarith
end RamanujanSelberg.TemperedCasselmanBound₂
end
end
section
open NumberField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl Cu)
open LocalHarmonicAnalysis.GeometricLemma
theorem TemperedCasselmanBound₂.tmp {x : WeilDeligneTheory.Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) {M} (h : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (cl ρ) M)
    (hM : ∀ p ∈ M, AutomorphicTensorProduct.Ex p.1 0) : LocalHarmonicAnalysis.WhittakerTypeLFactors.SatisfiesTemperedBound ρ 0 := by
  obtain ⟨m, ρ', β, π, Δ, g', e, s, -, ⟨T, hT⟩, rfl⟩ := h
  obtain rfl : m = n := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g'] using congrArg LocalHarmonicAnalysis.LinkedSegments.dm e
  have gi := fun i => AutomorphicRepresentationsGL.Lt.good_fin (s i).2.1
  refine (twistedTempered_of_homogeneous (M := List.ofFn fun i => cl (π i)) (fun z => ?_) (fun a ha => ?_) ⟨m, ρ', β, π, g', e, ⟨gi, rfl⟩,
    (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)).2 ⟨T.symm.toLinearMap, fun g y _ => T.injective ?_, T.symm.injective⟩⟩).2.1
  · have := (β.blk ⟨0, n0⟩).pos
    have := congrArg List.length z
    simp at this; omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    have sg : IsSegmentClassOf (cl (π i)) (cl (Δ i).σ) (Δ i).k := ⟨_, _, _, _, s i, LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (gi i), rfl⟩
    exact ⟨⟨_, _, sg⟩, sg.nx.trans (AutomorphicTensorProduct.Ex.nx sg.cu.pos (hM (cl (Δ i).σ, (Δ i).k) (Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)))⟩
  · have := hT g (T.symm y)
    rw [T.apply_symm_apply] at this
    exact (T.apply_symm_apply _).trans this.symm
theorem TemperedCasselmanBound₂.jacquetTemperedCasselmanBound_of_supercuspidalCorrespondence (s : TotallyRealFunctoriality.SmallExponentRigidity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : JacquetTemperedCasselmanBound := fun k _ π v h => by
  obtain ⟨M, a, b⟩ := ((s S).2 k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2).2.1.2 h
  have g := (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1
  exact TemperedCasselmanBound₂.casselmanExponentBound_of_tempered g (TemperedCasselmanBound₂.tmp (x := WeilDeligneTheory.ptV k v) π.2.1 g a b)
end RamanujanSelberg
end
end
