import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.LocalConverse
section
open NumberField IsDedekindDomain Filter MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (Rp GLv)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
def JacquetExponentsSatisfy {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F} (P : ℝ → Prop) (ρ : Rp (GLv (Fin n) v)) : Prop :=
  ∃ ϖ, RamanujanSelberg.Unif v ϖ ∧ ∀ i, 0 < i → i < n → ∀ (y : ρ.Y) (c : ℂ),
    y ∉ RamanujanSelberg.JacquetModuleKernel ρ i → ρ.π (RamanujanSelberg.blockScalarDiagonal i ϖ) y - c • y ∈ RamanujanSelberg.JacquetModuleKernel ρ i → P (‖c‖ * √(RamanujanSelberg.q v) ^ (i * (n - i)))
def L2c {k : Type} [Field k] [TopologicalSpace k] {n : ℕ} (c : GL (Fin n) k → ℂ) : Prop :=
  letI : MeasurableSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := borel _
  ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure → MemLp (fun x => c x.1) 2 ν
structure FormModel {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] (σ : k ≃+* F) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k)
    (f : RamanujanSelberg.Form F) (π : UC k) : Prop where
  rk : π.1.1 = f.n
  sat : ∀ v a, RamanujanSelberg.Sat v f.φ a → (π.1.2.loc (pl v)).Sph ∧ AutomorphicTensorProduct.sat (π.1.2.loc (pl v)) = a
  inf : ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → π.1.2.inf (τ.comp (σ : k →+* F)) = l
  jp : ∀ P v, JacquetExponentsSatisfy₂ P v f.φ → JacquetExponentsSatisfy P (π.1.2.loc (pl v))
  tmp : TotallyRealAndCMFunctoriality.Tempered π → f.Tempered
def Model : Prop := ForallTotallyRealOrCM fun F _ _ => ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), IsTotallyRealOrCM₂ k ∧
  (IsTotallyReal F → IsTotallyReal k) ∧ (∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v) ∧ ∀ f : RamanujanSelberg.Form F, ∃ π : UC k, FormModel σ pl f π
def JacquetCasselmanTemperednessCriterion : Prop := AllK fun k _ => ∀ (π : UC k) (v : RamanujanSelberg.Pl k), JacquetExponentsSatisfy (· ≤ 1) (π.1.2.loc v) →
  SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ∧ Cong (1 / 2) (exF v (ofUnitaryCusp π))
def StrictJacquetExponentCongruence : Prop := AllK fun k _ => ∀ (π : UC k) (v : RamanujanSelberg.Pl k), JacquetExponentsSatisfy (· < 1) (π.1.2.loc v) → Cong 1 (exF v (ofUnitaryCusp π))
end CyclicBaseChange
end
end
section
open NumberField Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace CasselmanCriterion
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open RamanujanSelberg SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents RamanujanSelberg.TemperedCasselmanBound₂
variable {K : Type} [Field K] [NumberField K] {n i : ℕ} {v : RamanujanSelberg.Pl K} {ρ : Rp (GLv (Fin n) v)}
theorem fix_pow {a : GLv (Fin n) v} {y : ρ.Y} (h : ρ.π a y = y) (m : ℕ) : ρ.π (a ^ m) y = y := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, map_mul, Module.End.mul_apply, h, ih]
theorem tr {P : ℝ → Prop} (g : ρ.Good) (h : JacquetExponentsSatisfy P ρ) (i0 : 0 < i) (hi : i < n) {ϖ'} (hϖ' : RamanujanSelberg.Unif v ϖ') {y : ρ.Y} {c : ℂ}
    (hy : y ∉ JacquetModuleKernel ρ i) (he : ρ.π (blockScalarDiagonal i ϖ') y - c • y ∈ JacquetModuleKernel ρ i) : P (‖c‖ * √(RamanujanSelberg.q v) ^ (i * (n - i))) := by
  obtain ⟨ϖ, hϖ, h⟩ := h
  obtain ⟨N1, N10, h1⟩ := pow_fix g.1 (blockScalarDiagonal_uniformizerRatio_mem_integralGL (i := i) hϖ) y
  obtain ⟨N2, N20, h2⟩ := pow_fix g.1 (blockScalarDiagonal_uniformizerRatio_mem_integralGL (i := i) hϖ') y
  have N0 : 0 < N1 * N2 := Nat.mul_pos N10 N20
  have f1 : ρ.π (blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ (N1 * N2)) y = y := by rw [pow_mul]; exact fix_pow h1 N2
  have f2 : ρ.π (blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ') ^ (N1 * N2)) y = y := by rw [mul_comm N1, pow_mul]; exact fix_pow h2 N1
  generalize N1 * N2 = N at N0 f1 f2
  have e : ρ.π (blockScalarDiagonal i ϖ ^ N) y = ρ.π (blockScalarDiagonal i ϖ' ^ N) y := by
    rw [blockScalarDiagonal_pow_eq_mul (ϖ := ϖ), blockScalarDiagonal_pow_eq_mul (ϖ := ϖ'), map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, f1, f2]
  have hW := jacquetModuleKernel_eq_coinvariantKernel (ρ := ρ) (i := i) one_pos
  set W := JacquetModuleKernel ρ i with hWd
  have st' : ∀ w ∈ W, ρ.π (blockScalarDiagonal i ϖ') w ∈ W := fun w => by
    rw [hW]
    exact action_mem_coinvariantsKer_of_conj fun a => par_norm (show _ ∈ weightLeviGL v (mu n i 1) from
      mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ (fun e' => e (by rw [e']))).1
  have p : ∀ m : ℕ, ρ.π (blockScalarDiagonal i ϖ' ^ m) y - c ^ m • y ∈ W := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (st' _ ih) (W.smul_mem (c ^ m) he) using 1
      rw [pow_succ', map_mul]; simp [smul_sub, smul_smul, pow_succ]
  have p1 := p N
  rw [← e] at p1
  obtain ⟨d, a, w, b, b'⟩ := UnitaryJacquetExponent.fac (ρ.π (blockScalarDiagonal i ϖ)) W hy (X ^ N - C (c ^ N)).roots (by
    rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_X_pow_sub_C _ N0.ne'), map_sub, aeval_C, aeval_X_pow, ← map_pow]
    exact p1)
  have := congrArg norm (show d ^ N = c ^ N by simpa [sub_eq_zero] using (mem_roots'.1 a).2)
  rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) N0.ne'] at this
  exact this ▸ h i i0 hi w d b b'
theorem jb (g : ρ.Good) (h : JacquetExponentsSatisfy (· ≤ 1) ρ) : CasselmanExponentBound₂ ρ := fun i i0 hi ϖ hϖ y c hy he => tr g h i0 hi hϖ hy he
theorem weak (h : JacquetExponentsSatisfy (· < 1) ρ) : JacquetExponentsSatisfy (· ≤ 1) ρ := by
  obtain ⟨ϖ, a, b⟩ := h
  exact ⟨ϖ, a, fun i i0 hi y c hy he => (b i i0 hi y c hy he).le⟩
theorem eig (g : ρ.Good) (h : JacquetExponentsSatisfy (· < 1) ρ) (i0 : 0 < i) (hi : i < n) {z} (hz : z ≠ 0)
    (e : HasInvariantEigenfunctional ρ.π (SymplecticTransfer.unipotentRadicalGL (mu n i 1) (Fv K v)) (tG v (mu n i 1)) z) : ‖z‖ * √(RamanujanSelberg.q v) ^ (i * (n - i)) < 1 := by
  obtain ⟨y, hy, he⟩ := UnitaryJacquetExponent.vec g hz e
  have t : (blockScalarDiagonal i (SymplecticTransfer.unif v) : GLv (Fin n) v) = tG v (mu n i 1) := Units.ext (by
    simp only [uniformizerTorus_val, blockScalarDiagonal]
    congr; ext a; simp only [mu]; split_ifs <;> simp)
  have := jacquetModuleKernel_eq_coinvariantKernel (ρ := ρ) (i := i) one_pos
  exact tr g h i0 hi UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif (this ▸ hy) (by rw [t, this]; exact he)
theorem two {β : SymplecticTransfer.Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} (g : ρ.Good) (h : JacquetExponentsSatisfy (· < 1) ρ) (E : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β σ 0) ρ)
    {e : Fin β.r → ℝ} (c : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (z0 : ∀ j, e j = 0) (r : 1 < β.r) : False := by
  obtain ⟨i, le, hi⟩ : ∃ i ≤ n, ∀ a : Fin n, (β.blk a).val < 1 ↔ a.val < i :=
    ⟨_, by simpa using Finset.card_le_univ (α := Fin n) _, fun a => (Fin.lt_card_filter_univ_iff_apply_of_imp
      (fun a => (β.blk a).val < 1) fun a b l m => lt_of_le_of_lt (β.mono l) m).symm⟩
  have i0 : 0 < i := by
    obtain ⟨a, ha⟩ := β.surj ⟨0, by omega⟩
    have := (hi a).1 (by simp [ha])
    omega
  have lt : i < n := by
    obtain ⟨a, ha⟩ := β.surj ⟨1, r⟩
    have := (hi a).not.1 (by simp [ha])
    have := a.2
    omega
  have rf : ∀ a b, mu n i 1 a < mu n i 1 b → AutomorphicRepresentationsGL.Red.mu β a < AutomorphicRepresentationsGL.Red.mu β b := fun a b => by
    have := hi a; have := hi b; simp only [mu, AutomorphicRepresentationsGL.Red.mu]; split_ifs <;> omega
  have hx : ∀ a b, β.blk a = β.blk b → mu n i 1 a = mu n i 1 b := fun a b e => by
    have h1 := hi a; have h2 := hi b; rw [e] at h1; simp only [mu, ← h1, ← h2]
  obtain ⟨Q, q0, hq⟩ := (AutomorphicRepresentationsGL.Lc.emb_fr g).1 E
  obtain ⟨z, a, d⟩ := exists_QE_norm_eq_of_radGL_le (κ := mu n i 1) (x := mu n i 1) q0 hq c hx
    fun u hu => SymplecticTransfer.mem_unipotentRadicalGL.2 fun a b e => SymplecticTransfer.mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e)
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have := eig g h i0 lt (norm_pos_iff.1 (d ▸ Real.rpow_pos_of_pos q0 _)) a
  rw [d, modulusExponent_eq_of_refines rf (fun _ _ => id), s_mu le, show RamanujanSelberg.q v = SymplecticTransfer.qv v from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul q0.le, ← Real.rpow_add q0, ← Real.rpow_zero (SymplecticTransfer.qv v), Real.rpow_lt_rpow_left_iff (SymplecticTransfer.one_lt_residueCard₇ v)] at this
  generalize i * (n - i) = j at this
  simp [mu, z0] at this
  linarith
open LocalHarmonicAnalysis.LinkedSegments LocalHarmonicAnalysis.GeometricLemma in
theorem card {x : WeilDeligneTheory.Pt} {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (h : JacquetExponentsSatisfy (· < 1) ρ) (u : AutomorphicTensorProduct.Ex (cl ρ) 0) {M}
    (s : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (cl ρ) M) : Multiset.card M ≤ 1 := by
  have hb := jb g (weak h)
  have p : 0 < dm (cl ρ) := by rw [dm_class_eq_card g]; simpa
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨l, rfl, so⟩ := AutomorphicTensorProduct.sorted M
  have el := s.el.1
  obtain ⟨β, σ, d⟩ := exists_dat el.dim.2 (n := n) (by rw [← el.dim.1, dm_class_eq_card g]; simp)
  obtain ⟨a, rfl, ha⟩ := d.fn
  have e : ∀ i, nx (cl (σ i)) = nx (a i).1 := fun i => by rw [ha, AutomorphicTensorProduct.nx_qs_eq_nx_fst (s.cu _ (List.mem_ofFn.2 ⟨i, rfl⟩))]
  have E := el.any g d
  have c : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * nx (cl (σ i))) := fun i => have := AutomorphicRepresentationsGL.Lc.ne_B β i; CE_card_mul_nx_cl (d.1 i)
  have z := SegmentExponentVanishing.zero g hb E (e := fun i => nx (cl (σ i))) (fun i j l => by
      simp only [e]; exact l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => List.pairwise_ofFn.1 so l)
    c (by simpa [u.nx p] using CE_card_mul_nx_cl g)
  by_contra hc
  exact two g h E c z (by simpa using hc)
end CasselmanCriterion
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelJacquetExponents
open RamanujanSelberg RamanujanSelberg.LocalConverseAbstract
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
theorem tail {X : Type} [MeasurableSpace X] (ν : Measure X) (g : X → ℝ≥0∞) (I : ∫⁻ x, g x ∂ν ≠ ⊤) {T : X → ℝ}
    (hT : Measurable T) :
    Tendsto (fun r : ℕ => ∫⁻ x, ({x | (r : ℝ) ≤ T x} : Set X).indicator g x ∂ν) atTop (𝓝 0) := by
  have ms : ∀ r : ℕ, MeasurableSet {x | (r : ℝ) ≤ T x} := fun r => measurableSet_le measurable_const hT
  have e : ∀ r : ℕ, ∫⁻ x, ({x | (r : ℝ) ≤ T x} : Set X).indicator g x ∂ν = ν.withDensity g {x | (r : ℝ) ≤ T x} := fun r => by
    rw [lintegral_indicator (ms r), withDensity_apply _ (ms r)]
  simp only [e]
  have em : ⋂ r : ℕ, {x | (r : ℝ) ≤ T x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨r, hr⟩ := exists_nat_gt (T x)
    exact absurd (Set.mem_iInter.1 hx r) (not_le.2 hr)
  have := tendsto_measure_iInter_atTop (μ := ν.withDensity g) (s := fun r : ℕ => {x | (r : ℝ) ≤ T x})
    (fun r => (ms r).nullMeasurableSet) (fun a b h x (hx : (b : ℝ) ≤ T x) => show (a : ℝ) ≤ T x from le_trans (by exact_mod_cast h) hx)
    ⟨0, by rw [withDensity_apply _ (ms 0)]; exact ne_top_of_le_ne_top I (setLIntegral_le_lintegral _ _)⟩
  rwa [em, measure_empty] at this
variable {K : Type} [Field K] [NumberField K] {n i m : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ}
theorem ent (hm : 0 < m) {k : GLv (Fin n) v} (hk : k ∈ (glD v (Fin n)).J m) (a b : Fin n) : ‖k.val a b‖ ≤ 2 := by
  have h : SymplecticTransfer.Cong v m k.val := ((glD v (Fin n)).mem_J hm).1 hk
  have h1 : ‖(k.val - 1) a b‖ ≤ 1 := (h a b).trans (pow_le_one₀ (by have := SymplecticTransfer.residueCard_pos₃ v; positivity)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ v).le))
  have h2 : ‖(1 : Matrix (Fin n) (Fin n) (Fv K v)) a b‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have e : k.val a b = (k.val - 1) a b + (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b := by simp
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)
def sz (x : GLv (Fin n) v) : ℝ := 4 * ∑ d, ∑ c, ‖x.val c d‖
theorem big (hm : 0 < m) {k k' t : GLv (Fin n) v} (hk : k ∈ (glD v (Fin n)).J m) (hk' : k' ∈ (glD v (Fin n)).J m) (b : Fin n) :
    ‖t.val b b‖ ≤ sz (k * t * k') := by
  set x := k * t * k'
  have e : t = k⁻¹ * x * k'⁻¹ := by simp [x, mul_assoc]
  have e' : t.val b b = ∑ d, (∑ c, (k⁻¹).val b c * x.val c d) * (k'⁻¹).val d b := by
    rw [e]; simp only [Units.val_mul, Matrix.mul_apply]
  have i1 := fun c => ent hm (inv_mem hk) b c
  have i2 := fun d => ent hm (inv_mem hk') d b
  rw [e', sz, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  have s : ‖∑ c, (k⁻¹).val b c * x.val c d‖ ≤ 2 * ∑ c, ‖x.val c d‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (i1 c) (norm_nonneg _)
  calc _ ≤ (2 * ∑ c, ‖x.val c d‖) * 2 := mul_le_mul s (i2 d) (norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem qv_pow_le_norm_tG_diag (hi : i < n) (j : ℕ) : SymplecticTransfer.qv v ^ (i * j) ≤ ‖(tG v (nu n i j)).val ⟨i, hi⟩ ⟨i, hi⟩‖ := by
  simp only [uniformizerTorus_val, diagonal_apply_eq, SymplecticTransfer.norm_unif_zpow, nu, TemperedCasselmanBound₂.mu, Pi.add_apply, if_neg (lt_irrefl i),
    zero_add, neg_neg]
  exact le_of_eq (by rw [← Nat.cast_mul, zpow_natCast])
end RamanujanModelJacquetExponents
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelJacquetExponents
open RamanujanSelberg RamanujanSelberg.LocalConverseAbstract
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ}
theorem js (g : ρ.Good) (ad : SymplecticTransfer.Admis ρ.π) (hB : IsInvariantInnerProduct₂ ρ B) (h : ∀ y y', L2c fun h => B (ρ.π h y) y') : JacquetExponentsSatisfy (· < 1) ρ := by
  have hϖ : Unif v (SymplecticTransfer.unif v) := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif
  refine ⟨SymplecticTransfer.unif v, hϖ, fun i i0 hi y c hy he => ?_⟩
  set ϖ := SymplecticTransfer.unif v
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨N, N0, hN⟩ := TemperedCasselmanBound₂.pow_fix g.1 (TemperedCasselmanBound₂.blockScalarDiagonal_uniformizerRatio_mem_integralGL (i := i) hϖ) y
  rw [TemperedCasselmanBound₂.jacquetModuleKernel_eq_coinvariantKernel Nat.one_pos] at hy he
  set W := cv ρ.π (SymplecticTransfer.unipotentRadicalGL (TemperedCasselmanBound₂.mu n i 1) (Fv K v))
  set D := glD v (Fin n)
  have st' : ∀ w ∈ W, ρ.π (blockScalarDiagonal i ϖ) w ∈ W := fun w => action_mem_coinvariantsKer_of_conj fun a => par_norm (show _ ∈ weightLeviGL v (TemperedCasselmanBound₂.mu n i 1) from
    mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ (fun e' => e (by rw [e']))).1
  have p : ∀ m : ℕ, ρ.π (blockScalarDiagonal i ϖ ^ m) y - c ^ m • y ∈ W := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (st' _ ih) (W.smul_mem (c ^ m) he) using 1
      rw [pow_succ', map_mul]; simp [smul_sub, smul_smul, pow_succ]
  have hN' : ∀ k : ℕ, ρ.π ((blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ N) ^ k) y = y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pi_mul, hN, ih]
  have y0 : y ≠ 0 := fun e => hy (e ▸ zero_mem _)
  have p2 : ∀ j : ℕ, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ρ.π (tG v (nu n i (N * j))) y - (ω * c ^ (n * (N * j))) • y ∈ W := fun j => by
    obtain ⟨ω, hω⟩ := D.cen_scalar g.1 g.2 (fun _ => -(i * (N * j : ℕ) : ℤ)) trivial fun _ _ _ => rfl
    rw [show D.t _ = tG v _ from D.φ_t trivial] at hω
    refine ⟨ω, ?_, ?_⟩
    · have e := congrArg norm (hB.1 (tG v fun _ => -(i * (N * j : ℕ) : ℤ)) y y)
      have b0 : ‖B y y‖ ≠ 0 := norm_ne_zero_iff.2 fun e => by simpa [e] using hB.2.2 y y0
      rw [hω] at e
      simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smulₛₗ, smul_eq_mul, norm_mul, RCLike.norm_conj,
        ← mul_assoc, mul_eq_right₀ b0, RingHom.id_apply] at e
      exact (mul_self_eq_one_iff.1 e).resolve_right (by linarith [norm_nonneg ω])
    · have := p (n * (N * j))
      rw [TemperedCasselmanBound₂.blockScalarDiagonal_pow_eq_mul, pi_mul, show blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ (n * (N * j)) = (blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ N) ^ (n * j) by
        rw [← pow_mul, mul_left_comm], hN'] at this
      rw [nu, tG_map_add, pi_mul, hω]
      simpa [smul_sub, smul_smul] using W.smul_mem ω this
  obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence ad.1 y
  have := (D.adm_iff.1 ad).2 m hm
  obtain ⟨l, l0, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  replace hl : ∀ w ∈ W, l w = 0 := fun w hw => by simpa [hl] using Submodule.mem_map_of_mem (f := l) hw
  obtain ⟨y', hy', hl'⟩ := riesz B hB.2.2 (fx ρ.π (D.J m)) l
  have := D.tg
  letI : MeasurableSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := borel _
  haveI : BorelSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := ⟨rfl⟩
  have : LocallyCompactSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker :=
    CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact.locallyCompactSpace_of_mem_nhds_of_group (x := 1)
      ((SymplecticTransfer.integralGLSubgroup_open.preimage continuous_subtype_val).mem_nhds (one_mem (SymplecticTransfer.IntegralGLSubgroup v (Fin n))))
  let J := (D.J m).subgroupOf (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker
  have hJ : IsOpen (J : Set (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker) := (D.J_open m).preimage continuous_subtype_val
  let ν : Measure (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := Measure.haar
  have J0 : ν J ≠ 0 := (hJ.measure_pos ν ⟨1, one_mem J⟩).ne'
  have J1 : ν J ≠ ⊤ := ne_top_of_le_ne_top CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact.measure_lt_top.ne (measure_mono fun x hx => by exact D.J_le m hx)
  have q0 : 0 < q v := SymplecticTransfer.residueCard_pos₃ v
  have I := MemLp.eLpNorm_lt_top (h y y' ν inferInstance)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp)
    (MemLp.aestronglyMeasurable (h y y' ν inferInstance)), ENNReal.toReal_ofNat] at I
  let gg : (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker → ℝ≥0∞ := fun x => ‖B (ρ.π x.1 y) y'‖ₑ ^ (2 : ℝ)
  let T : (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker → ℝ := fun x => sz x.1
  have cT : Continuous T := continuous_const.mul (continuous_finset_sum _ fun d _ => continuous_finset_sum _ fun c _ =>
    ((SymplecticTransfer.gl_entry_cont c d).comp continuous_subtype_val).norm)
  have tl := tail ν gg I.ne cT.measurable
  let Lr : ℝ := ‖l y‖ ^ 2 * (ν J).toReal
  have L0 : 0 < Lr := mul_pos (pow_pos (norm_pos_iff.2 l0) _) (ENNReal.toReal_pos J0 J1)
  have st : ‖c‖ ^ 2 * q v ^ (i * (n - i)) < 1 := by
    by_contra hc
    obtain ⟨r, hr⟩ := (tl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 L0))).exists
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r : ℝ) (SymplecticTransfer.one_lt_residueCard₇ v)
    obtain ⟨ι, _, x, x1, x2, x3⟩ := fam (v := v) hm hi.le (N * j)
    obtain ⟨z, hz, z1, z2⟩ := key (i := i) ad.1 hm hB hx (N * j)
    obtain ⟨ω, w1, w2⟩ := p2 j
    have lz : l z = ω * c ^ (n * (N * j)) * l y := by simpa [sub_eq_zero] using hl _ (add_mem z1 w2)
    have jl : j ≤ i * (N * j) := by nlinarith [Nat.mul_le_mul i0 (Nat.mul_le_mul N0 (le_refl j))]
    have M := meas ν hJ x x3 (g := ({x | (r : ℝ) ≤ T x} : Set _).indicator gg) (e := ‖l z‖ₑ ^ (2 : ℝ)) fun a k hk => by
      obtain ⟨k', a1, a2⟩ := x2 a
      have mem : x a * k ∈ ({x | (r : ℝ) ≤ T x} : Set _) := by
        show (r : ℝ) ≤ sz ((x a).1 * k.1)
        rw [a2]
        have b1 := big (t := tG v (nu n i (N * j))) hm a1 hk ⟨i, hi⟩
        have b2 := qv_pow_le_norm_tG_diag (v := v) hi (N * j)
        have b3 := pow_le_pow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le jl
        linarith
      rw [Set.indicator_of_mem mem]
      show _ ≤ ‖B (ρ.π ((x a).1 * k.1) y) y'‖ₑ ^ (2 : ℝ)
      rw [pi_mul, hx _ hk, a2, z2 _ hy' _ a1, hl' z hz]
    have M' := ENNReal.toReal_mono (ne_top_of_lt hr) M
    have hr' := ENNReal.toReal_lt_of_lt_ofReal hr
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, ENNReal.toReal_natCast, x1, lz, norm_mul, norm_mul,
      w1, one_mul, norm_pow, Real.rpow_two] at M'
    have e0 : (q v ^ (i * (n - i))) ^ (n * (N * j)) * ((‖c‖ ^ (n * (N * j)) * ‖l y‖) ^ 2 * (ν J).toReal) =
        (‖c‖ ^ 2 * q v ^ (i * (n - i))) ^ (n * (N * j)) * Lr := by
      simp only [Lr]; ring
    rw [e0] at M'
    have : 1 ≤ (‖c‖ ^ 2 * q v ^ (i * (n - i))) ^ (n * (N * j)) := one_le_pow₀ (not_lt.1 hc)
    nlinarith
  have s2 : (‖c‖ * √(q v) ^ (i * (n - i))) ^ 2 < 1 := by
    rwa [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt q0.le]
  exact (sq_lt_one_iff₀ (by positivity)).1 s2
end RamanujanModelJacquetExponents
end CyclicBaseChange
end
end
