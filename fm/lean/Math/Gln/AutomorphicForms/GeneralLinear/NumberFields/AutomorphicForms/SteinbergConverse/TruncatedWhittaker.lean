import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Main.Top
namespace QuadraticExpSeries
section
variable {R : Type} [CommRing R] {n m : ℕ}
lemma scalarMatrix_val_eq_smul_one₂ (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • 1 := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
lemma scalarMatrix_map_mul₃ (a b : Rˣ) : (blockScalarDiagonal n (a * b) : GL (Fin n) R) = blockScalarDiagonal n a * blockScalarDiagonal n b := by
  ext1; simp [scalarMatrix_val_eq_smul_one₂, smul_smul, mul_comm]
lemma scalarMatrix_one₃ : (blockScalarDiagonal n 1 : GL (Fin n) R) = 1 := by ext1; simp [scalarMatrix_val_eq_smul_one₂]
lemma scalarMatrix_mul_comm₇ (z : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n z * g = g * blockScalarDiagonal n z := Units.ext (by simp [scalarMatrix_val_eq_smul_one₂])
lemma map_scalarMatrix₂ {R' : Type} [CommRing R'] (f : R →+* R') (z : Rˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal n z : GL (Fin n) R) = blockScalarDiagonal n (Units.map f.toMonoidHom z) := by
  ext a b; simp [scalarMatrix_val_eq_smul_one₂, one_apply, apply_ite f]
lemma partialMirabolic_blockEmbedding (h : n < m) (x : GL (Fin n) R) : IsUnipotentFromRow (m - 1) (up h.le x) :=
  Proofs₂.LastRowFamilies.mirabolicChain_mono ((((reductionTheory_matrix_holds R m).up n h.le x).2.1 n le_rfl).2 ((reductionTheory_matrix_holds R n).z0 x).2.2.2.2.1) (by omega)
end
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
lemma continuous_adelic_scalarMatrix : Continuous (blockScalarDiagonal n : (Ad k)ˣ → G k n) := Units.continuous_iff.2 ⟨by simp only [Function.comp_def, scalarMatrix_val_eq_smul_one₂]; fun_prop, by
  have : ∀ z : (Ad k)ˣ, (blockScalarDiagonal n z : G k n)⁻¹.val = (z⁻¹).val • 1 := fun z => scalarMatrix_val_eq_smul_one₂ z⁻¹
  simp only [this]; exact Units.continuous_coe_inv.smul continuous_const⟩
lemma logNormDet_mul₂ (g h : G k m) : lnd (g * h) = lnd g + lnd h := Proofs₂.BandIdentityComparison.logDet_mul_eq_add₂ adelic_analysis_logarithm_statement g h
lemma continuous_logNormDet₂ : Continuous (lnd : G k m → ℝ) := Proofs₂.BandIdentityComparison.logDet_continuous adelic_analysis_logarithm_statement
lemma logNormDet_rational_mul_eq (γ : GL (Fin m) k) (g : G k m) : lnd (rat γ * g) = lnd g := by
  rw [logNormDet_mul₂, Proofs₂.BandIdentityComparison.logDet_rational adelic_analysis_logarithm_statement, zero_add]
lemma logNormDet_unipotent_mul {y : G k m} (hy : Uni y) (g : G k m) : lnd (y * g) = lnd g := by
  rw [logNormDet_mul₂, Proofs₂.IntegralEulerProduct.logNormDet_eq_zero_of_unipotentStep (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ m) y (((reductionTheory_matrix_holds _ m).z0 y).2.1.1 hy), zero_add]
lemma rat_up (h : n ≤ m) (a : GL (Fin n) k) : (rat (up h a) : G k m) = up h (rat a) := ((reductionTheory_matrix_holds k m).map _ _).2.1 n h a
lemma localComponent_blockEmbedding₂ (v : Pl k) (h : n ≤ m) (a : G k n) : gv v (up h a : G k m) = up h (gv v a) := ((reductionTheory_matrix_holds _ m).map _ _).2.1 n h a
lemma whittaker_rational_invariant {A : G k m → ℂ} (hA : WhA A) : IsInvariantRationalUnipotentFromRow 0 A := fun γ g hγ => by
  have M := ((reductionTheory_matrix_holds k m).map _ (algebraMap k (Ad k))).2.2.2 γ
  rw [rat, hA _ _ (((reductionTheory_matrix_holds _ m).z0 _).1.2 (M.2.2.1 0 hγ)), M.2.1, (adelic_analysis_additive_character k).2.2.2.1, one_mul]

structure Band (A : G k m → ℂ) : Prop where
  cont : Continuous A
  wh : WhA A
  cpt : ∀ t, ∃ Ω, IsCompact Ω ∧ ∀ g, A g ≠ 0 → |lnd g| ≤ t → ∃ γ, IsUnipotentFromRow 0 γ ∧ rat γ * g ∈ Ω
def degreeBandCutoff (t : ℝ) (A : G k m → ℂ) (g : G k m) : ℂ := (max 0 (min 1 (t + 1 - |lnd g|)) : ℝ) * A g
lemma degreeBandCutoff_eq {t : ℝ} (A : G k m → ℂ) {g : G k m} (hg : |lnd g| ≤ t) : degreeBandCutoff t A g = A g := by
  rw [degreeBandCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]; simp
lemma ser_cut {t : ℝ} (l : ℕ) (A : G k m → ℂ) {g : G k m} (hg : |lnd g| ≤ t) : ser 0 l (degreeBandCutoff t A) g = ser 0 l A g :=
  finsum_congr fun γ => by rw [degreeBandCutoff_eq A (by rwa [logNormDet_rational_mul_eq])]
namespace Band
variable {A : G k m → ℂ} (hA : Band A)
include hA
lemma depth (t : ℝ) : ∃ Ω, Depth 0 Ω (degreeBandCutoff t A) := by
  obtain ⟨Ω, hΩ, H⟩ := hA.cpt (t + 1)
  have := hA.cont
  have := continuous_logNormDet₂ (k := k) (m := m)
  refine ⟨Ω, by unfold degreeBandCutoff; fun_prop, fun γ g hγ => ?_, hΩ, fun y g hy => ?_, fun g hg => H g (right_ne_zero_of_mul hg) ?_⟩
  · rw [degreeBandCutoff, degreeBandCutoff, logNormDet_rational_mul_eq, whittaker_rational_invariant hA.wh γ g hγ]
  · rw [degreeBandCutoff, degreeBandCutoff, logNormDet_unipotent_mul hy.1, hA.wh y g hy.1]; ring
  · by_contra c
    apply left_ne_zero_of_mul hg
    rw [max_eq_left ((min_le_right _ _).trans (by linarith [not_le.1 c]))]; simp
variable (hs : St_ser k)
include hs
lemma fin (g : G k m) : {γ : RationalCosetSpace k m 0 | A (rat γ.out * g) ≠ 0}.Finite := by
  obtain ⟨Ω, h⟩ := hA.depth |lnd g|
  refine (hs.fin m 0 Ω {g} _ h isCompact_singleton).subset fun γ hγ => ⟨g, rfl, ?_⟩
  rwa [degreeBandCutoff_eq A (by rw [logNormDet_rational_mul_eq])]
lemma fin' (l : ℕ) (g : G k m) : (Function.support fun γ : RationalCosetSpace k m 0 => if MemScalarMulPartialMirabolic l γ.out then A (rat γ.out * g) else 0).Finite :=
  (hA.fin hs g).subset fun γ hγ e => hγ (by simp [e])
lemma ser_cont (l : ℕ) : Continuous (ser 0 l A) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨Ω, h⟩ := hA.depth (|lnd g| + 1)
  refine ((hs.inv m 0 Ω _ h).2.2 l l.zero_le).1.1.continuousAt.congr ?_
  filter_upwards [(continuous_logNormDet₂.abs.continuousAt (x := g)).eventually (Iic_mem_nhds (lt_add_one _))] with x hx using ser_cut l A hx
lemma ser_inv (l : ℕ) {γ} (hγ : MemScalarMulPartialMirabolic l γ) (g : G k m) : ser 0 l A (rat γ * g) = ser 0 l A g := by
  obtain ⟨Ω, h⟩ := hA.depth |lnd g|
  rw [← ser_cut l A (le_refl |lnd g|), ← ser_cut l A (t := |lnd g|) (by rw [logNormDet_rational_mul_eq]), ((hs.inv m 0 Ω _ h).2.2 l l.zero_le).2.1 γ g hγ]
lemma ser_step {l : ℕ} (hl : l + 1 < m) (g : G k m) {c : ℝ} (hc : ∀ x, ‖ser 0 (l + 1) A (RankinSelbergDefinitions.col (l + 1) x * g)‖ ≤ c) : ‖ser 0 l A g‖ ≤ c := by
  obtain ⟨Ω, h⟩ := hA.depth |lnd g|
  rw [← ser_cut l A (le_refl |lnd g|), ← ((hs.inv m 0 Ω _ h).2.2 l l.zero_le).2.2.1 hl]
  refine (adelicAnalysis_average_holds k _).le _ c fun x => ?_
  rw [norm_mul, RCLike.norm_conj, (adelic_analysis_additive_character k).2.1, mul_one, ser_cut _ A (by rw [logNormDet_unipotent_mul ((reductionTheory_matrix_holds _ m).col _ x x).1.1])]
  exact hc x
lemma ser_zero (h : n + 1 < m) (g : G k (n + 1)) {c : ℝ} : ∀ l ≤ n, (∀ y, Uni y → ‖ser 0 l A (up h.le (y * g))‖ ≤ c) → ‖ser 0 0 A (up h.le g)‖ ≤ c := by
  have M := reductionTheory_matrix_holds (Ad k) (n + 1)
  intro l
  induction l with
  | zero => exact fun _ H => by simpa using H 1 (M.zs 0).1.1
  | succ l ih =>
    refine fun hl H => ih (by omega) fun y hy => hA.ser_step hs (by omega) _ fun x => ?_
    rw [← ((reductionTheory_matrix_holds (Ad k) m).reductionTheoryField1.2 (l + 1) (n + 1) (by omega) h.le).2 (by omega) x, ← map_mul, ← mul_assoc]
    exact H _ ((M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 (M.col _ x x).1.1) ((M.z0 _).1.1 hy)))
lemma ser_le (l : ℕ) {B : ℝ≥0∞} (hB : ModulusSumsBounded 0 A B) (g : G k m) : ‖ser 0 l A g‖ₑ ≤ B := by
  rw [ser, finsum_eq_sum _ (hA.fin' hs l g)]
  refine (enorm_sum_le _ _).trans (((Finset.sum_le_sum fun γ _ => ?_).trans (ENNReal.sum_le_tsum _)).trans (hB g))
  split_ifs <;> simp
end Band

variable {ε : ℝ} {ζ : (Ad k)ˣ → ℂ} {E : G k m → ℂ}
lemma band_cz (hc : ConvolutionProperties k) (hE : Band E) (hb : Arcs.Bc E) (hζ : Zeta ε ζ) : Band (cz ζ E) where
  cont := (hc.one m _ .haar ζ (blockScalarDiagonal m) E (hζ.1.integrable_of_hasCompactSupport hζ.2.1) continuous_adelic_scalarMatrix.measurable hb).1.1
  wh y g hy := by
    simp only [cz, cv, mul_assoc, hE.wh y _ hy, ← integral_const_mul]
    congr 1; ext z; ring
  cpt t := by
    obtain ⟨Ω, hΩ, H⟩ := hE.cpt (t + m * ε)
    refine ⟨Ω * (blockScalarDiagonal m '' tsupport ζ)⁻¹, hΩ.mul (hζ.2.1.isCompact.image continuous_adelic_scalarMatrix).inv, fun g hg ht => ?_⟩
    obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero hg
    have h0 := left_ne_zero_of_mul hz
    obtain ⟨γ, hγ, e⟩ := H _ (right_ne_zero_of_mul hz) (by
      rw [logNormDet_mul₂, Proofs₂.TestFunctionDecay.logNormDet_scalar₃ (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ m)]
      refine (abs_add_le _ _).trans (add_le_add ht ?_)
      rw [abs_mul, Nat.abs_cast]; gcongr; exact (hζ.2.2.2.1 z).2 h0)
    exact ⟨γ, hγ, _, e, (blockScalarDiagonal m z)⁻¹, by simpa using ⟨z, subset_tsupport _ h0, rfl⟩, by simp [mul_assoc]⟩
lemma centralIntegral_re_nonneg_and_pos (hE : Continuous E) (hζ : Zeta ε ζ) (hp : ∀ z, |ln z| ≤ ε → 0 ≤ (E (blockScalarDiagonal m z)).re) (c : kˣ) :
    0 ≤ (cz ζ E (rat (blockScalarDiagonal m c))).re ∧ (c = 1 → 0 < (E 1).re → 0 < (cz ζ E (rat (blockScalarDiagonal m c))).re) := by
  have c1 : Continuous fun z => ζ z * E (rat (blockScalarDiagonal m c) * blockScalarDiagonal m z) := hζ.1.mul (hE.comp (continuous_adelic_scalarMatrix.const_mul _))
  have c2 : HasCompactSupport fun z => ζ z * E (rat (blockScalarDiagonal m c) * blockScalarDiagonal m z) := hζ.2.1.mul_right
  have e : (cz ζ E (rat (blockScalarDiagonal m c))).re = ∫ z, (ζ z * E (rat (blockScalarDiagonal m c) * blockScalarDiagonal m z)).re ∂.haar :=
    (integral_re (c1.integrable_of_hasCompactSupport c2)).symm
  have e1 (z) : (ζ z * E (rat (blockScalarDiagonal m c) * blockScalarDiagonal m z)).re = ‖ζ z‖ * (E (rat (blockScalarDiagonal m c) * blockScalarDiagonal m z)).re := by
    rw [← re_ofReal_mul, ← (hζ.2.2.2.1 z).1]
  have p (z) : 0 ≤ (ζ z * E (rat (blockScalarDiagonal m c) * blockScalarDiagonal m z)).re := by
    rw [e1]
    by_cases h0 : ζ z = 0
    · simp [h0]
    · rw [rat, map_scalarMatrix₂, ← scalarMatrix_map_mul₃]
      exact mul_nonneg (norm_nonneg _) (hp _ (by rw [(adelic_analysis_logarithm_statement k).mul, (adelic_analysis_logarithm_statement k).rat, zero_add]; exact (hζ.2.2.2.1 z).2 h0))
  rw [e]
  refine ⟨integral_nonneg p, fun hc h1 => (continuous_re.comp c1).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (c2.comp_left (g := re) rfl) p (x := 1) ?_⟩
  subst hc
  rw [e1, scalarMatrix_one₃, scalarMatrix_one₃, map_one, mul_one]
  exact (mul_pos (norm_pos_iff.2 hζ.2.2.1) h1).ne'
end QuadraticExpSeries
end GeneralLinearForms.Steinberg
