import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HolomorphicFamilies
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.VanishingMoments
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem one_le_ht (g : ArchimedeanGL₃ K m) : 1 ≤ ht g := by
  unfold ht; linarith [norm_nonneg (rI g), norm_nonneg (rI g⁻¹)]
theorem ht_pos (g : ArchimedeanGL₃ K m) : 0 < ht g := lt_of_lt_of_le one_pos (one_le_ht g)
theorem continuous_toMatrixAlgebra₂ : Continuous (rI : ArchimedeanGL₃ K m → ArchimedeanMatrixAlgebra₂ K m) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).emb.continuous
theorem ht_cont : Continuous (ht : ArchimedeanGL₃ K m → ℝ) := by
  unfold ht
  have a := continuous_toMatrixAlgebra₂ (K := K) (m := m)
  have b : Continuous fun g : ArchimedeanGL₃ K m => rI g⁻¹ := a.comp continuous_inv
  exact (continuous_const.add a.norm).add b.norm
theorem ht_inv (g : ArchimedeanGL₃ K m) : ht g⁻¹ = ht g := by
  unfold ht; rw [inv_inv]; ring
theorem ht_mul (g h : ArchimedeanGL₃ K m) : ht (g * h) ≤ ht g * ht h := by
  unfold ht
  have a : ‖rI (g * h)‖ ≤ ‖rI g‖ * ‖rI h‖ := by rw [map_mul]; exact norm_mul_le _ _
  have b : ‖rI (g * h)⁻¹‖ ≤ ‖rI g⁻¹‖ * ‖rI h⁻¹‖ := by rw [_root_.mul_inv_rev, map_mul, mul_comm (‖rI g⁻¹‖)]; exact norm_mul_le _ _
  have p := norm_nonneg (rI g); have q := norm_nonneg (rI g⁻¹)
  have r := norm_nonneg (rI h); have s := norm_nonneg (rI h⁻¹)
  nlinarith [mul_nonneg p s, mul_nonneg q r]
theorem archimedeanInvTranspose_inv (h : ArchimedeanGL₃ K m) : tI h⁻¹ = (tI h)⁻¹ := by
  have := adelicInvTranspose_inv (K := K) (ι := Fin m) (h, 1)
  have e : ((h, 1) : G K m)⁻¹ = (h⁻¹, 1) := by simp
  rw [e] at this
  exact congrArg Prod.fst this
theorem rI_tI_eq_Tr_rI_inv (h : ArchimedeanGL₃ K m) : rI (tI h) = RankinSelbergTheory.L2.Tr (rI h⁻¹) := by
  rw [← RankinSelbergTheory.L2.ringInverse_archimedeanMatrix]; exact (RankinSelbergTheory.L2.inverseTranspose_archimedeanMatrix h).symm
theorem height_invTranspose_le : ∃ C : ℝ, ∀ h : ArchimedeanGL₃ K m, ht (tI h) ≤ C * ht h := by
  obtain ⟨T, T0, hT⟩ := SemilinearMapClass.bound_of_continuous (RankinSelbergTheory.L2.Tr (K := K) (n := m))
    (LinearMap.continuous_of_finiteDimensional _)
  refine ⟨1 + T, fun h => ?_⟩
  have a : ‖rI (tI h)‖ ≤ T * ‖rI h⁻¹‖ := by rw [rI_tI_eq_Tr_rI_inv]; exact hT _
  have b : ‖rI (tI h)⁻¹‖ ≤ T * ‖rI h‖ := by
    rw [← archimedeanInvTranspose_inv, rI_tI_eq_Tr_rI_inv, inv_inv]; exact hT _
  unfold ht
  have p := norm_nonneg (rI h); have q := norm_nonneg (rI h⁻¹)
  nlinarith
theorem height_antidiagonal_mul_invTranspose_le : ∃ C : ℝ, ∀ h : ArchimedeanGL₃ K m, ht (ArchimedeanAntidiagonal K m * tI h) ≤ C * ht h := by
  obtain ⟨C, hC⟩ := height_invTranspose_le (K := K) (m := m)
  refine ⟨ht (ArchimedeanAntidiagonal K m) * C, fun h => ?_⟩
  calc _ ≤ ht (ArchimedeanAntidiagonal K m) * ht (tI h) := ht_mul _ _
    _ ≤ ht (ArchimedeanAntidiagonal K m) * (C * ht h) := by gcongr; exact (ht_pos _).le; exact hC h
    _ = _ := by ring
theorem one_mem_archimedeanUnipotent₂ : IsArchimedeanUnitriangular (1 : ArchimedeanGL₃ K m) := ⟨fun w => SymplecticTransfer.UniT.one, fun w => SymplecticTransfer.UniT.one⟩

def htN (r : ℕ) (h : ArchimedeanGL₃ K m) : ℝ := ⨅ u : {u : ArchimedeanGL₃ K m // IsArchimedeanUnitriangular u}, ht (u.1 * h) ^ r
theorem bddBelow_height_unipotent_mul_pow (r : ℕ) (h : ArchimedeanGL₃ K m) : BddBelow (range fun u : {u : ArchimedeanGL₃ K m // IsArchimedeanUnitriangular u} => ht (u.1 * h) ^ r) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact pow_nonneg (ht_pos _).le _⟩
instance : Nonempty {u : ArchimedeanGL₃ K m // IsArchimedeanUnitriangular u} := ⟨⟨1, one_mem_archimedeanUnipotent₂⟩⟩
theorem unipotentInfHeight_nonneg (r : ℕ) (h : ArchimedeanGL₃ K m) : 0 ≤ htN r h :=
  le_ciInf fun u => pow_nonneg (ht_pos _).le _
theorem unipotentInfHeight_le_height_pow (r : ℕ) (h : ArchimedeanGL₃ K m) : htN r h ≤ ht h ^ r := by
  calc htN r h ≤ ht ((1 : ArchimedeanGL₃ K m) * h) ^ r := ciInf_le (bddBelow_height_unipotent_mul_pow r h) ⟨1, one_mem_archimedeanUnipotent₂⟩
    _ = _ := by rw [one_mul]
theorem unipotentInfHeight_unipotent_mul (r : ℕ) {u : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) (h : ArchimedeanGL₃ K m) : htN r (u * h) = htN r h := by
  unfold htN
  let e : {u : ArchimedeanGL₃ K m // IsArchimedeanUnitriangular u} ≃ {u : ArchimedeanGL₃ K m // IsArchimedeanUnitriangular u} :=
    ⟨fun v => ⟨v.1 * u, RankinSelbergTheory.ArchimedeanIwasawa.inN_mul v.2 hu⟩, fun v => ⟨v.1 * u⁻¹, RankinSelbergTheory.ArchimedeanIwasawa.inN_mul v.2 (RankinSelbergTheory.ArchimedeanIwasawa.inN_inv hu)⟩,
      fun v => Subtype.ext (by simp), fun v => Subtype.ext (by simp)⟩
  rw [← e.iInf_comp (g := fun v : {u : ArchimedeanGL₃ K m // IsArchimedeanUnitriangular u} => ht (v.1 * h) ^ r)]
  exact iInf_congr fun v => by simp [e, mul_assoc]
theorem measurable_unipotentInfHeight (r : ℕ) : Measurable (htN r : ArchimedeanGL₃ K m → ℝ) := by
  refine measurable_of_Iio fun a => IsOpen.measurableSet ?_
  have : htN r ⁻¹' Iio a = ⋃ u : {u : ArchimedeanGL₃ K m // IsArchimedeanUnitriangular u}, (fun h => ht (u.1 * h) ^ r) ⁻¹' Iio a := by
    ext h
    simp only [mem_preimage, mem_Iio, mem_iUnion]
    exact ciInf_lt_iff (bddBelow_height_unipotent_mul_pow r h)
  rw [this]
  exact isOpen_iUnion fun u => isOpen_Iio.preimage ((ht_cont.comp (continuous_const.mul continuous_id)).pow r)
theorem norm_le_unipotentInfHeight_of_equivariant {b : Bool} {w : ArchimedeanGL₃ K m → ℂ} (hw : IsArchimedeanUnipotentEquivariant b w) {C : ℝ} {r : ℕ} (h : ∀ g, ‖w g‖ ≤ C * ht g ^ r) (g : ArchimedeanGL₃ K m) :
    ‖w g‖ ≤ C * htN r g := by
  have C0 : 0 ≤ C := by
    have a := (norm_nonneg _).trans (h 1)
    exact nonneg_of_mul_nonneg_left a (pow_pos (ht_pos _) _)
  rw [htN, Real.mul_iInf_of_nonneg C0]
  refine le_ciInf fun u => ?_
  have := h (u.1 * g)
  rwa [hw u.1 u.2, norm_mul, RankinSelbergTheory.LocalIntegrandEulerProduct.norm_archimedeanCharacter, one_mul] at this
end ArchimedeanWhittakerTheory
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def pe (ν : Fin n → ℂ) (g : G 𝕜 n) : ℂ := ∏ a, (dI g a : ℂ) ^ ((dk 𝕜 : ℂ) * ν a)
theorem iwasawaPower_zero (g : G 𝕜 n) : pe 0 g = 1 := by simp [pe]
theorem iwasawaPower_triangular_mul (ν : Fin n → ℂ) {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (g : G 𝕜 n) :
    pe ν (b * g) = (∏ a, (‖b.val a a‖ : ℂ) ^ ((dk 𝕜 : ℂ) * ν a)) * pe ν g := by
  simp only [pe, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [dI_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext hb, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (iwasawaDiag_pos g a).le]
theorem continuous_iwasawaPower : Continuous fun q : (Fin n → ℂ) × G 𝕜 n => pe q.1 q.2 :=
  continuous_finsetProd _ fun a _ => Continuous.cpow (Complex.continuous_ofReal.comp ((continuous_dI LocalHarmonicAnalysis.Lr.ext a).comp continuous_snd))
    (continuous_const.mul ((continuous_apply a).comp continuous_fst))
    fun q => Complex.ofReal_mem_slitPlane.2 (iwasawaDiag_pos q.2 a)
theorem continuous_pe_real : Continuous fun q : (Fin n → ℂ) × GL (Fin n) ℝ => pe q.1 q.2 := continuous_iwasawaPower
theorem continuous_pe_complex : Continuous fun q : (Fin n → ℂ) × GL (Fin n) ℂ => pe q.1 q.2 := continuous_iwasawaPower
theorem continuous_pe_comp_real {X : Type*} [TopologicalSpace X] {a : X → Fin n → ℂ} {b : X → GL (Fin n) ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => pe (𝕜 := ℝ) (a x) (b x) := continuous_pe_real.comp (ha.prodMk hb)
theorem continuous_pe_comp_complex {X : Type*} [TopologicalSpace X] {a : X → Fin n → ℂ} {b : X → GL (Fin n) ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => pe (𝕜 := ℂ) (a x) (b x) := continuous_pe_complex.comp (ha.prodMk hb)
theorem diff_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι) (c : ι → E → ℂ)
    (h : ∀ i ∈ s, Differentiable ℂ (c i)) : Differentiable ℂ fun x => ∏ i ∈ s, c i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem differentiable_iwasawaPower (g : G 𝕜 n) : Differentiable ℂ fun ν : Fin n → ℂ => pe ν g :=
  diff_prod _ _ fun a _ ν => DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (iwasawaDiag_pos g a).ne'))
theorem iwasawaDiagonal_triangular_mul_compact {b k : G 𝕜 n} (hb : b.val.BlockTriangular id) (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI (b * k) a = ‖b.val a a‖ := by
  have := dI_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext hb 1 a
  rwa [mul_one, iwasawaDiag_one LocalHarmonicAnalysis.Lr.ext, mul_one, ← dI_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext b hk] at this
theorem ent_le (M : Matrix (Fin n) (Fin n) 𝕜) (i j) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ j, ‖M i j‖₊ :=
    Finset.single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2
theorem dI_and_inv_dI_le_linear : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : G 𝕜 n) a, dI g a ≤ C * (1 + ‖g.val‖ + ‖(g⁻¹).val‖) ∧
    (dI g a)⁻¹ ≤ C * (1 + ‖g.val‖ + ‖(g⁻¹).val‖) := by
  obtain ⟨C₀, hC⟩ := (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).exists_bound_of_continuousOn
    (Units.continuous_val.continuousOn (s := (UnitaryMaximalCompact 𝕜 (Fin n) : Set (G 𝕜 n))))
  refine ⟨1 + |C₀|, by linarith [abs_nonneg C₀], fun g a => ?_⟩
  have hK : ∀ k ∈ MaximalCompactGL 𝕜 n, ‖k.val‖ ≤ 1 + |C₀| := fun k hk => by linarith [hC k hk, le_abs_self C₀]
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  have p := norm_nonneg (b * k).val
  have q := norm_nonneg ((b * k)⁻¹).val
  have c0 : 0 ≤ 1 + |C₀| := by positivity
  have e1 : b = (b * k) * k⁻¹ := by group
  have e2 : b⁻¹ = k * (b * k)⁻¹ := by group
  constructor
  · rw [iwasawaDiagonal_triangular_mul_compact hb hk]
    have : ‖b.val‖ ≤ ‖(b * k).val‖ * (1 + |C₀|) := by
      conv_lhs => rw [e1, Units.val_mul]
      exact (norm_mul_le _ _).trans (by gcongr; exact hK _ (inv_mem hk))
    nlinarith [ent_le b.val a a]
  · rw [iwasawaDiagonal_triangular_mul_compact hb hk, ← norm_inv, ← (tri_inv hb).2 a]
    have : ‖(b⁻¹).val‖ ≤ (1 + |C₀|) * ‖((b * k)⁻¹).val‖ := by
      conv_lhs => rw [e2, Units.val_mul]
      exact (norm_mul_le _ _).trans (by gcongr; exact hK _ hk)
    nlinarith [ent_le (b⁻¹).val a a]
theorem rpow_le_pow_of_abs_le {x T t : ℝ} {N : ℕ} (x0 : 0 < x) (h1 : x ≤ T) (h2 : x⁻¹ ≤ T) (T1 : 1 ≤ T) (ht : |t| ≤ N) :
    x ^ t ≤ T ^ N := by
  rw [← Real.rpow_natCast]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    exact (Real.rpow_le_rpow x0.le h1 h).trans (Real.rpow_le_rpow_of_exponent_le T1 ht)
  · rw [abs_of_nonpos h] at ht
    have : x ^ t = x⁻¹ ^ (-t) := by rw [Real.inv_rpow x0.le, Real.rpow_neg x0.le, inv_inv]
    rw [this]
    exact (Real.rpow_le_rpow (by positivity) h2 (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le T1 ht)
theorem norm_cpow_le_pow_of_norm_le {x T : ℝ} {s : ℂ} {N : ℕ} (x0 : 0 < x) (h1 : x ≤ T) (h2 : x⁻¹ ≤ T) (T1 : 1 ≤ T) (ht : ‖s‖ ≤ N) :
    ‖(x : ℂ) ^ s‖ ≤ T ^ N := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos x0]
  exact rpow_le_pow_of_abs_le x0 h1 h2 T1 ((Complex.abs_re_le_norm s).trans ht)
theorem prod_bd {ι : Type*} (s : Finset ι) (c : ι → ℂ) {B : ℝ} (h : ∀ i ∈ s, ‖c i‖ ≤ B) : ‖∏ i ∈ s, c i‖ ≤ B ^ s.card := by
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h
theorem localBorelCharacter_twist {χ χ' : Fin n → 𝕜 → ℂ} (ν : Fin n → ℂ) {b : G 𝕜 n} (hb : b.val.BlockTriangular id)
    (h : ∀ a x, x ≠ 0 → χ' a x = χ a x * (‖x‖ : ℂ) ^ ((dk 𝕜 : ℂ) * ν a)) :
    cB χ' b = cB χ b * ∏ a, (‖b.val a a‖ : ℂ) ^ ((dk 𝕜 : ℂ) * ν a) := by
  simp only [cB, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [h _ _ (tri_ne hb a)]
  ring
theorem dkR : (dk ℝ : ℂ) = 1 := by simp [dk]
theorem dkC : (dk ℂ : ℂ) = 2 := by simp [dk, Complex.finrank_real_complex]
theorem realCharacter_add (e : ℕ) (u v : ℂ) {x : ℝ} (h : x ≠ 0) : chR e (u + v) x = chR e u x * (‖x‖ : ℂ) ^ ((dk ℝ : ℂ) * v) := by
  have : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 h
  rw [dkR, one_mul, Real.norm_eq_abs, chR, chR, Complex.cpow_add _ _ this, mul_assoc]
theorem complexCharacter_add (k : ℤ) (u v : ℂ) {x : ℂ} (h : x ≠ 0) : chC k (u + v) x = chC k u x * (‖x‖ : ℂ) ^ ((dk ℂ : ℂ) * v) := by
  have : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  rw [dkC, chC, chC, mul_add, Complex.cpow_add _ _ this, mul_assoc]
theorem norm_cB_le_pow {χ : Fin n → 𝕜 → ℂ} {b : G 𝕜 n} {T : ℝ} {N : ℕ} (T1 : 1 ≤ T) (hb : b.val.BlockTriangular id)
    (h1 : ∀ a, ‖b.val a a‖ ≤ T) (h2 : ∀ a, ‖b.val a a‖⁻¹ ≤ T) (hχ : ∀ a, ‖χ a (b.val a a)‖ ≤ T ^ N)
    (hρ : ∀ a, ‖(Module.finrank ℝ 𝕜 : ℂ) * rhoB n a‖ ≤ N) : ‖cB χ b‖ ≤ (T ^ N * T ^ N) ^ n := by
  have := prod_bd Finset.univ (fun a => χ a (b.val a a) * (‖b.val a a‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a))
    (B := T ^ N * T ^ N) fun a _ => by
      rw [norm_mul]
      exact mul_le_mul (hχ a) (norm_cpow_le_pow_of_norm_le (norm_pos_iff.2 (tri_ne hb a)) (h1 a) (h2 a) T1 (hρ a)) (norm_nonneg _)
        (by positivity)
  simpa [cB] using this
end ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open AutomorphicRepresentationsGL RankinSelbergTheory
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {ν : Measure (ArchimedeanGL₃ K m)} [SFinite ν]
variable {κ f : ArchimedeanGL₃ K m → ℂ} {C : ℝ} {r : ℕ}
theorem C_nonneg (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) : 0 ≤ C := by
  have h := hf 1
  have := pow_pos (ht_pos (1 : ArchimedeanGL₃ K m)) r
  by_contra hc
  replace hc := not_le.1 hc
  nlinarith [norm_nonneg (f 1)]
theorem bd_mul (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) (g x : ArchimedeanGL₃ K m) :
    ‖κ x * f (g * x)‖ ≤ C * ht g ^ r * (‖κ x‖ * ht x ^ r) := by
  rw [norm_mul]
  have c0 := C_nonneg hf
  have h1 : ht (g * x) ^ r ≤ (ht g * ht x) ^ r :=
    pow_le_pow_left₀ (ht_pos _).le (ht_mul g x) r
  calc ‖κ x‖ * ‖f (g * x)‖ ≤ ‖κ x‖ * (C * (ht g * ht x) ^ r) :=
        mul_le_mul_of_nonneg_left ((hf _).trans (mul_le_mul_of_nonneg_left h1 c0)) (norm_nonneg _)
    _ = _ := by rw [mul_pow]; ring
theorem rk_bd (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) (hκ : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) (g : ArchimedeanGL₃ K m) :
    ‖RightConvolution₃ ν κ f g‖ ≤ C * ht g ^ r * ∫ x, ‖κ x‖ * ht x ^ r ∂ν := by
  rw [RightConvolution₃, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (.of_forall fun x => norm_nonneg _)
    (hκ.const_mul _) (.of_forall fun x => bd_mul hf g x))
theorem rk_cont (hc : Continuous f) (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) (hm : AEStronglyMeasurable κ ν)
    (hκ : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) : Continuous (RightConvolution₃ ν κ f) := by
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  have ev : ∀ᶠ g in 𝓝 g0, ht g ≤ ht g0 + 1 :=
    (ht_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (ht g0)))).mono fun g h => h.le
  have c0 := C_nonneg hf
  show ContinuousAt (fun g => ∫ x, κ x * f (g * x) ∂ν) g0
  refine continuousAt_of_dominated (bound := fun x => C * (ht g0 + 1) ^ r * (‖κ x‖ * ht x ^ r))
    (.of_forall fun g => hm.mul (hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    (hκ.const_mul _) (.of_forall fun x => (continuous_const.mul (hc.comp (continuous_id.mul continuous_const))).continuousAt)
  filter_upwards [ev] with g hg
  refine .of_forall fun x => (bd_mul hf g x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos g).le hg r) c0)
    (mul_nonneg (norm_nonneg _) (pow_nonneg (ht_pos x).le r))
theorem rk_sect {e l μ} (hs : Sect (K := K) e l μ f) (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) (hm : AEStronglyMeasurable κ ν)
    (hκ : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) : Sect e l μ (RightConvolution₃ ν κ f) :=
  ⟨rk_cont hs.1 hf hm hκ, fun b g hb => by
    simp only [RightConvolution₃, mul_assoc, hs.2 b _ hb, ← integral_const_mul]
    congr 1; funext x; ring⟩
theorem sect_lin {e l μ} {f₁ f₂ : ArchimedeanGL₃ K m → ℂ} (h₁ : Sect (K := K) e l μ f₁) (h₂ : Sect e l μ f₂) (a b : ℂ) :
    Sect e l μ fun x => a * f₁ x - b * f₂ x :=
  ⟨(continuous_const.mul h₁.1).sub (continuous_const.mul h₂.1), fun c g hc => by
    simp only [h₁.2 c g hc, h₂.2 c g hc]; ring⟩
theorem sect_smul {e l μ} {f₁ : ArchimedeanGL₃ K m → ℂ} (h₁ : Sect (K := K) e l μ f₁) (a : ℂ) : Sect e l μ fun x => a * f₁ x :=
  ⟨continuous_const.mul h₁.1, fun c g hc => by simp only [h₁.2 c g hc]; ring⟩
theorem sect_zero {e l μ} : Sect (K := K) (m := m) e l μ 0 := ⟨continuous_const, fun c g hc => by simp⟩
variable {lN : Measure (ArchUnipotent K m)} [SFinite lN]
theorem jac_rk (hc : Continuous f) (hJ : ∀ g, Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧
      ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * ht g ^ r) (hm : AEStronglyMeasurable κ ν)
    (hκ : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) (g : ArchimedeanGL₃ K m) :
    Jac lN (RightConvolution₃ ν κ f) g = RightConvolution₃ ν κ (Jac lN f) g := by
  have c0 : 0 ≤ C := C_nonneg (f := fun g => ((∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN : ℝ) : ℂ)) fun g => by
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact (hJ g).2
  set F : ArchUnipotent K m × ArchimedeanGL₃ K m → ℂ := fun p => κ p.2 * f (ArchimedeanAntidiagonal K m * p.1.1 * g * p.2) * conj (cb false p.1.1) with hFd
  have hFm : AEStronglyMeasurable F (lN.prod ν) := by
    refine (hm.comp_snd.mul (Continuous.aestronglyMeasurable ?_)).mul (Continuous.aestronglyMeasurable ?_)
    · exact hc.comp (show Continuous fun p : ArchUnipotent K m × ArchimedeanGL₃ K m => ArchimedeanAntidiagonal K m * p.1.1 * g * p.2 by fun_prop)
    · exact Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp (continuous_subtype_val.comp continuous_fst))
  have nF : ∀ p, ‖F p‖ = ‖κ p.2‖ * ‖f (ArchimedeanAntidiagonal K m * p.1.1 * (g * p.2))‖ := fun p => by
    simp only [hFd, norm_mul, Complex.norm_conj, RankinSelbergTheory.LocalIntegrandEulerProduct.norm_archimedeanCharacter, mul_one, mul_assoc]
  have hsl : ∀ x, Continuous fun u : ArchUnipotent K m => F (u, x) := fun x => show Continuous fun u : ArchUnipotent K m =>
      κ x * f (ArchimedeanAntidiagonal K m * u.1 * g * x) * conj (cb false u.1) from
    (continuous_const.mul (hc.comp (show Continuous fun u : ArchUnipotent K m => ArchimedeanAntidiagonal K m * u.1 * g * x by fun_prop))).mul
      (Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp continuous_subtype_val))
  have hF : Integrable F (lN.prod ν) := by
    refine (integrable_prod_iff' hFm).2 ⟨.of_forall fun x => ?_, ?_⟩
    · exact ((hJ (g * x)).1.norm.const_mul ‖κ x‖).mono' (hsl x).aestronglyMeasurable
        (.of_forall fun u => (nF _).le)
    · refine (hκ.const_mul (C * ht g ^ r)).mono' (hFm.norm.prod_swap.integral_prod_right') (.of_forall fun x => ?_)
      simp only [nF, integral_const_mul]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
      calc ‖κ x‖ * ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * (g * x))‖ ∂lN ≤ ‖κ x‖ * (C * ht (g * x) ^ r) :=
            mul_le_mul_of_nonneg_left (hJ _).2 (norm_nonneg _)
        _ ≤ ‖κ x‖ * (C * (ht g * ht x) ^ r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (ht_pos _).le (ht_mul g x) r) c0) (norm_nonneg _)
        _ = C * ht g ^ r * (‖κ x‖ * ht x ^ r) := by rw [mul_pow]; ring
  have e1 : Jac lN (RightConvolution₃ ν κ f) g = ∫ u, ∫ x, F (u, x) ∂ν ∂lN := by
    simp only [Jac, RightConvolution₃, hFd, ← integral_mul_const]
  have e2 : RightConvolution₃ ν κ (Jac lN f) g = ∫ x, ∫ u, F (u, x) ∂lN ∂ν := by
    simp only [Jac, RightConvolution₃, hFd, ← integral_const_mul, mul_assoc]
  rw [e1, e2]
  exact integral_integral_swap hF
end ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory
namespace HolomorphicParameterIntegrals
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc RankinSelbergTheory
open LocalHarmonicAnalysis.Lr (dI dk MaximalCompactGL)
open LocalHarmonicAnalysis.Lr.L (iwasawaDiag_pos)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def ArchimedeanSphericalPower (d : Par K m) (g : ArchimedeanGL₃ K m) : ℂ := (∏ w, pe (𝕜 := ℝ) (d.1 w) (g.1 w)) * ∏ w, pe (𝕜 := ℂ) (d.2 w) (g.2 w)
def BorelDiagonalPower (d : Par K m) (b : ArchimedeanGL₃ K m) : ℂ := (∏ w, ∏ a, (‖(b.1 w).val a a‖ : ℂ) ^ ((dk ℝ : ℂ) * d.1 w a)) *
  ∏ w, ∏ a, (‖(b.2 w).val a a‖ : ℂ) ^ ((dk ℂ : ℂ) * d.2 w a)
theorem archimedeanIwasawaPower_zero (g : ArchimedeanGL₃ K m) : ArchimedeanSphericalPower 0 g = 1 := by
  simp only [ArchimedeanSphericalPower, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, iwasawaPower_zero, Finset.prod_const_one, mul_one]
theorem archimedeanIwasawaPower_borel_mul (d : Par K m) {b : ArchimedeanGL₃ K m} (hb : InArchimedeanBorel b) (g : ArchimedeanGL₃ K m) : ArchimedeanSphericalPower d (b * g) = BorelDiagonalPower d b * ArchimedeanSphericalPower d g := by
  simp only [ArchimedeanSphericalPower, BorelDiagonalPower, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  rw [Finset.prod_congr rfl fun w _ => iwasawaPower_triangular_mul (d.1 w) (hb.1 w) (g.1 w),
    Finset.prod_congr rfl fun w _ => iwasawaPower_triangular_mul (d.2 w) (hb.2 w) (g.2 w),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring
theorem borelCharacter_add (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ d : Par K m) {b : ArchimedeanGL₃ K m} (hb : InArchimedeanBorel b) :
    cBI e l (μ + d) b = cBI e l μ b * BorelDiagonalPower d b := by
  have e₁ (w) := localBorelCharacter_twist (χ := fun i => chR (e w i) (μ.1 w i)) (χ' := fun i => chR (e w i) ((μ + d).1 w i)) (d.1 w) (hb.1 w)
    fun a x hx => realCharacter_add _ _ _ hx
  have e₂ (w) := localBorelCharacter_twist (χ := fun i => chC (l w i) (μ.2 w i)) (χ' := fun i => chC (l w i) ((μ + d).2 w i)) (d.2 w) (hb.2 w)
    fun a x hx => complexCharacter_add _ _ _ hx
  simp only [cBI, BorelDiagonalPower, e₁, e₂, Finset.prod_mul_distrib]
  ring
theorem continuous_archimedeanIwasawaPower_comp {X : Type*} [TopologicalSpace X] {a : X → Par K m} {b : X → ArchimedeanGL₃ K m} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => ArchimedeanSphericalPower (a x) (b x) := by
  unfold ArchimedeanSphericalPower
  refine Continuous.mul (continuous_finsetProd _ fun w _ => ?_) (continuous_finsetProd _ fun w _ => ?_)
  · exact continuous_pe_comp_real (by fun_prop) (by fun_prop)
  · exact continuous_pe_comp_complex (by fun_prop) (by fun_prop)
theorem differentiable_Ph (g : ArchimedeanGL₃ K m) : Differentiable ℂ fun d : Par K m => ArchimedeanSphericalPower d g := by
  unfold ArchimedeanSphericalPower
  refine Differentiable.mul (diff_prod _ _ fun w _ => ?_) (diff_prod _ _ fun w _ => ?_)
  · exact (differentiable_iwasawaPower (g.1 w)).comp (by fun_prop)
  · exact (differentiable_iwasawaPower (g.2 w)).comp (by fun_prop)

def Ok (T : ℝ) (g : ArchimedeanGL₃ K m) : Prop := (∀ w a, dI (g.1 w) a ≤ T ∧ (dI (g.1 w) a)⁻¹ ≤ T) ∧
  ∀ w a, dI (g.2 w) a ≤ T ∧ (dI (g.2 w) a)⁻¹ ≤ T
theorem realPlace_size_le_height₂ (g : ArchimedeanGL₃ K m) (w) : 1 + ‖(g.1 w).val‖ + ‖((g.1 w)⁻¹).val‖ ≤ ht g := by
  have a : ‖(g.1 w).val‖ ≤ ‖rI g‖ := (norm_le_pi_norm (rI g).1 w).trans (norm_fst_le (rI g))
  have b : ‖((g.1 w)⁻¹).val‖ ≤ ‖rI g⁻¹‖ := (norm_le_pi_norm (rI g⁻¹).1 w).trans (norm_fst_le (rI g⁻¹))
  unfold ht; linarith
theorem nrm2 (g : ArchimedeanGL₃ K m) (w) : 1 + ‖(g.2 w).val‖ + ‖((g.2 w)⁻¹).val‖ ≤ ht g := by
  have a : ‖(g.2 w).val‖ ≤ ‖rI g‖ := (norm_le_pi_norm (rI g).2 w).trans (norm_snd_le (rI g))
  have b : ‖((g.2 w)⁻¹).val‖ ≤ ‖rI g⁻¹‖ := (norm_le_pi_norm (rI g⁻¹).2 w).trans (norm_snd_le (rI g⁻¹))
  unfold ht; linarith
theorem exists_ok_mul_ht : ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ArchimedeanGL₃ K m, Ok (C * ht g) g := by
  obtain ⟨C₁, h₁, H₁⟩ := dI_and_inv_dI_le_linear (𝕜 := ℝ) (n := m)
  obtain ⟨C₂, h₂, H₂⟩ := dI_and_inv_dI_le_linear (𝕜 := ℂ) (n := m)
  refine ⟨max C₁ C₂, h₁.trans (le_max_left _ _), fun g => ⟨fun w a => ?_, fun w a => ?_⟩⟩
  · have p : C₁ * (1 + ‖(g.1 w).val‖ + ‖((g.1 w)⁻¹).val‖) ≤ max C₁ C₂ * ht g :=
      mul_le_mul (le_max_left _ _) (realPlace_size_le_height₂ g w) (by positivity) (by linarith [le_max_left C₁ C₂])
    exact ⟨(H₁ _ a).1.trans p, (H₁ _ a).2.trans p⟩
  · have p : C₂ * (1 + ‖(g.2 w).val‖ + ‖((g.2 w)⁻¹).val‖) ≤ max C₁ C₂ * ht g :=
      mul_le_mul (le_max_right _ _) (nrm2 g w) (by positivity) (by linarith [le_max_left C₁ C₂])
    exact ⟨(H₂ _ a).1.trans p, (H₂ _ a).2.trans p⟩
theorem nrm_c1 (μ : Par K m) (w a) : ‖μ.1 w a‖ ≤ ‖μ‖ :=
  (norm_le_pi_norm (μ.1 w) a).trans ((norm_le_pi_norm μ.1 w).trans (norm_fst_le μ))
theorem nrm_c2 (μ : Par K m) (w a) : ‖μ.2 w a‖ ≤ ‖μ‖ :=
  (norm_le_pi_norm (μ.2 w) a).trans ((norm_le_pi_norm μ.2 w).trans (norm_snd_le μ))
def TotalPlaceExponent (K : Type) [Field K] [NumberField K] (m N : ℕ) : ℕ :=
  N * m * Fintype.card (RP K) + N * m * Fintype.card (CP K)
theorem norm_archimedeanIwasawaPower_le {d : Par K m} {g : ArchimedeanGL₃ K m} {T : ℝ} {N : ℕ} (T1 : 1 ≤ T) (h : Ok T g) (hd : 2 * ‖d‖ ≤ N) :
    ‖ArchimedeanSphericalPower d g‖ ≤ T ^ TotalPlaceExponent K m N := by
  have p (w) : ‖pe (d.1 w) (g.1 w)‖ ≤ (T ^ N) ^ m := by
    have := prod_bd Finset.univ (fun a => (dI (g.1 w) a : ℂ) ^ ((dk ℝ : ℂ) * d.1 w a)) (B := T ^ N) fun a _ =>
      norm_cpow_le_pow_of_norm_le (iwasawaDiag_pos _ a) (h.1 w a).1 (h.1 w a).2 T1 (by
        rw [dkR, one_mul]; linarith [nrm_c1 d w a, norm_nonneg d])
    simpa [pe] using this
  have q (w) : ‖pe (d.2 w) (g.2 w)‖ ≤ (T ^ N) ^ m := by
    have := prod_bd Finset.univ (fun a => (dI (g.2 w) a : ℂ) ^ ((dk ℂ : ℂ) * d.2 w a)) (B := T ^ N) fun a _ =>
      norm_cpow_le_pow_of_norm_le (iwasawaDiag_pos _ a) (h.2 w a).1 (h.2 w a).2 T1 (by
        rw [dkC, norm_mul]; simp only [Complex.norm_ofNat]; linarith [nrm_c2 d w a])
    simpa [pe] using this
  have P := prod_bd Finset.univ _ fun w _ => p w
  have Q := prod_bd Finset.univ _ fun w _ => q w
  rw [ArchimedeanSphericalPower, norm_mul]
  refine (mul_le_mul P Q (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [TotalPlaceExponent, pow_add, pow_mul, pow_mul, pow_mul, pow_mul, Finset.card_univ, Finset.card_univ]
theorem rho_le (𝕜 : Type) [RCLike 𝕜] (hk : Module.finrank ℝ 𝕜 ≤ 2) (a : Fin m) :
    ‖(Module.finrank ℝ 𝕜 : ℂ) * rhoB m a‖ ≤ 2 * ∑ a, ‖rhoB m a‖ := by
  rw [norm_mul, Complex.norm_natCast]
  have := Finset.single_le_sum (f := fun a => ‖rhoB m a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  have h2 : ((Module.finrank ℝ 𝕜 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hk
  exact mul_le_mul h2 this (norm_nonneg _) (by norm_num)
theorem sect_bd {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect e l μ f) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ (T : ℝ) (g : ArchimedeanGL₃ K m), 1 ≤ T → Ok T g → ‖f g‖ ≤ B * T ^ N := by
  have kc : Continuous (kI : ArchimedeanMaximalCompact K m → ArchimedeanGL₃ K m) := by unfold kI; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_univ (X := ArchimedeanMaximalCompact K m)).exists_bound_of_continuousOn (hf.1.comp kc).continuousOn
  set N := ⌈2 * ‖μ‖ + 2 * ∑ a, ‖rhoB m a‖⌉₊ with hN
  have hN' : 2 * ‖μ‖ + 2 * ∑ a, ‖rhoB m a‖ ≤ N := Nat.le_ceil _
  have s0 : 0 ≤ ∑ a, ‖rhoB m a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (mem_univ _))
  refine ⟨B, TotalPlaceExponent K m (2 * N), B0, fun T g T1 h => ?_⟩
  choose b₁ k₁ hk₁ hb₁ e₁ using fun w => iwasawa_decomposition₂ (g.1 w)
  choose b₂ k₂ hk₂ hb₂ e₂ using fun w => iwasawa_decomposition₂ (g.2 w)
  let b : ArchimedeanGL₃ K m := (b₁, b₂)
  let k : ArchimedeanMaximalCompact K m := (fun w => ⟨k₁ w, hk₁ w⟩, fun w => ⟨k₂ w, hk₂ w⟩)
  have eg : g = b * kI k := Prod.ext (funext e₁) (funext e₂)
  have hb : InArchimedeanBorel b := ⟨hb₁, hb₂⟩
  have d₁ : ∀ w a, ‖(b₁ w).val a a‖ = dI (g.1 w) a := fun w a => by rw [e₁ w]; exact (iwasawaDiagonal_triangular_mul_compact (hb₁ w) (hk₁ w) a).symm
  have d₂ : ∀ w a, ‖(b₂ w).val a a‖ = dI (g.2 w) a := fun w a => by rw [e₂ w]; exact (iwasawaDiagonal_triangular_mul_compact (hb₂ w) (hk₂ w) a).symm
  have fe : f g = cBI e l μ b * f (kI k) := by
    conv_lhs => rw [eg]
    exact hf.2 _ _ hb
  have P (w) : ‖cB (fun i => chR (e w i) (μ.1 w i)) (b₁ w)‖ ≤ (T ^ N * T ^ N) ^ m := by
    refine norm_cB_le_pow T1 (hb₁ w) (fun a => by rw [d₁]; exact (h.1 w a).1) (fun a => by rw [d₁]; exact (h.1 w a).2)
      (fun a => ?_) (fun a => (rho_le ℝ (by simp) a).trans (by linarith [norm_nonneg μ]))
    rw [LocalHarmonicAnalysis.Lr.Z.norm_chR _ _ (tri_ne (hb₁ w) a)]
    refine rpow_le_pow_of_abs_le (norm_pos_iff.2 (tri_ne (hb₁ w) a)) (by rw [d₁]; exact (h.1 w a).1) (by rw [d₁]; exact (h.1 w a).2) T1 ?_
    have := (Complex.abs_re_le_norm _).trans (nrm_c1 μ w a)
    linarith [norm_nonneg μ]
  have Q (w) : ‖cB (fun i => chC (l w i) (μ.2 w i)) (b₂ w)‖ ≤ (T ^ N * T ^ N) ^ m := by
    refine norm_cB_le_pow T1 (hb₂ w) (fun a => by rw [d₂]; exact (h.2 w a).1) (fun a => by rw [d₂]; exact (h.2 w a).2)
      (fun a => ?_) (fun a => (rho_le ℂ (by simp [Complex.finrank_real_complex]) a).trans (by linarith [norm_nonneg μ]))
    rw [LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ (tri_ne (hb₂ w) a)]
    refine rpow_le_pow_of_abs_le (norm_pos_iff.2 (tri_ne (hb₂ w) a)) (by rw [d₂]; exact (h.2 w a).1) (by rw [d₂]; exact (h.2 w a).2) T1 ?_
    have := (Complex.abs_re_le_norm _).trans (nrm_c2 μ w a)
    rw [abs_mul, abs_two]
    linarith
  have c : ‖cBI e l μ b‖ ≤ T ^ TotalPlaceExponent K m (2 * N) := by
    rw [cBI, norm_mul]
    refine (mul_le_mul (prod_bd Finset.univ _ fun w _ => P w) (prod_bd Finset.univ _ fun w _ => Q w) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [TotalPlaceExponent, Finset.card_univ, Finset.card_univ]
    ring
  rw [fe, norm_mul, mul_comm]
  exact mul_le_mul (hB k (mem_univ _)) c (norm_nonneg _) B0
end HolomorphicParameterIntegrals

open HolomorphicParameterIntegrals RankinSelbergTheory in
theorem flat : Flat := by
  intro K _ _ m e l μ₀ f hf
  refine ⟨fun μ g => f g * ArchimedeanSphericalPower (μ - μ₀) g, ?_, fun μ => ⟨?_, fun b g hb => ?_⟩, fun g => ?_, ?_, fun R => ?_⟩
  · funext g
    simp [archimedeanIwasawaPower_zero]
  · exact hf.1.mul (continuous_archimedeanIwasawaPower_comp continuous_const continuous_id)
  · have := borelCharacter_add e l μ₀ (μ - μ₀) hb
    rw [add_sub_cancel] at this
    simp only
    rw [hf.2 b g hb, archimedeanIwasawaPower_borel_mul _ hb, this]
    ring
  · exact (differentiable_const _).mul ((differentiable_Ph g).comp (differentiable_id.sub_const μ₀))
  · exact (hf.1.comp continuous_snd).mul (continuous_archimedeanIwasawaPower_comp (continuous_fst.sub continuous_const) continuous_snd)
  · obtain ⟨B, N₀, B0, hB⟩ := sect_bd hf
    obtain ⟨C, C1, hC⟩ := exists_ok_mul_ht (K := K) (m := m)
    set N := ⌈2 * (R + ‖μ₀‖)⌉₊ with hN
    have hN' : 2 * (R + ‖μ₀‖) ≤ N := Nat.le_ceil _
    refine ⟨B * C ^ (N₀ + TotalPlaceExponent K m N), N₀ + TotalPlaceExponent K m N, fun μ hμ g => ?_⟩
    have T1 : 1 ≤ C * ht g := by nlinarith [one_le_ht g]
    have a := hB _ g T1 (hC g)
    have b : ‖ArchimedeanSphericalPower (μ - μ₀) g‖ ≤ (C * ht g) ^ TotalPlaceExponent K m N := norm_archimedeanIwasawaPower_le T1 (hC g) (by
      have := norm_sub_le μ μ₀
      linarith)
    rw [norm_mul]
    calc _ ≤ (B * (C * ht g) ^ N₀) * (C * ht g) ^ TotalPlaceExponent K m N := mul_le_mul a b (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add, mul_pow, mul_assoc]
end ArchimedeanWhittakerTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory
namespace HolomorphicParameterIntegrals
open AutomorphicRepresentationsGL RankinSelbergTheory

theorem tr0 {ι : Type*} [Fintype ι] {R : ℝ} {F : (ι → ℂ) → ℂ} (a : ι → ℝ) (ha : ∀ j, |a j| < R)
    (hF : DifferentiableOn ℂ F {z | ∀ j, ‖z j‖ < R})
    (h0 : ∀ z, (∀ j, ‖z j‖ < R) → (∀ j, (z j).re = a j) → F z = 0) : ∀ z, (∀ j, ‖z j‖ < R) → F z = 0 := by
  suffices H : ∀ S : Finset ι, ∀ z, (∀ j, ‖z j‖ < R) → (∀ j, j ∉ S → (z j).re = a j) → F z = 0 from
    fun z hz => H Finset.univ z hz (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun z hz h => h0 z hz fun j => h j (by simp)
  | insert j S hj ih =>
    intro z hz h
    let φ : ℂ → ι → ℂ := fun t => Function.update z j t
    have hφ : ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ i, ‖φ t i‖ < R := fun t ht i => by
      by_cases e : i = j
      · subst e; simpa [φ] using ht
      · simpa [φ, Function.update_of_ne e] using hz i
    have fd : DifferentiableOn ℂ (F ∘ φ) (Metric.ball 0 R) :=
      hF.comp (fun t _ => (hasFDerivAt_update z t).differentiableAt.differentiableWithinAt) hφ
    have fa := fd.analyticOnNhd Metric.isOpen_ball
    have aj : (a j : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using ha j
    have tl : Tendsto (fun s : ℝ => (a j : ℂ) + s * Complex.I) (𝓝[≠] 0) (𝓝[≠] (a j : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have c : Continuous fun s : ℝ => (a j : ℂ) + s * Complex.I := by fun_prop
        have t := c.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at t
        exact t.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    have ev : ∀ᶠ s : ℝ in 𝓝[≠] 0, (F ∘ φ) ((a j : ℂ) + s * Complex.I) = 0 := by
      have b : ∀ᶠ t in 𝓝[≠] (a j : ℂ), t ∈ Metric.ball (0 : ℂ) R :=
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds aj)
      filter_upwards [tl.eventually b] with s hs
      refine ih _ (hφ _ hs) fun i hi => ?_
      by_cases e : i = j
      · subst e; simp [φ]
      · have : φ ((a j : ℂ) + s * Complex.I) i = z i := by simp [φ, Function.update_of_ne e]
        rw [this]
        exact h i (by simp [e, hi])
    have := fa.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) R).isPreconnected aj
      (tl.frequently ev.frequently)
    have h2 := this (show z j ∈ Metric.ball (0 : ℂ) R by simpa using hz j)
    simpa [φ] using h2

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
abbrev ParameterCoordinateIndex (K : Type) [Field K] [NumberField K] (m : ℕ) := (RP K × Fin m) ⊕ (CP K × Fin m)
def toP (x : ParameterCoordinateIndex K m → ℂ) : Par K m := (fun w a => x (.inl (w, a)), fun w a => x (.inr (w, a)))
def ofP (z : Par K m) : ParameterCoordinateIndex K m → ℂ := Sum.elim (fun p => z.1 p.1 p.2) (fun p => z.2 p.1 p.2)
theorem toParameter_ofParameter (z : Par K m) : toP (ofP z) = z := rfl
theorem differentiable_toParameter : Differentiable ℂ (toP : (ParameterCoordinateIndex K m → ℂ) → Par K m) := by unfold toP; fun_prop
theorem ball_iff {R : ℝ} (hR : 0 < R) (z : Par K m) : ‖z‖ < R ↔ ∀ j, ‖ofP z j‖ < R := by
  constructor
  · rintro h (⟨w, a⟩ | ⟨w, a⟩)
    · exact (nrm_c1 z w a).trans_lt h
    · exact (nrm_c2 z w a).trans_lt h
  · intro h
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨(pi_norm_lt_iff hR).2 fun w => (pi_norm_lt_iff hR).2 fun a => h (.inl (w, a)),
      (pi_norm_lt_iff hR).2 fun w => (pi_norm_lt_iff hR).2 fun a => h (.inr (w, a))⟩
def mkP (s : Fin m → ℝ) (τ : Fin m → (RP K → ℝ) × (CP K → ℝ)) : Par K m :=
  (fun w i => (s i : ℂ) + (τ i).1 w * Complex.I, fun w i => (s i : ℂ) + (τ i).2 w * Complex.I)
theorem continuous_mkParameter (s : Fin m → ℝ) : Continuous (mkP s : _ → Par K m) := by unfold mkP; fun_prop
end HolomorphicParameterIntegrals

open HolomorphicParameterIntegrals AutomorphicRepresentationsGL RankinSelbergTheory in
theorem uniqueness_from_density_of_infinity_types : UniquenessOfInfinityTypesDense := by
  intro hD K _ _ m e l c
  refine ⟨m * |c| + 2, fun R hR F hF h0 μ hμ => ?_⟩
  have c0 := abs_nonneg c
  have R0 : 0 < R := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let s : Fin m → ℝ := fun i => -(i.val : ℝ) * |c|
  have hs : ∀ i, |s i| < R := fun i => by
    have : (i.val : ℝ) ≤ m := by exact_mod_cast i.2.le
    simp only [s, abs_mul, abs_neg, abs_abs, Nat.abs_cast]
    nlinarith
  have cn : ∀ i j : Fin m, i < j → c ≤ s i - s j := fun i j hij => by
    have h1 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    have h2 := mul_nonneg (sub_nonneg.2 h1) c0
    simp only [s]
    nlinarith [le_abs_self c]
  let a : ParameterCoordinateIndex K m → ℝ := Sum.elim (fun p => s p.2) (fun p => s p.2)
  have hU : ∀ x : ParameterCoordinateIndex K m → ℂ, (∀ j, ‖x j‖ < R) → toP x ∈ Metric.ball (0 : Par K m) R := fun x hx => by
    rw [mem_ball_zero_iff, ball_iff R0]
    rintro (⟨w, a⟩ | ⟨w, a⟩)
    · exact hx _
    · exact hx _
  have key := tr0 (F := F ∘ toP) a (by rintro (⟨w, a⟩ | ⟨w, a⟩) <;> exact hs _)
    (hF.comp differentiable_toParameter.differentiableOn fun x hx => hU x hx) ?_
  · have := key (ofP μ) ((ball_iff R0 μ).1 (by simpa using hμ))
    simpa [toParameter_ofParameter] using this
  intro z hz hre
  let τ₀ : Fin m → (RP K → ℝ) × (CP K → ℝ) := fun i => (fun w => (z (.inl (w, i))).im, fun w => (z (.inr (w, i))).im)
  have e₀ : mkP s τ₀ = toP z := Prod.ext (funext fun w => funext fun i => Complex.ext (by
      simpa [mkP, τ₀, toP, a] using (hre (.inl (w, i))).symm) (by simp [mkP, τ₀, toP]))
    (funext fun w => funext fun i => Complex.ext (by
      simpa [mkP, τ₀, toP, a] using (hre (.inr (w, i))).symm) (by simp [mkP, τ₀, toP]))
  let T : Fin m → Set ((RP K → ℝ) × (CP K → ℝ)) := fun i => {t | ∃ χ : Hecke K, UHe χ ∧
    HasHeckeInfinityType χ (fun w => e w i) (fun w => t.1 w * Complex.I) (fun w => l w i) fun w => t.2 w * Complex.I}
  have Dn : Dense (Set.pi univ T) := dense_pi _ fun i _ => hD K (fun w => e w i) (fun w => l w i)
  have mc := continuous_mkParameter (K := K) s
  have hz' : mkP s τ₀ ∈ Metric.ball (0 : Par K m) R := e₀ ▸ hU z hz
  have van : ∀ τ ∈ Set.pi univ T, mkP s τ ∈ Metric.ball (0 : Par K m) R → F (mkP s τ) = 0 := fun τ hτ hb => by
    choose χ hχ using fun i => hτ i (mem_univ i)
    refine h0 _ hb (fun i j hij => ⟨fun w => ?_, fun w => ?_⟩) ⟨χ, fun i => (s i : ℂ), fun i => ⟨(hχ i).1, ?_⟩⟩
    · simpa [mkP] using cn i j hij
    · simpa [mkP] using cn i j hij
    · have e₁ : (fun w => (mkP s τ).1 w i - (s i : ℂ)) = fun w => ((τ i).1 w : ℂ) * Complex.I :=
        funext fun w => add_sub_cancel_left _ _
      have e₂ : (fun w => (mkP s τ).2 w i - (s i : ℂ)) = fun w => ((τ i).2 w : ℂ) * Complex.I :=
        funext fun w => add_sub_cancel_left _ _
      rw [e₁, e₂]
      exact (hχ i).2
  by_contra hne
  have hne' : F (mkP s τ₀) ≠ 0 := by rw [e₀]; exact hne
  have hc : ContinuousAt (fun τ => F (mkP s τ)) τ₀ :=
    ContinuousAt.comp (f := mkP s) ((DifferentiableWithinAt.differentiableAt (hF _ hz') (Metric.isOpen_ball.mem_nhds hz')).continuousAt)
      mc.continuousAt
  have ev := (hc.eventually_ne hne').and (mc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hz'))
  obtain ⟨V, hV, oV, mV⟩ := eventually_nhds_iff.1 ev
  obtain ⟨τ, h1, h2⟩ := Dn.inter_open_nonempty V oV ⟨τ₀, mV⟩
  exact (hV τ h1).1 (van τ h2 (hV τ h1).2)
end ArchimedeanWhittakerTheory
end
end
section
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem norm_le_unipotentInfHeight_of_norm_invariant {w : ArchimedeanGL₃ K m → ℂ} (hw : ∀ u, IsArchimedeanUnitriangular u → ∀ g, ‖w (u * g)‖ = ‖w g‖) {C : ℝ} {r : ℕ}
    (h : ∀ g, ‖w g‖ ≤ C * ht g ^ r) (g : ArchimedeanGL₃ K m) : ‖w g‖ ≤ C * htN r g := by
  have C0 : 0 ≤ C := by
    have a := (norm_nonneg _).trans (h 1)
    exact nonneg_of_mul_nonneg_left a (pow_pos (ht_pos _) _)
  rw [htN, Real.mul_iInf_of_nonneg C0]
  refine le_ciInf fun u => ?_
  have := h (u.1 * g)
  rwa [hw u.1 u.2] at this

theorem antidiagonal_mul_invTranspose_eq (g : ArchimedeanGL₃ K m) : ArchimedeanAntidiagonal K m * tI g = RankinSelbergTheory.LocalIntegrandEulerProduct.tI g := rfl

theorem tilde_N {w : ArchimedeanGL₃ K m → ℂ} (hw : IsArchimedeanUnipotentEquivariant false w) (u : ArchimedeanGL₃ K m) (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K m) :
    ‖w (ArchimedeanAntidiagonal K m * tI (u * g))‖ = ‖w (ArchimedeanAntidiagonal K m * tI g)‖ := by
  rw [antidiagonal_mul_invTranspose_eq, antidiagonal_mul_invTranspose_eq, RankinSelbergTheory.LocalIntegrandEulerProduct.tI_mul₂, hw _ (RankinSelbergTheory.LocalIntegrandEulerProduct.star_archimedean_unipotent hu), norm_mul, RankinSelbergTheory.LocalIntegrandEulerProduct.norm_archimedeanCharacter, one_mul]

theorem rpow_le_two {a σ σ1 σ2 : ℝ} (ha : 0 < a) (h1 : σ1 ≤ σ) (h2 : σ ≤ σ2) : a ^ σ ≤ a ^ σ1 + a ^ σ2 := by
  rcases le_or_gt 1 a with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    linarith [Real.rpow_nonneg ha.le σ1]
  · have := Real.rpow_le_rpow_of_exponent_ge ha h.le h1
    linarith [Real.rpow_nonneg ha.le σ2]

theorem differentiableOn_archimedeanZetaIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ν : Measure (ArchimedeanGL₃ K m)}
    {A : ArchimedeanGL₃ K m → ℂ} {x : ℕ → EReal} (hA : IsGaugeIntegrable ν A x) {r : ℕ} {W : E → ArchimedeanGL₃ K m → ℂ} {V : Set E} (hV : IsOpen V)
    (hm : ∀ μ, Measurable (W μ)) (hd : ∀ g, Differentiable ℂ fun μ => W μ g) {C : ℝ}
    (hb : ∀ μ ∈ V, ∀ g, ‖W μ g‖ ≤ C * htN r g) :
    DifferentiableOn ℂ (fun p : ℂ × E => ArchimedeanZetaIntegral ν A (W p.2) p.1) {p | x r < ((p.1.re : ℝ) : EReal) ∧ p.2 ∈ V} := by
  have hO : IsOpen {p : ℂ × E | x r < ((p.1.re : ℝ) : EReal) ∧ p.2 ∈ V} :=
    (isOpen_lt continuous_const (continuous_coe_real_ereal.comp (Complex.continuous_re.comp continuous_fst))).inter
      (hV.preimage continuous_snd)
  refine holInt hO (fun p h => A h * W p.2 h * ((adI h : ℝ) : ℂ) ^ p.1) (Eventually.of_forall fun h => ?_)
    (fun p _ => ?_) (fun p0 hp0 => ?_)
  · refine Differentiable.differentiableOn ?_
    refine ((differentiable_const _).mul ((hd h).comp differentiable_snd)).mul ?_
    intro p
    exact DifferentiableAt.const_cpow differentiableAt_fst (Or.inl (Complex.ofReal_ne_zero.2 (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h).ne'))
  · exact ((hA.1.mul (hm p.2)).mul (RankinSelbergTheory.LocalIntegrandEulerProduct.cpow_cont p.1).measurable).aestronglyMeasurable
  · obtain ⟨σ1, h1, h1'⟩ := EReal.lt_iff_exists_real_btwn.1 hp0.1
    have h1'' : σ1 < p0.1.re := EReal.coe_lt_coe_iff.1 h1'
    set σ2 := p0.1.re + 1
    have S : {p : ℂ × E | σ1 < p.1.re ∧ p.1.re < σ2 ∧ p.2 ∈ V} ∈ 𝓝 p0 :=
      ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
        ((isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).inter (hV.preimage continuous_snd))).mem_nhds
        ⟨h1'', by simp [σ2], hp0.2⟩
    have HN := fun u (hu : IsArchimedeanUnitriangular u) g => unipotentInfHeight_unipotent_mul (K := K) (m := m) r hu g
    have I : ∀ σ : ℝ, σ1 ≤ σ → Integrable (fun h => ‖A h‖ * htN r h * adI h ^ σ) ν := fun σ hσ =>
      hA.2 r σ (lt_of_lt_of_le h1 (EReal.coe_le_coe_iff.2 hσ)) (htN r) (measurable_unipotentInfHeight r) HN fun g => ⟨unipotentInfHeight_nonneg r g, unipotentInfHeight_le_height_pow r g⟩
    refine ⟨_, S, fun h => C * (‖A h‖ * htN r h * adI h ^ σ1 + ‖A h‖ * htN r h * adI h ^ σ2),
      ((I σ1 le_rfl).add (I σ2 (by simp only [σ2]; linarith))).const_mul C, Eventually.of_forall fun h p hp => ?_⟩
    have a0 := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos a0]
    have w1 := hb p.2 hp.2.2 h
    have c0 : 0 ≤ C * htN r h := (norm_nonneg _).trans w1
    have r2 := rpow_le_two a0 hp.1.le hp.2.1.le
    calc ‖A h‖ * ‖W p.2 h‖ * adI h ^ p.1.re ≤ ‖A h‖ * (C * htN r h) * adI h ^ p.1.re := by gcongr
      _ ≤ ‖A h‖ * (C * htN r h) * (adI h ^ σ1 + adI h ^ σ2) := by gcongr
      _ = _ := by ring
end ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
end
end
section
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory
variable {n m : ℕ}

theorem le_swap {K : Type} [Field K] [NumberField K] {v : RankinSelbergTheory.Pl K} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)}
    {ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) v)} {ψ P Pd ε} (h : n ≠ m) (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ' ρ ψ P Pd ε := by
  rcases L with ⟨l, L⟩ | ⟨l, L⟩ | ⟨e, L⟩
  · exact .inr (.inl ⟨l, L⟩)
  · exact .inl ⟨l, L⟩
  · exact absurd e.symm h

theorem gam_swap {k : CharactersWithLocalConditions.Fld} [NumberField k] {ρ : Cusp k (Fin n)} {π : Cusp k (Fin m)} {a b : ℂ → ℂ} (h : n ≠ m)
    (G : RankinSelbergTheory.Gam ρ π a b) : RankinSelbergTheory.Gam π ρ a b := by
  obtain ⟨da, db, a0, b0, H⟩ := G
  exact ⟨da, db, a0, b0, fun P Pd ε J => H P Pd ε fun v => le_swap (Ne.symm h) (J v)⟩

theorem prod_realGammaFactor_swap {k : Type} [Field k] [NumberField k] (e : RP k → Fin n → ℕ) (u : RP k → Fin n → ℂ)
    (e' : RP k → Fin m → ℕ) (u' : RP k → Fin m → ℂ) (s : ℂ) :
    (∏ w, ∏ j, ∏ i, BaseChangeAndInduction.gR (e' w j + e w i) (u' w j + u w i) s) = ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gR (e w i + e' w j) (u w i + u' w j) s := by
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [add_comm (e' w j), add_comm (u' w j)]

theorem prod_complexGammaFactor_swap {k : Type} [Field k] [NumberField k] (l : CP k → Fin n → ℤ) (z : CP k → Fin n → ℂ)
    (l' : CP k → Fin m → ℤ) (z' : CP k → Fin m → ℂ) (s : ℂ) :
    (∏ w, ∏ j, ∏ i, BaseChangeAndInduction.gC (l' w j + l w i) (z' w j + z w i) s) = ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i + l' w j) (z w i + z' w j) s := by
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [add_comm (l' w j), add_comm (z' w j)]

theorem tateGammaProduct_swap {k : Type} [Field k] [NumberField k] (e : RP k → Fin n → ℕ) (l : CP k → Fin n → ℤ) (μ : Par k n)
    (e' : RP k → Fin m → ℕ) (l' : CP k → Fin m → ℤ) (μ' : Par k m) : TateGammaProduct e' l' μ' e l μ = TateGammaProduct e l μ e' l' μ' := by
  funext s; unfold TateGammaProduct; rw [prod_realGammaFactor_swap, prod_complexGammaFactor_swap]

theorem exists_haarMeasure_archimedeanUnipotent (K : Type) [Field K] [NumberField K] (m : ℕ) : ∃ l : Measure (ArchUnipotent K m), l.IsHaarMeasure :=
  ⟨Measure.haar, inferInstance⟩

theorem gam_ex {k : CharactersWithLocalConditions.Fld} [NumberField k] (ρ : Cusp k (Fin n)) (χ : Cusp k (Fin 1)) (hn : 0 < n) (uρ : ρ.Unitary)
    (uχ : χ.Unitary) : ∃ a b, RankinSelbergTheory.Gam ρ χ a b := by
  obtain ⟨a, b, h⟩ := RankinSelbergTheory.Main.fe k n 1 ρ χ hn one_pos uρ uχ
  exact ⟨a, b, h ρ χ uρ uχ (RankinSelbergTheory.WhittakerModels.same_self ρ) (RankinSelbergTheory.WhittakerModels.same_self χ)⟩
end ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
end
end
section
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory BaseChangeAndInduction
variable {n m : ℕ}

theorem cone_mono {K : Type} [Field K] [NumberField K] {c c' : ℝ} (h : c ≤ c') {μ : Par K m} (hμ : Cone c' μ) : Cone c μ :=
  fun i j hij => ⟨fun w => h.trans ((hμ i j hij).1 w), fun w => h.trans ((hμ i j hij).2 w)⟩

theorem setup {k : CharactersWithLocalConditions.Fld} [NumberField k] (hW : EntireWhittakerFamily) (hGX : CommonArchimedeanIntegrals) (hU : Uniq) (hH : HeckeCharacterCuspInduced)
    (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m)) (e u l z e' u' l' z') (a b : ℂ → ℂ)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (uρ : ρ.Unitary) (uπ : π.Unitary) (Iρ : RankinSelbergTheory.Ind ρ e u l z)
    (Iπ : RankinSelbergTheory.Ind π e' u' l' z') (G : RankinSelbergTheory.Gam ρ π a b) (P : ℂ → Prop)
    (hP : ∀ (μ : Par k m) (χ : Fin m → Hecke k) (s : Fin m → ℂ) (a b : Fin m → ℂ → ℂ), HasHeckeFamilyInfinityType χ s e' l' μ →
      (∀ j, RankinSelbergTheory.Gam ρ (χ j).cusp (a j) (b j)) → ∃ C, P C ∧ C ≠ 0 ∧ ∀ t, (∏ j, a j (t + s j)) * TateProductDenominator e l u z e' l' μ t =
        C * (∏ j, b j (t + s j)) * TateProductNumerator e l u z e' l' μ t) :
    ∃ (Ψ Ψd : Par k m → ℂ → ℂ) (X R : ℝ), ‖((u', z') : Par k m)‖ < R ∧
      (∀ s : ℂ, X < s.re → DifferentiableOn ℂ (fun μ => Ψ μ s) (Metric.ball 0 R)) ∧
      (∀ s : ℂ, DifferentiableOn ℂ (fun μ => Ψd μ s) (Metric.ball 0 R)) ∧
      (∀ F : Par k m → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) → (∀ μ ∈ Metric.ball (0 : Par k m) R,
        (∃ C, P C ∧ C ≠ 0 ∧ ∀ t : ℂ, X < t.re →
          C * TateProductNumerator e l u z e' l' μ t * Ψ μ t = sgP e' l' ^ (n - 1) * Ψd μ (1 - t) * TateProductDenominator e l u z e' l' μ t) → F μ = 0) →
        F (u', z') = 0) ∧
      (∃ x : ℝ, ∀ t : ℂ, x < t.re → a t * Ψ (u', z') t = sgP e' l' ^ (n - 1) * Ψd (u', z') (1 - t) * b t) ∧
      Differentiable ℂ (Ψd (u', z')) ∧ Ψd (u', z') ≠ 0 := by
  obtain ⟨lN, hlN⟩ := exists_haarMeasure_archimedeanUnipotent k m
  obtain ⟨w, c, wd, wp, wb, wc, wJ, wF, wJac⟩ := hW k m π e' u' l' z' lN hm uπ Iπ hlN
  obtain ⟨ν, A, B, x, c₂, hA, hB, hB0, hπ, hE⟩ := hGX k n m ρ (w (u', z')) lN hm hmn uρ wc (wp _).2.1 wJ hlN
  obtain ⟨R₀, hR₀⟩ := hU k m e' l' (max c c₂)
  set R := max R₀ (‖((u', z') : Par k m)‖ + 1) with hRdef
  obtain ⟨C₀, r, hC₀⟩ := wb R
  obtain ⟨C₁, hC₁⟩ := height_antidiagonal_mul_invTranspose_le (K := k) (m := m)
  set Ψ : Par k m → ℂ → ℂ := fun μ t => ArchimedeanZetaIntegral ν A (w μ) t with hΨ
  set Ψd : Par k m → ℂ → ℂ := fun μ t => ArchimedeanZetaIntegral ν B (fun h => w μ (ArchimedeanAntidiagonal k m * tI h)) t with hΨd
  have C₀0 : 0 ≤ C₀ := by
    have a := (norm_nonneg _).trans (hC₀ 0 (by rw [norm_zero]; exact le_trans (by positivity) (le_max_right _ _)) 1)
    exact nonneg_of_mul_nonneg_left a (pow_pos (ht_pos _) _)
  have b1 : ∀ μ ∈ Metric.ball (0 : Par k m) R, ∀ g, ‖w μ g‖ ≤ C₀ * htN r g := fun μ hμ g =>
    norm_le_unipotentInfHeight_of_equivariant (wp μ).2.1 (hC₀ μ (le_of_lt (mem_ball_zero_iff.1 hμ))) g
  have b2 : ∀ μ ∈ Metric.ball (0 : Par k m) R, ∀ g, ‖w μ (ArchimedeanAntidiagonal k m * tI g)‖ ≤ C₀ * C₁ ^ r * htN r g := fun μ hμ =>
    norm_le_unipotentInfHeight_of_norm_invariant (fun u hu g => tilde_N (wp μ).2.1 u hu g) fun g => by
      calc ‖w μ (ArchimedeanAntidiagonal k m * tI g)‖ ≤ C₀ * ht (ArchimedeanAntidiagonal k m * tI g) ^ r := hC₀ μ (le_of_lt (mem_ball_zero_iff.1 hμ)) _
        _ ≤ C₀ * (C₁ * ht g) ^ r := by gcongr; exact (ht_pos _).le; exact hC₁ g
        _ = C₀ * C₁ ^ r * ht g ^ r := by ring
  have H1 := differentiableOn_archimedeanZetaIntegral hA Metric.isOpen_ball (fun μ => (wp μ).1) wd b1
  have H2 := differentiableOn_archimedeanZetaIntegral (W := fun μ h => w μ (ArchimedeanAntidiagonal k m * tI h)) hB Metric.isOpen_ball
    (fun μ => (wp μ).1.comp (show Measurable fun h => RankinSelbergTheory.LocalIntegrandEulerProduct.tI h from RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanDualInvolution.measurable)) (fun g => wd _) b2
  set X : ℝ := x r with hX
  have sl1 : ∀ μ ∈ Metric.ball (0 : Par k m) R, DifferentiableOn ℂ (Ψ μ) {t : ℂ | X < t.re} := fun μ hμ =>
    H1.comp (differentiable_id.prodMk (differentiable_const μ)).differentiableOn fun t ht =>
      ⟨by simpa using ht, hμ⟩
  have sl2 : ∀ μ ∈ Metric.ball (0 : Par k m) R, Differentiable ℂ (Ψd μ) := fun μ hμ =>
    differentiableOn_univ.1 (H2.comp (differentiable_id.prodMk (differentiable_const μ)).differentiableOn fun t _ =>
      ⟨EReal.bot_lt_coe _, hμ⟩)
  have sm1 : ∀ s : ℂ, X < s.re → DifferentiableOn ℂ (fun μ => Ψ μ s) (Metric.ball 0 R) := fun s hs =>
    H1.comp ((differentiable_const s).prodMk differentiable_id).differentiableOn fun μ hμ => ⟨by simpa using hs, hμ⟩
  have sm2 : ∀ s : ℂ, DifferentiableOn ℂ (fun μ => Ψd μ s) (Metric.ball 0 R) := fun s =>
    H2.comp ((differentiable_const s).prodMk differentiable_id).differentiableOn fun μ hμ => ⟨EReal.bot_lt_coe _, hμ⟩
  have rel : ∀ μ ∈ Metric.ball (0 : Par k m) R, Cone (max c c₂) μ → (∃ χ s, HasHeckeFamilyInfinityType χ s e' l' μ) →
      ∃ C, P C ∧ C ≠ 0 ∧ ∀ t : ℂ, X < t.re →
        C * TateProductNumerator e l u z e' l' μ t * Ψ μ t = sgP e' l' ^ (n - 1) * Ψd μ (1 - t) * TateProductDenominator e l u z e' l' μ t := by
    rintro μ hμ hc ⟨χ, s, hF⟩
    obtain ⟨f, hf, hfw⟩ := wJac μ (cone_mono (le_max_left _ _) hc)
    have gx : ∀ j, ∃ a b, RankinSelbergTheory.Gam ρ (χ j).cusp a b := fun j =>
      gam_ex ρ (χ j).cusp hn uρ (hH k (χ j) _ _ _ _ (hF j).1 (hF j).2).1
    choose aj bj hG using gx
    obtain ⟨C, hPC, hC0, hHP⟩ := hP μ χ s aj bj hF hG
    have Rl := hE e' l' μ χ s f aj bj (cone_mono (le_max_right _ _) hc) hF hf hG
    rw [← hfw] at Rl
    have dN := Nf_s e l u z e' l' μ
    have dD := Df_s e l u z e' l' μ
    refine ⟨C, hPC, hC0, cont_t (A := fun t => ∏ j, aj j (t + s j)) (B := fun t => ∏ j, bj j (t + s j)) ?_ ?_ hHP Rl⟩
    · exact (((differentiableOn_const C).mul dN.differentiableOn).mul (sl1 μ hμ)).sub
        (((differentiableOn_const _).mul ((sl2 μ hμ).comp ((differentiable_const 1).sub differentiable_id)).differentiableOn).mul
          dD.differentiableOn)
    · exact IsMeromorphicNowhereLocallyZero.prod Finset.univ fun j _ =>
        (isMeromorphicNowhereLocallyZero_of_entire (hG j).2.1 (Function.ne_iff.1 (hG j).2.2.2.1).choose_spec).shift (s j)
  have hμπ : ((u', z') : Par k m) ∈ Metric.ball (0 : Par k m) R := mem_ball_zero_iff.2 (by
    rw [hRdef]; exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  refine ⟨Ψ, Ψd, X, R, mem_ball_zero_iff.1 hμπ, sm1, sm2, fun F hF h0 => ?_, hπ π a b (sgP e' l') uπ wF G (wp _).2.2,
    sl2 _ hμπ, hB0⟩
  exact hR₀ R (le_max_left _ _) F hF (fun μ hμ hc hx => h0 μ hμ (rel μ hμ hc hx)) (u', z') hμπ
end ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
end
end
section
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory BaseChangeAndInduction
variable {n m : ℕ}

theorem centralSign_ne_zero {K : Type} [Field K] [NumberField K] (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) : sgP e l ≠ 0 := by
  unfold sgP
  refine mul_ne_zero ?_ ?_ <;> refine Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
  exacts [pow_ne_zero _ (neg_ne_zero.2 one_ne_zero), zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)]

theorem exists_ne_zero_in_halfPlane_of_meromorphic {g : ℂ → ℂ} (hg : IsMeromorphicNowhereLocallyZero g) (X : ℝ) : ∃ s : ℂ, X < s.re ∧ g s ≠ 0 := by
  have h1 := (isMeromorphicNowhereLocallyZero_iff.1 hg ((X + 1 : ℝ) : ℂ)).2
  have h2 : ∀ᶠ z in 𝓝[≠] ((X + 1 : ℝ) : ℂ), X < z.re := nhdsWithin_le_nhds ((half_open X).mem_nhds (by simp))
  obtain ⟨s, a, b⟩ := (h2.and h1).exists
  exact ⟨s, a, b⟩

theorem gamma_ratio_eq_prod_up_to_const (hW : EntireWhittakerFamily) (hGX : CommonArchimedeanIntegrals) (hU : Uniq) (hH : HeckeCharacterCuspInduced) (hGJ : GodementJacquetGammaFactor) {k : CharactersWithLocalConditions.Fld} [NumberField k]
    (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m)) (e u l z e' u' l' z') (a b : ℂ → ℂ)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (uρ : ρ.Unitary) (uπ : π.Unitary) (Iρ : RankinSelbergTheory.Ind ρ e u l z)
    (Iπ : RankinSelbergTheory.Ind π e' u' l' z') (G : RankinSelbergTheory.Gam ρ π a b) : ∃ c : ℂ, c ≠ 0 ∧
    MeromorphicEq (a / b) fun s => c * (∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gR (e w i + e' w j) (u w i + u' w j) s) *
      ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i + l' w j) (z w i + z' w j) s := by
  obtain ⟨Ψ, Ψd, X, R, hR, sm1, sm2, tr, ⟨x, hx⟩, dΨd, Ψd0⟩ := setup hW hGX hU hH ρ π e u l z e' u' l' z' a b hn hm hmn uρ uπ
    Iρ Iπ G (fun _ => True) fun μ χ s aj bj hF hG => by
      obtain ⟨C, hC, h⟩ := hp e l u z e' l' μ s aj bj fun j =>
        have hχ := hH k (χ j) _ _ _ _ (hF j).1 (hF j).2
        hGJ k n ρ (χ j).cusp e u l z (fun w _ => e' w j) (fun w _ => μ.1 w j - s j) (fun w _ => l' w j)
          (fun w _ => μ.2 w j - s j) (aj j) (bj j) hn uρ hχ.1 Iρ hχ.2 (hG j)
      exact ⟨C, trivial, hC, h⟩
  set σ := sgP e' l' ^ (n - 1)
  set N := TateProductNumerator e l u z e' l'
  set D := TateProductDenominator e l u z e' l'
  have F0 : ∀ s1 s2 : ℂ, X < s1.re → X < s2.re → N (u', z') s1 * Ψ (u', z') s1 * Ψd (u', z') (1 - s2) * D (u', z') s2 =
      N (u', z') s2 * Ψ (u', z') s2 * Ψd (u', z') (1 - s1) * D (u', z') s1 := fun s1 s2 h1 h2 => by
    refine sub_eq_zero.1 (tr (fun μ => N μ s1 * Ψ μ s1 * Ψd μ (1 - s2) * D μ s2 - N μ s2 * Ψ μ s2 * Ψd μ (1 - s1) * D μ s1)
      ((((((Nf_μ e l u z e' l' s1).differentiableOn.mul (sm1 s1 h1)).mul (sm2 _)).mul (Df_μ e l u z e' l' s2).differentiableOn)).sub
        ((((Nf_μ e l u z e' l' s2).differentiableOn.mul (sm1 s2 h2)).mul (sm2 _)).mul (Df_μ e l u z e' l' s1).differentiableOn))
      fun μ hμ ⟨C, _, hC, h⟩ => ?_)
    have a1 := h s1 h1; have a2 := h s2 h2
    refine mul_left_cancel₀ hC ?_
    rw [mul_zero]
    linear_combination (Ψd μ (1 - s2) * D μ s2) * a1 - (Ψd μ (1 - s1) * D μ s1) * a2
  obtain ⟨zd, hzd⟩ := Function.ne_iff.1 Ψd0
  obtain ⟨TD, hTD⟩ := Df_ne e l u z e' l' (u', z')
  obtain ⟨TN, hTN⟩ := Nf_ne e l u z e' l' (u', z')
  have mΨd : IsMeromorphicNowhereLocallyZero fun t => Ψd (u', z') (1 - t) := (isMeromorphicNowhereLocallyZero_of_entire dΨd hzd).refl 1
  have mD : IsMeromorphicNowhereLocallyZero (D (u', z')) := isMeromorphicNowhereLocallyZero_of_entire (Df_s e l u z e' l' _) hTD
  obtain ⟨s2, hs2, h0⟩ := exists_ne_zero_in_halfPlane_of_meromorphic (mΨd.mul mD) X
  obtain ⟨K0, E⟩ := fin (C := Ψd (u', z') (1 - s2) * D (u', z') s2) (K := N (u', z') s2 * Ψ (u', z') s2) G.1 G.2.1
    (Nf_s e l u z e' l' _) (Df_s e l u z e' l' _) G.2.2.2.1 hTN hTD mΨd h0 (pow_ne_zero _ (centralSign_ne_zero e' l'))
    (fun t ht => by linear_combination F0 t s2 ht hs2) hx
  refine ⟨Ψd (u', z') (1 - s2) * D (u', z') s2 * σ / (N (u', z') s2 * Ψ (u', z') s2) / ιc e l e' l', div_ne_zero
    (div_ne_zero (mul_ne_zero h0 (pow_ne_zero _ (centralSign_ne_zero e' l'))) K0) (ιc_ne e l e' l'), E.trans (MeromorphicEq.of_eq fun s => ?_)⟩
  conv_rhs => rw [mul_assoc, prod_tateFactor_eq_numerator_div_denominator, ← mul_assoc, div_mul_cancel₀ _ (ιc_ne e l e' l')]

theorem asmM : GammaFactorsOfWhittakerFamily := by
  intro hW hGX hU hH hJ hGJ k _ n m ρ π e u l z e' u' l' z' a b hn hm uρ uπ Iρ Iπ G
  rcases le_or_gt m n with h | h
  · exact gamma_ratio_eq_prod_up_to_const hW hGX hU hH hGJ ρ π e u l z e' u' l' z' a b hn hm h uρ uπ Iρ Iπ G
  · obtain ⟨c, hc, E⟩ := gamma_ratio_eq_prod_up_to_const hW hGX hU hH hGJ π ρ e' u' l' z' e u l z a b hm hn h.le uπ uρ Iπ Iρ (gam_swap h.ne G)
    exact ⟨c, hc, E.trans (MeromorphicEq.of_eq fun s => by rw [prod_realGammaFactor_swap, prod_complexGammaFactor_swap])⟩
end ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
end
end
section
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory BaseChangeAndInduction
variable {n m : ℕ}

theorem mul_eq_mul_of_meromorphic_div_eq {a b N D : ℂ → ℂ} {ι : ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hN : Differentiable ℂ N)
    (hD : Differentiable ℂ D) (b0 : b ≠ 0) {zD : ℂ} (D0 : D zD ≠ 0) (E : MeromorphicEq (a / b) fun s => ι * (N s / D s)) :
    ∀ s, a s * D s = ι * b s * N s := by
  obtain ⟨zb, hzb⟩ := Function.ne_iff.1 b0
  have mb : IsMeromorphicNowhereLocallyZero b := isMeromorphicNowhereLocallyZero_of_entire hb hzb
  have mD : IsMeromorphicNowhereLocallyZero D := isMeromorphicNowhereLocallyZero_of_entire hD D0
  have E2 : MeromorphicEq (fun s => a s * D s) fun s => ι * b s * N s := (E.and (mb.ne.and mD.ne)).mono fun s ⟨h, p, q⟩ => by
    simp only [Pi.div_apply] at h
    rw [div_eq_iff p] at h
    show a s * D s = ι * b s * N s
    rw [h]; field_simp
  exact congrFun (E2.eq_of_cont (ha.mul hD).continuous ((hb.const_mul ι).mul hN).continuous)

theorem ιc_prod {k : Type} [Field k] [NumberField k] (e : RP k → Fin n → ℕ) (l : CP k → Fin n → ℤ)
    (e' : RP k → Fin m → ℕ) (l' : CP k → Fin m → ℤ) :
    ∏ j, ιc e l (fun w (_ : Fin 1) => e' w j) (fun w _ => l' w j) = ιc e l e' l' := by
  unfold ιc
  simp only [Fin.prod_univ_one]
  rw [Finset.prod_mul_distrib, reord, reord (fun w i j => Complex.I ^ (l w i + l' w j).natAbs)]

theorem gamma_ratio_eq_prod_exact (hW : EntireWhittakerFamily) (hGX : CommonArchimedeanIntegrals) (hU : Uniq) (hH : HeckeCharacterCuspInduced) (hGJ : ExactGodementJacquetGamma) {k : CharactersWithLocalConditions.Fld} [NumberField k]
    (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m)) (e u l z e' u' l' z') (a b : ℂ → ℂ)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (uρ : ρ.Unitary) (uπ : π.Unitary) (Iρ : RankinSelbergTheory.Ind ρ e u l z)
    (Iπ : RankinSelbergTheory.Ind π e' u' l' z') (G : RankinSelbergTheory.Gam ρ π a b) : MeromorphicEq (a / b) (TateGammaProduct e l (u, z) e' l' (u', z')) := by
  obtain ⟨Ψ, Ψd, X, R, hR, sm1, sm2, tr, ⟨x, hx⟩, dΨd, Ψd0⟩ := setup hW hGX hU hH ρ π e u l z e' u' l' z' a b hn hm hmn uρ uπ
    Iρ Iπ G (fun C => C = ιc e l e' l') fun μ χ s aj bj hF hG => by
      have hrel : ∀ j s', aj j s' * ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (1 - s' - (u w i + (μ.1 w j - s j)))) *
          ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (1 - s' - (z w i + (μ.2 w j - s j)))) =
          ιc e l (fun w (_ : Fin 1) => e' w j) (fun w _ => l' w j) * bj j s' *
          ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (s' + (u w i + (μ.1 w j - s j)))) *
          ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (s' + (z w i + (μ.2 w j - s j)))) := fun j s' => by
        have hχ := hH k (χ j) _ _ _ _ (hF j).1 (hF j).2
        have E := hGJ k n 1 ρ (χ j).cusp e u l z (fun w _ => e' w j) (fun w _ => μ.1 w j - s j) (fun w _ => l' w j)
          (fun w _ => μ.2 w j - s j) (aj j) (bj j) hn one_pos rfl uρ hχ.1 Iρ hχ.2 (hG j)
        have E' := mul_eq_mul_of_meromorphic_div_eq (hG j).1 (hG j).2.1 (Nf_s e l u z _ _ _) (Df_s e l u z _ _ _) (hG j).2.2.2.1
          (Df_ne e l u z _ _ _).choose_spec (E.trans (MeromorphicEq.of_eq fun s => prod_tateFactor_eq_numerator_div_denominator e l u z _ _ _ _ s)) s'
        simp only [TateProductNumerator, TateProductDenominator, Fin.prod_univ_one] at E'
        exact E'
      exact ⟨ιc e l e' l', rfl, ιc_ne e l e' l', by
        have := hp' e l u z e' l' μ s aj bj _ hrel
        rwa [ιc_prod] at this⟩
  set σ := sgP e' l' ^ (n - 1)
  set N := TateProductNumerator e l u z e' l'
  set D := TateProductDenominator e l u z e' l'
  set ι := ιc e l e' l'
  have G0 : ∀ s : ℂ, X < s.re → ι * N (u', z') s * Ψ (u', z') s = σ * Ψd (u', z') (1 - s) * D (u', z') s := fun s hs => by
    refine sub_eq_zero.1 (tr (fun μ => ι * N μ s * Ψ μ s - σ * Ψd μ (1 - s) * D μ s)
      ((((differentiableOn_const ι).mul (Nf_μ e l u z e' l' s).differentiableOn).mul (sm1 s hs)).sub
        (((differentiableOn_const σ).mul (sm2 _)).mul (Df_μ e l u z e' l' s).differentiableOn))
      fun μ hμ ⟨C, hPC, hC, h⟩ => ?_)
    subst hPC
    exact sub_eq_zero.2 (h s hs)
  obtain ⟨zd, hzd⟩ := Function.ne_iff.1 Ψd0
  obtain ⟨TD, hTD⟩ := Df_ne e l u z e' l' (u', z')
  obtain ⟨TN, hTN⟩ := Nf_ne e l u z e' l' (u', z')
  have mΨd : IsMeromorphicNowhereLocallyZero fun t => Ψd (u', z') (1 - t) := (isMeromorphicNowhereLocallyZero_of_entire dΨd hzd).refl 1
  have hσ : σ ≠ 0 := pow_ne_zero _ (centralSign_ne_zero e' l')
  obtain ⟨-, E⟩ := fin (C := ι) (K := σ) G.1 G.2.1 (Nf_s e l u z e' l' _) (Df_s e l u z e' l' _) G.2.2.2.1 hTN hTD mΨd
    (ιc_ne e l e' l') hσ G0 hx
  refine E.trans (MeromorphicEq.of_eq fun s => ?_)
  rw [mul_div_cancel_right₀ _ hσ]
  exact (prod_tateFactor_eq_numerator_div_denominator e l u z e' l' u' z' s).symm

theorem asmX : ExactGammaFactorsOfWhittakerFamily := by
  intro hW hGX hU hH hJ hGJ k _ n m ρ π e u l z e' u' l' z' a b hn hm _ uρ uπ Iρ Iπ G
  rcases le_or_gt m n with h | h
  · exact gamma_ratio_eq_prod_exact hW hGX hU hH hGJ ρ π e u l z e' u' l' z' a b hn hm h uρ uπ Iρ Iπ G
  · have E := gamma_ratio_eq_prod_exact hW hGX hU hH hGJ π ρ e' u' l' z' e u l z a b hm hn h.le uπ uρ Iπ Iρ (gam_swap h.ne G)
    rwa [tateGammaProduct_swap] at E
end ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def cF {m : ℕ} (F₀ : ArchimedeanMaximalCompact K m → ℂ) (f : ArchimedeanGL₃ K m → ℂ) (x : ArchimedeanGL₃ K m) : ℂ := ∫ k, F₀ k * f (kI k * x) ∂μK K m
theorem archimedeanEmbedding_one₂ : archimedeanEmbedding (K := K) (Nat.le_succ n) 1 = 1 := by
  show (em (K := K) _ ((1 : ArchimedeanGL₃ K n), (1 : GF K n))).1 = 1
  rw [Prod.mk_one_one, map_one]; rfl
theorem whittaker_WK_norm_le {m : ℕ} {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {B : ℝ} (hB : ∀ g, ‖φ g‖ ≤ B) (α : GF K m) :
    Continuous (fun x : ArchimedeanGL₃ K m => PartialWhittakerCoefficient (χb K false) 1 φ (x, α)) ∧ IsPolynomiallyBounded (fun x : ArchimedeanGL₃ K m => PartialWhittakerCoefficient (χb K false) 1 φ (x, α)) ∧
      IsArchimedeanUnipotentEquivariant false (fun x : ArchimedeanGL₃ K m => PartialWhittakerCoefficient (χb K false) 1 φ (x, α)) ∧ ∀ x, ‖PartialWhittakerCoefficient (χb K false) 1 φ (x, α)‖ ≤ B := by
  have hb : ∀ x, ‖PartialWhittakerCoefficient (χb K false) 1 φ (x, α)‖ ≤ B := fun x => RankinSelbergTheory.C2.norm_partialWhittakerCoefficient_le (L2.ps_χb false) fun u => hB _
  refine ⟨(A1.continuous_partialWhittakerCoefficient (L2.ps_χb false) hφ.cont 1).comp (continuous_id.prodMk continuous_const), ⟨B, 0, fun x => ?_⟩,
    fun u hu x => ?_, hb⟩
  · simpa using hb x
  · have := LocalIntegrandEulerProduct.whittakerCoeff_archimedean_unipotent_mul false hφ hu (x, α)
    simpa using this
variable {ν : Measure (ArchimedeanGL₃ K (n + 1))} [SFinite ν]
theorem int_k {k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} (hkm : Measurable (Function.uncurry k))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N) (g) : Integrable (k g) ν := by
  obtain ⟨C, N, h⟩ := hkd 0
  have := (h g).1
  simp only [pow_zero, mul_one] at this
  exact (integrable_norm_iff (hkm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).1 this
theorem psK_linear_combination {φ : G K (n + 1) → ℂ} {B : ℝ} (hB : ∀ g, ‖φ g‖ ≤ B) (hc : Continuous φ) {κ₁ κ₂ : ArchimedeanGL₃ K (n + 1) → ℂ}
    (h₁ : Integrable κ₁ ν) (h₂ : Integrable κ₂ ν) (a b : ℂ) (y) :
    psK ν (fun x => a * κ₁ x - b * κ₂ x) φ y = a * psK ν κ₁ φ y - b * psK ν κ₂ φ y := by
  have i : ∀ κ : ArchimedeanGL₃ K (n + 1) → ℂ, Integrable κ ν → Integrable (fun x => κ x * φ (y * (x, 1))) ν := fun κ h =>
    h.mul_bdd (c := B) (((continuous_archimedean_right_translate hc).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (.of_forall fun x => hB _)
  simp only [psK, sub_mul, mul_assoc]
  rw [integral_sub ((i _ h₁).const_mul a) ((i _ h₂).const_mul b), integral_const_mul, integral_const_mul]
theorem integral_linear_combination_mul_bounded {X : Type} [MeasurableSpace X] {μ : Measure X} {κ₁ κ₂ G : X → ℂ} (h₁ : Integrable κ₁ μ)
    (h₂ : Integrable κ₂ μ) (hG : AEStronglyMeasurable G μ) {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B) (a b : ℂ) :
    ∫ x, (a * κ₁ x - b * κ₂ x) * G x ∂μ = a * ∫ x, κ₁ x * G x ∂μ - b * ∫ x, κ₂ x * G x ∂μ := by
  have i : ∀ κ : X → ℂ, Integrable κ μ → Integrable (fun x => κ x * G x) μ := fun κ h =>
    h.mul_bdd (c := B) hG (.of_forall fun x => hB _)
  simp only [sub_mul, mul_assoc]
  rw [integral_sub ((i _ h₁).const_mul a) ((i _ h₂).const_mul b), integral_const_mul, integral_const_mul]
theorem rep (hK : KirillovOperatorKernel) (hC : CuspFunctionWhittakerInjectivity) (hCo : SectionCoefficientVector) (π : Cusp K (Fin (n + 1))) (e u l z) (hu : π.Unitary)
    (hI : Ind π e u l z) (hν : ν.IsHaarMeasure) :
    ∃ (f : ArchimedeanGL₃ K (n + 1) → ℂ) (a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ) (Fk : ArchimedeanGL₃ K n → ℂ) (k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ)
      (F₀ : ArchimedeanMaximalCompact K (n + 1) → ℂ) (w : ArchimedeanGL₃ K (n + 1) → ℂ) (C₀ : ℂ),
      Sect e l (u, z) f ∧ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (n + 1)).Test a ∧ Measurable (Function.uncurry k) ∧
      (∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
        ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N) ∧
      (∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
        RightConvolution₃ ν (k g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g) ∧
      Continuous F₀ ∧ Continuous w ∧ w ≠ 0 ∧ Fac false π w ∧ ∀ g, w g = C₀ * ∫ x, k g x * cF F₀ f x ∂ν := by
  obtain ⟨Fk, Fk1, hk⟩ := hK K n false ν hν
  obtain ⟨φ, f, a, w, W, M, hφ, hf, ha, hwc, hw0, hfac, hW1, hrep, hM, hη⟩ :=
    hCo K (n + 1) π e u l z ν n.succ_pos hu hI hν
  obtain ⟨k, hkm, hkd, hkW⟩ := hk a ha
  obtain ⟨B, hB0⟩ := hφ.bd 0
  have hB : ∀ g, ‖φ g‖ ≤ B := A1.RightDerivativesBounded.norm hB0
  have ik := int_k hkm hkd
  have wh : ∀ g h α, PartialWhittakerCoefficient (χb K false) 1 (psK ν (k g) φ) (archimedeanEmbedding (Nat.le_succ n) h, α) =
      Fk h * (w g * ∏ᶠ v, W v (Loc.cp v α)) := by
    intro g h α
    obtain ⟨c1, c2, c3, c4⟩ := whittaker_WK_norm_le hφ hB α
    rw [whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) (ik g) hφ.cont hB]
    have := hkW _ c1 c2 c3 g h
    simp only [RightConvolution₃] at this
    simp only [Prod.mk_mul_mk, mul_one, this, hrep g α, pW]
  have key : ∀ g g0 y, w g0 * psK ν (k g) φ y = w g * psK ν (k g0) φ y := by
    intro g g0
    have i' : Integrable (fun x => w g0 * k g x - w g * k g0 x) ν := ((ik g).const_mul (w g0)).sub ((ik g0).const_mul (w g))
    have hz := hC K n false (psK ν (fun x => w g0 * k g x - w g * k g0 x) φ) (cuspidal_kernelSmoothing i' hφ.toCu hB) fun h α => by
      obtain ⟨c1, c2, c3, c4⟩ := whittaker_WK_norm_le hφ hB α
      rw [whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) i' hφ.cont hB, integral_linear_combination_mul_bounded (ik g) (ik g0)
        ((c1.comp (continuous_const_mul (archimedeanEmbedding (Nat.le_succ n) h))).aestronglyMeasurable.congr (.of_forall fun x => by
          simp [Prod.mk_mul_mk]))
        (fun x => by simpa [Prod.mk_mul_mk] using c4 (archimedeanEmbedding (Nat.le_succ n) h * x)),
        ← whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) (ik g) hφ.cont hB, ← whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) (ik g0) hφ.cont hB, wh, wh]
      ring
    intro y
    have := congrFun hz y
    rw [psK_linear_combination hB hφ.cont (ik g) (ik g0)] at this
    simpa [sub_eq_zero] using this
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hw0
  have hy : ∃ y, ∫ x, k g0 x * φ (y * (x, 1)) ∂ν ≠ 0 := by
    by_contra hc
    push Not at hc
    have z : psK ν (k g0) φ = 0 := funext hc
    have := wh g0 1 1
    rw [z, Fk1] at this
    simp only [map_one, hW1, finprod_one, mul_one, one_mul] at this
    exact hg0 (by rw [← this]; simp [PartialWhittakerCoefficient])
  have := hM
  obtain ⟨η, F₀, hηi, hF₀, hcη, hne⟩ := hη (k g0) (ik g0) hy
  have hI : ∀ g, ∫ y, psK ν (k g) φ y.1 * η y ∂M = ∫ x, k g x * cF F₀ f x ∂ν := fun g => by
    rw [fubini_kernel_convolution (ik g) hφ.cont hB M continuous_subtype_val.measurable hηi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [cF, ← hcη, ← integral_const_mul, mul_assoc]
  have hI' : ∀ g, w g0 * ∫ y, psK ν (k g) φ y.1 * η y ∂M = w g * ∫ y, psK ν (k g0) φ y.1 * η y ∂M := fun g => by
    simp only [← integral_const_mul, ← mul_assoc, key g g0]
  refine ⟨f, a, Fk, k, F₀, w, w g0 / ∫ x, k g0 x * cF F₀ f x ∂ν, hf, ha, hkm, hkd, hkW, hF₀, hwc, hw0, hfac, fun g => ?_⟩
  have h1 := hI' g
  rw [hI, hI] at h1
  have hne' : ∫ y, psK ν (k g0) φ y.1 * η y ∂M ≠ 0 := hne
  rw [hI] at hne'
  rw [div_mul_eq_mul_div, eq_div_iff hne', h1]
end ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open AutomorphicRepresentationsGL RankinSelbergTheory
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem continuous_maximalCompactInclusion₂ : Continuous (kI : ArchimedeanMaximalCompact K m → ArchimedeanGL₃ K m) := by
  unfold kI; fun_prop
theorem exists_ht_kI_bound : ∃ Kb : ℝ, ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb := by
  obtain ⟨Kb, h⟩ := (isCompact_range (ht_cont.comp (continuous_maximalCompactInclusion₂ (K := K) (m := m)))).bddAbove
  exact ⟨Kb, fun k => h (mem_range_self k)⟩
instance : IsFiniteMeasure (μK K m) := by unfold μK; infer_instance
theorem F0_bd {F₀ : ArchimedeanMaximalCompact K m → ℂ} (h : Continuous F₀) : ∃ B, ∀ k, ‖F₀ k‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_range h.norm).bddAbove
  exact ⟨B, fun k => hB (mem_range_self k)⟩
variable {F₀ : ArchimedeanMaximalCompact K m → ℂ} {f : ArchimedeanGL₃ K m → ℂ} {C B0 Kb : ℝ} {r : ℕ}
theorem height_compact_mul_le (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb) (k : ArchimedeanMaximalCompact K m) (x : ArchimedeanGL₃ K m) : ht (kI k * x) ≤ Kb * ht x :=
  (ht_mul _ _).trans (mul_le_mul_of_nonneg_right (hKb k) (ht_pos _).le)
theorem cF_pointwise (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb)
    (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) {x : ArchimedeanGL₃ K m} {y : ℝ} (hxy : ht x ≤ y) (k : ArchimedeanMaximalCompact K m) :
    ‖F₀ k * f (kI k * x)‖ ≤ B0 * C * (Kb * y) ^ r := by
  have c0 := C_nonneg hf
  have b0 : 0 ≤ B0 := (norm_nonneg _).trans (hF₀ 1)
  have k0 : 0 ≤ Kb := (ht_pos _).le.trans (hKb 1)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hF₀ k) ((hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le
    ((height_compact_mul_le hKb k x).trans (mul_le_mul_of_nonneg_left hxy k0)) r) c0)) (norm_nonneg _) b0
theorem cF_bound (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb)
    (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) (x : ArchimedeanGL₃ K m) :
    ‖cF F₀ f x‖ ≤ (B0 * Kb ^ r * (μK K m).real univ) * C * ht x ^ r := by
  refine (norm_integral_le_of_norm_le_const (.of_forall fun k => cF_pointwise hF₀ hKb hf le_rfl k)).trans (le_of_eq ?_)
  rw [mul_pow]; ring
theorem continuous_extendedFunction (hF₀c : Continuous F₀) (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb)
    (hc : Continuous f) (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) : Continuous (cF F₀ f) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have ev : ∀ᶠ x in 𝓝 x0, ht x ≤ ht x0 + 1 :=
    (ht_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (ht x0)))).mono fun g h => h.le
  show ContinuousAt (fun x => ∫ k, F₀ k * f (kI k * x) ∂μK K m) x0
  refine continuousAt_of_dominated (bound := fun _ => B0 * C * (Kb * (ht x0 + 1)) ^ r)
    (.of_forall fun x => (hF₀c.mul (hc.comp (continuous_maximalCompactInclusion₂.mul continuous_const))).aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun k => (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))).continuousAt)
  filter_upwards [ev] with x hx
  exact .of_forall fun k => cF_pointwise hF₀ hKb hf hx k
variable {F : Par K m → ArchimedeanGL₃ K m → ℂ}
theorem norm_ball {μ₀ μ : Par K m} (h : μ ∈ Metric.ball μ₀ 1) : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
  have := mem_ball_iff_norm.1 h
  linarith [norm_le_norm_add_norm_sub' μ μ₀]
theorem cF_holomorphic (hd : ∀ g, Differentiable ℂ fun μ => F μ g) (hc : ∀ μ, Continuous (F μ))
    (hb : ∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖F μ g‖ ≤ C * ht g ^ r) (hF₀c : Continuous F₀)
    (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb) (x : ArchimedeanGL₃ K m) :
    Differentiable ℂ fun μ => cF F₀ (F μ) x := by
  have := holInt (ν := μK K m) isOpen_univ (fun μ k => F₀ k * F μ (kI k * x))
    (.of_forall fun k => ((hd _).const_mul _).differentiableOn)
    (fun μ _ => (hF₀c.mul ((hc μ).comp (continuous_maximalCompactInclusion₂.mul continuous_const))).aestronglyMeasurable)
    fun μ₀ _ => by
      obtain ⟨C, r, h⟩ := hb (‖μ₀‖ + 1)
      exact ⟨_, Metric.ball_mem_nhds μ₀ one_pos, fun _ => B0 * C * (Kb * ht x) ^ r, integrable_const _,
        .of_forall fun k μ hμ => cF_pointwise hF₀ hKb (h μ (norm_ball hμ)) le_rfl k⟩
  exact fun μ => (this.differentiableAt (isOpen_univ.mem_nhds (mem_univ μ)))
variable {ν : Measure (ArchimedeanGL₃ K m)} [SFinite ν] {k : ArchimedeanGL₃ K m → ArchimedeanGL₃ K m → ℂ}
theorem w_hol (hkm : Measurable (Function.uncurry k))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (hd : ∀ g, Differentiable ℂ fun μ => F μ g) (hc : ∀ μ, Continuous (F μ))
    (hb : ∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖F μ g‖ ≤ C * ht g ^ r) (hF₀c : Continuous F₀)
    (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb) (g : ArchimedeanGL₃ K m) :
    Differentiable ℂ fun μ => ∫ x, k g x * cF F₀ (F μ) x ∂ν := by
  have hkg : Measurable (k g) := hkm.comp measurable_prodMk_left
  have := holInt (ν := ν) isOpen_univ (fun μ x => k g x * cF F₀ (F μ) x)
    (.of_forall fun x => ((cF_holomorphic hd hc hb hF₀c hF₀ hKb x).const_mul _).differentiableOn)
    (fun μ _ => by
      obtain ⟨C, r, h⟩ := hb ‖μ‖
      exact hkg.aestronglyMeasurable.mul (continuous_extendedFunction hF₀c hF₀ hKb (hc μ) (h μ le_rfl)).aestronglyMeasurable)
    fun μ₀ _ => by
      obtain ⟨C, r, h⟩ := hb (‖μ₀‖ + 1)
      obtain ⟨C', N, h'⟩ := hkd r
      refine ⟨_, Metric.ball_mem_nhds μ₀ one_pos, fun x => (B0 * Kb ^ r * (μK K m).real univ * C) * (‖k g x‖ * ht x ^ r),
        ((h' g).1.const_mul _), .of_forall fun x μ hμ => ?_⟩
      rw [norm_mul]
      have := cF_bound hF₀ hKb (h μ (norm_ball hμ)) x
      calc ‖k g x‖ * ‖cF F₀ (F μ) x‖ ≤ ‖k g x‖ * (B0 * Kb ^ r * (μK K m).real univ * C * ht x ^ r) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
  exact fun μ => (this.differentiableAt (isOpen_univ.mem_nhds (mem_univ μ)))
theorem w_bd (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (hb : ∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖F μ g‖ ≤ C * ht g ^ r)
    (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb) (R : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖∫ x, k g x * cF F₀ (F μ) x ∂ν‖ ≤ C * ht g ^ N := by
  obtain ⟨C0, r, h0⟩ := hb R
  have h : ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖F μ g‖ ≤ max C0 0 * ht g ^ r := fun μ hμ g =>
    (h0 μ hμ g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (ht_pos _).le _))
  obtain ⟨C', N, h'⟩ := hkd r
  set D := B0 * Kb ^ r * (μK K m).real univ * max C0 0
  have d0 : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hF₀ 1))
    (pow_nonneg ((ht_pos _).le.trans (hKb 1)) _)) measureReal_nonneg) (le_max_right _ _)
  refine ⟨D * C', N, fun μ hμ g => ?_⟩
  calc ‖∫ x, k g x * cF F₀ (F μ) x ∂ν‖ ≤ ∫ x, D * (‖k g x‖ * ht x ^ r) ∂ν :=
        norm_integral_le_of_norm_le ((h' g).1.const_mul D) (.of_forall fun x => by
          rw [norm_mul]
          have := cF_bound hF₀ hKb (h μ hμ) x
          calc ‖k g x‖ * ‖cF F₀ (F μ) x‖ ≤ ‖k g x‖ * (D * ht x ^ r) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
            _ = _ := by ring)
    _ = D * ∫ x, ‖k g x‖ * ht x ^ r ∂ν := integral_const_mul _ _
    _ ≤ D * (C' * ht g ^ N) := mul_le_mul_of_nonneg_left (h' g).2 d0
    _ = _ := by ring
theorem w_meas (hkm : Measurable (Function.uncurry k)) {c : ArchimedeanGL₃ K m → ℂ} (hc : Continuous c) :
    Measurable fun g => ∫ x, k g x * c x ∂ν :=
  (StronglyMeasurable.integral_prod_right (f := fun g x => k g x * c x)
    (hkm.mul (hc.measurable.comp measurable_snd)).stronglyMeasurable).measurable
end ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {ν : Measure (ArchimedeanGL₃ K m)} [SFinite ν]
theorem testFunction_measurable_and_integrable_mul_height_pow [IsFiniteMeasureOnCompacts ν] {a : ArchimedeanMatrixAlgebra₂ K m → ℂ} (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a) (r : ℕ) :
    AEStronglyMeasurable (fun x => a (rI x)) ν ∧ Integrable (fun x => ‖a (rI x)‖ * ht x ^ r) ν := by
  have c : Continuous fun x : ArchimedeanGL₃ K m => a (rI x) := ha.cont
  refine ⟨c.aestronglyMeasurable, (c.norm.mul (ht_cont.pow r)).integrable_of_hasCompactSupport ?_⟩
  exact (ha.2.norm.mul_right (f' := fun x : ArchimedeanGL₃ K m => ht x ^ r))
variable {lN : Measure (ArchUnipotent K m)} [SFinite lN]
theorem jac_lin {f₁ f₂ : ArchimedeanGL₃ K m → ℂ} {y : ArchimedeanGL₃ K m} (h₁ : Integrable (fun u : ArchUnipotent K m => f₁ (ArchimedeanAntidiagonal K m * u.1 * y)) lN)
    (h₂ : Integrable (fun u : ArchUnipotent K m => f₂ (ArchimedeanAntidiagonal K m * u.1 * y)) lN) (a b : ℂ) :
    Jac lN (fun x => a * f₁ x - b * f₂ x) y = a * Jac lN f₁ y - b * Jac lN f₂ y :=
  integral_linear_combination_mul_bounded (G := fun u : ArchUnipotent K m => conj (cb false u.1)) h₁ h₂
    (Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp continuous_subtype_val)).aestronglyMeasurable
    (fun u => by rw [Complex.norm_conj, LocalIntegrandEulerProduct.norm_archimedeanCharacter]) a b
theorem jac_smul (f₁ : ArchimedeanGL₃ K m → ℂ) (a : ℂ) (y : ArchimedeanGL₃ K m) : Jac lN (fun x => a * f₁ x) y = a * Jac lN f₁ y := by
  simp only [Jac, mul_assoc, integral_const_mul]
theorem norm_jacquetIntegral_le_height_pow {f : ArchimedeanGL₃ K m → ℂ} {C : ℝ} {r : ℕ} (h : ∀ g, Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧
    ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * ht g ^ r) (g : ArchimedeanGL₃ K m) : ‖Jac lN f g‖ ≤ C * ht g ^ r :=
  (norm_integral_le_of_norm_le (h g).1.norm (.of_forall fun u => by
    rw [norm_mul, Complex.norm_conj, LocalIntegrandEulerProduct.norm_archimedeanCharacter, mul_one])).trans (h g).2
variable {F₀ : ArchimedeanMaximalCompact K m → ℂ} {f : ArchimedeanGL₃ K m → ℂ} {C B0 Kb : ℝ} {r : ℕ} {k : ArchimedeanGL₃ K m → ArchimedeanGL₃ K m → ℂ}
theorem fubini_kernel_maximalCompact (hkm : Measurable (Function.uncurry k)) (hF₀c : Continuous F₀) (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0)
    (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb) (hc : Continuous f) (hf : ∀ g, ‖f g‖ ≤ C * ht g ^ r) (g : ArchimedeanGL₃ K m)
    (hk : Integrable (fun x => ‖k g x‖ * ht x ^ r) ν) :
    ∫ x, k g x * cF F₀ f x ∂ν = ∫ k', F₀ k' * RightConvolution₃ ν (k g) f (kI k') ∂μK K m := by
  have hkg : Measurable (k g) := hkm.comp measurable_prodMk_left
  have hG : Integrable (fun z : ArchimedeanGL₃ K m × ArchimedeanMaximalCompact K m => k g z.1 * (F₀ z.2 * f (kI z.2 * z.1))) (ν.prod (μK K m)) := by
    refine ((hk.mul_prod (integrable_const (1 : ℝ))).const_mul (B0 * C * Kb ^ r)).mono'
      (hkg.aestronglyMeasurable.comp_fst.mul (Continuous.aestronglyMeasurable (by
        exact hF₀c.comp continuous_snd |>.mul (hc.comp ((continuous_maximalCompactInclusion₂.comp continuous_snd).mul continuous_fst)))))
      (.of_forall fun z => ?_)
    rw [norm_mul]
    have := cF_pointwise hF₀ hKb hf le_rfl z.2 (x := z.1)
    calc ‖k g z.1‖ * ‖F₀ z.2 * f (kI z.2 * z.1)‖ ≤ ‖k g z.1‖ * (B0 * C * (Kb * ht z.1) ^ r) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  simp only [cF, RightConvolution₃, ← integral_const_mul]
  rw [integral_integral_swap hG]
  refine integral_congr_ae (.of_forall fun k' => integral_congr_ae (.of_forall fun x => ?_))
  ring
theorem cone {n : ℕ} {ν : Measure (ArchimedeanGL₃ K (n + 1))} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {lN : Measure (ArchUnipotent K (n + 1))} [SFinite lN] {F₀ : ArchimedeanMaximalCompact K (n + 1) → ℂ} {f : ArchimedeanGL₃ K (n + 1) → ℂ}
    {k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} {a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ} {Fk : ArchimedeanGL₃ K n → ℂ} {e l μ}
    (hkm : Measurable (Function.uncurry k))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (n + 1)).Test a)
    (hkW : ∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
      RightConvolution₃ ν (k g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g)
    (hF₀c : Continuous F₀) (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := n + 1) k) ≤ Kb)
    (hJ : ∀ f', Sect (K := K) e l μ f' → Continuous (Jac lN f') ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f') ∧ ∃ (C : ℝ) (r : ℕ), ∀ g,
      Integrable (fun u : ArchUnipotent K (n + 1) => f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)) lN ∧
        ∫ u, ‖f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)‖ ∂lN ≤ C * ht g ^ r)
    (hP : ∀ f', Sect (K := K) e l μ f' → (∀ h, Jac lN f' (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f' = 0)
    (hf : Sect e l μ f) (hfb : ∀ g, ‖f g‖ ≤ C * ht g ^ r) :
    ∃ f', Sect e l μ f' ∧ ∀ g, ∫ x, k g x * cF F₀ f x ∂ν = Jac lN f' g := by
  obtain ⟨Jc, JN, CJ, rJ, hJb⟩ := hJ f hf
  have hkm' : ∀ g, AEStronglyMeasurable (k g) ν := fun g => (hkm.comp measurable_prodMk_left).aestronglyMeasurable
  have hkr : ∀ r g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν := fun r g => by
    obtain ⟨_, _, h⟩ := hkd r; exact (h g).1
  obtain ⟨ham, _⟩ := testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha 0
  have har : ∀ r, Integrable (fun x => ‖a (rI x)‖ * ht x ^ r) ν := fun r => (testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha r).2
  have Rs : ∀ g, Sect e l μ (RightConvolution₃ ν (k g) f) := fun g => rk_sect hf hfb (hkm' g) (hkr r g)
  have Ras : Sect e l μ (RightConvolution₃ ν (fun x => a (rI x)) f) := rk_sect hf hfb ham (har r)
  have jg : ∀ g y, Jac lN (RightConvolution₃ ν (k g) f) y = RightConvolution₃ ν (k g) (Jac lN f) y := fun g y =>
    jac_rk hf.1 hJb (hkm' g) (hkr rJ g) y
  have ja : ∀ y, Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) y = RightConvolution₃ ν (fun x => a (rI x)) (Jac lN f) y := fun y =>
    jac_rk hf.1 hJb ham (har rJ) y
  have k1 : ∀ g h, Jac lN (RightConvolution₃ ν (k g) f) (archimedeanEmbedding (Nat.le_succ n) h) =
      Fk h * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g := fun g h => by
    rw [jg, ja, hkW _ Jc ⟨CJ, rJ, norm_jacquetIntegral_le_height_pow hJb⟩ JN]
  set J := fun g => Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g with hJd
  have ii : ∀ g y, Integrable (fun u : ArchUnipotent K (n + 1) => RightConvolution₃ ν (k g) f (ArchimedeanAntidiagonal K (n + 1) * u.1 * y)) lN := fun g y => by
    obtain ⟨_, _, _, _, h⟩ := hJ _ (Rs g); exact (h y).1
  have k2 : ∀ g g1 x, J g1 * RightConvolution₃ ν (k g) f x = J g * RightConvolution₃ ν (k g1) f x := fun g g1 x => by
    have := hP _ (sect_lin (Rs g) (Rs g1) (J g1) (J g)) fun h => by
      rw [jac_lin (ii g _) (ii g1 _), k1, k1]; ring
    simpa [sub_eq_zero] using congrFun this x
  have fI : ∀ g, ∫ x, k g x * cF F₀ f x ∂ν = ∫ k', F₀ k' * RightConvolution₃ ν (k g) f (kI k') ∂μK K (n + 1) := fun g =>
    fubini_kernel_maximalCompact hkm hF₀c hF₀ hKb hf.1 hfb g (hkr r g)
  by_cases hz : ∃ g1, J g1 ≠ 0
  · obtain ⟨g1, h1⟩ := hz
    refine ⟨fun x => ((∫ x, k g1 x * cF F₀ f x ∂ν) / J g1) * RightConvolution₃ ν (fun x => a (rI x)) f x, sect_smul Ras _,
      fun g => ?_⟩
    rw [jac_smul, fI, fI]
    have : J g1 * ∫ k', F₀ k' * RightConvolution₃ ν (k g) f (kI k') ∂μK K (n + 1) =
        J g * ∫ k', F₀ k' * RightConvolution₃ ν (k g1) f (kI k') ∂μK K (n + 1) := by
      simp only [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun k' => by
        show J g1 * (F₀ k' * _) = J g * (F₀ k' * _)
        rw [mul_left_comm, k2 g g1, mul_left_comm])
    show _ = _ / J g1 * J g
    field_simp
    linear_combination this
  · push Not at hz
    refine ⟨0, sect_zero, fun g => ?_⟩
    have : RightConvolution₃ ν (k g) f = 0 := hP _ (Rs g) fun h => by rw [k1]; simp [← hJd, hz g]
    rw [fI, this]
    simp [Jac]
end ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem val_mI_fst_eq_neg_one (w : RP K) : ((mI K m).1 w).val = -1 := by
  simp only [mI, rationalToAdelicGL₄]
  simp
  ext i j
  simp [Matrix.neg_apply, Matrix.one_apply]
theorem val_mI_snd_eq_neg_one (w : CP K) : ((mI K m).2 w).val = -1 := by
  simp only [mI, rationalToAdelicGL₄]
  simp
  ext i j
  simp [Matrix.neg_apply, Matrix.one_apply]
theorem mI_mul_comm (g : ArchimedeanGL₃ K m) : mI K m * g = g * mI K m := by
  refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)
  · simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, val_mI_fst_eq_neg_one, neg_mul, one_mul, mul_neg, mul_one]
  · simp only [Prod.snd_mul, Pi.mul_apply, Units.val_mul, val_mI_snd_eq_neg_one, neg_mul, one_mul, mul_neg, mul_one]
theorem inArchimedeanBorel_neg_one : InArchimedeanBorel (mI K m) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rw [val_mI_fst_eq_neg_one]; intro i j h; simp only [Matrix.neg_apply, neg_eq_zero]; exact Matrix.one_apply_ne (ne_of_gt (show j < i from h))
  · rw [val_mI_snd_eq_neg_one]; intro i j h; simp only [Matrix.neg_apply, neg_eq_zero]; exact Matrix.one_apply_ne (ne_of_gt (show j < i from h))
theorem borelCharacter_neg_one (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m) : cBI e l μ (mI K m) = sgP e l := by
  unfold cBI sgP
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, val_mI_fst_eq_neg_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [chR]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, val_mI_snd_eq_neg_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [chC]
theorem jac_sign {lN : Measure (ArchUnipotent K m)} {e l μ} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect (K := K) e l μ f) (g : ArchimedeanGL₃ K m) :
    Jac lN f (mI K m * g) = sgP e l * Jac lN f g := by
  simp only [Jac, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show f _ * _ = _
  rw [show ArchimedeanAntidiagonal K m * u.1 * (mI K m * g) = mI K m * (ArchimedeanAntidiagonal K m * u.1 * g) by
    rw [← mul_assoc, ← mI_mul_comm (ArchimedeanAntidiagonal K m * u.1), mul_assoc],
    hf.2 _ _ inArchimedeanBorel_neg_one, borelCharacter_neg_one, mul_assoc]
theorem section_rightTranslate {e l μ} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect (K := K) e l μ f) (c : ℂ) (x : ArchimedeanGL₃ K m) :
    Sect e l μ fun g => c * f (g * x) :=
  ⟨continuous_const.mul (hf.1.comp (continuous_mul_const x)), fun b g hb => by
    simp only [mul_assoc, hf.2 b _ hb]; ring⟩
theorem jacquetIntegral_const_mul_rightTranslate (lN : Measure (ArchUnipotent K m)) (f : ArchimedeanGL₃ K m → ℂ) (c : ℂ) (x g : ArchimedeanGL₃ K m) :
    Jac lN (fun g => c * f (g * x)) g = c * Jac lN f (g * x) := by
  simp only [Jac, mul_assoc, integral_const_mul]
theorem cone_mono {c c' : ℝ} {μ : Par K m} (h : Cone c μ) (hc : c' ≤ c) : Cone c' μ := fun i j hij =>
  ⟨fun w => hc.trans ((h i j hij).1 w), fun w => hc.trans ((h i j hij).2 w)⟩
def μs (T : ℝ) : Par K m := (fun _ i => ((-(T * (i : ℕ)) : ℝ) : ℂ), fun _ i => ((-(T * (i : ℕ)) : ℝ) : ℂ))
theorem ball_cone (c : ℝ) : Metric.ball (μs (K := K) (m := m) (|c| + 2)) 1 ⊆ {μ | Cone c μ} := by
  intro μ hμ i j hij
  have hd := mem_ball_iff_norm.1 hμ
  have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  have T0 : 0 ≤ |c| := abs_nonneg c
  have e1 : ∀ w (i : Fin m), |(μ.1 w i).re - (-((|c| + 2) * (i : ℕ)))| < 1 := fun w i => by
    have : ‖(μ - μs (|c| + 2)).1 w i‖ < 1 :=
      lt_of_le_of_lt ((norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ w).trans (norm_fst_le _))) hd
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ (Complex.abs_re_le_norm ((μ - μs (|c| + 2)).1 w i))) this
    simp [μs]
  have e2 : ∀ w (i : Fin m), |(μ.2 w i).re - (-((|c| + 2) * (i : ℕ)))| < 1 := fun w i => by
    have : ‖(μ - μs (|c| + 2)).2 w i‖ < 1 :=
      lt_of_le_of_lt ((norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ w).trans (norm_snd_le _))) hd
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ (Complex.abs_re_le_norm ((μ - μs (|c| + 2)).2 w i))) this
    simp [μs]
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have a1 := abs_lt.1 (e1 w i); have a2 := abs_lt.1 (e1 w j)
    nlinarith [le_abs_self c]
  · have a1 := abs_lt.1 (e2 w i); have a2 := abs_lt.1 (e2 w j)
    nlinarith [le_abs_self c]
theorem ext_cone {c : ℝ} {D : Par K m → ℂ} (hD : Differentiable ℂ D) (h0 : ∀ μ, Cone c μ → D μ = 0) (μ : Par K m) :
    D μ = 0 :=
  idThm isOpen_univ convex_univ hD.differentiableOn Metric.isOpen_ball ⟨_, Metric.mem_ball_self one_pos⟩
    (subset_univ _) (fun ν hν => h0 ν (ball_cone c hν)) μ (mem_univ μ)
end ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
end
end
