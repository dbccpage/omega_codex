import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.VanishingMoments
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.BlockDefs
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Convergence
section
open Matrix MeasureTheory Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0
variable {n : ℕ} {k : Fin n → ℕ}

def TrigonometricPolynomialsDegreeLE (d : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {T | ∃ p : ℤ, |p| ≤ d ∧ T = fun θ : ℝ => Complex.exp (-(p * θ * Complex.I))}
theorem mul_mem {d : ℕ} {c : ℝ → ℂ} (hc : ∀ p : ℤ, |p| ≤ d → (fun θ : ℝ => c θ * Complex.exp (-(p * θ * Complex.I))) ∈ TrigonometricPolynomialsDegreeLE (d + 1))
    {T : ℝ → ℂ} (hT : T ∈ TrigonometricPolynomialsDegreeLE d) : (fun θ => c θ * T θ) ∈ TrigonometricPolynomialsDegreeLE (d + 1) := by
  induction hT using Submodule.span_induction with
  | mem x h =>
    obtain ⟨p, hp, rfl⟩ := h
    exact hc p hp
  | zero =>
    have : (fun θ => c θ * (0 : ℝ → ℂ) θ) = 0 := by funext θ; simp
    rw [this]; exact (TrigonometricPolynomialsDegreeLE (d + 1)).zero_mem
  | add x y _ _ hx hy =>
    have := (TrigonometricPolynomialsDegreeLE (d + 1)).add_mem hx hy
    convert this using 1
    funext θ; simp [mul_add]
  | smul a x _ hx =>
    have := (TrigonometricPolynomialsDegreeLE (d + 1)).smul_mem a hx
    convert this using 1
    funext θ; simp; ring
theorem gen_mem {d : ℕ} {p : ℤ} (h : |p| ≤ d) : (fun θ : ℝ => Complex.exp (-(p * θ * Complex.I))) ∈ TrigonometricPolynomialsDegreeLE d :=
  Submodule.subset_span ⟨p, h, rfl⟩
theorem shift_e (p : ℤ) (s : ℤ) (θ : ℝ) : Complex.exp (s * θ * Complex.I) * Complex.exp (-(p * θ * Complex.I)) =
    Complex.exp (-(((p - s : ℤ) : ℂ) * θ * Complex.I)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem cos_mem {d : ℕ} {T : ℝ → ℂ} (hT : T ∈ TrigonometricPolynomialsDegreeLE d) : (fun θ : ℝ => (Real.cos θ : ℂ) * T θ) ∈ TrigonometricPolynomialsDegreeLE (d + 1) := by
  refine mul_mem (fun p hp => ?_) hT
  have b0 := abs_le.1 hp
  have a1 : |p - 1| ≤ ((d + 1 : ℕ) : ℤ) := abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩
  have a2 : |p - (-1)| ≤ ((d + 1 : ℕ) : ℤ) := abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩
  have := (TrigonometricPolynomialsDegreeLE (d + 1)).smul_mem (1 / 2 : ℂ) ((TrigonometricPolynomialsDegreeLE (d + 1)).add_mem (gen_mem a1) (gen_mem a2))
  convert this using 1
  funext θ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← shift_e, ← shift_e, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf
theorem sin_mem {d : ℕ} {T : ℝ → ℂ} (hT : T ∈ TrigonometricPolynomialsDegreeLE d) : (fun θ : ℝ => (-(Real.sin θ) : ℂ) * T θ) ∈ TrigonometricPolynomialsDegreeLE (d + 1) := by
  refine mul_mem (fun p hp => ?_) hT
  have b0 := abs_le.1 hp
  have a1 : |p - 1| ≤ ((d + 1 : ℕ) : ℤ) := abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩
  have a2 : |p - (-1)| ≤ ((d + 1 : ℕ) : ℤ) := abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩
  have := (TrigonometricPolynomialsDegreeLE (d + 1)).smul_mem (Complex.I / 2 : ℂ) ((TrigonometricPolynomialsDegreeLE (d + 1)).sub_mem (gen_mem a1) (gen_mem a2))
  convert this using 1
  funext θ
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← shift_e, ← shift_e, Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf
theorem pow_mem (a b : ℕ) : (fun θ : ℝ => (Real.cos θ : ℂ) ^ a * (-(Real.sin θ) : ℂ) ^ b) ∈ TrigonometricPolynomialsDegreeLE (a + b) := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      have := gen_mem (d := 0) (p := 0) (by simp)
      simpa using this
    | succ b ih =>
      have := sin_mem ih
      rw [show 0 + (b + 1) = 0 + b + 1 by ring]
      convert this using 1
      funext θ; simp [pow_succ]; ring
  | succ a ih =>
    have := cos_mem ih
    rw [show a + 1 + b = a + b + 1 by ring]
    convert this using 1
    funext θ; simp [pow_succ]; ring
theorem continuous_and_integral_mul_eq_zero_of_mem_Vd {d : ℕ} {Φ : ℝ → ℂ} (hΦ : Continuous Φ)
    (h : ∀ p : ℤ, |p| ≤ d → ∫ θ in (0 : ℝ)..2 * Real.pi, Φ θ * Complex.exp (-(p * θ * Complex.I)) = 0) {T : ℝ → ℂ} (hT : T ∈ TrigonometricPolynomialsDegreeLE d) :
    Continuous T ∧ ∫ θ in (0 : ℝ)..2 * Real.pi, Φ θ * T θ = 0 := by
  induction hT using Submodule.span_induction with
  | mem x q =>
    obtain ⟨p, hp, rfl⟩ := q
    exact ⟨by fun_prop, h p hp⟩
  | zero => exact ⟨continuous_zero, by simp⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.1.add hy.1, ?_⟩
    simp only [Pi.add_apply, mul_add]
    have i1 : IntervalIntegrable (fun θ => Φ θ * x θ) volume 0 (2 * Real.pi) := (hΦ.mul hx.1).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => Φ θ * y θ) volume 0 (2 * Real.pi) := (hΦ.mul hy.1).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, hx.2, hy.2, add_zero]
  | smul a x _ hx =>
    refine ⟨hx.1.const_smul a, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∀ θ, Φ θ * (a * x θ) = a * (Φ θ * x θ) := fun θ => by ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, hx.2, mul_zero]

theorem blk_dec (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) (x : ℝ) {r : G ℝ n} (hr : IsRot i (nx i) (-Real.arctan x) r) :
    ∃ B : G ℝ n, B.val.BlockTriangular id ∧ B.val i i = Real.cos (Real.arctan x) ∧ B.val (nx i) (nx i) = (Real.cos (Real.arctan x))⁻¹ ∧
      (∀ a, a ≠ i → a ≠ nx i → B.val a a = 1) ∧ Lw (Pi.single i x) = B * r := by
  have ij : i < nx i := lt_nx_of_pos h hi
  have ne : i ≠ nx i := ij.ne
  obtain ⟨r', hr'⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.ex_rot ne (Real.arctan x)
  set j := nx i with hj
  set c := Real.cos (Real.arctan x) with hc
  set s := Real.sin (Real.arctan x) with hs
  have c0 : 0 < c := Real.cos_arctan_pos x
  have sq : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e1 : c = 1 / √(1 + x ^ 2) := Real.cos_arctan x
  have e2 : s = x * c := by rw [hs, Real.sin_arctan, e1]; ring
  have e3 : c⁻¹ - c = x * s := by
    have q : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
    rw [e2, e1]; field_simp; nlinarith
  have sv : Sup k (Pi.single i x) := fun a ha => by
    have : a ≠ i := fun e => ha (e ▸ hi)
    simp [this]
  have X : (Lw (Pi.single i x)).val = 1 + x • single j i (1 : ℝ) := by
    ext a b
    rw [Lw_val_apply_eq_one_add_ite h sv, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
    congr 1
    by_cases q : b = i
    · subst q; simp [hj, eq_comm]
    · simp [q, Ne.symm q]
  have key : (1 + x • single j i (1 : ℝ)) * rot i j (Real.arctan x) = 1 + (c - 1) • single i i (1 : ℝ) + (c⁻¹ - 1) • single j j (1 : ℝ) + s • single i j (1 : ℝ) := by
    simp only [rot, add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, single_mul_single_same, single_mul_single_of_ne, ne, ne.symm, ne_eq, not_false_eq_true, smul_zero, smul_add, smul_sub, mul_one, add_zero, zero_add, sub_zero, zero_sub]
    simp only [Real.cos_arctan x, ← e1, ← hc, ← hs]
    rw [show c⁻¹ = c + x * s by linarith, e2]
    module
  have rr : r' * r = 1 := Units.ext (by
    rw [Units.val_mul, rot_val ne hr', rot_val ne hr, rot_mul ne, add_neg_cancel, rot_zero]; rfl)
  have Bv : (Lw (Pi.single i x) * r').val = 1 + (c - 1) • single i i (1 : ℝ) + (c⁻¹ - 1) • single j j (1 : ℝ) + s • single i j (1 : ℝ) := by
    rw [Units.val_mul, X, rot_val ne hr', key]
  have en : ∀ a b, (Lw (Pi.single i x) * r').val a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b + (if a = i ∧ b = i then c - 1 else 0) +
      (if a = j ∧ b = j then c⁻¹ - 1 else 0) + (if a = i ∧ b = j then s else 0) := fun a b => by
    rw [Bv]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    congr 1
    · congr 1
      · congr 1
        by_cases q : a = i ∧ b = i <;> simp [q, eq_comm]
      · by_cases q : a = j ∧ b = j <;> simp [q, eq_comm]
    · by_cases q : a = i ∧ b = j <;> simp [q, eq_comm]
  refine ⟨Lw (Pi.single i x) * r', fun a b q => ?_, ?_, ?_, fun a h1 h2 => ?_, by rw [mul_assoc, rr, mul_one]⟩
  · have q' : b < a := q
    rw [en, Matrix.one_apply_ne q'.ne', if_neg (fun e => q'.ne (e.2.trans e.1.symm)), if_neg (fun e => q'.ne (e.2.trans e.1.symm)),
      if_neg (fun e => absurd ij (by rw [← e.1, ← e.2]; exact not_lt.2 q'.le))]
    simp
  · rw [en]; simp [ne]
  · rw [en]; simp [ne.symm]
  · rw [en]; simp [h1, h2]
end UnitaryWhittaker.AJacB
end
end
section
open NumberField Matrix MeasureTheory Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 RankinSelbergTheory
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} {k : Fin m → ℕ}
def jw (w : RP K) (g : G ℝ m) : ArchimedeanGL₃ K m := (Pi.mulSingle w g, 1)
theorem jR_val_eq_jw (w : RP K) (g : G ℝ m) : (jR w g).1 = jw w g := rfl
theorem jw_map_mul (w : RP K) (a b : G ℝ m) : jw w (a * b) = jw w a * jw w b := by
  simp only [jw, Prod.mk_mul_mk, mul_one, Pi.mulSingle_mul]
theorem continuous_jw (w : RP K) : Continuous (jw (K := K) (m := m) w) := by
  refine Continuous.prodMk (continuous_pi fun w' => ?_) continuous_const
  by_cases e : w' = w
  · subst e; simp only [jw, Pi.mulSingle_eq_same]; exact continuous_id
  · simpa [Pi.mulSingle_eq_of_ne e] using continuous_const
theorem inB_jw_of_blockTriangular (w : RP K) {b : G ℝ m} (hb : b.val.BlockTriangular id) : ArchimedeanWhittakerTheory.InArchimedeanBorel (jw (K := K) w b) := by
  refine ⟨fun w' => ?_, fun w' => ?_⟩
  · by_cases e : w' = w
    · subst e; simpa [jw] using hb
    · simpa [jw, Pi.mulSingle_eq_of_ne e] using Matrix.blockTriangular_one
  · simpa [jw] using Matrix.blockTriangular_one
theorem chR_one (e : ℕ) (u : ℂ) : chR e u 1 = 1 := by simp [chR]
theorem chC_one (e : ℤ) (u : ℂ) : chC e u 1 = 1 := by simp [chC]
theorem cB_chR_one (e : Fin m → ℕ) (u : Fin m → ℂ) : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e i) (u i)) (1 : G ℝ m) = 1 := by
  simp [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, chR_one]
theorem cB_chC_one (e : Fin m → ℤ) (u : Fin m → ℂ) : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (e i) (u i)) (1 : G ℂ m) = 1 := by
  simp [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, chC_one]
theorem borelCharacter_realPlaceEmbedding (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : ArchimedeanWhittakerTheory.Par K m) (w : RP K) (b : G ℝ m) :
    ArchimedeanWhittakerTheory.cBI e l μ (jw w b) = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e w i) (μ.1 w i)) b := by
  rw [ArchimedeanWhittakerTheory.cBI, Finset.prod_eq_single w]
  · simp [jw, cB_chC_one]
  · intro w' _ q
    simp [jw, Pi.mulSingle_eq_of_ne q, cB_chR_one]
  · simp
theorem pw {c : ℝ} (h : 0 < c) (z : ℂ) : (c : ℂ) ^ z = Complex.exp ((Real.log c : ℝ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h.ne'), Complex.ofReal_log h.le]
theorem chR_of_pos (e : ℕ) (u : ℂ) {c : ℝ} (h : 0 < c) : chR e u c = Complex.exp ((Real.log c : ℝ) * u) := by
  rw [chR, sign_pos h, abs_of_pos h, pw h]; simp
theorem cB_chR_diagonal_block (h : HasDisjointPairBlocks k) {i : Fin m} (hi : 0 < k i) (e : Fin m → ℕ) (u : Fin m → ℂ) {B : G ℝ m} {c : ℝ} (c0 : 0 < c)
    (b1 : B.val i i = c) (b2 : B.val (nx i) (nx i) = c⁻¹) (b3 : ∀ a, a ≠ i → a ≠ nx i → B.val a a = 1) :
    AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun a => chR (e a) (u a)) B = Complex.exp ((Real.log c : ℝ) * (u i - u (nx i) + 1)) := by
  have ne : i ≠ nx i := (lt_nx_of_pos h hi).ne
  have f : ∀ (a : Fin m) {t : ℝ}, 0 < t → chR (e a) (u a) t * (‖t‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB m a) =
      Complex.exp ((Real.log t : ℝ) * (u a + rhoB m a)) := fun a t t0 => by
    rw [chR_of_pos _ _ t0, Real.norm_of_nonneg t0.le, pw t0, ← Complex.exp_add]
    congr 1
    simp
    ring
  rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, Finset.prod_eq_mul i (nx i) ne]
  · rw [b1, b2, f i c0, f _ (inv_pos.2 c0), ← Complex.exp_add, Real.log_inv]
    congr 1
    have e1 : rhoB m (nx i) = rhoB m i - 1 := by
      simp only [rhoB]; rw [nx_val_eq_succ h hi]; push_cast; ring
    rw [e1]; push_cast; ring
  · intro a _ q
    rw [b3 a q.1 q.2, f a one_pos]; simp
  · simp
  · simp
end UnitaryWhittaker.AJacB
end
end
section
open NumberField Matrix MeasureTheory Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 RankinSelbergTheory
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} {k : Fin m → ℕ}
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : ArchimedeanWhittakerTheory.Par K m} {f : ArchimedeanGL₃ K m → ℂ} {w : RP K}
theorem sec_blk (h : HasDisjointPairBlocks k) {i : Fin m} (hi : 0 < k i) (hk : μ.1 w i - μ.1 w (nx i) = (k i : ℂ)) (hS : ArchimedeanWhittakerTheory.Sect e l μ f) (x : ℝ)
    {r : G ℝ m} (hr : IsRot i (nx i) (-Real.arctan x) r) (g : ArchimedeanGL₃ K m) :
    f (jw w (Lw (Pi.single i x)) * g) = ((Real.cos (Real.arctan x) ^ (k i + 1) : ℝ) : ℂ) * f (jw w r * g) := by
  obtain ⟨B, hb, b1, b2, b3, E⟩ := blk_dec h hi x hr
  have c0 := Real.cos_arctan_pos x
  rw [E, jw_map_mul, mul_assoc, hS.2 _ _ (inB_jw_of_blockTriangular w hb), borelCharacter_realPlaceEmbedding, cB_chR_diagonal_block h hi _ _ c0 b1 b2 b3, hk]
  congr 1
  rw [← Real.exp_log (pow_pos c0 (k i + 1)), Real.log_pow]
  push_cast
  ring_nf
theorem rot_cont {a b : Fin m} (hab : a ≠ b) {r : ℝ → G ℝ m} (hr : ∀ θ, IsRot a b θ (r θ)) : Continuous r := by
  refine LocalHarmonicAnalysis.NumberFieldFlath.val_emb.continuous_iff.2 ?_
  have : (Units.val ∘ r) = fun θ => rot a b θ := funext fun θ => rot_val hab (hr θ)
  rw [this]
  unfold rot
  fun_prop
theorem rotation_pi_blockTriangular_and_character (h : HasDisjointPairBlocks k) {i : Fin m} (hi : 0 < k i) (ee : Fin m → ℕ) (u : Fin m → ℂ) {r : G ℝ m} (hr : IsRot i (nx i) Real.pi r) :
    r.val.BlockTriangular id ∧ AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun a => chR (ee a) (u a)) r = (-1) ^ (ee i + ee (nx i)) := by
  have ne : i ≠ nx i := (lt_nx_of_pos h hi).ne
  have off : ∀ a b, a ≠ b → r.val a b = 0 := fun a b q => by
    rw [hr a b]; simp [q]
  have dg1 : r.val i i = -1 := by rw [hr i i]; simp [ne]
  have dg2 : r.val (nx i) (nx i) = -1 := by rw [hr]; simp [ne.symm]
  have dg3 : ∀ a, a ≠ i → a ≠ nx i → r.val a a = 1 := fun a p q => by rw [hr a a]; simp [p, q]
  have f1 : ∀ a : Fin m, chR (ee a) (u a) (-1) * (‖(-1 : ℝ)‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB m a) = (-1) ^ ee a := fun a => by
    simp [chR]
  have f2 : ∀ a : Fin m, chR (ee a) (u a) 1 * (‖(1 : ℝ)‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB m a) = 1 := fun a => by
    simp [chR]
  refine ⟨fun a b q => off a b (ne_of_gt q).symm.symm, ?_⟩
  rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, Finset.prod_eq_mul i (nx i) ne, dg1, dg2, f1, f1, pow_add]
  · intro a _ q
    rw [dg3 a q.1 q.2, f2]
  · simp
  · simp
theorem moment (h : HasDisjointPairBlocks k) {i : Fin m} (hi : 0 < k i) (hk : μ.1 w i - μ.1 w (nx i) = (k i : ℂ)) (hS : ArchimedeanWhittakerTheory.Sect e l μ f)
    (par : (e w i + e w (nx i) + k i + 1) % 2 = 0)
    (hB : ∀ r : ℝ → GL (Fin m) ℝ, (∀ θ, IsRot i (nx i) θ (r θ)) → ∀ (p : ℤ) g, |p| ≤ k i →
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (jw w (r θ) * g) * Complex.exp (-(p * θ * Complex.I)) = 0)
    (g : ArchimedeanGL₃ K m) {j : ℕ} (hj : j < k i) : ∫ x : ℝ, f (jw w (Lw (Pi.single i x)) * g) * (x : ℂ) ^ j = 0 := by
  have ne : i ≠ nx i := (lt_nx_of_pos h hi).ne
  choose r hr using fun θ => AutomorphicRepresentationsGL.BadulescuRenardClassification.ex_rot ne θ
  have rc := rot_cont ne hr
  obtain ⟨a, ha⟩ : ∃ a, a + j + 1 = k i := ⟨k i - j - 1, by omega⟩
  let Φ : ℝ → ℂ := fun θ => f (jw w (r θ) * g)
  have hΦ : Continuous Φ := hS.1.comp (((continuous_jw w).comp rc).mul continuous_const)
  let G : ℝ → ℂ := fun t => (Real.cos t : ℂ) ^ a * (Real.sin t : ℂ) ^ j * Φ (-t)
  have cG : Continuous G := by
    have : Continuous fun t : ℝ => Φ (-t) := hΦ.comp continuous_neg
    simp only [G]; fun_prop
  have s1 : ∫ x : ℝ, f (jw w (Lw (Pi.single i x)) * g) * (x : ℂ) ^ j = ∫ t in Ioo (-(Real.pi / 2)) (Real.pi / 2), G t := by
    have := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2)) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn G
    rw [image_univ, Real.range_arctan, setIntegral_univ] at this
    rw [this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show _ = _ • ((Real.cos (Real.arctan x) : ℂ) ^ a * (Real.sin (Real.arctan x) : ℂ) ^ j * Φ (- Real.arctan x))
    simp only [Φ, neg_neg]
    rw [sec_blk h hi hk hS x (hr _) g, ← ha]
    set c := Real.cos (Real.arctan x) with hc
    have c0 : 0 < c := Real.cos_arctan_pos x
    have q : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
    have e1 : c = 1 / √(1 + x ^ 2) := Real.cos_arctan x
    have e2 : Real.sin (Real.arctan x) = x * c := by rw [Real.sin_arctan, e1]; ring
    have e3 : 1 / (1 + x ^ 2) = c ^ 2 := by rw [e1, div_pow, one_pow, sq √(1 + x ^ 2), q]
    rw [e2, abs_of_pos (by positivity), e3, Complex.real_smul]
    push_cast
    ring
  have s2 : ∫ t in Ioo (-(Real.pi / 2)) (Real.pi / 2), G t = ∫ t in (-(Real.pi / 2))..(Real.pi / 2), G t := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  let Q : ℝ → ℂ := fun θ => G (-θ)
  have cQ : Continuous Q := cG.comp continuous_neg
  have s3 : ∫ t in (-(Real.pi / 2))..(Real.pi / 2), G t = ∫ t in (-(Real.pi / 2))..(Real.pi / 2), Q t := by
    have := intervalIntegral.integral_comp_neg (a := -(Real.pi / 2)) (b := Real.pi / 2) G
    rw [neg_neg] at this
    exact this.symm
  obtain ⟨rb, rm⟩ := rotation_pi_blockTriangular_and_character h hi (e w) (μ.1 w) (hr Real.pi)
  have per : Function.Periodic Q Real.pi := fun θ => by
    have e1 : r (θ + Real.pi) = r Real.pi * r θ := Units.ext (by
      rw [Units.val_mul, rot_val ne (hr _), rot_val ne (hr _), rot_val ne (hr _), rot_mul ne, add_comm])
    have e2 : Φ (θ + Real.pi) = (-1) ^ (e w i + e w (nx i)) * Φ θ := by
      simp only [Φ]
      rw [e1, jw_map_mul, mul_assoc, hS.2 _ _ (inB_jw_of_blockTriangular w rb), borelCharacter_realPlaceEmbedding, rm]
    simp only [Q, G, neg_neg, Real.cos_neg, Real.sin_neg]
    rw [e2, Real.cos_add_pi, Real.sin_add_pi]
    have ev : Even (a + j + e w i + e w (nx i)) := by
      rw [Nat.even_iff]; omega
    have e3 : ((-1 : ℂ)) ^ (a + j) * (-1) ^ (e w i + e w (nx i)) = 1 := by
      rw [← pow_add, show a + j + (e w i + e w (nx i)) = a + j + e w i + e w (nx i) by ring, ev.neg_one_pow]
    have e4 : ((-Real.cos θ : ℝ) : ℂ) = (-1) * (Real.cos θ : ℂ) := by push_cast; ring
    have e5 : ((- -Real.sin θ : ℝ) : ℂ) = (-1) * ((-Real.sin θ : ℝ) : ℂ) := by push_cast; ring
    rw [e4, e5, mul_pow, mul_pow]
    calc _ = ((-1 : ℂ) ^ a * (-1) ^ j * (-1) ^ (e w i + e w (nx i))) * ((Real.cos θ : ℂ) ^ a * ((-Real.sin θ : ℝ) : ℂ) ^ j * Φ θ) := by ring
      _ = _ := by rw [← pow_add, e3, one_mul]
  have ii : ∀ u v, IntervalIntegrable Q volume u v := fun u v => cQ.intervalIntegrable _ _
  have s4 : ∫ t in (0 : ℝ)..2 * Real.pi, Q t = 2 * ∫ t in (-(Real.pi / 2))..(Real.pi / 2), Q t := by
    have p1 := per.intervalIntegral_add_eq (-(Real.pi / 2)) 0
    have p2 := per.intervalIntegral_add_eq (-(Real.pi / 2)) Real.pi
    rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, zero_add] at p1
    rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, show Real.pi + Real.pi = 2 * Real.pi by ring] at p2
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 Real.pi) (ii Real.pi (2 * Real.pi)), ← p1, ← p2]
    ring
  have s5 : ∫ t in (0 : ℝ)..2 * Real.pi, Q t = 0 := by
    have := (continuous_and_integral_mul_eq_zero_of_mem_Vd hΦ (fun p hp => hB r hr p g (hp.trans (by exact_mod_cast (by omega : a + j ≤ k i)))) (pow_mem a j)).2
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Q, G, neg_neg, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [s1, s2, s3]
  rw [s5] at s4
  simpa using s4.symm
end UnitaryWhittaker.AJacB
end
end
section
open NumberField Matrix MeasureTheory Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} {k : RP K → Fin m → ℕ}
theorem sup_vx_realPlaceBlock (x : Bk k → ℝ) (w : RP K) : Sup (k w) (vx k x w) := fun a ha => by simp [vx, ha]
theorem LI_fst_eq_Lw (x : Bk k → ℝ) (w : RP K) : (BlockLowerUnipotent k x).1 w = Lw (vx k x w) := by
  rw [BlockLowerUnipotent, fst_mul_mul_apply, J1]; rfl
theorem LI_snd_eq_one (x : Bk k → ℝ) (w : CP K) : (BlockLowerUnipotent k x).2 w = 1 := by
  rw [BlockLowerUnipotent, snd_mul_mul_apply, J2]
  show Jn m ℂ * 1 * Jn m ℂ = 1
  rw [mul_one]; exact SymplecticTransfer.Jn_mul_self_eq_one
theorem blockCoordinateVector_zero : vx k (0 : Bk k → ℝ) = 0 := by
  funext w i; simp [vx]
theorem LI_zero_eq_one : BlockLowerUnipotent k (0 : Bk k → ℝ) = 1 := Prod.ext (funext fun w => by rw [LI_fst_eq_Lw, blockCoordinateVector_zero]; exact lowerBlockElement_zero)
  (funext fun w => LI_snd_eq_one _ w)
theorem blockCoordinateVector_add (x y : Bk k → ℝ) (w : RP K) : vx k (x + y) w = vx k x w + vx k y w := by
  funext i; simp only [vx, Pi.add_apply]; split_ifs <;> simp
theorem blockLowerUnipotent_add (hk : IsDiscreteSeriesBlockData k) (x y : Bk k → ℝ) : BlockLowerUnipotent k (x + y) = BlockLowerUnipotent k x * BlockLowerUnipotent k y := Prod.ext
  (funext fun w => by
    show _ = (BlockLowerUnipotent k x).1 w * (BlockLowerUnipotent k y).1 w
    rw [LI_fst_eq_Lw, LI_fst_eq_Lw, LI_fst_eq_Lw, blockCoordinateVector_add, Lw_add_eq_mul (bd_lb hk w) (sup_vx_realPlaceBlock x w) (sup_vx_realPlaceBlock y w)])
  (funext fun w => by
    show _ = (BlockLowerUnipotent k x).2 w * (BlockLowerUnipotent k y).2 w
    rw [LI_snd_eq_one, LI_snd_eq_one, LI_snd_eq_one, one_mul])
theorem vx_update (x : Bk k → ℝ) (p : Bk k) (s : ℝ) : vx k (Function.update x p s) p.1.1 = Pi.single p.1.2 s + vx k (Function.update x p 0) p.1.1 := by
  funext a
  by_cases q : a = p.1.2
  · subst q
    simp [vx, p.2]
  · have : ∀ h : 0 < k p.1.1 a, (⟨(p.1.1, a), h⟩ : Bk k) ≠ p := fun h e => q (by rw [← e])
    simp only [vx, Pi.add_apply, Pi.single_eq_of_ne q, zero_add]
    split_ifs with h
    · rw [Function.update_of_ne (this h), Function.update_of_ne (this h)]
    · rfl
theorem vx_update_of_ne (x : Bk k → ℝ) (p : Bk k) (s t : ℝ) {w : RP K} (q : w ≠ p.1.1) : vx k (Function.update x p s) w = vx k (Function.update x p t) w := by
  funext a
  have : ∀ h : 0 < k w a, (⟨(w, a), h⟩ : Bk k) ≠ p := fun h e => q (by rw [← e])
  simp only [vx]
  split_ifs with h
  · rw [Function.update_of_ne (this h), Function.update_of_ne (this h)]
  · rfl
theorem single_sup {κ : Fin m → ℕ} {i : Fin m} (hi : 0 < κ i) (s : ℝ) : Sup κ (Pi.single i s) := fun a ha => by
  have : a ≠ i := fun e => ha (e ▸ hi)
  simp [this]
theorem LI_update_eq_jw_mul (hk : IsDiscreteSeriesBlockData k) (x : Bk k → ℝ) (p : Bk k) (s : ℝ) :
    BlockLowerUnipotent k (Function.update x p s) = jw p.1.1 (Lw (Pi.single p.1.2 s)) * BlockLowerUnipotent k (Function.update x p 0) := Prod.ext
  (funext fun w => by
    show _ = (jw p.1.1 (Lw (Pi.single p.1.2 s))).1 w * (BlockLowerUnipotent k (Function.update x p 0)).1 w
    rw [LI_fst_eq_Lw, LI_fst_eq_Lw]
    by_cases q : w = p.1.1
    · subst q
      rw [vx_update, Lw_add_eq_mul (bd_lb hk _) (single_sup p.2 s) (sup_vx_realPlaceBlock _ _)]
      simp [jw]
    · rw [vx_update_of_ne x p s 0 q]
      simp [jw, Pi.mulSingle_eq_of_ne q])
  (funext fun w => by
    show _ = (jw p.1.1 (Lw (Pi.single p.1.2 s))).2 w * (BlockLowerUnipotent k (Function.update x p 0)).2 w
    rw [LI_snd_eq_one, LI_snd_eq_one]; simp [jw])
theorem rot_comm {κ : Fin m → ℕ} (h : HasDisjointPairBlocks κ) {i : Fin m} (hi : 0 < κ i) {v : Fin m → ℝ} (hv : Sup κ v) (h0 : v i = 0) {θ : ℝ} {r : G ℝ m}
    (hr : IsRot i (nx i) θ r) : r * Lw v = Lw v * r := Units.ext (by
  have ne : i ≠ nx i := (lt_nx_of_pos h hi).ne
  let X : Matrix (Fin m) (Fin m) ℝ := fun a b => if a = nx b then v b else 0
  let D : Matrix (Fin m) (Fin m) ℝ := r.val - 1
  have eL : (Lw v).val = 1 + X := by ext a b; rw [Lw_val_apply_eq_one_add_ite h hv]; rfl
  have eR : r.val = 1 + D := by simp [D]
  have d1 : ∀ a b, a ≠ i → a ≠ nx i → D a b = 0 := fun a b p q => by
    simp only [D, Matrix.sub_apply, hr a b, Matrix.one_apply]
    by_cases e : a = b
    · subst e; simp [p, q]
    · simp [e, p, q]
  have d2 : ∀ a b, b ≠ i → b ≠ nx i → D a b = 0 := fun a b p q => by
    simp only [D, Matrix.sub_apply, hr a b, Matrix.one_apply]
    by_cases e : a = b
    · subst e; simp [p, q]
    · simp [e, p, q]
  have x1 : ∀ a b, (b = i ∨ b = nx i) → X a b = 0 := fun a b q => by
    simp only [X]
    rcases q with rfl | rfl
    · simp [h0]
    · rw [hv _ (by rw [apply_nx_eq_zero h hi]; exact lt_irrefl _)]; simp
  have x2 : ∀ a b, (a = i ∨ a = nx i) → X a b = 0 := fun a b q => by
    simp only [X]
    split_ifs with e
    · by_contra z
      have t := sup_top hv z
      rcases q with rfl | rfl
      · exact top_not_bot h hi (e ▸ bot_nx_of_pos h t)
      · have e1 := nx_val_eq_succ h t
        have e2 := nx_val_eq_succ h hi
        rw [← e] at e1
        have : b = i := Fin.ext (by omega)
        exact z (by rw [this]; exact h0)
    · rfl
  have z1 : X * D = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases q : c = i ∨ c = nx i
    · rw [x1 a c q, zero_mul]
    · rw [d1 c b (fun e => q (.inl e)) (fun e => q (.inr e)), mul_zero]
  have z2 : D * X = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases q : c = i ∨ c = nx i
    · rw [x2 c b q, mul_zero]
    · rw [d2 a c (fun e => q (.inl e)) (fun e => q (.inr e)), zero_mul]
  rw [Units.val_mul, Units.val_mul, eL, eR]
  simp only [add_mul, mul_add, one_mul, mul_one, z1, z2, add_zero]
  abel)
theorem rot_K {a b : Fin m} (ne : a ≠ b) {θ : ℝ} {r : G ℝ m} (hr : IsRot a b θ r) : r ∈ MaximalCompactGL ℝ m := mem_unitaryMaximalCompact.2 (by
  have e : r.valᴴ = rot a b (-θ) := by
    rw [rot_val ne hr]
    simp only [rot, Real.cos_neg, Real.sin_neg, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
      transpose_sub, transpose_one, transpose_single]
    module
  rw [e, rot_val ne hr, rot_mul ne, neg_add_cancel, rot_zero])
theorem exists_kI_mul_jw_eq_kI {w : RP K} {r : G ℝ m} (hr : r ∈ MaximalCompactGL ℝ m) (κ : ArchimedeanMaximalCompact K m) : ∃ κ' : ArchimedeanMaximalCompact K m, kI κ * jw w r = kI κ' := by
  have hm : ∀ w', (Pi.mulSingle w r : RP K → G ℝ m) w' ∈ MaximalCompactGL ℝ m := fun w' => by
    by_cases e : w' = w
    · subst e; simpa using hr
    · simp [Pi.mulSingle_eq_of_ne e, one_mem]
  exact ⟨(fun w' => κ.1 w' * ⟨_, hm w'⟩, κ.2), Prod.ext (funext fun w' => rfl) (funext fun w' => by
    show (κ.2 w').1 * 1 = _
    rw [mul_one]; rfl)⟩
def k1 : ArchimedeanMaximalCompact K m := (fun _ => 1, fun _ => 1)
theorem kI_k1_eq_one : kI (k1 : ArchimedeanMaximalCompact K m) = 1 := rfl
def cA (s : ℝ) : ℝ := Real.cos (Real.arctan s)
theorem blockConstant_pos₂ (s : ℝ) : 0 < cA s := Real.cos_arctan_pos s
theorem cA_pow_le_two_pow_mul_wt (κ : ℕ) (s : ℝ) : cA s ^ (κ + 1) ≤ 2 ^ (κ + 1) * wt κ s := by
  have a := abs_nonneg s
  have q : √(1 + s ^ 2) * √(1 + s ^ 2) = 1 + s ^ 2 := Real.mul_self_sqrt (by positivity)
  have sq : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : cA s ≤ 2 / (1 + |s|) := by
    rw [cA, Real.cos_arctan, div_le_div_iff₀ sq (by linarith)]
    have : (1 + |s|) ^ 2 ≤ (2 * √(1 + s ^ 2)) ^ 2 := by
      have : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith [sq_nonneg (1 - |s|)]
    have := abs_le_of_sq_le_sq' this (by positivity)
    linarith [this.2]
  calc cA s ^ (κ + 1) ≤ (2 / (1 + |s|)) ^ (κ + 1) := pow_le_pow_left₀ (blockConstant_pos₂ s).le e _
    _ = _ := by rw [div_pow, wt, div_eq_mul_inv]
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {c : ArchimedeanWhittakerTheory.Par K m} {f : ArchimedeanGL₃ K m → ℂ}
theorem st_top (hk : IsDiscreteSeriesBlockData k) {w : RP K} {i : Fin m} (hi : 0 < k w i) : st (k w) i = i := st_not (top_not_bot (bd_lb hk w) hi)
theorem bp_apply_of_pos (hk : IsDiscreteSeriesBlockData k) (c : ArchimedeanWhittakerTheory.Par K m) {w : RP K} {i : Fin m} (hi : 0 < k w i) :
    (bp k c).1 w i = c.1 w i + (k w i : ℂ) / 2 ∧ (bp k c).1 w (nx i) = c.1 w i - (k w i : ℂ) / 2 := by
  have h := bd_lb hk w
  have e1 := st_top hk hi
  have e2 := blockStart_nextIndex₂ h hi
  have ne : nx i ≠ i := (lt_nx_of_pos h hi).ne'
  constructor
  · simp only [bp, off, e1, if_true]
  · simp only [bp, off, e2, if_neg (Ne.symm ne)]
    ring
theorem bp_sub_bp_nx (hk : IsDiscreteSeriesBlockData k) (c : ArchimedeanWhittakerTheory.Par K m) {w : RP K} {i : Fin m} (hi : 0 < k w i) :
    (bp k c).1 w i - (bp k c).1 w (nx i) = (k w i : ℂ) := by
  rw [(bp_apply_of_pos hk c hi).1, (bp_apply_of_pos hk c hi).2]; ring
theorem dec_T (hk : IsDiscreteSeriesBlockData k) (hS : Sect e l (bp k c) f) (T : Finset (Bk k)) : ∀ x : Bk k → ℝ, (∀ p, p ∉ T → x p = 0) → ∀ g S,
    (∀ κ, ‖f (kI κ * g)‖ ≤ S) → ‖f (BlockLowerUnipotent k x * g)‖ ≤ S * ∏ p ∈ T, cA (x p) ^ (k p.1.1 p.1.2 + 1) := by
  induction T using Finset.induction_on with
  | empty =>
    intro x hx g S hS'
    have : x = 0 := funext fun p => hx p (by simp)
    rw [this, LI_zero_eq_one]
    simpa [kI_k1_eq_one] using hS' k1
  | insert q T hq ih =>
    intro x hx g S hS'
    have h := bd_lb hk q.1.1
    have ne := (lt_nx_of_pos h q.2).ne
    obtain ⟨r, hr⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.ex_rot ne (-Real.arctan (x q))
    have e1 : BlockLowerUnipotent k x = jw q.1.1 (Lw (Pi.single q.1.2 (x q))) * BlockLowerUnipotent k (Function.update x q 0) := by
      rw [← LI_update_eq_jw_mul hk x q (x q), Function.update_eq_self]
    have cm : jw q.1.1 r * BlockLowerUnipotent k (Function.update x q 0) = BlockLowerUnipotent k (Function.update x q 0) * jw q.1.1 r := Prod.ext
      (funext fun w => by
        show (jw q.1.1 r).1 w * (BlockLowerUnipotent k (Function.update x q 0)).1 w = (BlockLowerUnipotent k (Function.update x q 0)).1 w * (jw q.1.1 r).1 w
        rw [LI_fst_eq_Lw]
        by_cases z : w = q.1.1
        · subst z
          simp only [jw, Pi.mulSingle_eq_same]
          refine rot_comm h q.2 (sup_vx_realPlaceBlock _ _) ?_ hr
          simp [vx, q.2]
        · simp [jw, Pi.mulSingle_eq_of_ne z])
      (funext fun w => by
        show (jw q.1.1 r).2 w * (BlockLowerUnipotent k (Function.update x q 0)).2 w = (BlockLowerUnipotent k (Function.update x q 0)).2 w * (jw q.1.1 r).2 w
        rw [LI_snd_eq_one]; simp [jw])
    rw [e1, mul_assoc, sec_blk h q.2 (bp_sub_bp_nx hk c q.2) hS (x q) hr, ← mul_assoc, cm, mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_pos (Real.cos_arctan_pos _) _).le, Finset.prod_insert hq]
    have step := ih (Function.update x q 0) (fun p hp => by
      by_cases z : p = q
      · subst z; simp
      · rw [Function.update_of_ne z]; exact hx p (by simp [z, hp])) (jw q.1.1 r * g) S (fun κ => by
        obtain ⟨κ', e2⟩ := exists_kI_mul_jw_eq_kI (w := q.1.1) (rot_K ne hr) κ
        rw [← mul_assoc, e2]; exact hS' κ')
    have e3 : ∏ p ∈ T, cA (Function.update x q 0 p) ^ (k p.1.1 p.1.2 + 1) = ∏ p ∈ T, cA (x p) ^ (k p.1.1 p.1.2 + 1) :=
      Finset.prod_congr rfl fun p hp => by
        have z : p ≠ q := fun z => hq (by rw [← z]; exact hp)
        rw [Function.update_of_ne z]
    rw [e3] at step
    calc _ ≤ Real.cos (Real.arctan (x q)) ^ (k q.1.1 q.1.2 + 1) * (S * ∏ p ∈ T, cA (x p) ^ (k p.1.1 p.1.2 + 1)) :=
          mul_le_mul_of_nonneg_left step (pow_pos (Real.cos_arctan_pos _) _).le
      _ = _ := by simp only [cA]; ring
end UnitaryWhittaker.AJacB
end
end
section
open NumberField Matrix MeasureTheory Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} {k : RP K → Fin m → ℕ}
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {c : ArchimedeanWhittakerTheory.Par K m} {f : ArchimedeanGL₃ K m → ℂ}
theorem scaleC {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : ∀ p, a p ≠ 0) (F : (ι → ℝ) → ℂ) :
    ∫ y, F (a * y) = (∏ p, |a p|)⁻¹ * ∫ y, F y := by
  classical
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' (diagonal a)
  have hL : ∀ y, A y = a * y := fun y => funext fun p => by
    show (Matrix.toLin' (diagonal a) y) p = _
    rw [Matrix.toLin'_apply, mulVec_diagonal]; rfl
  have hD : LinearMap.det A = ∏ p, a p := by
    rw [LinearMap.det_toLin', det_diagonal]
  have nz : LinearMap.det A ≠ 0 := by rw [hD]; exact Finset.prod_ne_zero_iff.2 fun p _ => ha p
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ι → ℝ)) nz
  let T : (ι → ℝ) ≃ₜ (ι → ℝ) := { toFun := fun y => a * y, invFun := fun y => a⁻¹ * y
                                  left_inv := fun y => funext fun p => by simp [ha p]
                                  right_inv := fun y => funext fun p => by simp [ha p]
                                  continuous_toFun := by fun_prop
                                  continuous_invFun := by fun_prop }
  have e1 : ∫ y, F (a * y) = ∫ z, F z ∂(Measure.map T.toMeasurableEquiv volume) :=
    (integral_map_equiv T.toMeasurableEquiv F).symm
  have e2 : (Measure.map T.toMeasurableEquiv (volume : Measure (ι → ℝ))) = Measure.map A volume := by
    congr 1
    exact funext fun y => (hL y).symm
  rw [e1, e2, hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hD, abs_inv, Finset.abs_prod, Complex.real_smul]
theorem prod_realPlaceBlock (g : Bk k → ℝ) : ∏ p, g p = ∏ w, ∏ a, if h : 0 < k w a then g ⟨(w, a), h⟩ else 1 := by
  let P : RP K × Fin m → Prop := fun x => 0 < k x.1 x.2
  let F : RP K × Fin m → ℝ := fun x => if h : 0 < k x.1 x.2 then g ⟨(x.1, x.2), h⟩ else 1
  have t : ∏ x, F x = ∏ p, g p := by
    rw [← (Equiv.sumCompl P).prod_comp, Fintype.prod_sum_type,
      Finset.prod_eq_one (s := Finset.univ) (f := fun y : {x // ¬ P x} => F (Equiv.sumCompl P (.inr y))) (fun y _ => dif_neg y.2), mul_one]
    exact Finset.prod_congr rfl fun y _ => dif_pos y.2
  rw [← Fintype.prod_prod_type' (f := fun w a => if h : 0 < k w a then g ⟨(w, a), h⟩ else 1)]
  exact t.symm
theorem moments (hk : IsDiscreteSeriesBlockData k) (par : ∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0)
    (hS : Sect e l (bp k c) f) (hB : Blk k f) (g₀ : ArchimedeanGL₃ K m) (p : Bk k) (y : Bk k → ℝ) (j : ℕ) (hj : j < k p.1.1 p.1.2) :
    ∫ x : ℝ, f (BlockLowerUnipotent k (Function.update y p x) * g₀) * (x : ℂ) ^ j = 0 := by
  have h := bd_lb hk p.1.1
  have e : ∀ x : ℝ, f (BlockLowerUnipotent k (Function.update y p x) * g₀) = f (jw p.1.1 (Lw (Pi.single p.1.2 x)) * (BlockLowerUnipotent k (Function.update y p 0) * g₀)) :=
    fun x => by rw [LI_update_eq_jw_mul hk y p x, mul_assoc]
  simp only [e]
  exact moment h p.2 (bp_sub_bp_nx hk c p.2) hS (par _ _ _ p.2 (nx_val_eq_succ h p.2))
    (fun r hr q g hq => hB _ _ _ p.2 (nx_val_eq_succ h p.2) r hr q g hq) _ hj
theorem continuous_vx_apply (w : RP K) (a : Fin m) : Continuous fun x : Bk k → ℝ => vx k x w a := by
  unfold vx
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
theorem continuous_nS {X : Type} [TopologicalSpace X] {v : X → Fin n → ℝ} (hv : Continuous v) : Continuous fun x => nS (v x) := by
  refine continuous_unitriangularOf.comp (continuous_pi fun p => ?_)
  unfold BlockRootCoordinates
  split_ifs
  · exact (continuous_apply _).comp hv
  · exact continuous_const
theorem continuous_LI_realPlaceBlock : Continuous (BlockLowerUnipotent k : (Bk k → ℝ) → ArchimedeanGL₃ K m) := by
  unfold BlockLowerUnipotent
  refine (continuous_const.mul ?_).mul continuous_const
  exact Continuous.prodMk (continuous_pi fun w => continuous_nS (continuous_pi fun a => continuous_vx_apply w a)) continuous_const
theorem sI_mul_self₂ (hk : IsDiscreteSeriesBlockData k) : sI hk * sI hk = (1 : ArchimedeanGL₃ K m) :=
  Prod.ext (funext fun w => sM_mul_self (bd_lb hk w)) (funext fun w => mul_one _)
theorem dkR : ((dk ℝ : ℕ) : ℝ) = 1 := by simp [dk]
theorem ph_of_blockTriangular {𝕜 : Type} [RCLike 𝕜] (ν : Fin n → ℝ) {b : G 𝕜 n} (hb : b.val.BlockTriangular id) :
    ph ν b = ∏ a, ‖b.val a a‖ ^ ((dk 𝕜 : ℝ) * (ν a + (rhoB n a).re)) := by
  unfold ph
  refine Finset.prod_congr rfl fun a _ => ?_
  have : dI b a = ‖b.val a a‖ := by
    have := B.dI_triangular_mul_compact hb (one_mem (MaximalCompactGL 𝕜 n)) a
    rwa [mul_one] at this
  rw [this]
theorem cB_congr_of_diag_eq {𝕜 : Type} [RCLike 𝕜] (χ : Fin n → 𝕜 → ℂ) {b b' : G 𝕜 n} (h : ∀ a, b.val a a = b'.val a a) : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ b = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ b' := by
  simp only [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, h]
theorem norm_cB_chR {ee : Fin n → ℕ} {u : Fin n → ℂ} {b : G ℝ n} (hb : b.val.BlockTriangular id) :
    ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (ee i) (u i)) b‖ = ∏ a, ‖b.val a a‖ ^ ((u a).re + (rhoB n a).re) := by
  have := norm_cB_eq_ph_mul (nmR ee u) hb (one_mem (MaximalCompactGL ℝ n))
  rw [mul_one, ph_of_blockTriangular _ hb] at this
  rw [this]
  simp only [dkR, one_mul]
theorem norm_cB_chC {ee : Fin n → ℤ} {u : Fin n → ℂ} {b : G ℂ n} (hb : b.val.BlockTriangular id) :
    ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (ee i) (u i)) b‖ = ph (fun i => (u i).re) b := by
  have := norm_cB_eq_ph_mul (nmC ee u) hb (one_mem (MaximalCompactGL ℂ n))
  rwa [mul_one] at this
end UnitaryWhittaker.AJacB
end
end
section
open NumberField Matrix MeasureTheory Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open AutomorphicRepresentationsGL.BadulescuRenardClassification (iwasawa_decomposition₂)
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} {k : RP K → Fin m → ℕ}
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {c : ArchimedeanWhittakerTheory.Par K m} {f : ArchimedeanGL₃ K m → ℂ}
theorem exp_place (hk : IsDiscreteSeriesBlockData k) (c : ArchimedeanWhittakerTheory.Par K m) (w : RP K) (x : Fin m → ℝ) (hx : ∀ a, 0 < x a) :
    (∏ a, x (pe (k w) a) ^ (((bp k c).1 w a).re + (rhoB m a).re)) *
      (∏ a, if 0 < k w a then (x a / x (nx a)) * min 1 ((x a / x (nx a)) ^ ((k w a : ℝ) - 1 / 2)) else 1) ≤
    ∏ a, x a ^ ((rc k c).1 w a + (rhoB m a).re) := by
  have h := bd_lb hk w
  refine exp_le h x hx _ _ (fun i hi => ?_) (fun a p q => ?_)
  · have e1 := st_top hk hi
    have e2 := blockStart_nextIndex₂ h hi
    obtain ⟨b1, b2⟩ := bp_apply_of_pos hk c hi
    refine ⟨?_, ?_, ?_⟩
    · rw [b1]; simp [rc, cn, e1]
    · rw [b2]; simp [rc, cn, e1]
    · simp [rc, cn, e1, e2]
  · have e1 := st_not q
    have : k w a = 0 := by omega
    simp [rc, cn, bp, off, e1, this]
theorem inner_data (hk : IsDiscreteSeriesBlockData k) (hS : Sect e l (bp k c) f) (h : ArchimedeanGL₃ K m) :
    ∃ (A : ℂ) (α β : Bk k → ℝ) (κ₀ : ArchimedeanMaximalCompact K m), (∀ p, α p ≠ 0) ∧ (∀ x, f (BlockLowerUnipotent k x * h) = A * f (BlockLowerUnipotent k (α * x + β) * kI κ₀)) ∧
      ‖A‖ * (∏ p : Bk k, |α p|⁻¹ * min 1 (|α p|⁻¹ ^ ((k p.1.1 p.1.2 : ℝ) - 1 / 2))) ≤ AJac0.ArchimedeanLocalProduct (rc k c) (sI hk * h) := by
  set h2 := sI hk * h with hh2
  choose b1 k1 hk1 hb1 e1 using fun w => iwasawa_decomposition₂ (h2.1 w)
  choose b2 k2 hk2 hb2 e2 using fun w => iwasawa_decomposition₂ (h2.2 w)
  let kc : ArchimedeanMaximalCompact K m := (fun w => ⟨k1 w, hk1 w⟩, fun w => ⟨k2 w, hk2 w⟩)
  let b : ArchimedeanGL₃ K m := (b1, b2)
  have eh2 : h2 = b * kI kc := Prod.ext (funext e1) (funext e2)
  have eh : h = sI hk * b * kI kc := by
    rw [mul_assoc, ← eh2, hh2, ← mul_assoc, sI_mul_self₂, one_mul]
  have d0 : ∀ w a, (b1 w).val a a ≠ 0 := fun w a => tri_ne (hb1 w) a
  let α : Bk k → ℝ := fun p => (b1 p.1.1).val (nx p.1.2) (nx p.1.2) / (b1 p.1.1).val p.1.2 p.1.2
  let β : Bk k → ℝ := fun p => (b1 p.1.1).val p.1.2 (nx p.1.2) / (b1 p.1.1).val p.1.2 p.1.2
  have hα : ∀ p, α p ≠ 0 := fun p => div_ne_zero (d0 _ _) (d0 _ _)
  have vy : ∀ x w, vx k (α * x + β) w = wy (k w) (b1 w) (vx k x w) := fun x w => by
    funext a
    by_cases t : 0 < k w a
    · simp only [vx, wy, t, dif_pos, if_true, Pi.add_apply, Pi.mul_apply, α, β]
      have := d0 w a
      field_simp
      ring
    · simp [vx, wy, t]
  choose B hB1 hB2 hB3 using fun (x : Bk k → ℝ) (w : RP K) => loc_id (bd_lb hk w) (sup_vx_realPlaceBlock x w) (hb1 w)
  let Bx : (Bk k → ℝ) → ArchimedeanGL₃ K m := fun x => (B x, b2)
  have hBx : ∀ x, InArchimedeanBorel (Bx x) := fun x => ⟨hB1 x, hb2⟩
  have gp : ∀ x, BlockLowerUnipotent k x * sI hk * b = Bx x * BlockLowerUnipotent k (α * x + β) * sI hk := fun x => Prod.ext
    (funext fun w => by
      show (BlockLowerUnipotent k x).1 w * sM (bd_lb hk w) * b1 w = B x w * (BlockLowerUnipotent k (α * x + β)).1 w * sM (bd_lb hk w)
      rw [LI_fst_eq_Lw, LI_fst_eq_Lw, vy, hB3 x w])
    (funext fun w => by
      show (BlockLowerUnipotent k x).2 w * 1 * b2 w = b2 w * (BlockLowerUnipotent k (α * x + β)).2 w * 1
      rw [LI_snd_eq_one, LI_snd_eq_one]; simp)
  have hκ : ∃ κ₀ : ArchimedeanMaximalCompact K m, sI hk * kI kc = kI κ₀ :=
    ⟨(fun w => ⟨sM (bd_lb hk w), sM_mem_maximalCompact _⟩ * kc.1 w, kc.2), Prod.ext (funext fun w => rfl) (funext fun w => one_mul _)⟩
  obtain ⟨κ₀, eκ⟩ := hκ
  let A : ℂ := cBI e l (bp k c) (Bx 0)
  have eA : ∀ x, cBI e l (bp k c) (Bx x) = A := fun x => by
    simp only [A, cBI, Bx]
    congr 1
    exact Finset.prod_congr rfl fun w _ => cB_congr_of_diag_eq _ fun a => by rw [hB2, hB2]
  refine ⟨A, α, β, κ₀, hα, fun x => ?_, ?_⟩
  · calc f (BlockLowerUnipotent k x * h) = f (BlockLowerUnipotent k x * sI hk * b * kI kc) := by rw [eh]; simp only [mul_assoc]
      _ = f (Bx x * (BlockLowerUnipotent k (α * x + β) * (sI hk * kI kc))) := by rw [gp]; simp only [mul_assoc]
      _ = _ := by rw [hS.2 _ _ (hBx x), eA, eκ]
  · have hr : AJac0.ArchimedeanLocalProduct (rc k c) h2 = AJac0.ArchimedeanLocalProduct (rc k c) b := by
      rw [eh2]; exact Ps_K _ _ (kI kc) hk1 hk2
    rw [hr, AJac0.ArchimedeanLocalProduct]
    let x : RP K → Fin m → ℝ := fun w a => ‖(b1 w).val a a‖
    have x0 : ∀ w a, 0 < x w a := fun w a => norm_pos_iff.2 (d0 w a)
    let g : Bk k → ℝ := fun p => |α p|⁻¹ * min 1 (|α p|⁻¹ ^ ((k p.1.1 p.1.2 : ℝ) - 1 / 2))
    have ga : ∀ (p : Bk k), |α p|⁻¹ = x p.1.1 p.1.2 / x p.1.1 (nx p.1.2) := fun p => by
      simp only [α, x]; rw [abs_div, inv_div]; rfl
    let D : RP K → ℝ := fun w => ∏ a, if h : 0 < k w a then g ⟨(w, a), h⟩ else 1
    let P : RP K → ℝ := fun w => ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e w i) ((bp k c).1 w i)) (B 0 w)‖
    let Q : CP K → ℝ := fun w => ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (l w i) ((bp k c).2 w i)) (b2 w)‖
    have eP : ∀ w, P w * D w ≤ ph ((rc k c).1 w) (b1 w) := fun w => by
      have := exp_place hk c w (x w) (x0 w)
      rw [ph_of_blockTriangular _ (hb1 w)]
      simp only [dkR, one_mul]
      have e1 : P w = ∏ a, x w (pe (k w) a) ^ (((bp k c).1 w a).re + (rhoB m a).re) := by
        simp only [P, norm_cB_chR (hB1 0 w), hB2 0 w]; rfl
      have e2 : D w = ∏ a, if 0 < k w a then (x w a / x w (nx a)) * min 1 ((x w a / x w (nx a)) ^ ((k w a : ℝ) - 1 / 2)) else 1 :=
        Finset.prod_congr rfl fun a _ => by
          by_cases t : 0 < k w a
          · simp only [t, dif_pos, if_true, g, ga]
          · simp [t]
      rw [e1, e2]
      exact this
    have eQ : ∀ w, Q w = ph ((rc k c).2 w) (b2 w) := fun w => norm_cB_chC (hb2 w)
    have eA' : ‖A‖ = (∏ w, P w) * ∏ w, Q w := by
      simp only [A, cBI, Bx, norm_mul, norm_prod, P, Q]
    have P0 : ∀ w, 0 ≤ P w * D w := fun w => by
      refine mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun a _ => ?_)
      split_ifs with t
      · refine mul_nonneg (inv_nonneg.2 (abs_nonneg _)) (le_min zero_le_one (Real.rpow_nonneg (inv_nonneg.2 (abs_nonneg _)) _))
      · exact zero_le_one
    have Q0 : 0 ≤ ∏ w, Q w := Finset.prod_nonneg fun w _ => norm_nonneg _
    rw [eA', show (∏ p, |α p|⁻¹ * min 1 (|α p|⁻¹ ^ ((k p.1.1 p.1.2 : ℝ) - 1 / 2))) = ∏ w, D w from prod_realPlaceBlock g]
    calc _ = (∏ w, P w * D w) * ∏ w, Q w := by rw [Finset.prod_mul_distrib]; ring
      _ ≤ (∏ w, ph ((rc k c).1 w) (b1 w)) * ∏ w, Q w :=
          mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun w _ => P0 w) fun w _ => eP w) Q0
      _ = _ := by simp only [eQ]; rfl
theorem chB_add (x y : Bk k → ℝ) : chB (x + y) = chB x * chB y := by
  simp only [chB, Pi.add_apply, Finset.sum_add_distrib, ← Complex.exp_add]
  congr 1; push_cast; ring
theorem norm_chB_realPlaceBlock (x : Bk k → ℝ) : ‖chB x‖ = 1 := by rw [chB, Complex.norm_exp_ofReal_mul_I]
end UnitaryWhittaker.AJacB
namespace UnitaryWhittaker
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac AJac0 RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R AJacB
theorem jacquetInnerIntegralDecay_holds : JacquetInnerIntegralDecay := by
  intro K _ _ m e l k hk par
  let κ : Bk k → ℕ := fun p => k p.1.1 p.1.2
  obtain ⟨C0, C00, hC⟩ := norm_fourier_le_of_vanishing_moments κ (fun p => p.2)
  set Dc : ℝ := ∏ p : Bk k, (2 : ℝ) ^ (κ p + 1) with hD
  have D0 : 0 < Dc := Finset.prod_pos fun p _ => by positivity
  have W0 : ∀ x : Bk k → ℝ, 0 < ∏ p : Bk k, wt (κ p) (x p) := fun x => Finset.prod_pos fun p _ => wt_pos _ _
  refine ⟨Dc * (1 + C0), by positivity, fun c f hS hB => ?_⟩
  have D1 : ∀ (x : Bk k → ℝ) g S, (∀ κ', ‖f (kI κ' * g)‖ ≤ S) → ‖f (BlockLowerUnipotent k x * g)‖ ≤ Dc * S * ∏ p, wt (κ p) (x p) := fun x g S h => by
    have S0 : 0 ≤ S := (norm_nonneg _).trans (h k1)
    refine (dec_T hk hS Finset.univ x (by simp) g S h).trans ?_
    calc S * ∏ p, cA (x p) ^ (k p.1.1 p.1.2 + 1) ≤ S * ∏ p, ((2 : ℝ) ^ (κ p + 1) * wt (κ p) (x p)) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p _ => (pow_pos (blockConstant_pos₂ _) _).le) fun p _ => cA_pow_le_two_pow_mul_wt _ _) S0
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
  refine ⟨fun x g S h => (D1 x g S h).trans ?_, fun M hM h => ?_⟩
  · have S0 : 0 ≤ S := (norm_nonneg _).trans (h k1)
    have := W0 x
    have c : Dc * S ≤ Dc * (1 + C0) * S := by nlinarith [mul_nonneg (mul_nonneg D0.le C00) S0]
    exact mul_le_mul_of_nonneg_right c this.le
  · have M0 : 0 ≤ M := (norm_nonneg _).trans (hM k1)
    obtain ⟨A, α, β, κ₀, hα, ex, hA⟩ := inner_data hk hS h
    let φ : (Bk k → ℝ) → ℂ := fun y => f (BlockLowerUnipotent k y * kI κ₀)
    have cφ : Continuous φ := hS.1.comp (continuous_LI_realPlaceBlock.mul continuous_const)
    have bφ : ∀ y, ‖φ y‖ ≤ (Dc * M) * ∏ p, wt (κ p) (y p) := fun y => D1 y _ M fun κ' => hM (κ' * κ₀)
    let t : Bk k → ℝ := fun p => (α p)⁻¹
    have F := hC φ (Dc * M) cφ bφ (fun p y j hj => moments hk par hS hB _ p y j hj) t
    let G' : (Bk k → ℝ) → ℂ := fun y => φ y * chB (t * (y - β))
    have e1 : BlockIntegral₂ k f h = A * ∫ x, G' (α * x + β) := by
      rw [BlockIntegral₂, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [G', ex x, mul_assoc]
      congr 3
      funext p
      simp [t, hα p]
    have e2 : ∫ x, G' (α * x + β) = (∏ p, |α p|)⁻¹ * ∫ y, G' y := by
      rw [scaleC hα (fun z => G' (z + β)), integral_add_right_eq_self G' β]
    have e3 : ∫ y, G' y = chB (-(t * β)) * ∫ y, φ y * Complex.exp ((2 * Real.pi * ∑ p, t p * y p : ℝ) * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have : t * (y - β) = -(t * β) + t * y := by ring
      simp only [G', this, chB_add]
      have : chB (t * y) = Complex.exp ((2 * Real.pi * ∑ p, t p * y p : ℝ) * Complex.I) := rfl
      rw [this]; ring
    rw [e1, e2, e3, norm_mul, norm_mul, norm_mul, norm_chB_realPlaceBlock, one_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Finset.prod_nonneg fun p _ => abs_nonneg _))]
    have Ps0 := (AJac0.Ps_pos (rc k c) (sI hk * h)).le
    have Pi0 : 0 ≤ (∏ p, |α p|)⁻¹ := inv_nonneg.2 (Finset.prod_nonneg fun p _ => abs_nonneg _)
    have eT : ∀ p, |t p| = |α p|⁻¹ := fun p => abs_inv _
    simp only [eT] at F
    calc _ ≤ ‖A‖ * ((∏ p, |α p|)⁻¹ * (C0 * (Dc * M) * ∏ p : Bk k, min 1 (|α p|⁻¹ ^ ((κ p : ℝ) - 1 / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F Pi0) (norm_nonneg _)
      _ = (C0 * Dc * M) * (‖A‖ * ∏ p : Bk k, |α p|⁻¹ * min 1 (|α p|⁻¹ ^ ((k p.1.1 p.1.2 : ℝ) - 1 / 2))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]; ring
      _ ≤ (C0 * Dc * M) * AJac0.ArchimedeanLocalProduct (rc k c) (sI hk * h) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ _ := by
          have : C0 * Dc * M ≤ Dc * (1 + C0) * M := by nlinarith [mul_nonneg D0.le M0]
          exact mul_le_mul_of_nonneg_right this Ps0
end UnitaryWhittaker
end
end
section
namespace UnitaryWhittaker
theorem jacquetIntegral_block : BlockJacquetIntegralOfParity := jacquet_integral_assembly jacquetInnerIntegralDecay_holds jacquet_outer_integral jac0_holds
end UnitaryWhittaker
end
