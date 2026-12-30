import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def InShiftedDominantCone (c : ℝ) (s : Fin m → ℂ) : Prop := ∀ i j : Fin m, i < j → c ≤ (s i).re - (s j).re
def IsGlobalBorelSection (χ : Fin m → Hecke K) (s : Fin m → ℂ) (Φ : G K m → ℂ) : Prop := Continuous Φ ∧
  ∀ (b : G K m) (t : Fin m → IdeleGroup₃ K) g, (jG b).val.BlockTriangular id → (∀ i, (jG b).val i i = ideleToAdele (t i)) →
    Φ (b * g) = (∏ i, ((χ i).χ (t i) : ℂ) * (abI (t i) : ℂ) ^ (s i + rhoB m i)) * Φ g
abbrev AdelicLongWeylElement (K : Type) [Field K] [NumberField K] (m : ℕ) : G K m := rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn m K)
def E1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m → ∃ c : ℝ, ∀ (χ : Fin m → Hecke K) s Φ,
  (∀ i, UHe (χ i)) → InShiftedDominantCone c s → IsGlobalBorelSection χ s Φ → ∃ φ' : G K m → ℂ, Au φ' ∧ (∃ r B, HasModerateGrowth₃ r B φ') ∧
    (∃ z : ℂ, ∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g) ∧ ∀ g,
    Integrable (fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical m K 1 => Φ (AdelicLongWeylElement K m * u.1.1 * g)) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV m K 1) ∧
    PartialWhittakerCoefficient (χb K false) 1 φ' g = ∫ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical m K 1, Φ (AdelicLongWeylElement K m * u.1.1 * g) *
      conj (χb K false (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV m K 1
abbrev LocalUnipotentSubgroup (m : ℕ) (v : RankinSelbergTheory.Pl K) : Subgroup (GLv (Fin m) v) := SymplecticTransfer.unipotentRadicalGL (fun a : Fin m => -(a : ℤ)) (AdelicSymplecticBasics.Fv K v)
instance (priority := high) mNv (v : RankinSelbergTheory.Pl K) : MeasurableSpace (LocalUnipotentSubgroup m v) := borel _
def IsLocalBorelSection (χ : Fin m → Hecke K) (s : Fin m → ℂ) (v : RankinSelbergTheory.Pl K) (f : GLv (Fin m) v → ℂ) : Prop := SymplecticTransfer.FSmooth f ∧
  ∀ (b : GLv (Fin m) v) (t : Fin m → (AdelicSymplecticBasics.Fv K v)ˣ) g, b.val.BlockTriangular id → (∀ i, b.val i i = (t i).val) →
    f (b * g) = (∏ i, ((χ i).loc v (t i) : ℂ) * (‖(t i).val‖ : ℂ) ^ (s i + rhoB m i)) * f g
def νN (m : ℕ) (v : RankinSelbergTheory.Pl K) : Measure (LocalUnipotentSubgroup m v) := SymplecticTransfer.normalizedHaar _ {u | u.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m)}
def LocalJacquetIntegral (v : RankinSelbergTheory.Pl K) (f : GLv (Fin m) v → ℂ) (g : GLv (Fin m) v) : ℂ :=
  ∫ u : LocalUnipotentSubgroup m v, f (SymplecticTransfer.Jn m _ * u.1 * g) * (psi v (SymplecticTransfer.supA u.1.val) : ℂ) ∂νN m v
def E2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m → ∃ c : ℝ, ∀ (χ : Fin m → Hecke K) s,
  (∀ i, UHe (χ i)) → InShiftedDominantCone c s → ∃ f : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ,
  (∀ v, IsLocalBorelSection χ s v (f v) ∧ (∀ g, Integrable (fun u : LocalUnipotentSubgroup m v => f v (SymplecticTransfer.Jn m _ * u.1 * g)) (νN m v)) ∧
    LocalJacquetIntegral v (f v) ∈ Wh (LocalBorelInduction χ s v) (psi v)⁻¹ ∧ LocalJacquetIntegral v (f v) 1 ≠ 0 ∧ Continuous (LocalJacquetIntegral v (f v))) ∧
  ∃ C : ℝ, ∀ᶠ v in cofinite, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m), f v k = 1) ∧
    ∫ u : {u : LocalUnipotentSubgroup m v | u.1 ∉ SymplecticTransfer.IntegralGLSubgroup v (Fin m)}, ‖f v (SymplecticTransfer.Jn m _ * u.1.1)‖ ∂(νN m v).comap Subtype.val ≤ C * SymplecticTransfer.qv v ^ (-2 : ℝ) ∧
    SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (fun i => ((χ i).loc v (SymplecticTransfer.unif v) : ℂ) * (SymplecticTransfer.qv v : ℂ) ^ (-s i)) fun g => LocalJacquetIntegral v (f v) g / LocalJacquetIntegral v (f v) 1
def E3 : Prop := E1 → E2 → BorelEisensteinAbsoluteConvergence
end UnitaryWhittaker.B
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer AdelicSymplecticBasics
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {v : Pl K}
def sfx {n : ℕ} (L : Fin n → ℝ) (p : Fin n) : ℝ := ∑ i, if p ≤ i then L i else 0
theorem abel (n : ℕ) : ∀ (e L : Fin (n + 1) → ℝ) (d : ℝ), (∀ i j, i < j → e j + d ≤ e i) → 0 ≤ d →
    (∀ p, p ≠ 0 → 0 ≤ sfx L p) → (∑ i, e i * L i ≤ e 0 * ∑ i, L i) ∧
      ∀ p, p ≠ 0 → ∑ i, e i * L i ≤ e 0 * ∑ i, L i - d * sfx L p := by
  induction n with
  | zero =>
    intro e L d _ _ _
    refine ⟨by simp, fun p hp => (hp (Fin.ext (by omega))).elim⟩
  | succ n ih =>
    intro e L d he hd hA
    have s1 : ∀ p : Fin (n + 1), sfx L p.succ = sfx (L ∘ Fin.succ) p := fun p => by
      rw [sfx, Fin.sum_univ_succ, if_neg (not_le.2 (Fin.succ_pos p)), zero_add]
      simp only [Fin.succ_le_succ_iff, sfx, Function.comp]
    have s0 : sfx (L ∘ Fin.succ) 0 = ∑ i : Fin (n + 1), L i.succ := by simp [sfx]
    obtain ⟨a, b⟩ := ih (e ∘ Fin.succ) (L ∘ Fin.succ) d (fun i j h => he _ _ (Fin.succ_lt_succ_iff.2 h)) hd
      (fun p hp => s1 p ▸ hA _ (Fin.succ_ne_zero p))
    simp only [Function.comp] at a b
    have T0 : 0 ≤ ∑ i : Fin (n + 1), L i.succ := by
      rw [← s0, ← s1]; exact hA _ (Fin.succ_ne_zero 0)
    have e1 : e (Fin.succ 0) + d ≤ e 0 := he _ _ (Fin.succ_pos 0)
    rw [Fin.sum_univ_succ (fun i => e i * L i), Fin.sum_univ_succ L]
    refine ⟨by nlinarith, fun p hp => ?_⟩
    obtain ⟨p', rfl⟩ := Fin.exists_succ_eq.2 hp
    rw [s1]
    by_cases h0 : p' = 0
    · subst h0; rw [s0]; nlinarith
    · have := b p' h0
      nlinarith
theorem block_mul {p : Fin m} {b k : Matrix (Fin m) (Fin m) (Fv K v)} (hb : b.BlockTriangular id)
    {R : Type} [Fintype R] [DecidableEq R] (f : R → Fin m) (r : R → Fin m) (hr : Function.Injective r)
    (hr' : ∀ i, i ∉ Set.range r → ∀ x, i < r x) :
    (b * k).submatrix r f = b.submatrix r r * k.submatrix r f := by
  refine Matrix.ext fun x y => ?_
  simp only [submatrix_apply, mul_apply]
  exact (Fintype.sum_of_injective r hr (fun j => b (r x) (r j) * k (r j) (f y)) (fun j => b (r x) j * k j (f y))
    (fun i hi => by show b (r x) i * _ = 0; rw [hb (hr' i hi x), zero_mul]) fun i => rfl).symm
abbrev LastRowIndices (p : Fin m) := {i : Fin m // p ≤ i}
theorem rw_range {p : Fin m} (i : Fin m) (h : i ∉ Set.range (Subtype.val : LastRowIndices p → Fin m)) (x : LastRowIndices p) : i < x.1 := by
  have : ¬ p ≤ i := fun e => h ⟨⟨i, e⟩, rfl⟩
  exact (not_le.1 this).trans_le x.2
theorem det_top {p : Fin m} {b : Matrix (Fin m) (Fin m) (Fv K v)} (hb : b.BlockTriangular id) :
    (b.submatrix (Subtype.val : LastRowIndices p → Fin m) Subtype.val).det = ∏ i ∈ Finset.Ici p, b i i := by
  have hT : (b.submatrix (Subtype.val : LastRowIndices p → Fin m) Subtype.val).BlockTriangular id := fun x y h => hb (show y.1 < x.1 from h)
  rw [det_of_upperTriangular hT]
  exact (Finset.prod_subtype (Finset.Ici p) (fun x => by simp) (fun i => b i i)).symm
def fc (a c : Fin m) (y : LastRowIndices a.rev) : Fin m := if y.1 = a.rev then c else y.1.rev
theorem det_u {u : GLv (Fin m) v} (hu : UniT u) (a c : Fin m) :
    (((Jn m (Fv K v)).val * u.val).submatrix (Subtype.val : LastRowIndices a.rev → Fin m) (fc a c)).det = u.val a c := by
  have e : ∀ i j, ((Jn m (Fv K v)).val * u.val) i j = u.val i.rev j := fun i j => by
    simp [mul_apply, Jn_val]
  have lo : (((Jn m (Fv K v)).val * u.val).submatrix (Subtype.val : LastRowIndices a.rev → Fin m) (fc a c)).BlockTriangular
      OrderDual.toDual := fun x y h => by
    have xy : x.1 < y.1 := h
    have : y.1 ≠ a.rev := fun q => by rw [q] at xy; exact absurd xy (not_lt.2 x.2)
    simp only [submatrix_apply, e, fc, if_neg this]
    rw [hu _ _ (Fin.rev_le_rev.2 xy.le)]
    exact one_apply_ne (fun q => xy.ne (Fin.rev_injective q))
  rw [det_of_lowerTriangular _ lo, Finset.prod_eq_single (⟨a.rev, le_rfl⟩ : LastRowIndices a.rev)]
  · simp [e, fc]
  · intro y _ hy
    have : y.1 ≠ a.rev := fun q => hy (Subtype.ext q)
    simp only [submatrix_apply, e, fc, if_neg this]
    rw [hu _ _ le_rfl]; simp
  · simp
theorem entry_le {u b k : GLv (Fin m) v} (hu : UniT u) (hb : b.val.BlockTriangular id) (hk : k ∈ IntegralGLSubgroup v (Fin m))
    (e : Jn m (Fv K v) * u = b * k) (a c : Fin m) : ‖u.val a c‖ ≤ ∏ i ∈ Finset.Ici a.rev, ‖b.val i i‖ := by
  have h1 : (Jn m (Fv K v)).val * u.val = b.val * k.val := by rw [← Units.val_mul, e, Units.val_mul]
  rw [← det_u hu a c, h1, block_mul hb _ _ Subtype.val_injective rw_range (p := a.rev), det_mul, det_top hb, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) (IsIntegralMatrix₃.det fun x y => ?_)
  exact (mem_integralGLSubgroup.1 hk).1 _ _
theorem diag_ne {b : GLv (Fin m) v} (hb : b.val.BlockTriangular id) (i : Fin m) : b.val i i ≠ 0 := by
  have := b.det_ne_zero
  rw [det_of_upperTriangular hb] at this
  exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
theorem diag_prod {u b k : GLv (Fin m) v} (hu : UniT u) (hb : b.val.BlockTriangular id) (hk : k ∈ IntegralGLSubgroup v (Fin m))
    (e : Jn m (Fv K v) * u = b * k) : ∏ i, ‖b.val i i‖ = 1 := by
  have h1 : (Jn m (Fv K v)).val * u.val = b.val * k.val := by rw [← Units.val_mul, e, Units.val_mul]
  have h2 := congrArg (fun x => ‖det x‖) h1
  simp only [det_mul, norm_mul, hu.det, norm_one, mul_one, norm_det_K hk, norm_det_K Jn_mem_integralGL] at h2
  rw [← norm_prod, ← det_of_upperTriangular hb]; exact h2.symm
theorem maj {u b k : GLv (Fin m) v} (hu : UniT u) (hb : b.val.BlockTriangular id) (hk : k ∈ IntegralGLSubgroup v (Fin m))
    (e : Jn m (Fv K v) * u = b * k) {w : Fin m → ℝ} {d : ℝ} (hd : 0 ≤ d) (hw : ∀ i j, i < j → w j + d ≤ w i) :
    ∏ i, ‖b.val i i‖ ^ w i ≤ 1 ∧ ∀ (a c : Fin m) (Q : ℝ), a < c → 0 < Q → Q ≤ ‖u.val a c‖ → ∏ i, ‖b.val i i‖ ^ w i ≤ Q ^ (-d) := by
  rcases m with _ | n
  · exact ⟨by simp, fun a => a.elim0⟩
  set L : Fin (n + 1) → ℝ := fun i => Real.log ‖b.val i i‖ with hL
  have pos : ∀ i, 0 < ‖b.val i i‖ := fun i => norm_pos_iff.2 (diag_ne hb i)
  have sx : ∀ p, sfx L p = Real.log (∏ i ∈ Finset.Ici p, ‖b.val i i‖) := fun p => by
    rw [Real.log_prod fun i _ => (pos i).ne', sfx, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have T1 : ∀ p : Fin (n + 1), 1 ≤ ∏ i ∈ Finset.Ici p, ‖b.val i i‖ := fun p => by
    have := entry_le hu hb hk e p.rev p.rev
    rw [hu _ _ le_rfl, Fin.rev_rev] at this
    simpa using this
  have S0 : ∑ i, L i = 0 := by
    rw [← Real.log_prod fun i _ => (pos i).ne', diag_prod hu hb hk e, Real.log_one]
  have ex : ∏ i, ‖b.val i i‖ ^ w i = Real.exp (∑ i, w i * L i) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [Real.rpow_def_of_pos (pos i), mul_comm]
  obtain ⟨a1, a2⟩ := abel n w L d hw hd fun p _ => by rw [sx]; exact Real.log_nonneg (T1 p)
  rw [ex, S0, mul_zero] at *
  refine ⟨Real.exp_le_one_iff.2 a1, fun a c Q ac Q0 hQ => ?_⟩
  have p0 : a.rev ≠ 0 := fun h => by
    have : (a : ℕ) = n := by have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
    have := c.2
    have : (a : ℕ) < c := ac
    omega
  have := a2 _ p0
  rw [sx] at this
  have QT : Q ≤ ∏ i ∈ Finset.Ici a.rev, ‖b.val i i‖ := hQ.trans (entry_le hu hb hk e a c)
  rw [Real.rpow_def_of_pos Q0]
  refine Real.exp_le_exp.2 (this.trans ?_)
  have := Real.log_le_log Q0 QT
  nlinarith
end UnitaryWhittaker.BorelLocalSections
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals UnitaryWhittaker.B
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {v : Pl K}
instance bNv : BorelSpace (LocalUnipotentSubgroup m v) := ⟨rfl⟩
theorem mem_localUnipotent_iff {g : GLv (Fin m) v} : g ∈ LocalUnipotentSubgroup m v ↔ UniT g :=
  mem_unipotentRadicalGL.trans (isUnitriangular_iff_radical (wt := fun a : Fin m => -(a : ℤ)) fun a b h => by
    have : (a : ℕ) < b := h
    simp only [neg_lt_neg_iff]; exact_mod_cast this).symm
theorem Nv_eq_NU : LocalUnipotentSubgroup m v = UpperUnipotentGroup m v := Subgroup.ext fun _ => mem_localUnipotent_iff
instance νN_haar : (νN m v).IsHaarMeasure := (normalizedHaar_spec_of_isCompact_isOpen (isCompact_unipotentRadicalGL_integral _) (isOpen_unipotentRadicalGL_integral _) ⟨1, one_mem (IntegralGLSubgroup v (Fin m))⟩).1
theorem νN_K : νN m v {u | u.1 ∈ IntegralGLSubgroup v (Fin m)} = 1 := (normalizedHaar_spec_of_isCompact_isOpen (isCompact_unipotentRadicalGL_integral _) (isOpen_unipotentRadicalGL_integral _) ⟨1, one_mem (IntegralGLSubgroup v (Fin m))⟩).2
theorem measurableSpace_eq_subtype_of_borelSpace {V : Subgroup (GLv (Fin m) v)} (ms : MeasurableSpace V) [h : @BorelSpace V _ ms] : ms = Subtype.instMeasurableSpace :=
  h.measurable_eq.trans (Subtype.borelSpace _).measurable_eq.symm
theorem right_inv {V : Subgroup (GLv (Fin m) v)} [ms : MeasurableSpace V] [BorelSpace V] (hV : V = UpperUnipotentGroup m v) (ν : Measure V)
    [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  obtain rfl := measurableSpace_eq_subtype_of_borelSpace ms
  subst hV
  exact haar_right_uni isClosed_unitriangularGroup (fun _ h => h) ν
instance νN_right : (νN m v).IsMulRightInvariant := right_inv Nv_eq_NU _
set_option synthInstance.maxHeartbeats 1000000 in
theorem vol_conj {V : Subgroup (GLv (Fin m) v)} [ms : MeasurableSpace V] [BorelSpace V] (hV : V = UpperUnipotentGroup m v) (ν : Measure V)
    [ν.IsHaarMeasure] (μ : Fin m → ℤ) : ν {x | (tμ m v μ)⁻¹ * x.1 * tμ m v μ ∈ IntegralGLSubgroup v (Fin m)} =
      ENNReal.ofReal (δnh v μ ^ 2) * ν {x | x.1 ∈ IntegralGLSubgroup v (Fin m)} := by
  obtain rfl := measurableSpace_eq_subtype_of_borelSpace ms
  subst hV
  obtain ⟨c, h1, h2⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_isModulus_unipotent (v := v) μ
  have := isMod_any h1 ν integralGLSubgroup_open.measurableSet
  rw [← h2, ENNReal.ofReal_coe_nnreal]; exact this
def StrataVolumeExponent (m : ℕ) : ℤ := -∑ i : Fin m, ((m : ℤ) - 1 - 2 * i) * i
def kμ (m : ℕ) (k : ℕ) : Fin m → ℤ := fun i => (k : ℤ) * i
def Sk (m : ℕ) (v : Pl K) (k : ℕ) : Set (LocalUnipotentSubgroup m v) := {x | (tμ m v (kμ m k))⁻¹ * x.1 * tμ m v (kμ m k) ∈ IntegralGLSubgroup v (Fin m)}
theorem Sk_meas (k : ℕ) : MeasurableSet (Sk m v k) :=
  (integralGLSubgroup_open.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)).measurableSet
theorem vol_Sk (k : ℕ) : νN m v (Sk m v k) = ENNReal.ofReal (qv v ^ ((k : ℤ) * StrataVolumeExponent m)) := by
  rw [Sk, vol_conj Nv_eq_NU, νN_K, mul_one, LocalHarmonicAnalysis.MirabolicRankinSelberg.auxiliarySquare]
  congr 2
  simp only [kμ, StrataVolumeExponent, mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring
theorem Sk_zero {u : LocalUnipotentSubgroup m v} (h : u ∈ Sk m v 0) : u.1 ∈ IntegralGLSubgroup v (Fin m) := by
  have e : kμ m 0 = 0 := by funext i; simp [kμ]
  simpa [Sk, e] using h
theorem small_mem {u : LocalUnipotentSubgroup m v} {k : ℕ} (h : ∀ a c, a < c → ‖u.1.val a c‖ ≤ qv v ^ (k : ℤ)) : u ∈ Sk m v k := by
  have hu : UniT u.1 := mem_localUnipotent_iff.1 u.2
  have e1 : (tμ m v (kμ m k))⁻¹ = tμ m v (-kμ m k) := (tμ_neg _).symm
  have e2 : tμ m v (kμ m k) = (tμ m v (-kμ m k))⁻¹ := by rw [tμ_neg, inv_inv]
  show (tμ m v (kμ m k))⁻¹ * u.1 * tμ m v (kμ m k) ∈ IntegralGLSubgroup v (Fin m)
  rw [e2, inv_inv]
  refine mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, by rw [tμ, (hu.conj_diagonalGL _).det, norm_one]⟩
  by_cases hj : j ≤ i
  · rw [tμ, hu.conj_diagonalGL _ i j hj]; exact IsIntegralMatrix₃.one i j
  rw [norm_tμ_conj]
  refine (mul_le_mul_of_nonneg_left (h i j (not_le.1 hj)) (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
  rw [← zpow_add₀ (residueCard_ne_zero₄ v), zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)]
  have : ((i : ℕ) : ℤ) + 1 ≤ (j : ℕ) := by rw [not_le, Fin.lt_def] at hj; omega
  simp only [kμ, Pi.neg_apply]
  nlinarith [Int.natCast_nonneg k]
theorem exists_Sk (u : LocalUnipotentSubgroup m v) : ∃ k, u ∈ Sk m v k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ a, ∑ c, ‖u.1.val a c‖) (one_lt_residueCard₇ v)
  refine ⟨k, small_mem fun a c _ => ?_⟩
  rw [zpow_natCast]
  refine le_trans ?_ hk.le
  exact (Finset.single_le_sum (f := fun c => ‖u.1.val a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun a => ∑ c, ‖u.1.val a c‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
theorem big_entry {u : LocalUnipotentSubgroup m v} {k : ℕ} (h : u ∉ Sk m v k) : ∃ a c, a < c ∧ qv v ^ (k + 1) ≤ ‖u.1.val a c‖ := by
  by_contra c
  push Not at c
  refine h (small_mem fun a b l => ?_)
  have := c a b l
  rw [← norm_lt_zpow_iff]
  exact_mod_cast this
theorem two_le_residueCard₈ (v : Pl K) : (2 : ℝ) ≤ qv v := by
  have h : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℕ) := one_lt_residueCard₇ v
  have : 1 < Ideal.absNorm v.asIdeal := by exact_mod_cast h
  show (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℕ)
  exact_mod_cast this
theorem tail_le {d C : ℝ} (hC : 0 ≤ C) (hd : (StrataVolumeExponent m : ℝ) + 2 ≤ d) {M : LocalUnipotentSubgroup m v → ℝ≥0∞}
    (hM : ∀ (u : LocalUnipotentSubgroup m v) a c Q, a < c → 0 < Q → Q ≤ ‖u.1.val a c‖ → M u ≤ ENNReal.ofReal (C * Q ^ (-d))) :
    ∫⁻ u in {u : LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)}, M u ∂νN m v ≤ ENNReal.ofReal (C * (2 * qv v ^ (-2 : ℝ))) := by
  set q := qv v with hq
  have q2 : 2 ≤ q := two_le_residueCard₈ v
  have q0 : 0 < q := by linarith
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (C * (q ^ (k + 1)) ^ (-d)) with hc
  have pw : ∀ u ∈ {u : LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)}, M u ≤ ∑' k, (Sk m v (k + 1)).indicator (fun _ => c k) u := fun u hu => by
    classical
    have ex := exists_Sk u
    have n0 : Nat.find ex ≠ 0 := fun e => hu (Sk_zero (e ▸ Nat.find_spec ex))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero n0
    have h1 : u ∈ Sk m v (k + 1) := by have := Nat.find_spec ex; rwa [hk] at this
    have h2 : u ∉ Sk m v k := Nat.find_min ex (by omega)
    obtain ⟨a, b, l, e⟩ := big_entry h2
    refine (hM u a b _ l (pow_pos q0 _) e).trans ?_
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [Set.indicator_of_mem h1]
  have mS : MeasurableSet {u : LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)} :=
    ((integralGLSubgroup_open.preimage continuous_subtype_val).measurableSet).compl
  refine (setLIntegral_mono' mS pw).trans (setLIntegral_le_lintegral _ _ |>.trans ?_)
  rw [lintegral_tsum fun k => (measurable_const.indicator (Sk_meas _)).aemeasurable]
  simp only [lintegral_indicator_const (Sk_meas _), vol_Sk]
  set x : ℝ := q ^ (-2 : ℝ) with hx
  have x0 : 0 ≤ x := (Real.rpow_pos_of_pos q0 _).le
  have x1 : x ≤ 1 / 2 := by
    rw [hx, Real.rpow_neg q0.le, Real.rpow_two, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have term : ∀ k : ℕ, c k * ENNReal.ofReal (q ^ (((k + 1 : ℕ) : ℤ) * StrataVolumeExponent m)) ≤ ENNReal.ofReal (C * x ^ (k + 1)) := fun k => by
    rw [hc, ← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (pow_pos q0 _).le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have a1 : (q ^ (k + 1)) ^ (-d) = q ^ (((k : ℝ) + 1) * (-d)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; push_cast; ring_nf
    have a2 : q ^ (((k + 1 : ℕ) : ℤ) * StrataVolumeExponent m) = q ^ (((k : ℝ) + 1) * (StrataVolumeExponent m : ℝ)) := by
      rw [← Real.rpow_intCast]; push_cast; ring_nf
    have a3 : x ^ (k + 1) = q ^ (((k : ℝ) + 1) * (-2)) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]; push_cast; ring_nf
    rw [a1, a2, a3, ← Real.rpow_add q0]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hs : HasSum (fun k : ℕ => C * x ^ (k + 1)) (C * (x * (1 - x)⁻¹)) := by
    have := (hasSum_geometric_of_lt_one x0 (by linarith)).mul_left (C * x)
    have e : (fun k : ℕ => C * x ^ (k + 1)) = fun k => C * x * x ^ k := by funext k; ring
    rw [e, show C * (x * (1 - x)⁻¹) = C * x * (1 - x)⁻¹ by rw [mul_assoc]]; exact this
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC (pow_nonneg x0 _)) hs.summable, hs.tsum_eq]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
  have : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith
end UnitaryWhittaker.BorelLocalSections
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer WhittakerFunctionals UnitaryWhittaker.B AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {v : Pl K}
def cT (χ : Fin m → Hecke K) (s : Fin m → ℂ) (v : Pl K) (t : Fin m → (Fv K v)ˣ) : ℂ :=
  ∏ i, ((χ i).loc v (t i) : ℂ) * (‖(t i).val‖ : ℂ) ^ (s i + rhoB m i)
def wE (s : Fin m → ℂ) (i : Fin m) : ℝ := (s i).re + ((m : ℝ) - 1) / 2 - i
theorem loc_norm {χ : Hecke K} (h : UHe χ) (x : (Fv K v)ˣ) : ‖(χ.loc v x : ℂ)‖ = 1 := by
  rw [Hecke.loc_apply]; exact h _
theorem norm_cT_eq_prod {χ : Fin m → Hecke K} (hU : ∀ i, UHe (χ i)) (s : Fin m → ℂ) (t : Fin m → (Fv K v)ˣ) :
    ‖cT χ s v t‖ = ∏ i, ‖(t i).val‖ ^ wE s i := by
  rw [cT, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_mul, loc_norm (hU i), one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (t i).ne_zero)]
  congr 1
  simp [rhoB, wE, add_sub_assoc]
theorem wE_add_le_of_coneS {s : Fin m → ℂ} {c : ℝ} (h : InShiftedDominantCone c s) {i j : Fin m} (l : i < j) : wE s j + (c + 1) ≤ wE s i := by
  have h1 := h i j l
  have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast l
  simp only [wE]; linarith
theorem LSec.rt {χ : Fin m → Hecke K} {s} {f : GLv (Fin m) v → ℂ} (h : IsLocalBorelSection χ s v f) (g : GLv (Fin m) v) :
    IsLocalBorelSection χ s v (SymplecticTransfer.rt g f) := ⟨h.1.rt g, fun b t x hb ht => by
  simp only [SymplecticTransfer.rt, mul_assoc]; exact h.2 b t (x * g) hb ht⟩
theorem bdd_K {f : GLv (Fin m) v → ℂ} (h : FSmooth f) : ∃ C, 0 ≤ C ∧ ∀ k ∈ IntegralGLSubgroup v (Fin m), ‖f k‖ ≤ C := by
  obtain ⟨C, hC⟩ := (integralGLSubgroup_compact (v := v) (ι := Fin m)).exists_bound_of_continuousOn h.isLocallyConstant.continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun k hk => (hC k hk).trans (le_max_left _ _)⟩
theorem exists_iwasawa_upperTriangular_mul_integralGL (g : GLv (Fin m) v) : ∃ b k, b.val.BlockTriangular id ∧ k ∈ IntegralGLSubgroup v (Fin m) ∧ g = b * k := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL g
  refine ⟨u * tμ m v μ, k, fun a c h => ?_, hk, e⟩
  have h' : c < a := h
  rw [Units.val_mul, tμ, diagonalGL_val, mul_diagonal, hu a c h'.le, Matrix.one_apply_ne h'.ne', zero_mul]
def diagonalTorusPart {b : GLv (Fin m) v} (hb : b.val.BlockTriangular id) (i : Fin m) : (Fv K v)ˣ := Units.mk0 _ (diag_ne hb i)
theorem sec_le {χ : Fin m → Hecke K} {s} {f : GLv (Fin m) v → ℂ} (hU : ∀ i, UHe (χ i)) (hf : IsLocalBorelSection χ s v f) {C : ℝ}
    (hC : ∀ k ∈ IntegralGLSubgroup v (Fin m), ‖f k‖ ≤ C) {b k : GLv (Fin m) v} (hb : b.val.BlockTriangular id) (hk : k ∈ IntegralGLSubgroup v (Fin m)) :
    ‖f (b * k)‖ ≤ C * ∏ i, ‖b.val i i‖ ^ wE s i := by
  have e := hf.2 b (diagonalTorusPart hb) k hb fun i => rfl
  rw [e, norm_mul]
  have e2 := norm_cT_eq_prod hU s (diagonalTorusPart hb)
  rw [cT] at e2
  rw [e2, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC k hk) (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
theorem sec_J {χ : Fin m → Hecke K} {s} {f : GLv (Fin m) v → ℂ} {c C : ℝ} (hc : 0 ≤ c + 1) (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s)
    (hf : IsLocalBorelSection χ s v f) (C0 : 0 ≤ C) (hC : ∀ k ∈ IntegralGLSubgroup v (Fin m), ‖f k‖ ≤ C) (u : LocalUnipotentSubgroup m v) :
    ‖f (Jn m _ * u.1)‖ ≤ C ∧ ∀ a b Q, a < b → 0 < Q → Q ≤ ‖u.1.val a b‖ → ‖f (Jn m _ * u.1)‖ ≤ C * Q ^ (-(c + 1)) := by
  obtain ⟨b, k, hb, hk, e⟩ := exists_iwasawa_upperTriangular_mul_integralGL (Jn m (Fv K v) * u.1)
  obtain ⟨h1, h2⟩ := maj (mem_localUnipotent_iff.1 u.2) hb hk e hc fun i j l => wE_add_le_of_coneS hs l
  have := sec_le hU hf hC hb hk
  rw [← e] at this
  exact ⟨this.trans (mul_le_of_le_one_right C0 h1), fun a' b' Q l Q0 hQ =>
    this.trans (mul_le_mul_of_nonneg_left (h2 a' b' Q l Q0 hQ) C0)⟩
theorem mK : MeasurableSet {u : LocalUnipotentSubgroup m v | u.1 ∈ IntegralGLSubgroup v (Fin m)} := (integralGLSubgroup_open.preimage continuous_subtype_val).measurableSet
theorem cont_sec {f : GLv (Fin m) v → ℂ} (h : FSmooth f) (g : GLv (Fin m) v) : Continuous fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1 * g) :=
  h.isLocallyConstant.continuous.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
theorem lint_tail {χ : Fin m → Hecke K} {s} {f : GLv (Fin m) v → ℂ} {c C : ℝ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1)
    (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s) (hf : IsLocalBorelSection χ s v f) (C0 : 0 ≤ C) (hC : ∀ k ∈ IntegralGLSubgroup v (Fin m), ‖f k‖ ≤ C) :
    ∫⁻ u in {u : LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)}, ‖f (Jn m _ * u.1)‖ₑ ∂νN m v ≤ ENNReal.ofReal (C * (2 * qv v ^ (-2 : ℝ))) :=
  tail_le C0 hc fun u a b Q l Q0 hQ => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((sec_J c0 hU hs hf C0 hC u).2 a b Q l Q0 hQ)
theorem int_J {χ : Fin m → Hecke K} {s} {f : GLv (Fin m) v → ℂ} {c : ℝ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1)
    (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s) (hf : IsLocalBorelSection χ s v f) : Integrable (fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1)) (νN m v) := by
  obtain ⟨C, C0, hC⟩ := bdd_K hf.1
  have ct : Continuous fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1) := by simpa using cont_sec hf.1 1
  refine ⟨ct.aestronglyMeasurable, ?_⟩
  show ∫⁻ u, ‖f (Jn m _ * u.1)‖ₑ ∂νN m v < ⊤
  rw [← lintegral_add_compl _ mK]
  refine ENNReal.add_lt_top.2 ⟨?_, (lint_tail hc c0 hU hs hf C0 hC).trans_lt ENNReal.ofReal_lt_top⟩
  have : ∫⁻ u in {u : LocalUnipotentSubgroup m v | u.1 ∈ IntegralGLSubgroup v (Fin m)}, ‖f (Jn m _ * u.1)‖ₑ ∂νN m v ≤ ∫⁻ u in {u : LocalUnipotentSubgroup m v | u.1 ∈ IntegralGLSubgroup v (Fin m)}, ENNReal.ofReal C ∂νN m v :=
    lintegral_mono fun u => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (sec_J c0 hU hs hf C0 hC u).1
  refine this.trans_lt ?_
  rw [setLIntegral_const, νN_K, mul_one]
  exact ENNReal.ofReal_lt_top
theorem int_g {χ : Fin m → Hecke K} {s} {f : GLv (Fin m) v → ℂ} {c : ℝ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1)
    (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s) (hf : IsLocalBorelSection χ s v f) (g : GLv (Fin m) v) :
    Integrable (fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1 * g)) (νN m v) :=
  int_J hc c0 hU hs (LSec.rt hf g)
theorem cont_psi : Continuous fun u : LocalUnipotentSubgroup m v => ((psi v (supA u.1.val) : Circle) : ℂ) :=
  continuous_subtype_val.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp (continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_subtype_val)))
theorem int_psi {f : GLv (Fin m) v → ℂ} (h : FSmooth f) {g : GLv (Fin m) v} (hi : Integrable (fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1 * g)) (νN m v)) :
    Integrable (fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1 * g) * (psi v (supA u.1.val) : ℂ)) (νN m v) :=
  hi.mono (((cont_sec h g).mul cont_psi).aestronglyMeasurable) (ae_of_all _ fun u => by rw [norm_mul, Circle.norm_coe, mul_one])
theorem JL_rt_apply (f : GLv (Fin m) v → ℂ) (g h : GLv (Fin m) v) : LocalJacquetIntegral v (SymplecticTransfer.rt h f) g = LocalJacquetIntegral v f (g * h) := by
  simp only [UnitaryWhittaker.B.LocalJacquetIntegral, SymplecticTransfer.rt, mul_assoc]
theorem JL_whittaker_equivariant (f : GLv (Fin m) v → ℂ) {w : GLv (Fin m) v} (hw : UniT w) (g : GLv (Fin m) v) :
    LocalJacquetIntegral v f (w * g) = ((psi v)⁻¹ (supA w.val) : ℂ) * LocalJacquetIntegral v f g := by
  let w' : LocalUnipotentSubgroup m v := ⟨w, mem_localUnipotent_iff.2 hw⟩
  have e := integral_mul_right_eq_self (μ := νN m v) (fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1 * g) * (psi v (supA u.1.val) : ℂ)) w'
  have p : ∀ u : LocalUnipotentSubgroup m v, ((psi v (supA (u * w').1.val) : Circle) : ℂ) = (psi v (supA u.1.val) : ℂ) * (psi v (supA w.val) : ℂ) := fun u => by
    have : supA (u * w').1.val = supA u.1.val + supA w.val := superdiagonalSum_mul (mem_localUnipotent_iff.1 u.2) hw
    rw [this, AddChar.map_add_eq_mul]; rfl
  have i1 : (((psi v)⁻¹ (supA w.val) : Circle) : ℂ) * (psi v (supA w.val) : ℂ) = 1 := by
    rw [AddChar.inv_apply', Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _)]
  rw [UnitaryWhittaker.B.LocalJacquetIntegral, UnitaryWhittaker.B.LocalJacquetIntegral, ← e, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [p]
  show f (Jn m _ * u.1 * (w * g)) * _ = _ * (f (Jn m _ * (u.1 * w) * g) * _)
  rw [show Jn m (Fv K v) * u.1 * (w * g) = Jn m _ * (u.1 * w) * g by group]
  linear_combination (-(f (Jn m _ * (u.1 * w) * g)) * (psi v (supA u.1.val) : ℂ)) * i1
theorem fSmooth_JL {f : GLv (Fin m) v → ℂ} (h : FSmooth f) : FSmooth (LocalJacquetIntegral v f) := by
  obtain ⟨J, hJ, hj⟩ := smooth_iff_exists_open_subgroup.1 h
  exact smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hjj => funext fun g => by
    show LocalJacquetIntegral v f (g * j) = _
    rw [← JL_rt_apply, hj j hjj]⟩
end UnitaryWhittaker.BorelLocalSections
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer WhittakerFunctionals UnitaryWhittaker.B AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory LocalHarmonicAnalysis.Jac
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {v : Pl K}
abbrev LocalBorelSubgroup (m : ℕ) (v : Pl K) : Subgroup (GLv (Fin m) v) := weightParabolicGL v (fun a : Fin m => -(a : ℤ))
theorem mem_localBorelSubgroup {b : GLv (Fin m) v} : b ∈ LocalBorelSubgroup m v ↔ b.val.BlockTriangular id :=
  ⟨fun h a c l => h a c (by have : (c : ℕ) < a := l; simp only [neg_lt_neg_iff]; exact_mod_cast this),
   fun h a c l => h (show (c : ℕ) < a by simpa using l)⟩
open Classical in
def dv (b : GLv (Fin m) v) (i : Fin m) : (Fv K v)ˣ := if h : b.val i i = 0 then 1 else Units.mk0 _ h
theorem dv_val_eq_diag {b : GLv (Fin m) v} (hb : b ∈ LocalBorelSubgroup m v) (i) : (dv b i).val = b.val i i := by
  rw [dv, dif_neg (diag_ne (mem_localBorelSubgroup.1 hb) i)]; rfl
theorem diag_mul {b b' : GLv (Fin m) v} (hb : b ∈ LocalBorelSubgroup m v) (hb' : b' ∈ LocalBorelSubgroup m v) (i) : (b * b').val i i = b.val i i * b'.val i i := by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
  rcases lt_or_gt_of_ne hl with h | h
  · rw [mem_localBorelSubgroup.1 hb h, zero_mul]
  · rw [mem_localBorelSubgroup.1 hb' h, mul_zero]
theorem borelDiagonal_mul {b b' : GLv (Fin m) v} (hb : b ∈ LocalBorelSubgroup m v) (hb' : b' ∈ LocalBorelSubgroup m v) : dv (b * b') = dv b * dv b' :=
  funext fun i => Units.ext (by
    rw [dv_val_eq_diag (mul_mem hb hb'), diag_mul hb hb', Pi.mul_apply, Units.val_mul, dv_val_eq_diag hb, dv_val_eq_diag hb'])
theorem torusCharacter_mul₄ (χ : Fin m → Hecke K) (s) (t t' : Fin m → (Fv K v)ˣ) : cT χ s v (t * t') = cT χ s v t * cT χ s v t' := by
  simp only [cT, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, map_mul, Units.val_mul, Units.val_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  ring
def IsTrivialOnPrincipalUnits (χ : Fin m → Hecke K) (v : Pl K) (r : ℕ) : Prop := ∀ i (x : (Fv K v)ˣ), ‖x.val - 1‖ ≤ (qv v)⁻¹ ^ r → (χ i).loc v x = 1
theorem cT_dv_eq_one {χ : Fin m → Hecke K} {s} {r : ℕ} (h0 : 0 < r) (hr : IsTrivialOnPrincipalUnits χ v r) {x : GLv (Fin m) v} (hx : x ∈ LocalBorelSubgroup m v)
    (hk : x ∈ PrincipalCongruenceSubgroupGL v (Fin m) r) : cT χ s v (dv x) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have c : ‖(dv x i).val - 1‖ ≤ (qv v)⁻¹ ^ r := by
    have := hk.1 i i
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, ← dv_val_eq_diag hx] at this
  have lt : ‖(dv x i).val - 1‖ < 1 := c.trans_lt (pow_lt_one₀ (inv_residueCard_pos₂ v).le (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)) h0.ne')
  have n1 : ‖(dv x i).val‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : Fv K v)) (y := (dv x i).val - 1) (by rw [norm_one]; exact lt.ne')
    rw [add_sub_cancel, norm_one, max_eq_left lt.le] at this
    exact this
  rw [hr i _ c, n1]; simp
def Cl (m : ℕ) (v : Pl K) (r : ℕ) (g : GLv (Fin m) v) : Prop :=
  ∃ b ∈ LocalBorelSubgroup m v, ∃ κ ∈ PrincipalCongruenceSubgroupGL v (Fin m) r, g = b * Jn m _ * κ
theorem cl_wd {χ : Fin m → Hecke K} {s} {r : ℕ} (h0 : 0 < r) (hr : IsTrivialOnPrincipalUnits χ v r) {b b' κ κ' : GLv (Fin m) v} (hb : b ∈ LocalBorelSubgroup m v)
    (hb' : b' ∈ LocalBorelSubgroup m v) (hκ : κ ∈ PrincipalCongruenceSubgroupGL v (Fin m) r) (hκ' : κ' ∈ PrincipalCongruenceSubgroupGL v (Fin m) r) (e : b * Jn m _ * κ = b' * Jn m _ * κ') :
    cT χ s v (dv b) = cT χ s v (dv b') := by
  have x1 : b'⁻¹ * b ∈ LocalBorelSubgroup m v := mul_mem (inv_mem hb') hb
  have x2 : b'⁻¹ * b = Jn m _ * (κ' * κ⁻¹) * (Jn m _)⁻¹ := by
    have : b = b' * Jn m _ * κ' * κ⁻¹ * (Jn m _)⁻¹ := by rw [← e]; group
    rw [this]; group
  have x3 : b'⁻¹ * b ∈ PrincipalCongruenceSubgroupGL v (Fin m) r := x2 ▸ principalCongruenceSubgroupGL_conj Jn_mem_integralGL (mul_mem hκ' (inv_mem hκ))
  have := cT_dv_eq_one (s := s) h0 hr x1 x3
  rw [show b = b' * (b'⁻¹ * b) by group, borelDiagonal_mul hb' x1, torusCharacter_mul₄, this, mul_one]
open Classical in
def fS (χ : Fin m → Hecke K) (s : Fin m → ℂ) (v : Pl K) (r : ℕ) (g : GLv (Fin m) v) : ℂ :=
  if h : Cl m v r g then cT χ s v (dv h.choose) else 0
theorem fS_eq {χ : Fin m → Hecke K} {s} {r : ℕ} (h0 : 0 < r) (hr : IsTrivialOnPrincipalUnits χ v r) {b κ : GLv (Fin m) v} (hb : b ∈ LocalBorelSubgroup m v)
    (hκ : κ ∈ PrincipalCongruenceSubgroupGL v (Fin m) r) : fS χ s v r (b * Jn m _ * κ) = cT χ s v (dv b) := by
  have h : Cl m v r (b * Jn m _ * κ) := ⟨b, hb, κ, hκ, rfl⟩
  rw [fS, dif_pos h]
  obtain ⟨b1, κ1, k1, e⟩ := h.choose_spec
  exact cl_wd h0 hr b1 hb k1 hκ e.symm
theorem fS_ne {χ : Fin m → Hecke K} {s} {r : ℕ} {g : GLv (Fin m) v} (h : ¬ Cl m v r g) : fS χ s v r g = 0 := dif_neg h
theorem fS_sec {χ : Fin m → Hecke K} {s} {r : ℕ} (h0 : 0 < r) (hr : IsTrivialOnPrincipalUnits χ v r) : IsLocalBorelSection χ s v (fS χ s v r) := by
  refine ⟨smooth_iff_exists_open_subgroup.2 ⟨PrincipalCongruenceSubgroupGL v (Fin m) r, principalCongruenceSubgroupGL_open r, fun j hj => funext fun g => ?_⟩, fun b t g hb ht => ?_⟩
  · show fS χ s v r (g * j) = _
    by_cases h : Cl m v r g
    · obtain ⟨b, hb, κ, hκ, rfl⟩ := h
      rw [mul_assoc, fS_eq h0 hr hb (mul_mem hκ hj), fS_eq h0 hr hb hκ]
    · have h' : ¬ Cl m v r (g * j) := fun ⟨b, hb, κ, hκ, e⟩ => h ⟨b, hb, κ * j⁻¹, mul_mem hκ (inv_mem hj), by
        rw [← mul_assoc, ← e]; group⟩
      rw [fS_ne h, fS_ne h']
  · have hb' := mem_localBorelSubgroup.2 hb
    have et : dv b = t := funext fun i => Units.ext ((dv_val_eq_diag hb' i).trans (ht i))
    show _ = cT χ s v t * _
    by_cases h : Cl m v r g
    · obtain ⟨b₁, hb₁, κ, hκ, rfl⟩ := h
      rw [show b * (b₁ * Jn m _ * κ) = (b * b₁) * Jn m _ * κ by group, fS_eq h0 hr (mul_mem hb' hb₁) hκ, fS_eq h0 hr hb₁ hκ,
        borelDiagonal_mul hb' hb₁, torusCharacter_mul₄, et]
    · have h' : ¬ Cl m v r (b * g) := fun ⟨b₁, hb₁, κ, hκ, e⟩ => h ⟨b⁻¹ * b₁, mul_mem (inv_mem hb') hb₁, κ, hκ, by
        rw [mul_assoc, mul_assoc, ← mul_assoc b₁, ← e]; group⟩
      rw [fS_ne h, fS_ne h', mul_zero]
theorem cl_supp {r : ℕ} (h0 : 0 < r) {u : LocalUnipotentSubgroup m v} (h : Cl m v r (Jn m _ * u.1)) : u.1 ∈ PrincipalCongruenceSubgroupGL v (Fin m) r := by
  obtain ⟨b, hb, κ, hκ, e⟩ := h
  set μ : Fin m → ℤ := fun a => -(a : ℤ) with hμ
  obtain ⟨n, hn, hnK, hP⟩ := iwahori h0 μ (inv_mem hκ)
  have eL : ∀ a c : Fin m, ((Jn m _ * b * Jn m _ : GLv (Fin m) v)).val a c = b.val a.rev c.rev := fun a c => by
    have e1 : ∀ (X : Matrix (Fin m) (Fin m) (Fv K v)) a c, ((Jn m (Fv K v)).val * X) a c = X a.rev c := fun X a c => by
      simp [mul_apply, Jn_val]
    have e2 : ∀ (X : Matrix (Fin m) (Fin m) (Fv K v)) a c, (X * (Jn m (Fv K v)).val) a c = X a c.rev := fun X a c => by
      rw [mul_apply, Finset.sum_eq_single c.rev (fun x _ hx => by
        rw [Jn_val, if_neg (fun q => hx (by rw [q, Fin.rev_rev])), mul_zero]) (by simp)]
      simp [Jn_val]
    rw [Units.val_mul, Units.val_mul, e2, e1]
  have hL : Jn m _ * b * Jn m _ ∈ weightParabolicGL v (-μ) := fun a c l => by
    rw [eL]
    have : (a : ℕ) < c := by simpa [hμ] using l
    exact mem_localBorelSubgroup.1 hb (Fin.rev_lt_rev.2 this)
  have eu : u.1 = (Jn m _ * b * Jn m _) * κ := by
    have : Jn m (Fv K v) * (Jn m _ * u.1) = u.1 := by rw [← mul_assoc, Jn_mul_self_eq_one, one_mul]
    rw [← this, e]; group
  have e2 : u.1 * n⁻¹ = (Jn m _ * b * Jn m _) * (n * κ⁻¹)⁻¹ := by rw [eu]; group
  have : u.1 * n⁻¹ = 1 := rad_opp (mul_mem u.2 (inv_mem hn)) (e2 ▸ mul_mem hL (inv_mem hP))
  rw [mul_inv_eq_one.1 this]; exact hnK
theorem fS_J {χ : Fin m → Hecke K} {s} {r : ℕ} (h0 : 0 < r) (hr : IsTrivialOnPrincipalUnits χ v r) (u : LocalUnipotentSubgroup m v) (h : u.1 ∈ PrincipalCongruenceSubgroupGL v (Fin m) r) :
    fS χ s v r (Jn m _ * u.1) = 1 := by
  have := fS_eq (s := s) h0 hr (one_mem _) h
  rwa [one_mul, cT_dv_eq_one h0 hr (one_mem _) (one_mem _)] at this
theorem sup_small {r : ℕ} (h0 : 0 < r) {u : GLv (Fin m) v} (h : u ∈ PrincipalCongruenceSubgroupGL v (Fin m) r) : ‖supA u.val‖ ≤ (qv v)⁻¹ ^ r := by
  have c0 : 0 ≤ (qv v)⁻¹ ^ r := pow_nonneg (inv_residueCard_pos₂ v).le _
  rw [superdiagonalSum_fin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c0 fun a _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c0 fun b _ => ?_
  split_ifs with e
  · have := h.1 a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (fun q => by rw [q] at e; omega), sub_zero] at this
  · simpa using c0
theorem JL_fS_one_ne_zero {χ : Fin m → Hecke K} {s} {r : ℕ} (h0 : 0 < r) (hr : IsTrivialOnPrincipalUnits χ v r) (hψ : ∀ x, ‖x‖ ≤ (qv v)⁻¹ ^ r → psi v x = 1) :
    UnitaryWhittaker.B.LocalJacquetIntegral v (fS χ s v r) 1 ≠ 0 := by
  set S : Set (LocalUnipotentSubgroup m v) := {u | u.1 ∈ PrincipalCongruenceSubgroupGL v (Fin m) r} with hS
  have oS : IsOpen S := (principalCongruenceSubgroupGL_open r).preimage continuous_subtype_val
  have e : ∀ u : LocalUnipotentSubgroup m v, fS χ s v r (Jn m _ * u.1 * 1) * (psi v (supA u.1.val) : ℂ) = S.indicator (fun _ => (1 : ℂ)) u := fun u => by
    rw [mul_one]
    by_cases h : u ∈ S
    · rw [Set.indicator_of_mem h, fS_J h0 hr u h, hψ _ (sup_small h0 h)]; simp
    · rw [Set.indicator_of_notMem h, fS_ne fun c => h (cl_supp h0 c), zero_mul]
  have pos : 0 < νN m v S := oS.measure_pos _ ⟨1, one_mem (PrincipalCongruenceSubgroupGL v (Fin m) r)⟩
  have fin : νN m v S ≠ ⊤ := ne_top_of_le_ne_top (by rw [νN_K]; exact ENNReal.one_ne_top)
    (measure_mono fun u h => principalCongruenceSubgroupGL_le₄ r h : νN m v S ≤ νN m v {u | u.1 ∈ IntegralGLSubgroup v (Fin m)})
  rw [UnitaryWhittaker.B.LocalJacquetIntegral]
  simp only [e]
  rw [integral_indicator_const _ oS.measurableSet]
  have : (νN m v).real S ≠ 0 := (ENNReal.toReal_pos pos.ne' fin).ne'
  simpa using this
theorem exists_r (χ : Fin m → Hecke K) (v : Pl K) : ∃ r, 0 < r ∧ IsTrivialOnPrincipalUnits χ v r ∧ ∀ x, ‖x‖ ≤ (qv v)⁻¹ ^ r → psi v x = 1 := by
  have h1 : ∀ i, ∃ r, ∀ k ∈ PrincipalCongruenceSubgroupGL v (Fin 1) r, (χ i).loc v (Matrix.GeneralLinearGroup.det k) = 1 := fun i => by
    have o : IsOpen {g : GL (Fin 1) (Fv K v) | (χ i).loc v (Matrix.GeneralLinearGroup.det g) = 1} :=
      (_root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.loc_open (χ i) v).preimage AutomorphicRepresentationsGL.det_cont
    exact exists_principalCongruenceSubgroupGL (o.mem_nhds (by simp))
  choose r₀ hr₀ using h1
  obtain ⟨c, hc, -⟩ := exists_conductor (psi v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
  refine ⟨(∑ i, r₀ i) + c.natAbs + 1, by omega, fun i x hx => ?_, fun x hx => hc x (hx.trans ?_)⟩
  · have m1 : dg (fun _ : Fin 1 => x) ∈ PrincipalCongruenceSubgroupGL v (Fin 1) (r₀ i) := by
      refine principalCongruenceSubgroupGL_anti (?_ : r₀ i ≤ (∑ i, r₀ i) + c.natAbs + 1) ((mem_principalCongruenceSubgroupGL_pos (by omega)).2 fun a b => ?_)
      · have := Finset.single_le_sum (f := r₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
      · obtain rfl : a = b := Subsingleton.elim _ _
        rw [Matrix.sub_apply, diagonalGL_val, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact hx
    have := hr₀ i _ m1
    rwa [show Matrix.GeneralLinearGroup.det (dg fun _ : Fin 1 => x) = x from Units.ext ((det_diagonalGL₂ _).trans (by simp))] at this
  · rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    refine zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le ?_
    push_cast; have := abs_nonneg c; have : -|c| ≤ c := neg_abs_le c
    have : (c.natAbs : ℤ) = |c| := Int.natCast_natAbs c
    have s0 : (0 : ℤ) ≤ ∑ i, (r₀ i : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    omega
end UnitaryWhittaker.BorelLocalSections
end
end
