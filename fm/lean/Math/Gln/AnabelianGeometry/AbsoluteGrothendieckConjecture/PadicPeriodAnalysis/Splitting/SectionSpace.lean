import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g n : ℕ}

theorem polyradiusGaussNorm_const_nonneg (r : ℝ) (f : MvPowerSeries (Fin g) C') :
    0 ≤ polyradiusGaussNorm (fun _ : Fin g => r) f :=
  polyradiusGaussNorm_nonneg _ f

theorem polyradiusGaussNorm_const_neg (r : ℝ) (f : MvPowerSeries (Fin g) C') :
    polyradiusGaussNorm (fun _ : Fin g => r) (-f) = polyradiusGaussNorm (fun _ : Fin g => r) f :=
  MvPowerSeries.gaussNorm_neg _ _ (fun x => norm_neg x) f

theorem polyradiusGaussNorm_const_smul (r : ℝ) (a : C') (f : MvPowerSeries (Fin g) C') :
    polyradiusGaussNorm (fun _ : Fin g => r) (a • f) = ‖a‖ * polyradiusGaussNorm (fun _ : Fin g => r) f := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
  congr 1
  funext t
  rw [MvPowerSeries.coeff_smul]
  show ‖a * coeff t f‖ * _ = ‖a‖ * (‖coeff t f‖ * _)
  rw [norm_mul, mul_assoc]

theorem C_mem_tateAlgebraEqualRadius₇ (r : ℝ) (a : C') :
    (MvPowerSeries.C a : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r :=
  MvPowerSeries.isRestricted_C _ a

theorem smul_mem_tateAlgebraEqualRadius₂ {r : ℝ} (a : C') {f : MvPowerSeries (Fin g) C'}
    (hf : f ∈ tateAlgebraEqualRadius C' g r) : a • f ∈ tateAlgebraEqualRadius C' g r := by
  rw [MvPowerSeries.smul_eq_C_mul]
  exact (tateAlgebraEqualRadius C' g r).mul_mem (C_mem_tateAlgebraEqualRadius₇ r a) hf

theorem polyradiusGaussNorm_const_sum_le {r : ℝ} (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin g) C') (hf : ∀ i ∈ s, f i ∈ tateAlgebraEqualRadius C' g r) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, polyradiusGaussNorm (fun _ : Fin g => r) (f i) ≤ b) :
    polyradiusGaussNorm (fun _ : Fin g => r) (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    exact hb
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hs : ∑ i ∈ s, f i ∈ tateAlgebraEqualRadius C' g r :=
      Subring.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine (polyradiusGaussNorm_add_le_max (fun _ => hr) (hf j (Finset.mem_insert_self _ _)) hs).trans
      (max_le (h j (Finset.mem_insert_self _ _)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem vectorGaussNorm_nonneg₄ (r : ℝ) (w : Fin n → MvPowerSeries (Fin g) C') :
    0 ≤ vectorGaussNorm r w :=
  Real.iSup_nonneg fun _ => polyradiusGaussNorm_nonneg _ _

theorem gauss_le_vnorm (r : ℝ) (w : Fin n → MvPowerSeries (Fin g) C') (i : Fin n) :
    polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ vectorGaussNorm r w :=
  le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin g => r) (w i)) (Set.finite_range _).bddAbove i

theorem vectorGaussNorm_le_of_forall_le₄ {r b : ℝ} {w : Fin n → MvPowerSeries (Fin g) C'} (hb : 0 ≤ b)
    (h : ∀ i, polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ b) : vectorGaussNorm r w ≤ b :=
  Real.iSup_le h hb

theorem vnorm_le_iff {r b : ℝ} {w : Fin n → MvPowerSeries (Fin g) C'} (hb : 0 ≤ b) :
    vectorGaussNorm r w ≤ b ↔ ∀ i, polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ b :=
  ⟨fun h i => (gauss_le_vnorm r w i).trans h, vectorGaussNorm_le_of_forall_le₄ hb⟩

theorem vnorm_zero (r : ℝ) : vectorGaussNorm r (0 : Fin n → MvPowerSeries (Fin g) C') = 0 :=
  le_antisymm (vectorGaussNorm_le_of_forall_le₄ le_rfl fun i => by
    rw [Pi.zero_apply, polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero])
    (vectorGaussNorm_nonneg₄ r _)

theorem vnorm_neg (r : ℝ) (w : Fin n → MvPowerSeries (Fin g) C') :
    vectorGaussNorm r (-w) = vectorGaussNorm r w := by
  unfold vectorGaussNorm
  congr 1
  funext i
  rw [Pi.neg_apply, polyradiusGaussNorm_const_neg]

theorem vnorm_sub_comm (r : ℝ) (v w : Fin n → MvPowerSeries (Fin g) C') :
    vectorGaussNorm r (v - w) = vectorGaussNorm r (w - v) := by
  rw [← neg_sub, vnorm_neg]

theorem vectorGaussNorm_smul₂ (r : ℝ) (a : C') (w : Fin n → MvPowerSeries (Fin g) C') :
    vectorGaussNorm r (a • w) = ‖a‖ * vectorGaussNorm r w := by
  unfold vectorGaussNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
  congr 1
  funext i
  rw [Pi.smul_apply, polyradiusGaussNorm_const_smul]

theorem Csmul_eq (a : C') (w : Fin n → MvPowerSeries (Fin g) C') :
    (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w = a • w := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, MvPowerSeries.smul_eq_C_mul]

theorem vectorGaussNorm_C_smul_eq_norm_mul (r : ℝ) (a : C') (w : Fin n → MvPowerSeries (Fin g) C') :
    vectorGaussNorm r ((MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w) = ‖a‖ * vectorGaussNorm r w := by
  rw [Csmul_eq, vectorGaussNorm_smul₂]

theorem vnorm_add_le {r : ℝ} (hr : 0 < r) {v w : Fin n → MvPowerSeries (Fin g) C'}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius C' g r) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    vectorGaussNorm r (v + w) ≤ max (vectorGaussNorm r v) (vectorGaussNorm r w) :=
  vectorGaussNorm_le_of_forall_le₄ (le_max_of_le_left (vectorGaussNorm_nonneg₄ r v)) fun i =>
    (polyradiusGaussNorm_add_le_max (fun _ => hr) (hv i) (hw i)).trans
      (max_le_max (gauss_le_vnorm r v i) (gauss_le_vnorm r w i))

theorem vnorm_sub_le {r : ℝ} (hr : 0 < r) {v w : Fin n → MvPowerSeries (Fin g) C'}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius C' g r) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    vectorGaussNorm r (v - w) ≤ max (vectorGaussNorm r v) (vectorGaussNorm r w) := by
  rw [sub_eq_add_neg, ← vnorm_neg r w]
  exact vnorm_add_le hr hv fun i => (tateAlgebraEqualRadius C' g r).neg_mem (hw i)

theorem vnorm_sum_le {r : ℝ} (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → MvPowerSeries (Fin g) C') (hf : ∀ j ∈ s, ∀ i, f j i ∈ tateAlgebraEqualRadius C' g r)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ j ∈ s, vectorGaussNorm r (f j) ≤ b) :
    vectorGaussNorm r (∑ j ∈ s, f j) ≤ b :=
  vectorGaussNorm_le_of_forall_le₄ hb fun i => by
    rw [Finset.sum_apply]
    exact polyradiusGaussNorm_const_sum_le hr s (fun j => f j i) (fun j hj => hf j hj i) hb
      fun j hj => (gauss_le_vnorm r (f j) i).trans (h j hj)

theorem vnorm_eq_zero {r : ℝ} (hr : 0 < r) {w : Fin n → MvPowerSeries (Fin g) C'}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) : vectorGaussNorm r w = 0 ↔ w = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ vnorm_zero r⟩
  have h1 := gauss_le_vnorm r w i
  rw [h] at h1
  exact (polyradiusGaussNorm_eq_zero_iff (fun _ => hr) (hw i)).mp (le_antisymm h1 (polyradiusGaussNorm_nonneg _ _))

theorem vnorm_fsmul_le {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin g) C'}
    (hf : f ∈ tateAlgebraEqualRadius C' g r) {w : Fin n → MvPowerSeries (Fin g) C'}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    vectorGaussNorm r (f • w) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f * vectorGaussNorm r w :=
  vectorGaussNorm_le_of_forall_le₄ (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (vectorGaussNorm_nonneg₄ r w)) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, polyradiusGaussNorm_mul (fun _ => hr) hf (hw i)]
    exact mul_le_mul_of_nonneg_left (gauss_le_vnorm r w i) (polyradiusGaussNorm_nonneg _ _)

theorem nsmul_eq_natCast_smul_vector (k : ℕ) (w : Fin n → MvPowerSeries (Fin g) C') : k • w = (k : C') • w := by
  funext i
  ext t
  rw [Pi.smul_apply, Pi.smul_apply, map_nsmul, MvPowerSeries.coeff_smul, nsmul_eq_mul]

theorem vnorm_nsmul_le (r : ℝ) (k : ℕ) (w : Fin n → MvPowerSeries (Fin g) C') :
    vectorGaussNorm r (k • w) ≤ vectorGaussNorm r w := by
  rw [nsmul_eq_natCast_smul_vector, vectorGaussNorm_smul₂]
  exact mul_le_of_le_one_left (vectorGaussNorm_nonneg₄ r w) (IsUltrametricDist.norm_natCast_le_one C' k)

theorem mulVec_mem_tateAlgebraEqualRadius {r : ℝ} {M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius C' g r) {w : Fin n → MvPowerSeries (Fin g) C'}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) (i : Fin n) : M.mulVec w i ∈ tateAlgebraEqualRadius C' g r := by
  rw [Matrix.mulVec, dotProduct]
  exact Subring.sum_mem _ fun j _ => (tateAlgebraEqualRadius C' g r).mul_mem (hM i j) (hw j)

theorem vnorm_mulVec_le {r : ℝ} (hr : 0 < r)
    {M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius C' g r)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) ≤ c)
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    vectorGaussNorm r (M.mulVec w) ≤ c * vectorGaussNorm r w :=
  vectorGaussNorm_le_of_forall_le₄ (mul_nonneg hc0 (vectorGaussNorm_nonneg₄ r w)) fun i => by
    rw [Matrix.mulVec, dotProduct]
    exact polyradiusGaussNorm_const_sum_le hr Finset.univ (fun j => M i j * w j)
      (fun j _ => (tateAlgebraEqualRadius C' g r).mul_mem (hM i j) (hw j))
      (mul_nonneg hc0 (vectorGaussNorm_nonneg₄ r w)) fun j _ => by
        rw [polyradiusGaussNorm_mul (fun _ => hr) (hM i j) (hw j)]
        exact mul_le_mul (hc i j) (gauss_le_vnorm r w j) (polyradiusGaussNorm_nonneg _ _) hc0

theorem exists_bound_polyradiusGaussNorm_entry (r : ℝ) (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) ≤ c := by
  refine ⟨∑ i, ∑ j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j),
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => polyradiusGaussNorm_nonneg _ _,
    fun i j => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => ∑ j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j))
    (fun i _ => Finset.sum_nonneg fun j _ => polyradiusGaussNorm_nonneg _ _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => polyradiusGaussNorm (fun _ : Fin g => r) (M i j))
    (fun j _ => polyradiusGaussNorm_nonneg _ _) (Finset.mem_univ j)

theorem vnorm_restr {r r' : ℝ} (hr' : 0 < r') (hle : r' ≤ r)
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    (∀ i, w i ∈ tateAlgebraEqualRadius C' g r') ∧ vectorGaussNorm r' w ≤ vectorGaussNorm r w := by
  have h := tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) (fun _ => r') (fun _ => hr')
    (fun _ => hle)
  exact ⟨fun i => h.1 (hw i), vectorGaussNorm_le_of_forall_le₄ (vectorGaussNorm_nonneg₄ r w) fun i =>
    (h.2 _ (hw i)).trans (gauss_le_vnorm r w i)⟩

theorem norm_coeff_mul_weight_le_vectorGaussNorm {r : ℝ} {w : Fin n → MvPowerSeries (Fin g) C'}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) (i : Fin n) (t : Fin g →₀ ℕ) :
    ‖coeff t (w i)‖ * t.prod ((fun _ : Fin g => r) · ^ ·) ≤ vectorGaussNorm r w :=
  (norm_coeff_mul_le_polyradiusGaussNorm (hw i) t).trans (gauss_le_vnorm r w i)

def tateSubmodule (r : ℝ) : Submodule C' (MvPowerSeries (Fin g) C') where
  carrier := tateAlgebraEqualRadius C' g r
  add_mem' := fun ha hb => (tateAlgebraEqualRadius C' g r).add_mem ha hb
  zero_mem' := (tateAlgebraEqualRadius C' g r).zero_mem
  smul_mem' := fun a _ hf => smul_mem_tateAlgebraEqualRadius₂ a hf

theorem sec_add_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {v w : Fin n → MvPowerSeries (Fin g) C'} (hv : v ∈ idempotentBundleSections e r) (hw : w ∈ idempotentBundleSections e r) :
    v + w ∈ idempotentBundleSections e r :=
  ⟨fun i => (tateAlgebraEqualRadius C' g r).add_mem (hv.1 i) (hw.1 i), by rw [Matrix.mulVec_add, hv.2, hw.2]⟩

theorem sec_zero_mem (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (r : ℝ) :
    (0 : Fin n → MvPowerSeries (Fin g) C') ∈ idempotentBundleSections e r :=
  ⟨fun _ => (tateAlgebraEqualRadius C' g r).zero_mem, Matrix.mulVec_zero _⟩

theorem sec_neg_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) : -w ∈ idempotentBundleSections e r :=
  ⟨fun i => (tateAlgebraEqualRadius C' g r).neg_mem (hw.1 i), by rw [Matrix.mulVec_neg, hw.2]⟩

theorem sec_sub_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {v w : Fin n → MvPowerSeries (Fin g) C'} (hv : v ∈ idempotentBundleSections e r) (hw : w ∈ idempotentBundleSections e r) :
    v - w ∈ idempotentBundleSections e r := by
  rw [sub_eq_add_neg]; exact sec_add_mem hv (sec_neg_mem hw)

theorem sec_smul_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r)
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) : f • w ∈ idempotentBundleSections e r :=
  ⟨fun i => (tateAlgebraEqualRadius C' g r).mul_mem hf (hw.1 i), by rw [Matrix.mulVec_smul, hw.2]⟩

theorem sec_csmul_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    (a : C') {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) :
    a • w ∈ idempotentBundleSections e r := by
  rw [← Csmul_eq]
  exact sec_smul_mem (C_mem_tateAlgebraEqualRadius₇ r a) hw

theorem sec_Csmul_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    (a : C') {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) :
    (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w ∈ idempotentBundleSections e r :=
  sec_smul_mem (C_mem_tateAlgebraEqualRadius₇ r a) hw

theorem sec_nsmul_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    (k : ℕ) {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) :
    k • w ∈ idempotentBundleSections e r := by
  rw [nsmul_eq_natCast_smul_vector]
  exact sec_csmul_mem _ hw

theorem sec_sum_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {ι : Type*} (s : Finset ι) (f : ι → Fin n → MvPowerSeries (Fin g) C')
    (hf : ∀ j ∈ s, f j ∈ idempotentBundleSections e r) : ∑ j ∈ s, f j ∈ idempotentBundleSections e r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sec_zero_mem e r
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact sec_add_mem (hf j (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def sectionSubmodule (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (r : ℝ) :
    Submodule C' (Fin n → MvPowerSeries (Fin g) C') where
  carrier := idempotentBundleSections e r
  add_mem' := sec_add_mem
  zero_mem' := sec_zero_mem e r
  smul_mem' := fun a _ hw => sec_csmul_mem a hw

theorem mem_secSub {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {w : Fin n → MvPowerSeries (Fin g) C'} : w ∈ sectionSubmodule e r ↔ w ∈ idempotentBundleSections e r :=
  Iff.rfl

def normedSections (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) {r : ℝ} (_hr : 0 < r) :
    Type _ :=
  sectionSubmodule e r

section sec

variable {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ} {hr : 0 < r}

instance : AddCommGroup (normedSections e hr) := inferInstanceAs (AddCommGroup (sectionSubmodule e r))

instance : Module C' (normedSections e hr) := inferInstanceAs (Module C' (sectionSubmodule e r))

def normedSections.vec (w : normedSections e hr) : Fin n → MvPowerSeries (Fin g) C' :=
  Subtype.val (w : sectionSubmodule e r)

def normedSections.mk (hr : 0 < r) (w : Fin n → MvPowerSeries (Fin g) C') (hw : w ∈ idempotentBundleSections e r) :
    normedSections e hr :=
  (⟨w, hw⟩ : sectionSubmodule e r)

theorem normedSections.vec_mem (w : normedSections e hr) : w.vec ∈ idempotentBundleSections e r :=
  (w : sectionSubmodule e r).2

theorem normedSections.vec_tate (w : normedSections e hr) (i : Fin n) : w.vec i ∈ tateAlgebraEqualRadius C' g r :=
  w.vec_mem.1 i

@[simp] theorem normedSections.vec_mk (w : Fin n → MvPowerSeries (Fin g) C') (hw : w ∈ idempotentBundleSections e r) :
    (normedSections.mk hr w hw).vec = w := rfl

@[simp] theorem normedSections.mk_vec (w : normedSections e hr) : normedSections.mk hr w.vec w.vec_mem = w := rfl

@[ext] theorem normedSections.ext {v w : normedSections e hr} (h : v.vec = w.vec) : v = w :=
  Subtype.ext (p := fun x => x ∈ sectionSubmodule e r) h

theorem normedSections.vec_injective : Function.Injective (normedSections.vec (e := e) (hr := hr)) :=
  fun _ _ h => normedSections.ext h

@[simp] theorem normedSections.vec_add (v w : normedSections e hr) : (v + w).vec = v.vec + w.vec := rfl
@[simp] theorem normedSections.vec_zero : (0 : normedSections e hr).vec = 0 := rfl
@[simp] theorem normedSections.vec_neg (w : normedSections e hr) : (-w).vec = -w.vec := rfl
@[simp] theorem normedSections.vec_sub (v w : normedSections e hr) : (v - w).vec = v.vec - w.vec := rfl
@[simp] theorem normedSections.vec_smul (a : C') (w : normedSections e hr) : (a • w).vec = a • w.vec := rfl

def normedSections.vecLinearMap : normedSections e hr →ₗ[C'] (Fin n → MvPowerSeries (Fin g) C') :=
  (sectionSubmodule e r).subtype

@[simp] theorem normedSections.vecLinearMap_apply (w : normedSections e hr) : normedSections.vecLinearMap w = w.vec := rfl

@[simp] theorem normedSections.vec_nsmul (k : ℕ) (w : normedSections e hr) : (k • w).vec = k • w.vec :=
  map_nsmul (normedSections.vecLinearMap (e := e) (hr := hr)) k w

@[simp] theorem normedSections.vec_sum {ι : Type*} (s : Finset ι) (f : ι → normedSections e hr) :
    (∑ i ∈ s, f i).vec = ∑ i ∈ s, (f i).vec :=
  map_sum (normedSections.vecLinearMap (e := e) (hr := hr)) f s

def sectionAddGroupNorm : AddGroupNorm (normedSections e hr) where
  toFun w := vectorGaussNorm r w.vec
  map_zero' := vnorm_zero r
  add_le' v w := (vnorm_add_le hr v.vec_tate w.vec_tate).trans
    (max_le_add_of_nonneg (vectorGaussNorm_nonneg₄ r _) (vectorGaussNorm_nonneg₄ r _))
  neg' w := vnorm_neg r w.vec
  eq_zero_of_map_eq_zero' w h :=
    normedSections.ext ((vnorm_eq_zero hr w.vec_tate).mp h)

instance normedSections.instNormed : NormedAddCommGroup (normedSections e hr) :=
  sectionAddGroupNorm.toNormedAddCommGroup

theorem normedSections.norm_def (w : normedSections e hr) : ‖w‖ = vectorGaussNorm r w.vec := rfl

theorem normedSections.dist_def (v w : normedSections e hr) : dist v w = vectorGaussNorm r (v.vec - w.vec) := by
  rw [dist_eq_norm, normedSections.norm_def, normedSections.vec_sub]

instance normedSections.instNormedSpace : NormedSpace C' (normedSections e hr) where
  norm_smul_le a w := by
    rw [normedSections.norm_def, normedSections.norm_def, normedSections.vec_smul, vectorGaussNorm_smul₂]

instance normedSections.instUltra : IsUltrametricDist (normedSections e hr) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun v w => by
    rw [normedSections.norm_def, normedSections.norm_def, normedSections.norm_def, normedSections.vec_add]
    exact vnorm_add_le hr v.vec_tate w.vec_tate

end sec

theorem normedSections_complete [CompleteSpace C'] (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C'))
    {r : ℝ} (hr : 0 < r) : CompleteSpace (normedSections e hr) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  set P : (Fin g →₀ ℕ) → ℝ := fun t => t.prod ((fun _ : Fin g => r) · ^ ·) with hP
  have hPpos : ∀ t, 0 < P t := fun t => polyradius_prod_pow_pos₂ (fun _ => hr) t
  have hcd : ∀ a b : normedSections e hr, ∀ i t,
      ‖coeff t (a.vec i) - coeff t (b.vec i)‖ * P t ≤ dist a b := by
    intro a b i t
    rw [normedSections.dist_def]
    have := norm_coeff_mul_weight_le_vectorGaussNorm (w := a.vec - b.vec)
      (fun j => (tateAlgebraEqualRadius C' g r).sub_mem (a.vec_tate j) (b.vec_tate j)) i t
    rw [Pi.sub_apply, map_sub] at this
    exact this
  have hcs : ∀ i t, CauchySeq fun k => coeff t ((u k).vec i) := by
    intro i t
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * P t) (mul_pos hε (hPpos t))
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    have := (hcd (u m) (u k) i t).trans_lt (hN m hm k hk)
    exact lt_of_mul_lt_mul_right this (hPpos t).le
  choose c hc using fun i t => cauchySeq_tendsto_of_complete (hcs i t)
  have hunif : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ i t, ‖coeff t ((u m).vec i) - c i t‖ * P t ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm i t => ?_⟩
    have hlim : Tendsto (fun k => ‖coeff t ((u m).vec i) - coeff t ((u k).vec i)‖ * P t) atTop
        (𝓝 (‖coeff t ((u m).vec i) - c i t‖ * P t)) :=
      ((tendsto_const_nhds.sub (hc i t)).norm).mul_const _
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (hcd (u m) (u k) i t).trans (hN m hm k hk).le
  obtain ⟨W, hW⟩ : ∃ W : Fin n → MvPowerSeries (Fin g) C', ∀ i t, coeff t (W i) = c i t :=
    ⟨fun i t => c i t, fun _ _ => rfl⟩
  have hWt : ∀ i, W i ∈ tateAlgebraEqualRadius C' g r := by
    intro i
    show Tendsto (fun t => ‖coeff t (W i)‖ * P t) cofinite (𝓝 0)
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
      ha.trans_le (mul_nonneg (norm_nonneg _) (hPpos t).le), fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    have h0 : Tendsto (fun t => ‖coeff t ((u N).vec i)‖ * P t) cofinite (𝓝 0) :=
      (u N).vec_tate i
    filter_upwards [(tendsto_order.1 h0).2 (ε / 2) (half_pos hε)] with t ht
    have key : ‖c i t‖ ≤ max ‖coeff t ((u N).vec i)‖ ‖coeff t ((u N).vec i) - c i t‖ := by
      have := IsUltrametricDist.norm_add_le_max (coeff t ((u N).vec i))
        (c i t - coeff t ((u N).vec i))
      rwa [add_sub_cancel, norm_sub_rev (c i t)] at this
    calc ‖coeff t (W i)‖ * P t = ‖c i t‖ * P t := by rw [hW]
      _ ≤ max ‖coeff t ((u N).vec i)‖ ‖coeff t ((u N).vec i) - c i t‖ * P t :=
        mul_le_mul_of_nonneg_right key (hPpos t).le
      _ = max (‖coeff t ((u N).vec i)‖ * P t) (‖coeff t ((u N).vec i) - c i t‖ * P t) :=
        max_mul_of_nonneg _ _ (hPpos t).le
      _ < ε := max_lt (ht.trans (half_lt_self hε)) ((hN N le_rfl i t).trans_lt (half_lt_self hε))
  have hWe : e.mulVec W = W := by
    funext i
    ext t
    have hform : ∀ v : Fin n → MvPowerSeries (Fin g) C', coeff t (e.mulVec v i) =
        ∑ j, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal t, coeff q.1 (e i j) * coeff q.2 (v j) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, map_sum, MvPowerSeries.coeff_mul]
    have h1 : Tendsto (fun k => coeff t (e.mulVec (u k).vec i)) atTop
        (𝓝 (coeff t (e.mulVec W i))) := by
      simp only [hform, hW]
      exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun q _ => (hc j q.2).const_mul _
    have h2 : (fun k => coeff t (e.mulVec (u k).vec i)) = fun k => coeff t ((u k).vec i) := by
      funext k; rw [(u k).vec_mem.2]
    rw [h2] at h1
    rw [hW]
    exact tendsto_nhds_unique h1 (hc i t)
  have hWs : W ∈ idempotentBundleSections e r := ⟨hWt, hWe⟩
  refine ⟨normedSections.mk hr W hWs, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [normedSections.dist_def, normedSections.vec_mk]
  refine lt_of_le_of_lt (vectorGaussNorm_le_of_forall_le₄ (half_pos hε).le fun i => ?_) (half_lt_self hε)
  refine polyradiusGaussNorm_le_of_forall_le (half_pos hε).le fun t => ?_
  rw [Pi.sub_apply, map_sub, hW]
  exact hN m hm i t

section bundle

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem pos_of_mem_admissibleNormRadii (hp : 0 < p) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) : 0 < r :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _) hr.1

abbrev bundleSectionSpace (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r) : Type _ :=
  normedSections (B.e r) hr

theorem bundleSectionSpace_complete [CompleteSpace C'] (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r) :
    CompleteSpace (bundleSectionSpace B hr) :=
  normedSections_complete _ hr

def sectionsOfGrowthLe (B : polydiscConnectionBundle p C' g act d) (x : C') (t r : ℝ) :
    Set (Fin B.n → MvPowerSeries (Fin g) C') :=
  {w | w ∈ idempotentBundleSections (B.e r) r ∧ ∀ s : ℝ, t < s → ∃ K : ℝ, ∀ k : ℕ,
    vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k}

theorem slowGrowthSections_eq_sectionsOfGrowthLe (B : polydiscConnectionBundle p C' g act d) (x : C') (r : ℝ) :
    slowGrowthSections B x r = sectionsOfGrowthLe B x p r :=
  rfl

theorem sectionsOfGrowthLe_mono (B : polydiscConnectionBundle p C' g act d) (x : C') {t t' : ℝ} (h : t ≤ t') (r : ℝ) :
    sectionsOfGrowthLe B x t r ⊆ sectionsOfGrowthLe B x t' r :=
  fun _ hw => ⟨hw.1, fun s hs => hw.2 s (h.trans_lt hs)⟩

end bundle

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
