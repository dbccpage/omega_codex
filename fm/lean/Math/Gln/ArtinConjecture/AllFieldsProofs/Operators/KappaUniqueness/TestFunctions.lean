import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.BlockMatrices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorMapFactor
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CyclotomicCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Function Matrix Topology Filter
namespace KappaUniqueness
open ArtinAllFields.EF.Op ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec

variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K)

variable (p) in
def eps (n : ℕ) : ℝ := (p : ℝ) ^ (-(n : ℤ))

theorem eps_nonneg (n : ℕ) : 0 ≤ eps p n := (zpow_pos (by exact_mod_cast hp.1.pos) _).le

theorem eps_le_one (n : ℕ) : eps p n ≤ 1 := zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.1.one_lt.le) (by omega)

omit [FiniteDimensional ℚ_[p] K] in
theorem norm_sum_le {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i

omit [FiniteDimensional ℚ_[p] K] in
theorem norm_det_le {N : ℕ} {y : Matrix (Fin N) (Fin N) K} (h : ∀ r c, ‖y r c‖ ≤ 1) : ‖y.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_sum_le _ _ zero_le_one fun σ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rw [one_smul, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
  · rw [Units.neg_smul, one_smul, norm_neg, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

omit [FiniteDimensional ℚ_[p] K] in
theorem norm_mul_le_one {l m n : ℕ} {x : Matrix (Fin l) (Fin m) K} {y : Matrix (Fin m) (Fin n) K}
    (hx : ∀ r c, ‖x r c‖ ≤ 1) (hy : ∀ r c, ‖y r c‖ ≤ 1) (r c) : ‖(x * y) r c‖ ≤ 1 := by
  rw [Matrix.mul_apply]
  exact norm_sum_le _ _ zero_le_one fun k => by rw [norm_mul]; exact mul_le_one₀ (hx _ _) (norm_nonneg _) (hy _ _)

theorem mem_cpt_iff {N : ℕ} {g : GL (Fin N) K} : g ∈ cpt K N ↔ (∀ r c, ‖g.val r c‖ ≤ 1) ∧ ‖(g.val.det : K)‖ = 1 := Iff.rfl

theorem inv_mem_cpt {N : ℕ} {g : GL (Fin N) K} (h : g ∈ cpt K N) : g⁻¹ ∈ cpt K N := (OverconvergentVectorExistence.compactSubgroupGL K N).inv_mem h

variable (p) in
def Slab (N n : ℕ) [NeZero N] (t : Z2 p) : Set (GL (Fin N) K) :=
  {l | l ∈ cpt K N ∧ ‖ofUnramifiedQuadraticIntegers F t * l.val 0 0 - 1‖ ≤ eps p n}

variable {a b : ℕ} [NeZero a] [NeZero b]

variable (p a b) in
def SlabTestSet (n : ℕ) (w : Z2 p × Z2 p) : Set (GL (Fin (a + b)) K) :=
  {g | g ∈ cpt K (a + b) ∧ (∀ (i : Fin a) (j : Fin b), ‖g.val (Fin.natAdd a j) (Fin.castAdd b i)‖ ≤ eps p n) ∧
    ‖ofUnramifiedQuadraticIntegers F w.1 * g.val (Fin.castAdd b 0) (Fin.castAdd b 0) - 1‖ ≤ eps p n ∧
    ‖ofUnramifiedQuadraticIntegers F w.2 * g.val (Fin.natAdd a 0) (Fin.natAdd a 0) - 1‖ ≤ eps p n}

theorem rad_mem_cpt {m : Matrix (Fin a) (Fin b) K} (hm : m ∈ radInt K a b) : rad m ∈ cpt K (a + b) := by
  refine ⟨fun r c => ?_, ?_⟩
  · change ‖tri 1 m r c‖ ≤ 1
    refine Fin.addCases (fun i => Fin.addCases (fun i' => ?_) fun j' => ?_) (fun j => Fin.addCases (fun i' => ?_) fun j' => ?_) r c
    · simp only [KernelFaces.tri_cc, Prod.fst_one, Matrix.one_apply]; split_ifs <;> simp
    · simp only [KernelFaces.tri_castAdd_natAdd]; exact hm i j'
    · simp only [KernelFaces.tri_natAdd_castAdd, norm_zero]; exact zero_le_one
    · simp only [KernelFaces.tri_nn, Prod.snd_one, Matrix.one_apply]; split_ifs <;> simp
  · change ‖(tri 1 m).det‖ = 1
    simp [KernelFaces.det_tri]

theorem rad_mul_val_nat (m : Matrix (Fin a) (Fin b) K) (g : GL (Fin (a + b)) K) (j : Fin b) (c) :
    (rad m * g).val (Fin.natAdd a j) c = g.val (Fin.natAdd a j) c := by
  rw [Units.val_mul, KernelFaces.val_rad, Matrix.mul_apply, Fin.sum_univ_add]
  simp [Matrix.one_apply]

theorem rad_mul_val_cc (m : Matrix (Fin a) (Fin b) K) (g : GL (Fin (a + b)) K) (i i' : Fin a) :
    (rad m * g).val (Fin.castAdd b i) (Fin.castAdd b i') =
      g.val (Fin.castAdd b i) (Fin.castAdd b i') + ∑ j : Fin b, m i j * g.val (Fin.natAdd a j) (Fin.castAdd b i') := by
  rw [Units.val_mul, KernelFaces.val_rad, Matrix.mul_apply, Fin.sum_univ_add]
  simp [Matrix.one_apply]

theorem mul_rad_val_cast (m : Matrix (Fin a) (Fin b) K) (g : GL (Fin (a + b)) K) (r) (i : Fin a) :
    (g * rad m).val r (Fin.castAdd b i) = g.val r (Fin.castAdd b i) := by
  rw [Units.val_mul, KernelFaces.val_rad, Matrix.mul_apply, Fin.sum_univ_add]
  simp [Matrix.one_apply]

theorem mul_rad_val_nn (m : Matrix (Fin a) (Fin b) K) (g : GL (Fin (a + b)) K) (j j' : Fin b) :
    (g * rad m).val (Fin.natAdd a j) (Fin.natAdd a j') =
      (∑ i : Fin a, g.val (Fin.natAdd a j) (Fin.castAdd b i) * m i j') + g.val (Fin.natAdd a j) (Fin.natAdd a j') := by
  rw [Units.val_mul, KernelFaces.val_rad, Matrix.mul_apply, Fin.sum_univ_add]
  simp [Matrix.one_apply]

omit [FiniteDimensional ℚ_[p] K] in
theorem norm_ofQuadraticIntegers_le_one (t : Z2 p) : ‖ofUnramifiedQuadraticIntegers F t‖ ≤ 1 := t.2.2

omit [FiniteDimensional ℚ_[p] K] in
theorem slab_condition_add_iff (t : Z2 p) {n : ℕ} {x δ : K} (hδ : ‖δ‖ ≤ eps p n) :
    ‖ofUnramifiedQuadraticIntegers F t * (x + δ) - 1‖ ≤ eps p n ↔ ‖ofUnramifiedQuadraticIntegers F t * x - 1‖ ≤ eps p n := by
  have h : ‖ofUnramifiedQuadraticIntegers F t * δ‖ ≤ eps p n := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ofQuadraticIntegers_le_one F t)).trans hδ
  constructor <;> intro k
  · have := IsUltrametricDist.norm_add_le_max (ofUnramifiedQuadraticIntegers F t * (x + δ) - 1) (-(ofUnramifiedQuadraticIntegers F t * δ))
    rw [show ofUnramifiedQuadraticIntegers F t * (x + δ) - 1 + -(ofUnramifiedQuadraticIntegers F t * δ) = ofUnramifiedQuadraticIntegers F t * x - 1 by ring, norm_neg] at this
    exact this.trans (max_le k h)
  · have := IsUltrametricDist.norm_add_le_max (ofUnramifiedQuadraticIntegers F t * x - 1) (ofUnramifiedQuadraticIntegers F t * δ)
    rw [show ofUnramifiedQuadraticIntegers F t * x - 1 + ofUnramifiedQuadraticIntegers F t * δ = ofUnramifiedQuadraticIntegers F t * (x + δ) - 1 by ring] at this
    exact this.trans (max_le k h)

theorem rad_mul_mem {m : Matrix (Fin a) (Fin b) K} (hm : m ∈ radInt K a b) (g : GL (Fin (a + b)) K) (n : ℕ) (w : Z2 p × Z2 p) :
    rad m * g ∈ SlabTestSet p F a b n w ↔ g ∈ SlabTestSet p F a b n w := by
  simp only [SlabTestSet, Set.mem_ofPred_eq, rad_mul_val_nat, rad_mul_val_cc]
  have hc : rad m * g ∈ cpt K (a + b) ↔ g ∈ cpt K (a + b) := (OverconvergentVectorExistence.compactSubgroupGL K (a + b)).mul_mem_cancel_left (rad_mem_cpt hm)
  rw [hc]
  refine and_congr_right fun _ => and_congr_right fun hC => and_congr_left fun _ => slab_condition_add_iff F w.1 ?_
  exact norm_sum_le _ _ (eps_nonneg n) fun j => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hm 0 j)).trans (hC 0 j)

theorem mul_rad_mem {m : Matrix (Fin a) (Fin b) K} (hm : m ∈ radInt K a b) (g : GL (Fin (a + b)) K) (n : ℕ) (w : Z2 p × Z2 p) :
    g * rad m ∈ SlabTestSet p F a b n w ↔ g ∈ SlabTestSet p F a b n w := by
  simp only [SlabTestSet, Set.mem_ofPred_eq, mul_rad_val_cast, mul_rad_val_nn]
  have hc : g * rad m ∈ cpt K (a + b) ↔ g ∈ cpt K (a + b) := (OverconvergentVectorExistence.compactSubgroupGL K (a + b)).mul_mem_cancel_right (rad_mem_cpt hm)
  rw [hc]
  refine and_congr_right fun _ => and_congr_right fun hC => and_congr_right fun _ => ?_
  rw [add_comm]
  exact slab_condition_add_iff F w.2 (norm_sum_le _ _ (eps_nonneg n) fun i => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hm i 0)).trans (hC i 0))


theorem isLocallyConstant_ind {X B : Type} [TopologicalSpace X] [Zero B] [One B] {S : Set X} (hS : IsClopen S) :
    IsLocallyConstant fun x => if x ∈ S then (1 : B) else 0 := fun s => by
  by_cases h1 : (1 : B) ∈ s <;> by_cases h0 : (0 : B) ∈ s
  · convert isOpen_univ (X := X); ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]
  · convert hS.isOpen; ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]
  · convert hS.compl.isOpen; ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]
  · convert isOpen_empty (X := X); ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]

theorem isClopen_ball_pre {X : Type} [TopologicalSpace X] {φ : X → K} (hφ : Continuous φ) (c : K) (n : ℕ) :
    IsClopen {x | ‖φ x - c‖ ≤ eps p n} := by
  have := IsUltrametricDist.isClopen_closedBall c (r := eps p n) (zpow_pos (by exact_mod_cast hp.1.pos) _).ne'
  convert this.preimage hφ using 1
  ext x; simp [Metric.mem_closedBall, dist_eq_norm]

theorem continuous_entry {N : ℕ} (r c : Fin N) : Continuous fun g : GL (Fin N) K => g.val r c :=
  Units.continuous_val.matrix_elem r c

theorem isClopen_slabTestSet (n : ℕ) (w : Z2 p × Z2 p) : IsClopen (SlabTestSet p F a b n w) := by
  have hC : IsClopen {g : GL (Fin (a + b)) K | ∀ (i : Fin a) (j : Fin b), ‖g.val (Fin.natAdd a j) (Fin.castAdd b i)‖ ≤ eps p n} := by
    rw [Set.setOf_forall]
    refine isClopen_iInter_of_finite fun i => ?_
    rw [Set.setOf_forall]
    refine isClopen_iInter_of_finite fun j => ?_
    simpa using isClopen_ball_pre (continuous_entry (Fin.natAdd a j) (Fin.castAdd b i)) 0 n
  exact RationalInterpolation.isClopen_cpt.inter (hC.inter ((isClopen_ball_pre ((continuous_const.mul (continuous_entry _ _))) 1 n).inter
    (isClopen_ball_pre ((continuous_const.mul (continuous_entry _ _))) 1 n)))

variable (p a b) in
def tf (B : Type) [Zero B] [One B] (n : ℕ) (w : Z2 p × Z2 p) (g : GL (Fin (a + b)) K) : B :=
  if g ∈ SlabTestSet p F a b n w then 1 else 0

theorem isCont_testFunction {B : Type} [CommRing B] (I : Ideal B) (n : ℕ) (w : Z2 p × Z2 p) : IsCont I (tf p F a b B n w) :=
  ⟨HasCompactSupport.intro RationalInterpolation.isCompact_cpt fun g hg => if_neg fun h => hg h.1,
    fun _ => (isLocallyConstant_ind (isClopen_slabTestSet F n w)).comp _⟩

theorem radInv_testFunction {B : Type} [Zero B] [One B] (n : ℕ) (w : Z2 p × Z2 p) : RadInv (tf p F a b B n w) := fun m hm g => by
  simp only [tf, rad_mul_mem F hm]

theorem testFunction_mul_rad {B : Type} [Zero B] [One B] (n : ℕ) (w : Z2 p × Z2 p) :
    ∀ m ∈ radInt K a b, ∀ g, tf p F a b B n w (g * rad m) = tf p F a b B n w g := fun m hm g => by
  simp only [tf, mul_rad_mem F hm]

theorem support_testFunction_subset_cpt {B : Type} [Zero B] [One B] (n : ℕ) (w : Z2 p × Z2 p) : support (tf p F a b B n w) ⊆ cpt K (a + b) :=
  fun g hg => by
    by_contra h
    exact hg (if_neg fun k => h k.1)


omit [NeZero a] [NeZero b] in
theorem par_mem_cpt {m : Matrix (Fin a) (Fin b) K} {l : GL (Fin a) K × GL (Fin b) K} :
    rad m * levi l ∈ cpt K (a + b) ↔ l.1 ∈ cpt K a ∧ l.2 ∈ cpt K b ∧ m ∈ radInt K a b := by
  rw [mem_cpt_iff, mem_cpt_iff, mem_cpt_iff, KernelFaces.val_par, KernelFaces.det_tri, norm_mul]
  constructor
  · rintro ⟨h, d⟩
    have e₁ : ∀ i i' : Fin a, ‖l.1.val i i'‖ ≤ 1 := fun i i' => by simpa using h (Fin.castAdd b i) (Fin.castAdd b i')
    have e₂ : ∀ j j' : Fin b, ‖l.2.val j j'‖ ≤ 1 := fun j j' => by simpa using h (Fin.natAdd a j) (Fin.natAdd a j')
    have e₃ : ∀ i j, ‖(m * l.2.val) i j‖ ≤ 1 := fun i j => by simpa using h (Fin.castAdd b i) (Fin.natAdd a j)
    have d₁ := norm_det_le e₁
    have d₂ := norm_det_le e₂
    have n₁ : ‖l.1.val.det‖ = 1 := le_antisymm d₁ (by nlinarith [norm_nonneg l.1.val.det, norm_nonneg l.2.val.det])
    have n₂ : ‖l.2.val.det‖ = 1 := le_antisymm d₂ (by nlinarith [norm_nonneg l.1.val.det, norm_nonneg l.2.val.det])
    refine ⟨⟨e₁, n₁⟩, ⟨e₂, n₂⟩, fun i j => ?_⟩
    have hinv := (inv_mem_cpt (K := K) (g := l.2) ⟨e₂, n₂⟩).1
    have : m = (m * l.2.val) * (l.2⁻¹).val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [this]
    exact norm_mul_le_one e₃ hinv i j
  · rintro ⟨⟨e₁, n₁⟩, ⟨e₂, n₂⟩, hm⟩
    refine ⟨fun r c => ?_, by rw [n₁, n₂, one_mul]⟩
    refine Fin.addCases (fun i => Fin.addCases (fun i' => ?_) fun j' => ?_) (fun j => Fin.addCases (fun i' => ?_) fun j' => ?_) r c
    · simpa using e₁ i i'
    · simpa using norm_mul_le_one (x := m) (y := l.2.val) hm e₂ i j'
    · simp
    · simpa using e₂ j j'

theorem radical_mul_levi_mem_slabTestSet_iff (m : Matrix (Fin a) (Fin b) K) (l : GL (Fin a) K × GL (Fin b) K) (n : ℕ) (w : Z2 p × Z2 p) :
    rad m * levi l ∈ SlabTestSet p F a b n w ↔ m ∈ radInt K a b ∧ l.1 ∈ Slab p F a n w.1 ∧ l.2 ∈ Slab p F b n w.2 := by
  have e : ∀ (i : Fin a) (j : Fin b), ‖(rad m * levi l).val (Fin.natAdd a j) (Fin.castAdd b i)‖ ≤ eps p n :=
    fun i j => by rw [KernelFaces.val_par, KernelFaces.tri_natAdd_castAdd, norm_zero]; exact eps_nonneg n
  simp only [SlabTestSet, Slab, Set.mem_ofPred_eq, par_mem_cpt, e, implies_true, true_and]
  rw [KernelFaces.val_par, KernelFaces.tri_cc, KernelFaces.tri_nn]
  tauto

omit [FiniteDimensional ℚ_[p] K] [NeZero a] [NeZero b] in
theorem radInt_add {x y : Matrix (Fin a) (Fin b) K} (hx : x ∈ radInt K a b) (hy : y ∈ radInt K a b) : x + y ∈ radInt K a b :=
  fun r c => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx r c) (hy r c))

variable (K a b) in
def radSub : AddSubgroup (Matrix (Fin a) (Fin b) K) where
  carrier := radInt K a b
  add_mem' := radInt_add
  zero_mem' := fun r c => by simp
  neg_mem' := fun {x} hx r c => by simpa using hx r c

theorem closure_radInt : AddSubgroup.closure (radInt K a b) = radSub K a b :=
  le_antisymm ((AddSubgroup.closure_le _).2 fun _ hx => hx) fun _ hx => AddSubgroup.subset_closure hx

theorem cterm_testFunction_eq {B : Type} [CommRing B] [Module (Z2 p) B] (n : ℕ) (w : Z2 p × Z2 p) (l : GL (Fin a) K × GL (Fin b) K) :
    cterm (tf p F a b B n w) l =
      toUnramifiedQuadraticIntegers (cyc l.2.val.det ^ a) • (if l.1 ∈ Slab p F a n w.1 ∧ l.2 ∈ Slab p F b n w.2 then (1 : B) else 0) := by
  unfold cterm cosetSum
  congr 1
  have out0 : (Quotient.out (0 : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b))) ∈ radInt K a b := by
    have h := (QuotientAddGroup.eq_zero_iff (Quotient.out (0 : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b)))).1
      (QuotientAddGroup.out_eq' 0)
    have h2 := (closure_radInt (K := K) (a := a) (b := b)).le h
    exact AddSubgroup.mem_carrier.2 h2
  by_cases P : l.1 ∈ Slab p F a n w.1 ∧ l.2 ∈ Slab p F b n w.2
  · rw [if_pos P, finsum_eq_single _ (0 : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b))]
    · simp only [tf, radical_mul_levi_mem_slabTestSet_iff, out0, P, and_self, if_true]
    · intro y hy
      simp only [tf, radical_mul_levi_mem_slabTestSet_iff]
      rw [if_neg]
      rintro ⟨hm, -⟩
      exact hy (by rw [← QuotientAddGroup.out_eq' y]; exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure hm))
  · rw [if_neg P]
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    simp only [tf, radical_mul_levi_mem_slabTestSet_iff]
    rw [if_neg]
    exact fun h => P h.2

theorem cen_mul_mem_slab_iff {N n : ℕ} [NeZero N] (z : (Z2 p)ˣ) (t : Z2 p) (l : GL (Fin N) K) :
    cen N F z * l ∈ Slab p F N n t ↔ l ∈ Slab p F N n (t * z) := by
  have e : (cen N F z * l).val 0 0 = ofUnramifiedQuadraticIntegers F z * l.val 0 0 := by
    rw [Units.val_mul]
    change (algebraMap K (Matrix (Fin N) (Fin N) K) (ofUnramifiedQuadraticIntegers F z) * l.val) 0 0 = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [Slab, Set.mem_ofPred_eq, e, map_mul, mul_assoc, GroupRingFactorisation.cen_mul_mem (F := F)]

theorem slab_mul_eq_of_norm_sub_one_le {N n : ℕ} [NeZero N] (t u : Z2 p) (hu : ‖ofUnramifiedQuadraticIntegers F u - 1‖ ≤ eps p n) :
    Slab p F N n (t * u) = Slab p F N n t := by
  ext l
  simp only [Slab, Set.mem_ofPred_eq]
  refine and_congr_right fun hl => ?_
  have h1 : ‖l.val 0 0‖ ≤ 1 := hl.1 0 0
  rw [map_mul, show ofUnramifiedQuadraticIntegers F t * ofUnramifiedQuadraticIntegers F u * l.val 0 0 = ofUnramifiedQuadraticIntegers F t * (l.val 0 0 + l.val 0 0 * (ofUnramifiedQuadraticIntegers F u - 1)) by ring]
  exact slab_condition_add_iff F t (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hu)

theorem one_mem_slab_iff_norm_sub_one_le {N n : ℕ} [NeZero N] (t : Z2 p) : (1 : GL (Fin N) K) ∈ Slab p F N n t ↔ ‖ofUnramifiedQuadraticIntegers F t - 1‖ ≤ eps p n := by
  simp [Slab, RationalInterpolation.one_mem_cpt]

theorem isClopen_slab (N n : ℕ) [NeZero N] (t : Z2 p) : IsClopen (Slab p F N n t) :=
  RationalInterpolation.isClopen_cpt.inter (isClopen_ball_pre (continuous_const.mul (continuous_entry 0 0)) 1 n)

theorem slab_subset_cpt (N n : ℕ) [NeZero N] (t : Z2 p) : Slab p F N n t ⊆ cpt K N := fun _ h => h.1

end KappaUniqueness
