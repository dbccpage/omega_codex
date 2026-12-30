import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.LatticeAveraging
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LowerBlockSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5_avg
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Bd (A : Matrix (Fin n) (Fin n) x.K) (r : ℝ) : Prop := ∀ i k, ‖A i k‖ ≤ r

theorem Bd.mul {A B : Matrix (Fin n) (Fin n) x.K} {a b : ℝ} (hA : Bd A a) (hB : Bd B b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bd (A * B) (a * b) := fun i k => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun t _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i t) (hB t k) (norm_nonneg _) ha

theorem Bd.add {A B : Matrix (Fin n) (Fin n) x.K} {a : ℝ} (hA : Bd A a) (hB : Bd B a) : Bd (A + B) a :=
  fun i k => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i k) (hB i k))

theorem Bd.mono {A : Matrix (Fin n) (Fin n) x.K} {a b : ℝ} (hA : Bd A a) (h : a ≤ b) : Bd A b :=
  fun i k => (hA i k).trans h

def Near (k : x.G n) (r : ℝ) : Prop := Bd (k.val - 1) r

theorem Near.mul {a b : x.G n} {r : ℝ} (ha : Near a r) (hb : Near b r) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Near (a * b) r := by
  have e : (a * b).val - 1 = (a.val - 1) * (b.val - 1) + ((a.val - 1) + (b.val - 1)) := by
    rw [Units.val_mul]; noncomm_ring
  unfold Near
  rw [e]
  exact ((Bd.mul ha hb h0 h0).mono (mul_le_of_le_one_right h0 h1)).add (Bd.add ha hb)

theorem emb : Topology.IsEmbedding (Units.val : x.G n → Matrix (Fin n) (Fin n) x.K) := by
  refine Units.isEmbedding_val_mk' (f := fun A => A⁻¹) ?_ fun u => (Matrix.coe_units_inv u).symm
  intro A hA
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  refine (continuousAt_matrix_inv A ?_).continuousWithinAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hd

theorem radius {U : Set (x.G n)} (hU : IsOpen U) (h1 : (1 : x.G n) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : x.G n, Near k ε → k ∈ U := by
  obtain ⟨V, hV, rfl⟩ := emb.isInducing.isOpen_iff.1 hU
  let V' : Set (Fin n → Fin n → x.K) := Matrix.of ⁻¹' V
  have hV' : IsOpen V' := hV.preimage continuous_id
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV' (fun i k => (1 : Matrix (Fin n) (Fin n) x.K) i k) (by exact h1)
  refine ⟨ε / 2, half_pos hε, fun k hk => by
    have h := hb (a := fun i c => k.val i c) ?_
    · exact h
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    rw [pi_norm_lt_iff hε]
    exact fun c => lt_of_le_of_lt (hk i c) (half_lt_self hε)⟩

def Inv (W : x.G n → ℂ) (r : ℝ) : Prop := ∀ g k, Near k r → W (g * k) = W g

theorem int_mem {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set X} (hS : IsCompact S) (hμ : μ Sᶜ = 0) {h : X → x.G n} (hh : Continuous h)
    {c : X → ℂ} (hc : Continuous c) (hc1 : ∀ z, ‖c z‖ ≤ 1) :
    (fun g => ∫ z, c z * W (g * h z) ∂μ) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  let f : X → σ.V := fun z => σ.π (h z) a
  have lf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_exists_open f).2 fun z => ?_
    refine ⟨(fun z' => (h z)⁻¹ * h z') ⁻¹' {g | σ.π g a = a}, (σ.smooth a).preimage (continuous_const.mul hh),
      by simp, fun z' hz' => ?_⟩
    have : σ.π ((h z)⁻¹ * h z') a = a := hz'
    show σ.π (h z') a = σ.π (h z) a
    conv_rhs => rw [← this]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have fin : (f '' S).Finite := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    rw [Set.image_eq_range]
    exact (lf.comp_continuous continuous_subtype_val).range_finite
  refine ⟨Λ, ∑ v ∈ fin.toFinset, (∫ z in f ⁻¹' {v}, c z ∂μ) • v, hΛ, funext fun g => ?_⟩
  have mv : ∀ v, MeasurableSet (f ⁻¹' {v}) := fun v => (lf.isOpen_fiber v).measurableSet
  have ic : Integrable c μ := Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall hc1)
  have ae : ∀ᵐ z ∂μ, z ∈ S := mem_ae_iff.2 hμ
  simp only [map_sum, map_smul, smul_eq_mul]
  calc ∫ z, c z * Λ (σ.π (g * h z) a) ∂μ
      = ∫ z, ∑ v ∈ fin.toFinset, (f ⁻¹' {v}).indicator c z * Λ (σ.π g v) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae] with z hz
        rw [Finset.sum_eq_single (f z)]
        · rw [Set.indicator_of_mem (show z ∈ f ⁻¹' {f z} from rfl), map_mul]; rfl
        · intro v _ hv
          rw [Set.indicator_of_notMem (show z ∉ f ⁻¹' {v} from fun e => hv (Eq.symm e)), zero_mul]
        · exact fun e => absurd (fin.mem_toFinset.2 ⟨z, hz, rfl⟩) e
    _ = _ := by
        rw [integral_finset_sum _ fun v _ => (ic.indicator (mv v)).mul_const _]
        exact Finset.sum_congr rfl fun v _ => by rw [integral_mul_const, integral_indicator (mv v)]

abbrev cu (j : Fin n) (z : Fin j.val → x.K) : x.G n := ColumnBlockUnipotent n (q := j.val) le_rfl z

theorem columnUnipotent_eq_val₂ (j : Fin n) (z : Fin j.val → x.K) : unipotentOfColumn j z = (cu j z).val := by
  rw [← nCol_eq]
  ext i c
  simp only [unipotentOfColumn, upperUnipotentColumn, Matrix.of_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem colAvg_eq (D : LocalCorrespondence.Ms x) (j : Fin n) (m : ℕ) (W : x.G n → ℂ) (hj : 0 < j.val) (g : x.G n) :
    colAvg D j m W g = ((Measure.pi fun _ : Fin j.val => D.dx) (columnLattice₃ (x := x) j m)).toReal⁻¹ *
      ∫ z in columnLattice₃ (x := x) j m, (D.ψ (z ⟨j.val - 1, by omega⟩) : ℂ) * W (g * cu j z) ∂Measure.pi fun _ => D.dx := by
  simp only [colAvg, dif_pos hj, columnUnipotent_eq_val₂, ← Units.val_mul, ev_val, Complex.ofReal_inv]

theorem lattice_eq₂ (j : Fin n) (m : ℕ) :
    columnLattice₃ (x := x) j m = Metric.closedBall (0 : Fin j.val → x.K) ((x.q : ℝ) ^ m) := by
  ext z
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  rfl

theorem col_mem (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ)
    (j : Fin n) (m : ℕ) (hj : 0 < j.val) : colAvg D j m W ∈ σ.Wh ψ := by
  have : D.dx.IsAddHaarMeasure := D.haar
  set μ := Measure.pi fun _ : Fin j.val => D.dx
  have hL : IsCompact (columnLattice₃ (x := x) j m) := lattice_eq₂ j m ▸ isCompact_closedBall _ _
  have : IsFiniteMeasure (μ.restrict (columnLattice₃ (x := x) j m)) := isFiniteMeasure_restrict.2 hL.measure_ne_top
  have h := int_mem hW (μ.restrict (columnLattice₃ (x := x) j m)) hL
    (by rw [Measure.restrict_apply hL.measurableSet.compl]; simp) (h := cu j) (continuous_Cu le_rfl)
    (c := fun z => (D.ψ (z ⟨j.val - 1, by omega⟩) : ℂ))
    (continuous_subtype_val.comp (D.cont.comp (continuous_apply _))) (fun z => (Circle.norm_coe _).le)
  obtain ⟨Λ, a, hΛ, e⟩ := h
  refine ⟨Λ, (((μ (columnLattice₃ (x := x) j m)).toReal⁻¹ : ℝ) : ℂ) • a, hΛ, funext fun g => ?_⟩
  rw [colAvg_eq D j m W hj, map_smul, map_smul, smul_eq_mul, ← congrFun e g, Complex.ofReal_inv]

theorem col_inv (D : LocalCorrespondence.Ms x) {W : x.G n → ℂ} {r : ℝ} (hW : Inv W r) (j : Fin n) (m : ℕ) (hj : 0 < j.val) (hr : 0 ≤ r)
    (hq : 1 ≤ (x.q : ℝ)) {r' : ℝ} (hr' : 0 ≤ r') (h : (x.q : ℝ) ^ m * r' * (x.q : ℝ) ^ m ≤ r) :
    Inv (colAvg D j m W) r' := by
  intro g k hk
  rw [colAvg_eq D j m W hj, colAvg_eq D j m W hj]
  congr 1
  refine setIntegral_congr_fun (lattice_eq₂ (x := x) j m ▸ (isCompact_closedBall _ _).measurableSet) fun z hz => ?_
  have R : 0 ≤ (x.q : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg _) _
  have R1 : (1 : ℝ) ≤ (x.q : ℝ) ^ m := one_le_pow₀ hq
  have b1 : Bd (1 : Matrix (Fin n) (Fin n) x.K) ((x.q : ℝ) ^ m) := fun i c => by
    rw [Matrix.one_apply]; split_ifs <;> simp [R, R1]
  have bY : ∀ w ∈ columnLattice₃ (x := x) j m, Bd (ColumnBlockMatrix₂ n j.val w) ((x.q : ℝ) ^ m) := fun w hw i c => by
    simp only [ColumnBlockMatrix₂, Matrix.of_apply]
    split_ifs
    · exact hw _
    · simpa using R
  have bp : Bd (cu j z).val ((x.q : ℝ) ^ m) := by rw [Cu_val_eq_one_add_Ym]; exact b1.add (bY z hz)
  have bm : Bd (cu j z)⁻¹.val ((x.q : ℝ) ^ m) := by
    show Bd (1 - ColumnBlockMatrix₂ n j.val z) _
    rw [sub_eq_add_neg]
    exact b1.add fun i c => by rw [Matrix.neg_apply, norm_neg]; exact bY z hz i c
  have nk : Near ((cu j z)⁻¹ * k * cu j z) r := by
    have e : ((cu j z)⁻¹ * k * cu j z).val - 1 = (cu j z)⁻¹.val * (k.val - 1) * (cu j z).val := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
    unfold Near
    rw [e]
    exact ((bm.mul hk R hr').mul bp (mul_nonneg R hr') R).mono h
  have := hW (g * cu j z) _ nk
  show _ * W _ = _ * W _
  congr 1
  rw [← this]
  group

theorem ann {ψ : AddChar x.K Circle} {t0 : x.K} (ht : ψ t0 ≠ 1) {R : ℝ} (hR : 0 < R) {a : x.K}
    (h : ∀ t, ‖t‖ ≤ R → ψ (a * t) = 1) : ‖a‖ ≤ ‖t0‖ / R := by
  by_contra hc
  rw [not_le] at hc
  have ha : a ≠ 0 := fun e => by rw [e, norm_zero] at hc; exact absurd hc (not_lt.2 (by positivity))
  refine ht ?_
  have := h (t0 / a) (by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ha)]
    rw [div_lt_iff₀ hR] at hc
    nlinarith)
  rwa [mul_div_cancel₀ _ ha] at this

def Q (j : ℕ) (g : x.G n) : Prop := ∀ a : Fin n, j ≤ a.val → ∀ c, g.val a c = (1 : Matrix (Fin n) (Fin n) x.K) a c

theorem col_supp (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹) {t0 : x.K} (ht : D.ψ t0 ≠ 1)
    (hq : 0 < (x.q : ℝ)) (j : Fin n) (i : Fin n) (hij : i.val + 1 = j.val) (m : ℕ) (g : x.G n) (hg : Q j.val g)
    (h : colAvg D j m W g ≠ 0) :
    W g ≠ 0 ∧ ∀ l : Fin n, l.val < j.val →
      ‖(1 : Matrix (Fin n) (Fin n) x.K) i l - g.val i l‖ ≤ ‖t0‖ / (x.q : ℝ) ^ m := by
  have hj : 0 < j.val := by omega
  have : D.dx.IsAddHaarMeasure := D.haar
  set μ := Measure.pi fun _ : Fin j.val => D.dx
  set L := columnLattice₃ (x := x) j m with hL
  let Y : (Fin j.val → x.K) → Fin j.val → x.K := fun z a =>
    ∑ l : Fin j.val, g.val ⟨a.val, by omega⟩ ⟨l.val, by omega⟩ * z l
  have hY : ∀ z, g * cu j z = cu j (Y z) * g := fun z => by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Cu_val_eq_one_add_Ym, Cu_val_eq_one_add_Ym, mul_add, add_mul, one_mul, mul_one]
    congr 1
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have rhs : ∑ t, ColumnBlockMatrix₂ n j.val (Y z) a t * g.val t c = ColumnBlockMatrix₂ n j.val (Y z) a j * g.val j c :=
      Finset.sum_eq_single j (fun t _ ht => by
        have ht' : t.val ≠ j.val := fun e => ht (Fin.ext e)
        simp [ColumnBlockMatrix₂, ht']) (by simp)
    rw [rhs, hg j le_rfl c]
    by_cases hc : c = j
    · subst hc
      rw [Matrix.one_apply_eq, mul_one]
      by_cases ha : a.val < c.val
      · simp only [ColumnBlockMatrix₂, Matrix.of_apply, ha, and_self, dite_true, Y]
        refine (Fintype.sum_of_injective (Fin.castLE c.isLt.le) (Fin.castLE_injective _) _ _ (fun t ht => ?_)
          fun s => ?_).symm
        · have : ¬ t.val < c.val := fun h' => ht ⟨⟨t.val, h'⟩, rfl⟩
          simp [this]
        · simp only [Fin.val_castLE, s.isLt, and_self, dite_true]; rfl
      · simp only [ColumnBlockMatrix₂, Matrix.of_apply, ha, and_false, dite_false]
        refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h'
        · rw [hg a (by omega) t, Matrix.one_apply_ne (fun e => by subst e; omega), zero_mul]
        · rw [mul_zero]
    · rw [Matrix.one_apply_ne (fun e => hc e.symm), mul_zero]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hc' : c.val ≠ j.val := fun e => hc (Fin.ext e)
      simp [ColumnBlockMatrix₂, hc']
  have left : ∀ y : Fin j.val → x.K, W (cu j y * g) = (D.ψ (-(y ⟨i.val, by omega⟩)) : ℂ) * W g := by
    intro y
    rw [(good_of_mem hW).1 (cu j y) (fun a c (hac : c < a) => ?_) (fun a => ?_) g, AddChar.inv_apply]
    · congr 4
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · rw [if_pos hij, Cu_val_eq_one_add_Ym, Matrix.add_apply,
          Matrix.one_apply_ne (fun e => by subst e; omega), zero_add]
        simp only [ColumnBlockMatrix₂, Matrix.of_apply]
        exact dif_pos ⟨trivial, by omega⟩
      · exact fun c _ hc => if_neg fun e => hc (Fin.ext (by omega))
      · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with hc
        · have hai : a.val ≠ i.val := fun e => ha (Fin.ext e)
          rw [Cu_val_eq_one_add_Ym, Matrix.add_apply, Matrix.one_apply_ne (fun e => by subst e; omega), zero_add]
          simp [ColumnBlockMatrix₂, show c.val ≠ j.val by omega]
        · rfl
      · simp
    · have hac' : c.val < a.val := hac
      rw [Cu_val_eq_one_add_Ym, Matrix.add_apply, Matrix.one_apply_ne hac.ne', zero_add]
      simp only [ColumnBlockMatrix₂, Matrix.of_apply]
      exact dif_neg fun e => by omega
    · rw [Cu_val_eq_one_add_Ym, Matrix.add_apply, Matrix.one_apply_eq]
      have : ColumnBlockMatrix₂ n j.val y a a = 0 := by simp only [ColumnBlockMatrix₂, Matrix.of_apply]; exact dif_neg fun e => by omega
      rw [this, add_zero]
  let ℓ : (Fin j.val → x.K) → x.K := fun z => z ⟨i.val, by omega⟩ - Y z ⟨i.val, by omega⟩
  rw [colAvg_eq D j m W hj] at h
  have hi : (⟨j.val - 1, by omega⟩ : Fin j.val) = ⟨i.val, by omega⟩ := Fin.ext (by simp; omega)
  simp only [hY, left, hi, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    integral_mul_const] at h
  have hWg : W g ≠ 0 := fun e => h (by simp [e])
  refine ⟨hWg, fun l hl => ann ht (pow_pos hq m) fun t htR => ?_⟩
  by_contra hne
  refine h ?_
  let z0 : Fin j.val → x.K := Pi.single ⟨l.val, hl⟩ t
  have op_add₂ : ∀ z, ℓ (z0 + z) = ℓ z0 + ℓ z := fun z => by
    simp only [ℓ, Y, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  have l0 : ℓ z0 = ((1 : Matrix (Fin n) (Fin n) x.K) i l - g.val i l) * t := by
    simp only [ℓ, Y, z0]
    rw [Finset.sum_eq_single (⟨l.val, hl⟩ : Fin j.val) (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same, sub_mul, Pi.single_apply, Matrix.one_apply]
    simp [Fin.ext_iff]
  have hz0 : z0 ∈ L := fun b => by
    simp only [z0, Pi.single_apply]
    split_ifs
    · exact htR
    · simp [pow_nonneg hq.le]
  have mL : MeasurableSet L := hL ▸ lattice_eq₂ (x := x) j m ▸ (isCompact_closedBall _ _).measurableSet
  let f : (Fin j.val → x.K) → ℂ := L.indicator fun z => (D.ψ (ℓ z) : ℂ)
  have tr : ∀ z, f (z0 + z) = (D.ψ (ℓ z0) : ℂ) * f z := fun z => by
    have iff : z0 + z ∈ L ↔ z ∈ L := by
      rw [hL, lattice_eq₂, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      have hz : ‖z0‖ ≤ (x.q : ℝ) ^ m := mem_closedBall_zero_iff.1 (lattice_eq₂ (x := x) j m ▸ hz0)
      constructor <;> intro hh
      · refine (pi_norm_le_iff_of_nonneg (pow_nonneg hq.le m)).2 fun b => ?_
        have : z b = (z0 + z) b + -(z0 b) := by simp
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_le_pi_norm _ b).trans hh)
          ((norm_neg _).trans_le ((norm_le_pi_norm _ b).trans hz)))
      · refine (pi_norm_le_iff_of_nonneg (pow_nonneg hq.le m)).2 fun b => ?_
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_le_pi_norm _ b).trans hz)
          ((norm_le_pi_norm _ b).trans hh))
    simp only [f, Set.indicator_apply, iff]
    split_ifs
    · rw [op_add₂, AddChar.map_add_eq_mul, Circle.coe_mul]
    · rw [mul_zero]
  have key : (D.ψ (ℓ z0) : ℂ) * ∫ z, f z ∂μ = ∫ z, f z ∂μ := by
    rw [← integral_const_mul]
    simp only [← tr]
    exact integral_add_left_eq_self f z0
  have z : ∫ z, f z ∂μ = 0 := by
    by_contra hz
    exact hne (Circle.coe_eq_one.1 ((mul_eq_right₀ hz).1 (l0 ▸ key)))
  have : ∫ z in L, (D.ψ (ℓ z) : ℂ) ∂μ = 0 := by rw [← integral_indicator mL]; exact z
  simp only [ℓ] at this
  rw [this]; simp

end ArtinGaloisProofs.a5_avg
