import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.UnipotentSmoothing
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Measure
import Mathlib.Analysis.Complex.Tietze

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open MeasureTheory Filter Topology Grand
open Matrix hiding vec

section
open 𝔸

def smoothPartitionBump (x : ℝ) : ℝ := (x + 1).smoothTransition - x.smoothTransition

theorem abs_lt_one_of_tent_ne_zero₂ {x : ℝ} (h : smoothPartitionBump x ≠ 0) : |x| < 1 := by
  contrapose! h
  obtain l | l := le_abs'.1 h
  · rw [smoothPartitionBump, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos] <;> linarith
  · rw [smoothPartitionBump, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le] <;> linarith

theorem hasSum_smoothPartitionBump (x : ℝ) : HasSum (fun m : ℤ => smoothPartitionBump (m + x)) 1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  convert hasSum_sum_of_ne_finset_zero (s := {-⌊x⌋ - 1, -⌊x⌋}) (L := .unconditional ℤ) (f := fun m : ℤ => smoothPartitionBump (m + x)) fun m h => by_contra fun ne => h ?_
  · rw [Finset.sum_pair (by omega), smoothPartitionBump, smoothPartitionBump, Real.smoothTransition.zero_of_nonpos (x := (-⌊x⌋ - 1 : ℤ) + x),
      Real.smoothTransition.one_of_one_le (x := (-⌊x⌋ : ℤ) + x + 1)]
    all_goals push_cast; grind
  · have := abs_lt.1 (abs_lt_one_of_tent_ne_zero₂ ne)
    have : -2 < m + ⌊x⌋ ∧ m + ⌊x⌋ < 1 := by rify; constructor <;> linarith
    simp; omega

open scoped Classical

def line (x : 𝔸) : ℝ := if x.2 ∈ multiples 1 then smoothPartitionBump x.1 else 0

theorem line_nonneg (x) : 0 ≤ line x := ite_nonneg (sub_nonneg.2 (Real.smoothTransition.monotone (by simp))) le_rfl

theorem hasSum_line (x : 𝔸) : HasSum (fun t => line (algebraMap ℚ 𝔸 t + x)) 1 := by
  obtain ⟨s, m⟩ := exists_sub_mem_lattice one_ne_zero fun _ : Unit => x.2
  have e (t : ℚ) : (algebraMap ℚ 𝔸 (t - s ()) + x).2 ∈ multiples 1 ↔ ∃ m : ℤ, m = t := by
    have := ratToFinite_mem_lattice (t := fun _ : Unit => t) (q := 1)
    rw [show (algebraMap ℚ 𝔸 (t - s ()) + x).2 = algebraMap ℚ 𝔸f t + (x.2 - algebraMap ℚ 𝔸f (s ())) by rw [map_sub, sub_add_comm, add_comm, add_sub_assoc']; simp; abel]
    refine (AddSubgroup.add_mem_cancel_right _ (m () trivial)).trans ?_
    simpa [lattice, AddSubgroup.mem_pi] using this
  refine (Equiv.subRight (s ())).hasSum_iff.1 ((Int.cast_injective.hasSum_iff fun t h => by exact ite_eq_right (mt (e t).1 h)).1 ?_)
  exact (hasSum_smoothPartitionBump (x.1 - s ())).congr_fun fun m => (ite_eq_left ((e m).2 ⟨m, rfl⟩)).trans
    (congrArg smoothPartitionBump (show ((m - s () : ℚ) : ℝ) + x.1 = _ by push_cast; ring))

theorem exists_unity (ι : Type) [Fintype ι] : ∃ β : Test ι ℝ, HasCompactSupport β ∧ ∀ x, β x = ∏ i, line (x i) := by
  classical
  have c : HasCompactSupport fun u : Euc ι => ∏ i, smoothPartitionBump (u i) :=
    .intro ((isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1).image (PiLp.continuous_toLp 2 _)) fun u h => by_contra fun ne =>
      h ⟨u, fun i _ => mem_closedBall_zero_iff.2 (abs_lt_one_of_tent_ne_zero₂ (Finset.prod_ne_zero_iff.1 ne i (Finset.mem_univ i))).le, rfl⟩
  refine ⟨.cell (c.toSchwartzMap (contDiff_prod fun i _ => by unfold smoothPartitionBump; fun_prop)) 0 1,
    .intro ((split _).symm.isCompact_preimage.2 (c.prod (isCompact_lattice (q := 1)))) fun x m => ?_, fun x => ?_⟩
  · rw [Test.cell_apply _ _ one_ne_zero, ite_eq_right_iff, sub_zero]
    exact fun l => image_eq_zero_of_notMem_tsupport fun a => m ⟨a, l⟩
  · simp only [Test.cell_apply _ _ one_ne_zero, sub_zero, line, Fintype.prod_ite_zero]
    exact if_congr ⟨fun h i => h i trivial, fun h i _ => h i⟩ rfl rfl

end

open GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Grand.Cusp
variable {n j : ℕ} [HasField n]

variable (n) in
def part (z : Adele (Fld n)) : ℝ := ∏ a, line (adeleCoordEquiv n z a)

variable (n) in
theorem isPartition : IsPartition (part n) := by
  obtain ⟨β, c, e⟩ := exists_unity (Fin (fdeg n))
  have : part n = β ∘ adeleCoordEquiv n := funext fun _ => (e _).symm
  refine ⟨this ▸ β.continuous.comp (adeleCoordEquiv n).continuous, this ▸ c.comp_homeomorph (adeleCoordEquiv n).toHomeomorph, fun _ => Finset.prod_nonneg fun _ _ => line_nonneg _, fun x => ?_⟩
  exact ((fieldBasis n).equivFun.toEquiv.hasSum_iff.2 (hasSum_prod 0 (q := fun a γ => line (algebraMap ℚ 𝔸 (γ a) + adeleCoordEquiv n x a)) (fun _ _ => line_nonneg _)
    (by simp +contextual) fun a _ => by simpa using hasSum_line _)).congr_fun fun c => by simp [part, adeleCoordEquiv_algebraMap]

instance instNeZeroNatFrank : NeZero (frank n) := ⟨(HasField.fieldRank_pos n).ne'⟩

theorem integral_parts (a : Fin (frank n) → Fld n) : ∫ v : AdelicVector n, ∏ k, (part n (v k) : ℂ) * adeleClassCharacter (a k) (v k) = ∏ k, ∫ z, part n z * adeleClassCharacter (a k) z :=
  integral_fintype_prod_volume_eq_prod (E := fun _ => Adele (Fld n)) fun k z => (part n z : ℂ) * adeleClassCharacter (a k) z

variable (n) in
theorem exists_isKernel : ∃ μ, IsKernel μ ∧ ∀ v, μ (adelicCoordinates n v) = (∏ k, (part n (v k) : ℂ)) * adeleClassCharacter (fdiff n).1 (-v 0) := by
  obtain ⟨β, c, e⟩ := exists_unity (Fin n)
  have p (v t) : (𝔸.psi (adelicCoordinates n v ⬝ᵥ (twist n).1 *ᵥ 𝔸.rat (restrictionCoordinates n t)) : ℂ) = ∏ k, adeleClassCharacter (fdiff n * t k) (v k) := by
    simp only [← adelicCoordinates_rat, psi_adelicCoordinates, adeleClassCharacter_apply, ← coe_psi_dot]
    simp only [dotProduct, Finset.mul_sum, map_mul, mul_assoc, mul_comm (v _)]
  let μ := Test.modulate ((twist n).1 *ᵥ 𝔸.rat (restrictionCoordinates n (-Pi.single 0 1))) β.toComplex
  have m (v) : μ (adelicCoordinates n v) = ∏ k, part n (v k) * adeleClassCharacter (fdiff n * (-Pi.single 0 1 : _ → Fld n) k) (v k) := by
    rw [Test.modulate_apply, dotProduct_comm, p, Test.toComplex_apply, e, ← (restrictionIndexEquiv n).prod_comp, Fintype.prod_prod_type, Finset.prod_mul_distrib, mul_comm]
    simp [part]
  refine ⟨μ, ⟨(c.comp_left Complex.ofReal_zero).mul_left, fun t ne => ?_⟩, fun v => ?_⟩
  · obtain ⟨k, ne⟩ := Function.ne_iff.1 ne
    have (v : AdelicVector n) : (𝔸.psi (adelicCoordinates n v ⬝ᵥ (twist n).1 *ᵥ 𝔸.rat (restrictionCoordinates n t)) : ℂ) * μ (adelicCoordinates n v) =
        ∏ k, part n (v k) * adeleClassCharacter (fdiff n * (t - Pi.single 0 1 : _ → Fld n) k) (v k) := by
      rw [p, m, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [mul_left_comm _ (part n _ : ℂ), adeleClassCharacter_apply, ← coe_psi_add, ← add_mul, ← map_add, ← mul_add, sub_eq_add_neg, Pi.add_apply]
    rw [← integral_adelicCoordinates]
    simp only [this]
    rw [integral_parts]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (((isPartition n).integral _).trans (ite_eq_right (by simpa [sub_eq_zero, Pi.single_apply] using ne)))
  · rw [m, Finset.prod_mul_distrib]
    exact congrArg _ ((Finset.prod_eq_single 0 (by simp +contextual [adeleClassCharacter_apply]) (by simp)).trans (by simp [adeleClassCharacter_apply]))

theorem slide_eq (l : j ≤ frank n) {x : Fin j → Fin n → 𝔸} (X : ℕ → ℕ → Adele (Fld n)) (e : ∀ i k, (adelicCoordinates n).symm (x i) k = X i k) (Λ i) :
    slide x Λ i = Λ i + ∑ k, (if i < k then X i (k - i - 1) else 0) • Λ k := by
  induction j generalizing X with
  | zero => simp [slide]
  | succ j h =>
    rw [slide, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | succ i => simpa [Fin.tail] using h (by omega) (x := Fin.tail x) (fun i => X (i + 1)) (fun i => e i.succ) (Fin.tail Λ) i
    | zero =>
      suffices comb (x 0) (Fin.tail Λ) = ∑ k : Fin (j + 1), X 0 k • Λ k.succ by simpa
      rw [comb, vecMul_eq_sum]
      refine (Fintype.sum_of_injective (Fin.castLE l) (Fin.castLE_injective l) _ _ (fun k o => smul_eq_zero_of_right _ (dite_eq_right (by simpa using o))) fun k => ?_).symm
      rw [e]; exact congrArg _ (dite_eq_left (t := fun h => Fin.tail Λ ⟨k, h⟩) k.2).symm

variable (e : j + 1 = frank n)

def rows (g : GA (frank n) (Fld n)) : Frame n (j + 1) := fun i => g.1 (i.cast e)

theorem continuous_rows : Continuous (rows e) := continuous_pi fun _ => continuous_pi (Units.continuous_val.matrix_elem _)

def slot (p : Above (frank n)) : Fin j × Fin (frank n) := (⟨p.1.1, by have := p.2; omega⟩, ⟨p.1.2 - p.1.1 - 1, by omega⟩)

theorem slot_injective : (slot e).Injective := fun ⟨⟨a, b⟩, p⟩ ⟨⟨c, d⟩, q⟩ h => by simp [slot] at h p q ⊢; omega

theorem simple_slot (x : Frame n j) : simple (Function.uncurry x ∘ slot e) = ∑ i, x i 0 := by
  rw [simple]
  refine Finset.sum_bij' (fun p _ => (slot e p).1) (fun i _ => ⟨(⟨i, by omega⟩, ⟨i + 1, by omega⟩), by simp⟩) (by simp) (by simp) ?_ (by simp [slot]) fun p h => ?_
  · simp +contextual [slot]
  · simp [slot, ← (Finset.mem_filter.1 h).2]

theorem slide_rows (x : Frame n j) (g) : slide (fun i => adelicCoordinates n (x i)) (rows e g) = rows e (RamanujanBound.Change.upper (Function.uncurry x ∘ slot e) * g) := funext fun i => by
  rw [slide_eq (by omega) (fun i k => if h : i < j ∧ k < frank n then x ⟨i, h.1⟩ ⟨k, h.2⟩ else 0) (by simp)]
  conv_rhs => rw [rows, Units.val_mul, mul_apply_eq_vecMul, vecMul_eq_sum]
  rw [← (finCongr e).sum_comp, ← Fintype.sum_ite_eq i (rows e g), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain l | rfl | l := lt_trichotomy i k
  · simp [upper_apply, l, l.ne, rows, slot, show i.1 < j by omega, show k.1 - i - 1 < frank n by omega]
  · simp [rows]
  · simp [upper_apply, l.ne', l.not_gt]

theorem integral_frames (F : (Fin j → Fin n → 𝔸) → ℂ) : ∫ x : Frame n j, F (fun i => adelicCoordinates n (x i)) = ∫ x, F x :=
  (volume_preserving_pi fun _ : Fin j => measurePreserving_adelicCoordinates n).integral_comp
    (Homeomorph.piCongrRight fun _ : Fin j => (adelicCoordinates n).toHomeomorph).measurableEmbedding F

theorem average_eq {μ : Test (Fin n) ℂ} (m : ∀ v, μ (adelicCoordinates n v) = (∏ k, (part n (v k) : ℂ)) * adeleClassCharacter (fdiff n).1 (-v 0)) (w g) :
    Boundary.average μ w (rows e g) = smoothed (part n) (fdiff n) (w ∘ rows e) g := by
  simp only [smoothed, Complex.ofReal_prod]
  rw [← integral_unused (b := fun z => part n z) (by simpa [adeleClassCharacter_apply] using (isPartition n).integral 0) (slot_injective e), ← integral_uncurry, Boundary.average,
    ← integral_frames]
  refine congrArg _ (funext fun x => ?_)
  have (s : Finset (Fin j)) : adeleClassCharacter (fdiff n).1 (∑ i ∈ s, -x i 0) = ∏ i ∈ s, adeleClassCharacter (fdiff n).1 (-x i 0) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ h => rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, h]
  rw [Function.comp_apply, slide_rows, simple_slot, Fintype.prod_prod_type, ← Finset.sum_neg_distrib, this]
  simp only [m, Finset.prod_mul_distrib, Function.uncurry_apply_pair]; ring

theorem isClosedEmbedding_rows (r : ℝ) : IsClosedEmbedding fun g : {g : GA (frank n) (Fld n) // |detPos g| ≤ r} => rows e g := by
  have c : Continuous fun g : {g : GA (frank n) (Fld n) // |detPos g| ≤ r} => rows e g := (continuous_rows e).comp continuous_subtype_val
  refine .of_continuous_injective_isClosedMap c (fun g h q => Subtype.ext (Units.ext (funext fun i => congrFun q (i.cast e.symm))))
    (isProperMap_iff_isCompact_preimage.2 ⟨c, fun K k => ?_⟩).isClosedMap
  obtain ⟨Z, cz, z⟩ := exists_coords (isCompact_iUnion fun i => k.image (continuous_apply i))
  refine ((isClosed_le continuous_detPos.abs continuous_const).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_entries cz r)).of_isClosed_subset
    (k.isClosed.preimage c) fun g m => ⟨g.2, fun i => z (g.1.1 i) (Set.mem_iUnion.2 ⟨i.cast e.symm, _, m, rfl⟩)⟩

theorem eq_single_of_upper {E : Type} [Field E] [NumberField E] {k : ℕ} [NeZero k] {ξ : Fin k → E} {y}
    (h : ∀ i, ((upper y).1 *ᵥ rat ξ) i - (Pi.single 0 1 : _ → Adele E) i ∈ cube E 2⁻¹) : (upper y).1 *ᵥ rat ξ = Pi.single 0 1 := by
  have fix : (upper y).1 *ᵥ rat (Pi.single 0 1) = Pi.single 0 1 := funext fun i => by
    obtain rfl | p := (Fin.zero_le i).eq_or_lt
    · simp [rat_single]
    · simp [rat_single, upper_of_lt _ p, p.ne']
  rw [← fix] at h ⊢
  suffices ∀ i, (ξ - Pi.single 0 1 : _ → E) i = 0 by rw [sub_eq_zero.1 (funext this)]
  simp only [← Pi.sub_apply, ← mulVec_sub, ← map_sub] at h
  generalize ξ - Pi.single 0 1 = ξ at h
  intro i
  induction i using WellFoundedGT.induction with | ind i z
  have := h i
  rw [mulVec, dotProduct, Finset.sum_eq_single i (fun x _ ne => by obtain l | l := ne.lt_or_gt <;> simp [upper_of_lt, z, l]) (by simp), upper_self, one_mul] at this
  exact eq_zero_of_mem_cube this (by norm_num)

theorem exists_extension {w : GA (frank n) (Fld n) → ℂ} (c : Continuous w) {C} (k : IsCompact C) {U : Set (Frame n (j + 1))} (o : IsOpen U) (sub : rows e '' C ⊆ U) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ r, ∃ W, IsWeight K W ∧ ∀ g, |detPos g| ≤ r → (w g ≠ 0 → g ∈ C) → W (rows e g) = w g := by
  have cs := k.image (continuous_rows e)
  obtain ⟨K, k, inner, outer⟩ := exists_compact_between cs o sub
  obtain ⟨θ, one, zero, -⟩ := exists_continuous_one_zero_of_isCompact cs isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 inner)
  refine ⟨K, k, outer, fun r => ?_⟩
  obtain ⟨W, ext⟩ := ContinuousMap.exists_extension' (isClosedEmbedding_rows e r) ⟨fun g => w g.1, c.comp continuous_subtype_val⟩
  refine ⟨fun Λ => θ Λ * W Λ, ⟨(Complex.continuous_ofReal.comp θ.2).mul W.2,
    fun h => interior_subset (not_not.1 fun x => left_ne_zero_of_mul h (congrArg Complex.ofReal (zero x)))⟩, fun g d h => ?_⟩
  have same : W (rows e g) = w g := congrFun ext ⟨g, d⟩
  by_cases z : w g = 0
  · simp [same, z]
  · simp [same, one (Set.mem_image_of_mem _ (h z))]

theorem _root_.FormsAsCovers.Boundary.exists_average {f : GA (frank n) (Fld n) → ℂ} (c : IsCusp f) (d : Cusp.Decays f) {t : AdelicVector n} (nz : t ≠ 0)
    {U : Set (Frame n (j + 1))} (o : IsOpen U) (mem : ∀ g : GA (frank n) (Fld n), g.1 *ᵥ t = Pi.single 0 1 → rows e g ∈ U) (r : ℝ) (A : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ μ K w, IsKernel μ ∧ IsCompact K ∧ K ⊆ U ∧ IsWeight K w ∧ ∀ g : GA (frank n) (Fld n), g.1 *ᵥ t ∈ Set.range rat → |detPos g| ≤ r →
      height g ^ A * ‖f g - ∑' γ, Boundary.average μ w (rows e (RamanujanBound.Cusp.global γ * g))‖ ≤ ε := by
  obtain ⟨μ, ker, m⟩ := exists_isKernel n
  obtain ⟨w, i, s, near⟩ := exists_whittaker c d (fdiff n).ne_zero nz (eventually_cubes _) r A p
  obtain ⟨K, k, sub, ext⟩ := exists_extension e i.1
    (i.2.inter_right (isClosed_eq (Units.continuous_val.matrix_mulVec (continuous_const (y := t))) (continuous_const (y := Pi.single 0 1)))) o
    (Set.image_subset_iff.2 fun g h => mem g h.2)
  obtain ⟨W, weight, same⟩ := ext r
  refine ⟨μ, K, W, ker, k, sub, weight, fun g ⟨ξ, q⟩ det => ?_⟩
  have eq (y γ) := same (RamanujanBound.Change.upper y * (RamanujanBound.Cusp.global γ * g))
    (by rwa [detPos_mul, detPos_mul, detPos_global, show detPos (RamanujanBound.Change.upper y) = 0 by simpa using log_detNorm (RamanujanBound.Change.upper y), zero_add, zero_add])
    fun z => ⟨subset_tsupport _ z, by
      have := s _ (subset_tsupport _ z)
      simp only [Set.mem_ofPred_eq, Units.val_mul, ← mulVec_mulVec, ← q, global_mulVec] at this ⊢
      exact eq_single_of_upper this⟩
  have := near g ⟨ξ, q⟩ det
  rw [← tsum_global_congr ((isPartition n).compact_smoothed i.2) i.2 ((isPartition n).sum_smoothed i)] at this
  simpa only [average_eq e m, smoothed, Function.comp_apply, eq] using this

end FormsAsCovers.Boundary.Whittaker
