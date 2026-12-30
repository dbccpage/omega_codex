import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.SmallBump
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.FourierExpansion

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.Test Grand.𝔸 Filter Topology Set Support MeasureTheory
open Matrix hiding vec map
variable {P : Type} {n j : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l : Multiset (P → ℝ)} {K : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℝ} {g : Test (Fin n) ℝ}

theorem Near.cons {Q} {Λ : Frame n j} {x} (h : Near late Q l Λ) (low : IsLower Q) (z : x ≠ 0) : Near late Q l (Fin.cons x Λ : Frame n (j + 1)) := by
  obtain ⟨g, b, q⟩ := h
  obtain ⟨φ, a⟩ := exists_isBump z
  refine ⟨Fin.cons φ g, Fin.cases a b, low q (Under.rfl.add (.of_subset fun u m => ?_))⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
  exact Multiset.mem_map.2 ⟨i.succ, by simp⟩

def cols (Λ : Frame n j) := resMat n (square Λ)ᵀ

@[fun_prop] theorem continuous_cols : Continuous (cols (n := n) (j := j)) := (continuous_resMat n).comp continuous_square.matrix_transpose

theorem cols_mulVec (Λ : Frame n j) (x) : cols Λ *ᵥ x = adelicCoordinates n (comb x Λ) := by
  rw [comb, ← mulVec_transpose, ← resMat_adelicCoordinates, ContinuousAddEquiv.apply_symm_apply, cols]

def moved (g : Test (Fin n) ℝ) (w : Frame n (j + 1) → ℝ) (x : Fin n → 𝔸) (Λ : Frame n (j + 2)) : ℝ :=
  g (adelicCoordinates n (Λ 0 + comb x (Fin.tail Λ))) * w (Fin.tail Λ)

def swept (g : Test (Fin n) ℝ) (K : Set (Frame n (j + 1))) (R : Set (Fin n → 𝔸)) : Set (Frame n (j + 2)) :=
  (fun p : (_ × _) × _ => Fin.cons ((adelicCoordinates n).symm p.1.2 - comb p.1.1 p.2) p.2) '' (R ×ˢ tsupport g) ×ˢ K

theorem IsWeight.moved (hw : IsWeight K w) {R x} (m : x ∈ R) : IsWeight (swept g K R) (moved g w x) :=
  ⟨by have := hw.1; unfold Boundary.moved; fun_prop,
    fun {Λ} z => ⟨((x, _), Fin.tail Λ), ⟨⟨m, subset_tsupport _ (left_ne_zero_of_mul z)⟩, hw.mem (right_ne_zero_of_mul z)⟩, by simp⟩⟩

def twisted {X : Type} [TopologicalSpace X] (T : Pairing X (Fin n)) : Pairing X (Fin n) := T ∘ₗ DistribSMul.toLinearMap ℝ _ (twist n)

theorem IsPairing.twisted {X : Type} [TopologicalSpace X] {S : Set X} {T : Pairing X (Fin n)} (h : IsPairing S T) : IsPairing S (twisted T) :=
  fun N z => have ⟨k, C, p, b⟩ := h N z; ⟨k, C, p, fun φ f => by simpa using! b (twist n • φ) f⟩

variable [Divisors P]

theorem Halves.transform (h : Halves S early late) (Γ : Test (Fin n) ℂ) : early (twist n • rePart (transform Γ)) = early (realPartFourierTransform (rePart Γ)) := by
  have e : (2 : ℝ) • realPartFourierTransform (rePart Γ) = twist n • rePart (Test.transform Γ) + reflect (twist n • rePart (Test.transform Γ)) := by
    ext y
    simp only [Test.smul_apply, Test.add_apply, reflect_apply, twist_apply, fmirror_apply, mulVec_neg, mirror_eq, Test.map_apply, transform_apply]
    rw [← map_add, ← integral_add (Γ.integrable_psi _) (Γ.integrable_psi _), ← integral_smul,
      ← ContinuousLinearMap.integral_comp_comm _ ((Γ.integrable_psi _).fun_add (Γ.integrable_psi _))]
    congr with x
    simp only [neg_dotProduct, neg_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    simp; ring
  apply smul_right_injective _ (two_ne_zero (α := ℝ))
  simpa only [map_smul, map_add, h.even, two_smul] using (congrArg early e).symm

variable (f : Fits S late l K) (cg : HasCompactSupport g) (ind : ∀ x, adelicCoordinates n x ∈ tsupport g → ∀ Λ ∈ K, Indep (Fin.cons x Λ : Frame n (j + 2)))
include f cg ind

theorem Fits.swept {R} (c : IsCompact R) : Fits S late l (swept g K R) := by
  have i : ∀ Λ ∈ Boundary.swept g K R, Indep Λ :=
    forall_mem_image.2 fun p m => (ind _ (by simpa using m.1.2) _ m.2).move (f.indep _ m.2) le_rfl (comb_mem _ _)
  exact ⟨((c.prod cg).prod f.1).image (.finCons (by fun_prop) continuous_snd), i, f.div,
    forall_mem_image.2 fun p m => (f.near _ m.2).cons isLower_vertical ((i _ ⟨p, m, rfl⟩).ne_zero 0)⟩

variable (M : Measures S late E) (h : Halves S early late) (hw : IsWeight K w) {F : E →ₗ[ℝ] ℝ}
  (rad : IsRadon {Λ : Frame n (j + 2) | Indep Λ ∧ Near late S.Vertical l Λ} (F ∘ₗ M.ν l))
include hw

theorem Measures.moved_rat (t x) : M.ν l (moved g w (rat t + x)) = M.ν l (moved g w x) := by
  obtain ⟨γ, e⟩ := comb_rat (j + 1) t
  rw [← M.shift γ (f.swept cg ind (isCompact_singleton (x := x))) (hw.moved rfl)]
  congr 1 with Λ
  simp only [moved, Fin.cons_zero, Fin.tail_cons, comb_add, e, add_assoc]; rfl

theorem Fits.exists_swept (R) (c : IsCompact R) : ∃ Q ⊆ {Λ : Frame n (j + 2) | Indep Λ ∧ Near late S.Vertical l Λ},
    IsCompact Q ∧ ∀ x ∈ R, ∀ Λ, moved g w x Λ ≠ 0 → Λ ∈ Q :=
  have f := f.swept cg ind c; ⟨_, fun _ m => ⟨f.2 _ m, f.4 _ m⟩, f.1, fun _ m _ => (hw.moved m).mem⟩

omit [Divisors P] f cg ind in
theorem IsWeight.continuous_moved : Continuous (Boundary.moved g w).uncurry := by have := hw.1; unfold Boundary.moved Function.uncurry; fun_prop

omit [Divisors P] f cg ind hw in
theorem continuous_integral_translate {μ : Test (Fin n) ℂ} (c : HasCompactSupport μ) :
    Continuous fun p : Frame n (j + 1) × _ => ∫ x, g (p.2 + cols p.1 *ᵥ x) * (μ x).re :=
  continuousOn_univ.1 (continuousOn_integral_of_compact_support c (Continuous.continuousOn (by unfold Function.uncurry; fun_prop))
    fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m])

omit [Divisors P] f cg ind in
theorem IsWeight.isWeight_integral_moved {μ : Test (Fin n) ℂ} (c : HasCompactSupport μ) :
    IsWeight (swept g K (tsupport μ)) fun Λ => ∫ x, Boundary.moved g w x Λ * (μ x).re := by
  refine ⟨?_, fun z => ?_⟩
  · simp only [Boundary.moved, mul_right_comm _ (w _), integral_mul_const, map_add, ← cols_mulVec]
    exact ((continuous_integral_translate (g := g) c).comp (f := fun Λ : Frame n (j + 2) => (Fin.tail Λ, adelicCoordinates n (Λ 0))) (by fun_prop)).mul (hw.1.comp continuous_id.finTail)
  obtain ⟨x, z⟩ := exists_ne_zero_of_integral_ne_zero z
  exact (hw.moved (subset_tsupport μ fun e => by simp [e] at z)).mem (left_ne_zero_of_mul z)

include rad

theorem Measures.integral_moved {μ : Test (Fin n) ℂ} (c : HasCompactSupport μ) :
    F (M.ν l fun Λ => ∫ x, moved g w x Λ * (μ x).re) = ∫ x, F (M.ν l (moved g w x)) * (μ x).re :=
  rad.integral hw.continuous_moved (f.exists_swept cg ind hw) (by fun_prop) (c.comp_left Complex.zero_re) (hw.isWeight_integral_moved c).1

include h

theorem Measures.form_twisted_transform_eq_integral {T : Pairing _ (Fin n)} (eq : ∀ φ f, T φ f = F (M.ν (early φ ::ₘ l) fun Λ => f Λ * w Λ)) {μ : Test (Fin n) ℂ} (c : HasCompactSupport μ) :
    form K (fun Λ => (cols Λ)ᵀ) (twisted T) (transform (toComplex g)) (reflect (transform μ)) = ∫ x, -F (M.ν l (moved g w x)) * (μ x).re := by
  have := parts_neBot f.1
  simp only [neg_mul, integral_neg, ← M.integral_moved f cg ind hw rad c]
  let Γ (a : Frame n (j + 1)) := rePart (smear (toComplex g) μ (cols a))
  have val (a y) : Γ a y = ∫ x, g (y + cols a *ᵥ x) * (μ x).re := by
    simpa [Γ, smear_apply] using (integral_re (Continuous.integrable_of_hasCompactSupport (μ := volume) (by fun_prop)
      (c.mul_left (f := fun x => (g (y + cols a *ᵥ x) : ℂ))))).symm
  let D (a : Frame n (j + 1)) := (fun p : _ × _ => p.2 - cols a *ᵥ p.1) '' tsupport μ ×ˢ tsupport g
  have cD (a) : IsCompact (D a) := (c.isCompact.prod cg).image (by fun_prop)
  have sD (a) : tsupport (Γ a) ⊆ D a := closure_minimal (fun y z =>
    have ⟨x, z⟩ := exists_ne_zero_of_integral_ne_zero ((val a y).symm.trans_ne z)
    ⟨(x, _), ⟨subset_tsupport μ fun e => by simp [show μ x = 0 from e] at z, subset_tsupport _ (left_ne_zero_of_mul z)⟩, by simp⟩) (cD a).isClosed
  have mem {a y} (m : a ∈ K) : y ∈ D a → Fin.cons ((adelicCoordinates n).symm y) a ∈ swept g K (tsupport μ) := by
    rintro ⟨p, k, rfl⟩; exact ⟨(p, a), ⟨k, m⟩, by simp [cols_mulVec]⟩
  have fs := f.swept cg ind c
  obtain ⟨Q, cQ, int, sub⟩ := exists_compact_between fs.1 (isOpen_indep.inter (isOpen_iff_mem_nhds.2 fun _ => Near.eventually))
    fun Λ m => ⟨fs.2 _ m, fs.4 _ m⟩
  obtain ⟨C, b⟩ := rad Q sub cQ
  refine (tendsto_of_bound C fun ε p => ?_).limUnder_eq
  have cG : Continuous (fun a (Λ : Frame n (j + 2)) => Γ a (adelicCoordinates n (Λ 0)) * w (Fin.tail Λ)).uncurry := by
    simp only [val]
    exact ((continuous_integral_translate (g := g) c).comp (f := fun p : _ × Frame n (j + 2) => (p.1, adelicCoordinates n (p.2 0))) (by fun_prop)).mul (hw.1.comp continuous_snd.finTail)
  filter_upwards [eventually_near cG cQ p, eventually_fine (Q := fun a x => ∀ y ∈ D a, Fin.cons ((adelicCoordinates n).symm y) x ∈ Q) fun a m =>
    (cD a).eventually_forall_of_forall_eventually (x₀ := a) (P := fun x y => (Fin.cons ((adelicCoordinates n).symm y :) x : Frame n (j + 2)) ∈ Q) fun y k => by
      exact (Continuous.finCons (A := fun _ => AdelicVector n) ((continuous_adelicCoordinates_symm n).comp continuous_snd)
        continuous_fst).tendsto (a, y) (mem_interior_iff_mem_nhds.1 (int (mem m k)))] with π near fine
  let s (i) (Λ : Frame n (j + 2)) := Γ (π.pt i) (adelicCoordinates n (Λ 0)) * (π.ω i (Fin.tail Λ) * w (Fin.tail Λ))
  have ws (i) : IsWeight Q (s i) := ⟨by have := hw.1; fun_prop, fun z => by
    simpa using fine i _ (left_ne_zero_of_mul (right_ne_zero_of_mul z)) _ (sD _ (subset_tsupport _ (left_ne_zero_of_mul z)))⟩
  have e (i) : twisted T (rePart (along (transform (toComplex g)) (reflect (transform μ)) (cols (π.pt i))ᵀ)) (π.ω i) = -F (M.ν l (s i)) := by
    refine (eq ..).trans ?_
    rw [← transform_smear, DistribSMul.toLinearMap_apply, h.transform, M.early_fmirror h f (w := fun Λ => π.ω i Λ * w Λ) (hw.smul (π.ω i).continuous), map_neg]
    refine congrArg (-F ·) (M.cons (f.inter (isClosed_tsupport _)) (hw.inter (π.ω i)) ((cD _).of_isClosed_subset (isClosed_tsupport _) (sD _))
      fun x m Λ k => (sub ?_).1).symm
    exact closure_minimal (t := (Fin.cons (α := fun _ => AdelicVector n) x) ⁻¹' Q) (fun a z => by simpa using fine i a z _ (sD _ m))
      (cQ.isClosed.preimage (Continuous.finCons (A := fun _ => AdelicVector n) continuous_const continuous_id)) k.2
  have W := ((hw.isWeight_integral_moved (g := g) c).mono (int.trans interior_subset)).sub (.sum ws)
  refine le_of_eq_of_le (by simp [riemann, e, neg_add_eq_sub]) ((W.abs_le b p.le fun Λ => ?_).trans_eq (mul_comm ..))
  by_cases! m : Λ ∉ Q
  · rw [W.eq_zero m, abs_zero]; exact p.le
  by_cases! k : Fin.tail Λ ∉ K
  · simp [s, moved, hw.eq_zero k, p.le]
  refine le_of_eq_of_le ((abs_sub_comm ..).trans (congrArg _ ?_)) (near _ k Λ m)
  simp only [Finset.sum_apply, s, moved, mul_right_comm _ (w _), integral_mul_const, map_add, ← cols_mulVec, val, smul_eq_mul, mul_left_comm]

end FormsAsCovers.Boundary
