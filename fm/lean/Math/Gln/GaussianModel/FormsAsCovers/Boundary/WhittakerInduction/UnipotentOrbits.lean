import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.𝔸 MeasureTheory Filter Topology Set Submodule
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele arch)
variable {n j : ℕ} [HasField n] {Λ Λ' : Frame n j} {l v : AdelicVector n}

def shade (v : AdelicVector n) := fun a => arch (v a)

theorem indep_cons : Indep (Fin.cons l Λ : Frame n (j + 1)) ↔
    Indep Λ ∧ ∀ c : NumberField.mixedEmbedding.mixedSpace (Fld n), c • shade l ∈ span (NumberField.mixedEmbedding.mixedSpace (Fld n)) (range (shade ∘ Λ)) → c = 0 := by
  change LinearIndependent _ (fun i => shade ((Fin.cons l Λ : Frame n (j + 1)) i)) ↔ LinearIndependent _ (fun i => shade (Λ i)) ∧ _
  simp only [Fintype.linearIndependent_iff, mem_span_range_iff_exists_fun, Fin.forall_fin_succ_pi, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.forall_fin_succ, Function.comp]
  refine ⟨fun h => ⟨fun g e => (h 0 g (by simpa)).2, fun c ⟨g, e⟩ => (h c (-g) (by simp [e])).1⟩, fun ⟨a, b⟩ c g e => ?_⟩
  obtain rfl := b c ⟨-g, by simpa using neg_eq_of_add_eq_zero_left e⟩
  exact ⟨rfl, a g (by simpa using e)⟩

theorem Indep.shade_ne (h : Indep Λ) (i) : shade (Λ i) ≠ 0 := LinearIndependent.ne_zero i h

theorem Indep.ne_zero (h : Indep Λ) (i) : Λ i ≠ 0 := fun e => h.shade_ne i (by ext1; simp [e, shade])

theorem Indep.tail {Λ : Frame n (j + 1)} (h : Indep Λ) : Indep (Fin.tail Λ) := LinearIndependent.comp h _ (Fin.succ_injective j)

open Classical in
theorem isOpen_indep : IsOpen {Λ : Frame n j | Indep Λ} := by
  let f (Λ : Frame n j) := ((Fintype.linearCombination (NumberField.mixedEmbedding.mixedSpace (Fld n)) (shade ∘ Λ)).restrictScalars ℝ).toContinuousLinearMap
  have c : Continuous f := continuous_clm_apply.2 fun x => show Continuous fun Λ : Frame n j => ∑ i, x i • shade (Λ i) from
    continuous_finsetSum _ fun i _ => continuous_pi fun a => (GaussianFoundations.Ideles.continuous_arch.comp (continuous_apply_apply i a)).const_mul (x i)
  convert ContinuousLinearMap.isOpen_injective.preimage c
  exact Set.ext fun _ => linearIndependent_iff_injective_fintypeLinearCombination

theorem shade_mem (h : v ∈ span (Adele (Fld n)) (range Λ)) : shade v ∈ span (NumberField.mixedEmbedding.mixedSpace (Fld n)) (range (shade ∘ Λ)) := by
  rw [mem_span_range_iff_exists_fun] at h ⊢
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => arch (c i), by ext1; simp [shade]⟩

theorem Indep.move (h : Indep (Fin.cons l Λ : Frame n (j + 1))) (k : Indep Λ') (s : span (Adele (Fld n)) (range Λ') ≤ span _ (range Λ))
    (m : v ∈ span (Adele (Fld n)) (range Λ)) : Indep (Fin.cons (l - v) Λ' : Frame n (j + 1)) := by
  refine indep_cons.2 ⟨k, fun c e => (indep_cons.1 h).2 c ?_⟩
  convert add_mem (span_le.2 (range_subset_iff.2 fun i => shade_mem (s (subset_span (mem_range_self i)))) e) (smul_mem _ c (shade_mem m))
  ext1; simp [shade, mul_sub]

theorem comb_mem (x) (Λ : Frame n j) : comb x Λ ∈ span (Adele (Fld n)) (range Λ) := by
  rw [comb, vecMul_eq_sum]
  refine sum_mem fun i _ => smul_mem _ _ ?_
  change dite _ _ _ ∈ _
  split; exacts [subset_span (mem_range_self _), zero_mem _]

theorem comb_add (x y) (Λ : Frame n j) : comb (x + y) Λ = comb x Λ + comb y Λ := by simp [comb, add_vecMul]

variable (j) in
theorem comb_rat (t) : ∃ γ : Fin j → Fld n, ∀ Λ : Frame n j, comb (rat t) Λ = ∑ k, algebraMap _ (Adele (Fld n)) (γ k) • Λ k := by
  refine ⟨∑ i : Fin (frank n), if h : i.1 < j then Pi.single ⟨i, h⟩ ((restrictionCoordinates n).symm t i) else 0, fun Λ => ?_⟩
  simp only [comb, vecMul_eq_sum, Finset.sum_apply, map_sum, Finset.sum_smul, adelicCoordinates_symm_rat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ • dite _ _ _ = _
  split <;> simp [Pi.single_apply, apply_ite (algebraMap (Fld n) (Adele (Fld n)))]

@[fun_prop] theorem continuous_square : Continuous (square (n := n) (j := j)) := continuous_pi fun i => by
  change Continuous fun _ => dite _ _ _
  by_cases h : i.1 < j <;> simp only [h, ↓reduceDIte] <;> fun_prop

variable {X : Type} [TopologicalSpace X]

@[fun_prop] theorem continuous_comb {x : X → Fin n → 𝔸} {Λ : X → Frame n j} (a : Continuous x) (b : Continuous Λ) : Continuous fun t => comb (x t) (Λ t) :=
  ((continuous_adelicCoordinates_symm n).comp a).matrix_vecMul (continuous_square.comp b)

def unslide : ∀ {j}, (Fin j → Fin n → 𝔸) → Frame n (j + 1) → Frame n (j + 1)
  | 0, _, Λ => Λ
  | _ + 1, x, Λ => Fin.cons (Λ 0 - comb (x 0) (unslide (Fin.tail x) (Fin.tail Λ))) (unslide (Fin.tail x) (Fin.tail Λ))

@[fun_prop] theorem continuous_slide {x : X → Fin j → Fin n → 𝔸} {Λ : X → Frame n (j + 1)} (a : Continuous x) (b : Continuous Λ) :
    Continuous fun t => slide (x t) (Λ t) := by
  induction j with
  | zero => exact b
  | succ j h => exact .finCons (((continuous_apply 0).comp b).add (continuous_comb (by fun_prop) b.finTail)) (h a.finTail b.finTail)

@[fun_prop] theorem continuous_unslide {x : X → Fin j → Fin n → 𝔸} {Λ : X → Frame n (j + 1)} (a : Continuous x) (b : Continuous Λ) :
    Continuous fun t => unslide (x t) (Λ t) := by
  induction j with
  | zero => exact b
  | succ j h => exact .finCons (((continuous_apply 0).comp b).sub (continuous_comb (by fun_prop) (h a.finTail b.finTail))) (h a.finTail b.finTail)

theorem unslide_slide (x) (Λ : Frame n (j + 1)) : unslide x (slide x Λ) = Λ := by
  induction j with
  | zero => rfl
  | succ j h => simp [unslide, slide, h]

theorem SameFlag.span_le (h : SameFlag Λ Λ') : span (Adele (Fld n)) (range Λ') ≤ span _ (range Λ) := Submodule.span_le.2 <| range_subset_iff.2 fun i =>
  have ⟨x, _, e⟩ := h i
  e ▸ add_mem (subset_span (mem_range_self i)) ((mem_span_range_iff_exists_fun _).2 ⟨x, rfl⟩)

theorem sameFlag_unslide (x) (Λ : Frame n (j + 1)) : SameFlag Λ (unslide x Λ) := by
  induction j with
  | zero => exact fun i => ⟨0, by simp [unslide]⟩
  | succ j h =>
    have h := h (Fin.tail x) (Fin.tail Λ)
    refine Fin.cases ?_ fun i => ?_
    · obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun _).1 (neg_mem (h.span_le (comb_mem (x 0) _)))
      exact ⟨Fin.cons 0 c, by simp, by rw [Fin.sum_univ_succ]; simpa [unslide, sub_eq_add_neg] using! e.symm⟩
    · obtain ⟨c, z, e⟩ := h i
      exact ⟨Fin.cons 0 c, Fin.cases (by simp) (by simpa using z), by rw [Fin.sum_univ_succ]; simpa [unslide] using! e⟩

theorem Indep.unslide {Λ : Frame n (j + 1)} (h : Indep Λ) (x) : Indep (unslide x Λ) := by
  induction j with
  | zero => exact h
  | succ j k =>
    have s := (sameFlag_unslide (Fin.tail x) (Fin.tail Λ)).span_le
    exact Indep.move (by rwa [Fin.cons_self_tail]) (k h.tail _) s (s (comb_mem _ _))

theorem SameFlag.dot_iff {Λ Λ' : Frame n (j + 1)} (h : SameFlag Λ Λ') : (fun i => Λ' i ⬝ᵥ v) = Pi.single 0 1 ↔ (fun i => Λ i ⬝ᵥ v) = Pi.single 0 1 := by
  have k (i) (z : ∀ k > i, Λ k ⬝ᵥ v = (Pi.single 0 1 : _ → Adele (Fld n)) k) : Λ' i ⬝ᵥ v = Λ i ⬝ᵥ v := by
    obtain ⟨x, a, e⟩ := h i
    rw [e, add_dotProduct, sum_dotProduct, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => (le_or_gt k i).elim (by simp [a k ·]) fun l => by simp [z k l, Fin.ne_zero_of_lt l]
  simp only [funext_iff]
  exact ⟨fun e i => WellFoundedGT.induction i fun i z => (k i z).symm.trans (e i), fun e i => (k i fun k _ => e k).trans (e i)⟩

variable {μ : Test (Fin n) ℂ} {K : Set (Frame n (j + 1))} {w w' : Frame n (j + 1) → ℂ}

def orbit (μ : Test (Fin n) ℂ) (K : Set (Frame n (j + 1))) := (fun p : _ × _ => unslide p.1 p.2) '' (univ.pi fun _ => tsupport μ) ×ˢ K

theorem isCompact_orbit (m : HasCompactSupport μ) (c : IsCompact K) : IsCompact (orbit μ K) := ((isCompact_univ_pi fun _ => m).prod c).image (by fun_prop)

omit [HasField n] in
theorem mem_of_prod {x : Fin j → Fin n → 𝔸} {z : ℂ} (h : (∏ i, μ (x i)) * z ≠ 0) : x ∈ univ.pi fun _ => tsupport μ :=
  fun i _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) i (by simp))

theorem IsWeight.average (h : IsWeight K w) (m : HasCompactSupport μ) : IsWeight (orbit μ K) (average μ w) where
  continuous := have := h.1; continuousOn_univ.1 <| continuousOn_integral_of_compact_support (isCompact_univ_pi fun _ => m)
    (Continuous.continuousOn (by unfold Function.uncurry; fun_prop)) fun _ _ _ => not_imp_comm.1 mem_of_prod
  mem {Λ} z := have ⟨x, z⟩ := exists_ne_zero_of_integral_ne_zero z; ⟨(x, _), ⟨mem_of_prod z, h.mem (right_ne_zero_of_mul z)⟩, unslide_slide x Λ⟩

theorem integrable_slide (m : HasCompactSupport μ) (c : Continuous w) (Λ) : Integrable fun x : Fin j → Fin n → 𝔸 => (∏ i, μ (x i)) * w (slide x Λ) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (.intro (isCompact_univ_pi fun _ => m) fun _ => not_imp_comm.1 mem_of_prod)

theorem average_sub (m : HasCompactSupport μ) (c : Continuous w) (c' : Continuous w') (Λ) : average μ (w - w') Λ = average μ w Λ - average μ w' Λ := by
  simpa only [average, Pi.sub_apply, mul_sub] using integral_sub (integrable_slide m c Λ) (integrable_slide m c' Λ)

theorem average_sum {I : Type} [Fintype I] {w : I → Frame n (j + 1) → ℂ} (m : HasCompactSupport μ) (c : ∀ i, Continuous (w i)) :
    (fun Λ => (average μ (∑ i, w i) Λ).re) = ∑ i, fun Λ => (average μ (w i) Λ).re := by
  ext Λ
  simp only [average, Finset.sum_apply, Finset.mul_sum, integral_finsetSum _ fun i _ => integrable_slide m (c i) Λ, Complex.re_sum]

theorem average_smul (c : ℂ) (Λ) : average μ (c • w) Λ = c * average μ w Λ := by simp [average, ← integral_const_mul, mul_left_comm]

theorem norm_average_le {B : ℝ} (h : ∀ Λ, ‖w Λ‖ ≤ B) (Λ) : ‖average μ w Λ‖ ≤ B * (∫ x, ‖μ x‖) ^ j := by
  refine (norm_integral_le_of_norm_le ((Integrable.fintype_prod fun _ : Fin j => μ.integrable.norm).const_mul B)
    (.of_forall fun x => by grw [norm_mul, h, norm_prod, mul_comm])).trans_eq ?_
  rw [integral_const_mul, integral_fintype_prod_eq_pow (fun x => ‖μ x‖), Fintype.card_fin]

theorem average_cons (g : AdelicVector n → ℂ) (w : Frame n (j + 1) → ℂ) (Λ : Frame n (j + 2)) :
    average μ (fun Λ => g (Λ 0) * w (Fin.tail Λ)) Λ = (∫ x, g (Λ 0 + comb x (Fin.tail Λ)) * μ x) * average μ w (Fin.tail Λ) := by
  rw [average, average, ← integral_prod_mul, ← Measure.volume_eq_prod, ← (volume_preserving_piFinSuccAbove (fun _ => Fin n → 𝔸) 0).integral_comp']
  congr with x
  change _ = g (Λ 0 + comb (x 0) (Fin.tail Λ)) * μ (x 0) * ((∏ i : Fin j, μ (x i.succ)) * w (slide (Fin.tail x) (Fin.tail Λ)))
  simp only [slide, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ]; ring

end FormsAsCovers.Boundary
