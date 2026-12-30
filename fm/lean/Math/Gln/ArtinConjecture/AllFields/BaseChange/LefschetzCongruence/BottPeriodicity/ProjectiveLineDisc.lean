import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Bott
open Matrix
open scoped ComplexConjugate

attribute [local simp] Circle.norm_coe
abbrev D : Type := Metric.closedBall (0 : ℂ) 1
abbrev S2 := ComplexProjectiveSpace (Fin 2)
@[fun_prop] theorem cont_circle : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
def inc (z : Circle) : D := ⟨z, by simp⟩
@[fun_prop] theorem cont_inc : Continuous inc := cont_circle.subtype_mk _
theorem inc_inj : Function.Injective inc := fun _ _ h => Circle.ext (congrArg (fun d : D => d.1) h)

def shrink (x : unitInterval × D) : D := ⟨_, (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem (inc 1).2 x.2.2 x.1.2⟩
@[fun_prop] theorem cont_shrink : Continuous shrink := by unfold shrink; fun_prop
@[simp] theorem shrink_zero (d) : shrink (0, d) = inc 1 := by simp [shrink]
@[simp] theorem shrink_one (d) : shrink (1, d) = d := by simp [shrink]
@[simp] theorem shrink_base (t) : shrink (t, inc 1) = inc 1 := by simp [shrink]

def ht (d : D) : ℝ := √(1 - ‖d.1‖ ^ 2)
theorem ht_sq (d : D) : ht d ^ 2 = 1 - ‖d.1‖ ^ 2 := Real.sq_sqrt (by have := mem_closedBall_zero_iff.1 d.2; simpa)
def uv (d : D) : Fin 2 → ℂ := ![d.1, ht d]
@[fun_prop] theorem continuous_uv : Continuous uv := by unfold uv ht; fun_prop
theorem star_uv_dotProduct_uv (d : D) : star (uv d) ⬝ᵥ uv d = 1 := by
  have : (ht d : ℂ) ^ 2 = 1 - (‖d.1‖ : ℂ) ^ 2 := mod_cast ht_sq d
  simp [dotProduct, uv, Complex.conj_mul' d.1, ← sq, this]
theorem uv_inc_eq (z) : uv (inc z) = ![(z : ℂ), 0] := by simp [uv, ht, inc]

def discCollapse (d : D) : S2 := ⟨vecMulVec (uv d) (star (uv d)), by rw [vecMulVec_mul_vecMulVec, star_uv_dotProduct_uv, one_smul], by simp,
  by rw [trace_vecMulVec, dotProduct_comm, star_uv_dotProduct_uv]⟩
@[fun_prop] theorem cont_discCollapse : Continuous discCollapse := (continuous_uv.matrix_vecMulVec continuous_uv.star).subtype_mk _
theorem discCollapse_inc (z w) : discCollapse (inc z) = discCollapse (inc w) := by
  ext i j; simp only [discCollapse, vecMulVec_apply]; fin_cases i <;> fin_cases j <;> simp [uv_inc_eq, Complex.mul_conj']

theorem discCollapse_eq {d d' : D} (h : discCollapse d = discCollapse d') : d = d' ∨ ∃ z w, inc z = d ∧ inc w = d' := by
  have e (i j) : uv d i * conj (uv d j) = uv d' i * conj (uv d' j) := congrArg (fun e : S2 => e.1 i j) h
  have a : ht d = ht d' := (mul_self_inj (a := ht d) (b := ht d') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
    (by have := e 1 1; simp [uv] at this; exact_mod_cast this)
  have b (d : D) (h : ht d = 0) : ∃ z, inc z = d :=
    ⟨⟨d.1, mem_sphere_zero_iff_norm.2 (by have := ht_sq d; rw [h] at this; nlinarith [norm_nonneg d.1])⟩, rfl⟩
  by_cases k : ht d' = 0
  · exact .inr ((b d (a.trans k)).imp fun z h => (b d' k).imp fun _ h' => ⟨h, h'⟩)
  · exact .inl (Subtype.ext (by simpa [uv, a, k] using e 0 1))

theorem discCollapse_surj : Function.Surjective discCollapse := by
  rintro ⟨e, h1, h2, h3⟩
  have c (i j) : conj (e j i) = e i j := congrFun₂ h2 i j
  obtain ⟨s, hs⟩ := Complex.conj_eq_iff_real.1 (c 1 1)
  have t : e 0 0 = 1 - s := by rw [← h3, trace_fin_two, hs]; ring
  have i : ‖e 0 1‖ ^ 2 + s * s = s := by
    have := congrFun₂ h1 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, ← c 1 0, hs, Complex.conj_mul'] at this
    exact_mod_cast this
  have s0 : 0 ≤ s := by nlinarith
  obtain ⟨d, n, w⟩ : ∃ d : ℂ, ‖d‖ ^ 2 = 1 - s ∧ e 0 1 = d * √s := by
    rcases s0.eq_or_lt with rfl | p
    · exact ⟨1, by simpa using i⟩
    refine ⟨e 0 1 / √s, ?_, (div_mul_cancel₀ _ (mod_cast (Real.sqrt_pos.2 p).ne')).symm⟩
    simp [div_pow, s0]; field_simp; linarith
  refine ⟨⟨d, mem_closedBall_zero_iff.2 (by nlinarith)⟩, ?_⟩
  ext i j
  simp only [discCollapse, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [uv, ht, n, t, hs, ← c 1 0, w, Complex.mul_conj']
  · exact_mod_cast n
  · ring
  · exact_mod_cast Real.mul_self_sqrt s0

variable {X M : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace M]
theorem descend (f : X × D → M) (hf : Continuous f) (h : ∀ x z w, f (x, inc z) = f (x, inc w)) :
    ∃ g : X × S2 → M, Continuous g ∧ ∀ x d, g (x, discCollapse d) = f (x, d) := by
  choose s hs using discCollapse_surj
  have e (x d) : f (x, s (discCollapse d)) = f (x, d) := by
    obtain k | ⟨z, w, k, rfl⟩ := discCollapse_eq (hs (discCollapse d))
    · rw [k]
    · rw [← k, h]
  have c : Continuous (Prod.map (@id X) discCollapse) := by fun_prop
  exact ⟨fun y => f (y.1, s y.2), (c.isClosedMap.isQuotientMap c (Function.surjective_id.prodMap discCollapse_surj)).continuous_iff.2
    (hf.congr fun y => (e y.1 y.2).symm), e⟩

theorem extend {m n : Type} [Fintype m] [Fintype n] (u : X × Circle → Matrix m n ℂ) (hu : Continuous u) :
    ∃ U : X × D → Matrix m n ℂ, Continuous U ∧ ∀ x z, U (x, inc z) = u (x, z) := by
  have c : Continuous (Prod.map (@id X) inc) := by fun_prop
  have : TietzeExtension.{0} (m → n → ℂ) := .of_tvs ℝ
  obtain ⟨U, h⟩ := ContinuousMap.exists_extension' (X := X × D) (Y := m → n → ℂ) (c.isClosedEmbedding (Function.injective_id.prodMap inc_inj)) ⟨fun y i j => u y i j, by exact hu⟩
  exact ⟨fun y => of (U y), U.2, fun x z => congrFun h (x, z)⟩
end ArtinAllFields.ComplexKTheory.Bott
