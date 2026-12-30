import Gln.GaussianModel.FiniteCovers.Converse.MatrixCoefficients
import Gln.GaussianModel.FiniteCovers.Converse.Directions.LeafFrames

noncomputable section
namespace FiniteCoverTheory.Converse.Directions
open GaussianFoundations GaussianFoundations.SlidingFunctions Set Submodule
open scoped Pointwise

variable {Z : Flow} {γ : Z →ₜ* GalQ} {Fr : Nat.Primes → Z → Prop} (K : Coords γ Fr) (ι : ℂˣ →ₜ* Z)

def leaf (θ : Z × Z) (t : ℂ) : Z := θ.1 * (θ.2 * ι (expUnit t) * θ.2⁻¹)

def form (θ : ℂ × Z × Z) (t : ℂ) : Fin K.s → ℝ := K.real (leaf ι θ.2 t)⁻¹

theorem continuous_form : Continuous (form K ι).uncurry := by unfold form leaf; fun_prop

theorem adic_leaf (θ t) : K.adic (γ (leaf ι θ t)⁻¹) = K.adic (γ (leaf ι θ 0)⁻¹) :=
  TotallyDisconnectedSpace.eq_of_continuous (fun t => K.adic (γ (leaf ι θ t)⁻¹)) (by unfold leaf; fun_prop) t 0

theorem inv_leaf (θ t) : (leaf ι θ t)⁻¹ = θ.2 * ι (expUnit (-t)) * θ.2⁻¹ * θ.1⁻¹ := by
  simp [leaf, mul_assoc, show expUnit (-t) = (expUnit t)⁻¹ from eq_inv_of_mul_eq_one_left (by simp [← expUnit_add])]

variable {K ι} {X : Multiset (ℂ × ℂ)} (H : K.HasCharacters ι X)
include H

theorem dot_form_mem (θ v) : (v ⬝ᵥ form K ι θ ·) ∈ (combo (-X.toFinset)).range := by
  obtain ⟨f, conj, eq, -, tr⟩ := H
  have : (v ⬝ᵥ K.real ·) ∈ span ℝ (range fun z ζ => f (ζ * z)) :=
    eq ▸ (mem_span_range_iff_exists_fun ℝ).2 ⟨v, by ext; simp [dotProduct]⟩
  refine (span_le (p := (combo (-X.toFinset)).range.comap (.funLeft ℝ ℝ fun t => (leaf ι θ.2 t)⁻¹))).2 (range_subset_iff.2 fun z => ?_) this
  have := tr (θ.2.2⁻¹ * θ.2.1⁻¹ * z * θ.2.2)
  rw [show {p | p ∈ X} = X.toFinset by ext; simp, mem_span_image_finset_iff_exists_fun'] at this
  obtain ⟨c, h⟩ := this
  refine ⟨fun p => c (-p), funext fun t => ?_⟩
  convert congrArg Complex.re (congrFun h (-t)) using 1
  · exact congrArg Complex.re (by simp [char])
  · rw [Complex.ofReal_re, ← conj θ.2.2 (ι _ * _)]
    simp [inv_leaf, mul_assoc]

theorem range_le_realised : (combo (-X.toFinset)).range ≤ realised (form K ι) := by
  obtain ⟨f, conj, eq, val, -⟩ := H
  let A := Fintype.linearCombination ℝ fun i ζ => K.real ζ i
  have ap (v ζ) : A v ζ = v ⬝ᵥ K.real ζ := by simp [A, Fintype.linearCombination_apply, dotProduct]
  have mem (z) : (fun ζ => f (ζ * z)) ∈ A.range := by rw [Fintype.range_linearCombination, eq]; exact subset_span ⟨z, rfl⟩
  have cf : Continuous f := by
    obtain ⟨v, h⟩ := mem 1
    exact (continuous_const.dotProduct K.real.continuous).congr fun ζ => by simpa [ap] using congrFun h ζ
  obtain ⟨B, h⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have key (a) : (fun t => f (ι (expUnit (a - t)))) ∈ realised (form K ι) := by
    refine ⟨⟨fun θ => B ⟨_, mem (leaf ι θ.2 a)⟩, B.continuous_of_finiteDimensional.comp (.subtype_mk (by unfold leaf; fun_prop) _)⟩,
      fun θ t => (ap ..).symm.trans (congr(($h ⟨_, mem (leaf ι θ.2 a)⟩).1 (leaf ι θ.2 t)⁻¹).trans (.trans ?_ (conj θ.2.2 _)))⟩
    rw [inv_leaf]
    simp [leaf, sub_eq_neg_add, expUnit_add, mul_assoc]
  obtain ⟨step, inj⟩ := (dense_steps (-X.toFinset)).nonempty
  refine range_combo_le inj le_rfl (c := fun p => X.count (-p)) (by simp) fun i _ a => ?_
  convert smul_mem _ a.re (key (i * step)) using 2 with t
  rw [Pi.smul_apply, smul_eq_mul, ← Complex.re_mul_ofReal, val, combo_apply, Finset.sum_multiset_map_count, Finset.sum_neg_index, Finset.mul_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun p _ => ?_)
  simp [char]; ring_nf

end FiniteCoverTheory.Converse.Directions
