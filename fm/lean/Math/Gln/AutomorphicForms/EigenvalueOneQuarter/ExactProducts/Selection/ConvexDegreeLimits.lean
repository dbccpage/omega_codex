import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Rotation.UpperBound
import Gln.ForMathlib.Topology.Ultralimit

noncomputable section

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule Filter Topology
open scoped NNReal

namespace ExactProducts

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] {A : Type*}
  {f f' g : LabelledMatrixFun O (PartitionProfile × ℝ)}
  {F : A → LabelledMatrixFun O (PartitionProfile × ℝ)} {l : Filter A}

theorem surjective_one [DecidableEq ρ] : (1 : Matrix ρ ρ O).mulVec.Surjective :=
  fun y => ⟨y, one_mulVec y⟩

open Label in
theorem zero_le_degree_zero (hf : IsConvexDegree f) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) : 0 ≤ f v 0 := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have := hf.mul_mul_le 1 u (a := 0) (a' := 0) .const rfl hv (by simpa [hu] using surjective_one)
  simpa [hu, hf.one] using this

theorem exists_abs_degree_le (C : ℝ) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → PartitionProfile × ℝ) :
    ∃ B : ℝ, ∀ f : LabelledMatrixFun O (PartitionProfile × ℝ), IsConvexDegree f →
      (∀ g a, pairDegree f (frame g a) 0 ≤ C * laplace a) → |f v p| ≤ B := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  refine ⟨max (∑ i, C * laplace (a i)) (∑ i, C * laplace ((-a) i)), fun f hf tail => ?_⟩
  have up (a) : f v (frames g a) ≤ ∑ i, C * laplace (a i) :=
    (le_sum_pairDegree hf hv _).trans (Finset.sum_le_sum fun i _ => tail (g i) (a i))
  have mid := (hf.convexOn hv g).2 (Set.mem_univ a) (Set.mem_univ (-a))
    (one_half_pos (α := ℝ)).le (one_half_pos (α := ℝ)).le (add_halves 1)
  simp only [smul_neg, add_neg_cancel, frames_zero, smul_eq_mul] at mid
  refine abs_le'.2 ⟨(up a).trans (le_max_left ..), le_trans ?_ (le_max_right ..)⟩
  linarith [up (-a), zero_le_degree_zero hf hv]

def TendstoDegree (F : A → LabelledMatrixFun O (PartitionProfile × ℝ)) (l : Filter A)
    (g : LabelledMatrixFun O (PartitionProfile × ℝ)) : Prop :=
  ∀ ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ O⦄, v.mulVec.Surjective →
    ∀ p, Tendsto (fun a => F a v p) l (𝓝 (g v p))

variable (F) in
def ultralimitDegree (u : Ultrafilter A) : LabelledMatrixFun O (PartitionProfile × ℝ) :=
  fun _ _ _ _ v p => limUnder (u : Filter A) fun a => F a v p

theorem tendstoDegree_ultralimitDegree_of_bounded (u : Ultrafilter A)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
      ∀ p, ∃ B : ℝ, ∀ᶠ a in u, |F a v p| ≤ B) : TendstoDegree F u (ultralimitDegree F u) :=
  fun _ _ _ _ _ hv p => (h hv p).elim fun _ hB => u.tendsto_limUnder_of_norm_le hB

theorem tendstoDegree_ultralimitDegree (u : Ultrafilter A) (C : ℝ)
    (hF : ∀ᶠ a in u, IsConvexDegree (F a))
    (tail : ∀ᶠ a in u, ∀ g b, pairDegree (F a) (frame g b) 0 ≤ C * laplace b) :
    TendstoDegree F u (ultralimitDegree F u) :=
  tendstoDegree_ultralimitDegree_of_bounded u fun hv p => (exists_abs_degree_le C hv p).imp
    fun _ hB => (hF.and tail).mono fun _ ha => hB _ ha.1 ha.2

omit [Fintype ρ] in
theorem surjective_fromBlocks {ρ' κ' : Type} [Fintype κ'] {v : Matrix ρ κ O} (u : Matrix ρ κ' O)
    {v' : Matrix ρ' κ' O} (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) :
    (fromBlocks v u 0 v').mulVec.Surjective := fun y => by
  obtain ⟨x', hx'⟩ := hv' (y ∘ Sum.inr)
  obtain ⟨x, hx⟩ := hv (y ∘ Sum.inl - u *ᵥ x')
  exact ⟨Sum.elim x x', by simp [fromBlocks_mulVec, hx, hx']⟩

namespace TendstoDegree

variable (h : TendstoDegree F l g)
include h

theorem tendsto_pairDegree (p q) :
    Tendsto (fun a => pairDegree (F a) p q) l (𝓝 (pairDegree g p q)) :=
  h (bordered_mulVec_surjective _) _

variable [l.NeBot]

open Label in
theorem isLogVolume (hF : ∀ᶠ a in l, IsLogVolume (F a)) : IsLogVolume g where
  mul_mul_le m _ θ _ _ hθ card hv hv' :=
    le_of_tendsto_of_tendsto (h hv' _) (h hv _) (hF.mono fun _ ha => ha.mul_mul_le m θ hθ card hv hv')
  add_le u _ a a' hv hv' := le_of_tendsto_of_tendsto ((h hv _).add (h hv' _))
    (h (surjective_fromBlocks u hv hv') _) (hF.mono fun _ ha => ha.add_le u a a' hv hv')
  fromBlocks_eq a a' hv hv' := tendsto_nhds_unique_of_eventuallyEq
    (h (surjective_fromBlocks 0 hv hv') _) ((h hv _).add (h hv' _))
    (hF.mono fun _ ha => ha.fromBlocks_eq a a' hv hv')

theorem isConvexDegree (hF : ∀ᶠ a in l, IsConvexDegree (F a)) : IsConvexDegree g where
  toIsLogVolume := h.isLogVolume (hF.mono fun _ ha => ha.toIsLogVolume)
  one p := tendsto_nhds_unique_of_eventuallyEq (h surjective_one p) tendsto_const_nhds
    (hF.mono fun _ ha => ha.one p)
  invariant s _ _ _ _ _ hv p := tendsto_nhds_unique_of_eventuallyEq (h hv _) (h hv p)
    (hF.mono fun _ ha => ha.invariant s hv p)
  convexOn hv s := ⟨convex_univ, fun _ hx _ hy a b ha hb hab =>
    le_of_tendsto_of_tendsto (h hv _) (((h hv _).const_smul a).add ((h hv _).const_smul b))
      (hF.mono fun _ hf => (hf.convexOn hv s).2 hx hy ha hb hab)⟩

theorem hasOrderGE {a : O} {e : ℝ} (hF : ∀ᶠ i in l, HasOrderGE (F i) a e) : HasOrderGE g a e :=
  tendsto_nhds_unique_of_eventuallyEq (h (bordered_mulVec_surjective _) _) (h surjective_one _) hF

end TendstoDegree

def mixDegree (a b : ℝ) (f f' : LabelledMatrixFun O (PartitionProfile × ℝ)) :
    LabelledMatrixFun O (PartitionProfile × ℝ) :=
  fun _ _ _ _ v p => a * f v p + b * f' v p

open Label in
theorem isConvexDegree_mixDegree (hf : IsConvexDegree f) (hf' : IsConvexDegree f') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsConvexDegree (mixDegree a b f f') where
  mul_mul_le m _ θ _ _ hθ card hv hv' := add_le_add
    (mul_le_mul_of_nonneg_left (hf.mul_mul_le m θ hθ card hv hv') ha)
    (mul_le_mul_of_nonneg_left (hf'.mul_mul_le m θ hθ card hv hv') hb)
  add_le u _ p p' hv hv' := by
    have h := mul_le_mul_of_nonneg_left (hf.add_le u p p' hv hv') ha
    have h' := mul_le_mul_of_nonneg_left (hf'.add_le u p p' hv hv') hb
    simp only [mixDegree]
    linarith
  fromBlocks_eq p p' hv hv' := by
    simp only [mixDegree, hf.fromBlocks_eq p p' hv hv', hf'.fromBlocks_eq p p' hv hv']
    ring
  one p := by simp only [mixDegree, hf.one, hf'.one, ← add_mul, hab, one_mul]
  invariant s _ _ _ _ _ hv p := by simp only [mixDegree, hf.invariant s hv, hf'.invariant s hv]
  convexOn hv s := ((hf.convexOn hv s).smul ha).add ((hf'.convexOn hv s).smul hb)

theorem hasOrderGE_mixDegree {x : O} {e : ℝ} (hf : HasOrderGE f x e) (hf' : HasOrderGE f' x e)
    (a b : ℝ) : HasOrderGE (mixDegree a b f f') x e :=
  congrArg₂ (a * · + b * ·) hf hf'

end ExactProducts
