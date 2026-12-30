import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FibreBound
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.ValuationPullback

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial

variable (k : Type) {K F : Type} [Field k] [Field K] [Algebra k K] [Field F]
  [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
  (h1 : ∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a))
  (v : ValuationSubring K) (t θ : K)

def ConstantExtValuationAlgebra : Subalgebra (AlgebraicClosure k) F :=
  Algebra.adjoin (AlgebraicClosure k) (ι '' (v : Set K))

include h1 in
theorem aeval_map_algebraicClosure_eq_map_aeval (G : Polynomial k) :
    aeval (ι θ) (G.map (algebraMap k (AlgebraicClosure k))) = ι (aeval θ G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a =>
    simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow, h1]

omit [Algebra k K] in
theorem map_mem_constantExtValuationAlgebra (x : K) (hx : x ∈ v) : ι x ∈ ConstantExtValuationAlgebra k ι v :=
  Algebra.subset_adjoin ⟨x, hx, rfl⟩

omit [Algebra k K] in
theorem aeval_mem_constantExtValuationAlgebra (hθv : θ ∈ v) (G : Polynomial (AlgebraicClosure k)) :
    aeval (ι θ) G ∈ ConstantExtValuationAlgebra k ι v :=
  Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem ι hθv))
    (Polynomial.aeval_mem_adjoin_singleton _ _)

include h1 in
theorem exists_eq_aeval_add_uniformizer_mul (htv : t ∈ v) (hdiv : ∀ y : K, v.valuation y < 1 → ∃ b ∈ v, y = t * b)
    (hθv : θ ∈ v) (hθ : ∀ c ∈ v, ∃ G : Polynomial k, v.valuation (c - aeval θ G) < 1)
    (a : F) (ha : a ∈ ConstantExtValuationAlgebra k ι v) :
    ∃ (G : Polynomial (AlgebraicClosure k)) (a' : F), a' ∈ ConstantExtValuationAlgebra k ι v ∧
      a = aeval (ι θ) G + ι t * a' := by
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨G, hG⟩ := hθ c hc
    obtain ⟨b, hb, hb'⟩ := hdiv _ hG
    refine ⟨G.map (algebraMap k _), ι b, map_mem_constantExtValuationAlgebra k ι v b hb, ?_⟩
    rw [aeval_map_algebraicClosure_eq_map_aeval k ι h1 θ G, ← map_mul, ← hb', ← map_add, add_sub_cancel]
  | algebraMap a =>
    exact ⟨C a, 0, Subalgebra.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, a', ha', e⟩ := hx
    obtain ⟨G', b', hb', e'⟩ := hy
    exact ⟨G + G', a' + b', Subalgebra.add_mem _ ha' hb', by rw [e, e', map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G, a', ha', e⟩ := hx
    obtain ⟨G', b', hb', e'⟩ := hy
    refine ⟨G * G', aeval (ι θ) G * b' + a' * aeval (ι θ) G' + ι t * a' * b', ?_, ?_⟩
    · have h3 := aeval_mem_constantExtValuationAlgebra k ι v θ hθv G
      have h4 := aeval_mem_constantExtValuationAlgebra k ι v θ hθv G'
      have h5 := map_mem_constantExtValuationAlgebra k ι v t htv
      refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ h3 hb')
        (Subalgebra.mul_mem _ ha' h4)) ?_
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h5 ha') hb'
    · rw [e, e', map_mul]; ring


open Classical in
def LagrangeRootFactor (P : Polynomial k) (r : AlgebraicClosure k) : Polynomial (AlgebraicClosure k) :=
  (((P.map (algebraMap k (AlgebraicClosure k))).roots.erase r).map (fun a => X - C a)).prod

omit [Field K] [Algebra k K] [Field F] [Algebra (AlgebraicClosure k) F] in
theorem map_eq_X_sub_C_mul_lagrangeRootFactor (P : Polynomial k) (hPm : P.Monic) (r : AlgebraicClosure k)
    (hr : r ∈ (P.map (algebraMap k (AlgebraicClosure k))).roots) :
    P.map (algebraMap k (AlgebraicClosure k)) = (X - C r) * LagrangeRootFactor k P r := by
  classical
  conv_lhs => rw [(IsAlgClosed.splits (P.map (algebraMap k (AlgebraicClosure k)))).eq_prod_roots_of_monic
    (hPm.map _)]
  unfold LagrangeRootFactor
  rw [← Multiset.prod_map_erase hr]

omit [Field K] [Algebra k K] [Field F] [Algebra (AlgebraicClosure k) F] in
theorem lagrangeRootFactor_ne (P : Polynomial k) (hPs : P.Separable) (r : AlgebraicClosure k) :
    (LagrangeRootFactor k P r).eval r ≠ 0 := by
  classical
  have hnd := Polynomial.nodup_roots (hPs.map (f := algebraMap k (AlgebraicClosure k)))
  unfold LagrangeRootFactor
  rw [eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_ne_zero ?_
  intro h0
  obtain ⟨a, ha, hz⟩ := Multiset.mem_map.1 h0
  rw [hnd.mem_erase_iff] at ha
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hz
  exact ha.1 (sub_eq_zero.1 hz).symm

omit [Field K] [Algebra k K] [Field F] [Algebra (AlgebraicClosure k) F] in
theorem map_dvd_lagrangeRootFactor_mul (P : Polynomial k) (hPm : P.Monic) (r : AlgebraicClosure k)
    (hr : r ∈ (P.map (algebraMap k (AlgebraicClosure k))).roots)
    (G : Polynomial (AlgebraicClosure k)) (hG : G.eval r = 0) :
    ∃ H, LagrangeRootFactor k P r * G = P.map (algebraMap k (AlgebraicClosure k)) * H := by
  obtain ⟨H, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hG
  exact ⟨H, by rw [map_eq_X_sub_C_mul_lagrangeRootFactor k P hPm r hr]; ring⟩

end ConstantBaseChange
end G
end PadicSections
