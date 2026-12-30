import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.IteratedImage

namespace PadicSections
namespace G

open Matrix

section
variable {k : Type} [Field k] (σ : RingAut k) {V : Type} [AddCommGroup V] [Module k V]
  (T : V →+ V)

def twistPartialProd {n : ℕ} (m : Matrix (Fin n) (Fin n) k) (i : ℕ) : Matrix (Fin n) (Fin n) k :=
  ((List.range i).map (fun l => m.map (fun x => (σ ^ l) x))).prod

theorem twistPartialProd_succ {n : ℕ} (m : Matrix (Fin n) (Fin n) k) (i : ℕ) :
    twistPartialProd σ m (i+1) = twistPartialProd σ m i * m.map (fun x => (σ ^ i) x) := by
  simp [twistPartialProd, List.range_succ, List.prod_append]

theorem repr_semilinear_eq_mulVec {n : ℕ} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (b : Module.Basis (Fin n) k V) (m : Matrix (Fin n) (Fin n) k)
    (hm : ∀ j, T (b j) = ∑ i, m i j • b i) (v : V) (r : Fin n) :
    b.repr (T v) r = (m *ᵥ (fun j => σ (b.repr v j))) r := by
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  simp only [hT, hm, Finset.smul_sum, map_sum, map_smul, Module.Basis.repr_self]
  simp [Matrix.mulVec, dotProduct, Finsupp.single_apply, mul_comm]

theorem repr_iterate_eq_twistPartialProd_mulVec {n : ℕ} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (b : Module.Basis (Fin n) k V) (m : Matrix (Fin n) (Fin n) k)
    (hm : ∀ j, T (b j) = ∑ i, m i j • b i) (i : ℕ) (v : V) :
    (fun r => b.repr (T^[i] v) r) = twistPartialProd σ m i *ᵥ (fun j => (σ ^ i) (b.repr v j)) := by
  induction i generalizing v with
  | zero => funext r; simp [twistPartialProd]
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih (T v), twistPartialProd_succ, ← Matrix.mulVec_mulVec]
    congr 1
    funext r
    have h2 : ∀ (y : Fin n → k), (σ ^ i) ((m *ᵥ y) r) =
        (m.map (fun x => (σ ^ i) x) *ᵥ fun j => (σ ^ i) (y j)) r :=
      fun y => RingHom.map_mulVec ((σ ^ i : RingAut k) : k →+* k) m y r
    rw [repr_semilinear_eq_mulVec σ T hT b m hm v r, h2]
    simp only [ringAut_pow_succ_apply]

end

end G
end PadicSections
