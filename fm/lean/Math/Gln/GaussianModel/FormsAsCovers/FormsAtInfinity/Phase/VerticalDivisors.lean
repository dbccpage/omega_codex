import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.HodgeIndexJoint

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology

variable {d : ℕ} {P : Type} [Meets d P] {H K M W D V z u v : P → ℝ} {x : Graph.Cycle P}

def dot (x : Graph.Cycle P) : LinearMap.BilinForm ℝ (P → ℝ) :=
  .mk₂ ℝ (fun u v => deg (cl u * (cl v * x))) (by simp [add_mul]) (by simp) (by simp [add_mul, mul_add]) (by simp)

theorem dot_apply : dot x u v = deg (cl u * (cl v * x)) := rfl

theorem dot_comm (u v : P → ℝ) : dot x u v = dot x v u := congrArg deg (mul_left_comm ..)

variable (n : Nef x)
include n

theorem dot_nonneg (h : IsConvex H) (k : IsConvex K) : 0 ≤ dot x H K := by
  obtain ⟨T, p, t⟩ := exists_polys h
  refine ge_of_tendsto ((t n).1 k) (p.mono fun ε p => ?_)
  obtain ⟨s, ⟨u, m⟩, unit, e⟩ := id p
  simpa [cl_sub, cl_unit (unit u m)] using (n.cons k).nonneg (p.convex.isDivisor.sub (.of_unit (unit u m)))
    fun p => sub_nonneg.2 ((s.le_sup' (· p) m).trans_eq (e p).symm)

theorem abs_dot_le (a : Dominates H u) (b : Dominates K v) : |dot x u v| ≤ dot x H K := by
  have := dot_nonneg n (H := H + u) (K := K + v) a.1 b.1
  have := dot_nonneg n (H := H + u) (K := K - v) a.1 b.2
  have := dot_nonneg n (H := H - u) (K := K + v) a.2 b.1
  have := dot_nonneg n (H := H - u) (K := K - v) a.2 b.2
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at *
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Hodge.index (h : Hodge P) (m : IsConvex M) : IsDivisor u → dot x M M * dot x u u ≤ dot x M u ^ 2 := fun ⟨H, dom⟩ => by
  have key (t : ℝ) (p : 0 < t) : dot x (M + t • H) (M + t • H) * dot x u u ≤ dot x (M + t • H) u ^ 2 := by
    have := h (H := M + t • H) (K := M + t • H + t • u) n (m.add (dom.convex.const_mul p.le))
      ((m.add (dom.1.const_mul p.le)).congr fun _ => by simp; ring)
    generalize M + t • H = N at this
    simp only [← dot_apply] at this
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm u N] at this
    exact le_of_mul_le_mul_left (by linarith) (pow_pos p 2)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at key
  exact le_of_tendsto_of_tendsto (b := 𝓝[>] 0) ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key)

theorem Hodge.primitive (h : Hodge P) (dom : Dominates M D) (pos : 0 < dot x M M) (a : IsDivisor u) (e : dot x M u = 0) :
    dot x D u ^ 2 ≤ 2 * dot x M M * -dot x u u := by
  have := discrim_le_zero (a := 2 * dot x M M) (b := -2 * dot x D u) (c := -dot x u u) fun t => by
    have l := h.index n dom.convex (u := u + t • D) (a.add (IsDivisor.const_mul ⟨M, dom⟩ t))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm u D, e, zero_add, mul_pow] at l
    grw [← sq_abs (dot x M D), abs_dot_le n dom.convex.dominates dom, sq (dot x M M), mul_left_comm (t ^ 2)] at l
    nlinarith [le_of_mul_le_mul_left l pos, mul_le_mul_of_nonneg_left (abs_le.1 (abs_dot_le n dom dom)).1 (sq_nonneg t)]
  rw [discrim] at this
  linarith

theorem Hodge.proportional (h : Hodge P) (fibre : IsConvex z) (square : dot x z z = 0) (pos : 0 < dot x M M) (hD : Dominates M D) (hV : Dominates W V) :
    (dot x M z * dot x D V - dot x M V * dot x D z) ^ 2 ≤ 8 * dot x M M * dot x M z * dot x M W * dot x W z := by
  have m := hD.convex
  have key {K} (k : IsConvex K) (le : dot x M K ≤ 2 * dot x M W) :
      (dot x M z * dot x D K - dot x M K * dot x D z) ^ 2 ≤ 8 * dot x M M * dot x M z * dot x M W * dot x K z := by
    have l := h.primitive n hD pos (u := dot x M z • K - dot x M K • z) ((k.isDivisor.const_mul _).sub (fibre.isDivisor.const_mul _)) (by simp [mul_comm])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm z K, square] at l
    linarith [mul_le_mul_of_nonneg_left le (mul_nonneg (mul_nonneg pos.le (dot_nonneg n m fibre)) (dot_nonneg n k fibre)),
      mul_nonneg pos.le (mul_nonneg (sq_nonneg (dot x M z)) (dot_nonneg n k k))]
  have b := abs_le.1 (abs_dot_le n m.dominates hV)
  have p := key (K := W + V) hV.1 (by rw [map_add]; linarith)
  have q := key (K := W - V) hV.2 (by rw [map_sub]; linarith)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at p q
  linarith [sq_nonneg (dot x M z * dot x D W - dot x M W * dot x D z)]

theorem Hodge.apart (h : Hodge P) (fibre : IsConvex z) (square : dot x z z = 0) (pos : 0 < dot x M M) (hD : Dominates M D) (hV : Dominates W V)
    (apart : ∀ p, D p = 0 ∨ V p = 0) : (dot x M V * dot x D z) ^ 2 ≤ 8 * dot x M M * dot x M z * dot x M W * dot x W z := by
  have : dot x D V = 0 := by simp [dot_apply, ← mul_assoc, cl_mul_cl ⟨M, hD⟩ ⟨W, hV⟩ apart]
  simpa [this] using h.proportional n fibre square pos hD hV

end FormsAsCovers.Infinity.Phase
