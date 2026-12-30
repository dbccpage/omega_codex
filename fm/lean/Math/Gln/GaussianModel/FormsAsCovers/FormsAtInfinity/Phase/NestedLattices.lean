import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PairFibres
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.NestedLattices

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Chain FormsAsCovers.Graph FormsAsCovers.Tube NumberField

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem same_determinant (p : Pair n) {v} (leg : 0 < p.chain.zFin v) {h : linearGL n} {h' : linearGL (base n)} {g u g' u'}
    (s : Stays (view p.chain h)) (s' : Stays (view p.det h')) (m : reframe (join g u) ∈ linearGL n) (m' : reframe (join g' u') ∈ linearGL (base n))
    (t : Stays ((join g u)⁻¹ • view p.chain h)) (t' : Stays ((join g' u')⁻¹ • view p.det h')) (l : 1 ≤ |g.1.det|) (l' : 1 ≤ |g'.1.det|)
    (near : |g.1.det| < 2 * |g'.1.det|) (near' : |g'.1.det| < 2 * |g.1.det|) :
    ∃ M M', g.1 = (toInt (coords n).vec M).map Int.cast ∧ g'.1 = (toInt (coords (base n)).vec M').map Int.cast ∧
      Associated (M := 𝓞 (Fld n)) M.det M'.det := by
  obtain ⟨a, b, e, prime, val⟩ := exists_uniformiser v
  have pos : 0 < p.chain.fieldAnomaly b := (mul_pos leg (step_pos' v)).trans_eq (fieldAnomaly_uniformiser val p.fixed (sharp_of_zFin leg)).symm
  obtain ⟨M, j, eq, det, index⟩ := s.exists_index p.fixed h.2 m t l e prime pos
  obtain ⟨M', j', eq', det', index' : _ = |(Algebra.norm ℤ a : ℝ)| ^ j'⟩ :=
    Stays.exists_index (n := base n) (a := a) (b := b) s' p.det_fixed h'.2 m' t' l' e prime (pos.trans_eq (p.first b).symm)
  have two : 2 ≤ |(Algebra.norm ℤ a : ℝ)| := by
    have x : Ideal.absNorm (.span {a}) ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 (by simpa using prime.ne_zero)
    have y : Ideal.absNorm (.span {a}) ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 (mt Ideal.span_singleton_eq_top.1 prime.2.1)
    rw [Ideal.absNorm_span_singleton] at x y
    exact_mod_cast (show 2 ≤ |Algebra.norm ℤ a| by grind)
  rw [index, index'] at near near'
  have le {i j : ℕ} (l : |(Algebra.norm ℤ a : ℝ)| ^ i < 2 * |(Algebra.norm ℤ a : ℝ)| ^ j) : i ≤ j :=
    Nat.lt_succ_iff.1 <| (pow_lt_pow_iff_right₀ (one_lt_two.trans_le two)).1 <| l.trans_le (by rw [pow_succ']; gcongr)
  obtain rfl := (le near).antisymm (le near')
  exact ⟨M, M', eq, eq', det.trans det'.symm⟩

end FormsAsCovers.Infinity.Phase
