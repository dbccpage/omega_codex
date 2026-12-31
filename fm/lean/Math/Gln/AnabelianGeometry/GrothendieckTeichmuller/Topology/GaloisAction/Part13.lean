import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private lemma circleExp_one_div_pow (N : ℕ) (hN : 0 < N) : ex (1 / (N : ℝ)) ^ N = 1 := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : (N : ℂ) * (2 * Real.pi * Complex.I * ((1 / (N : ℝ) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private lemma rootOfUnity_pow_mul_pow (N k : ℕ) (hN : 0 < N) (z : ℂ) :
    (ex (1 / (N : ℝ)) ^ k * z) ^ N = z ^ N := by
  rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, circleExp_one_div_pow N hN, one_pow, one_mul]

private lemma rootOfUnity_pow_ne_zero (N k : ℕ) (hN : 0 < N) : ex (1 / (N : ℝ)) ^ k ≠ 0 := by
  apply pow_ne_zero
  intro h
  have := circleExp_one_div_pow N hN
  rw [h, zero_pow hN.ne'] at this
  exact zero_ne_one this

private lemma rootOfUnity_pow_mul_not_mem (S : Set ℂ) (b : ℂ) (N k : ℕ) (hN : 0 < N)
    (z : Lf ({z | b + z ^ N ∈ S} \ {0})) :
    ex (1 / (N : ℝ)) ^ k * z.1 ∉ ({z | b + z ^ N ∈ S} \ {0}) := by
  intro h
  apply z.2
  refine ⟨?_, ?_⟩
  · have h1 : b + (ex (1 / (N : ℝ)) ^ k * z.1) ^ N ∈ S := h.1
    rw [rootOfUnity_pow_mul_pow N k hN] at h1
    exact h1
  · intro h0
    rw [Set.mem_singleton_iff] at h0
    apply h.2
    rw [Set.mem_singleton_iff, h0, mul_zero]

theorem galoisTopologyFact2_holds : GaloisTopologyFact2 := by
  intro S b N hS hb hN
  have hTfin : ({z | b + z ^ N ∈ S} : Set ℂ).Finite := by
    apply Set.Finite.subset
      (hS.biUnion fun s _ => (Polynomial.nthRoots N (s - b)).toFinset.finite_toSet)
    intro z hz
    simp only [Set.mem_iUnion]
    refine ⟨b + z ^ N, hz, ?_⟩
    simp [Polynomial.mem_nthRoots hN]
  let w : C(Lf {z | b + z ^ N ∈ S}, Lf S) :=
    ⟨fun z => ⟨b + z.1 ^ N, z.2⟩, (by fun_prop : Continuous fun z : Lf {z | b + z ^ N ∈ S} =>
      b + z.1 ^ N).subtype_mk (fun z => z.2)⟩
  let i : C(Lf {z | b + z ^ N ∈ S}, Lf ({z | b + z ^ N ∈ S} \ {0})) :=
    ⟨fun z => ⟨z.1, fun h => z.2 h.1⟩, continuous_subtype_val.subtype_mk
      (fun (z : Lf {z | b + z ^ N ∈ S}) (h : z.1 ∈ ({z | b + z ^ N ∈ S} \ {0})) => z.2 h.1)⟩
  let o : Lf ({z | b + z ^ N ∈ S} \ {0}) := ⟨0, fun h => h.2 (Set.mem_singleton 0)⟩
  refine ⟨{z | b + z ^ N ∈ S}, {z | b + z ^ N ∈ S} \ {0}, w, i, o, hTfin, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y.1 - b) hN
    have hy : b + z ^ N = y.1 := by rw [hz]; ring
    refine ⟨⟨z, ?_⟩, ?_⟩
    · show ¬ (b + z ^ N ∈ S)
      rw [hy]; exact y.2
    · exact Subtype.ext hy
  · intro k
    let R : C(Lf ({z | b + z ^ N ∈ S} \ {0}), Lf ({z | b + z ^ N ∈ S} \ {0})) :=
      ⟨fun z => ⟨ex (1 / (N : ℝ)) ^ k * z.1, rootOfUnity_pow_mul_not_mem S b N k hN z⟩,
        (by fun_prop : Continuous fun z : Lf ({z | b + z ^ N ∈ S} \ {0}) =>
          ex (1 / (N : ℝ)) ^ k * z.1).subtype_mk (rootOfUnity_pow_mul_not_mem S b N k hN)⟩
    exact ⟨R, ⟨hS, hN, hb, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
