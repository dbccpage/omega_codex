import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Matrix

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem zd_cl (N c : ProfiniteIntegerRing₂) : IsClosed {a : ProfiniteIntegerRing₂ | N ∣ a - c} := by
  convert ((isCompact_range (f := fun a : ProfiniteIntegerRing₂ => N * a) (by fun_prop)).isClosed).preimage
    (f := fun a => a - c) (by fun_prop) using 1
  ext a; exact exists_congr fun _ => eq_comm

theorem zd_of_lib (_L : BaseFacts) : ProfiniteRingProperties := by
  have d : DenseRange (Int.cast : ℤ → ProfiniteIntegerRing₂) := denseRange_intCast_profinite
  refine ⟨d, fun N hN => ?_⟩
  have N0 : (N : ℤ) ≠ 0 := by omega
  have ap : ∀ a : ProfiniteIntegerRing₂, a ∈ ⋃ n ∈ Set.Ico (0 : ℤ) N, {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a - n} := fun a =>
    d.induction_on a ((Set.finite_Ico _ _).isClosed_biUnion fun n _ => zd_cl _ _) fun n =>
      Set.mem_biUnion (x := n % N) ⟨Int.emod_nonneg _ N0, Int.emod_lt_of_pos _ (by omega)⟩
        ⟨(n / N : ℤ), by rw [Int.emod_def]; push_cast; ring⟩
  simp only [Set.mem_iUnion] at ap
  refine ⟨fun a h => funext fun p => (mul_eq_zero.1 (congrFun h p)).resolve_left
    (Nat.cast_ne_zero.2 hN.ne'), ⟨by simpa using zd_cl N 0, isClosed_compl_iff.1 ?_⟩,
    fun n => ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ⟨c, by simp [h]⟩⟩,
    fun a => (ap a).imp fun _ h => h.2, ?_⟩
  · convert ((Set.finite_Ico (0 : ℤ) N).subset (Set.sep_subset _ fun n : ℤ =>
      ¬ (N : ProfiniteIntegerRing₂) ∣ n)).isClosed_biUnion fun n _ => zd_cl N n using 1
    ext a
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, h1, h2⟩ := ap a
      exact ⟨n, ⟨h1, fun e => h (by simpa using dvd_add h2 e)⟩, h2⟩
    · rintro ⟨n, h1, h2⟩ e
      exact h1.2 (by simpa using dvd_sub e h2)
  · rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    rintro p k hp ⟨b, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [← Int.natCast_dvd]
    push_cast
    refine (PadicInt.pow_p_dvd_int_iff k n).1 ⟨b * c ⟨p, hp⟩, ?_⟩
    have e : (n : ℤ_[p]) = ((p ^ k * b : ℕ) : ℤ_[p]) * c ⟨p, hp⟩ := congrFun h ⟨p, hp⟩
    simpa [mul_assoc] using e
  · rintro ⟨k, rfl⟩ a h
    convert dvd_sub (dvd_mul_right _ a) (h.mul_left k) using 1
    push_cast; ring

theorem zn_of_lib (_L : BaseFacts) : ProfiniteRingFact := by
  intro U hU
  obtain ⟨N, h⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace
    (V := fun N : ℕ+ => {a : ProfiniteIntegerRing₂ | ((N : ℕ) : ProfiniteIntegerRing₂) ∣ a - 0}) (fun M N => ⟨M * N,
      fun a h => dvd_trans (by simp) h, fun a h => dvd_trans (by simp) h⟩)
    (fun N => zd_cl _ _) (U := U) (fun a ha => by
      have : a = 0 := funext fun p => PadicInt.ext_of_toZModPow.1 fun n => by
        obtain ⟨c, hc⟩ := Set.mem_iInter.1 ha ⟨p.1 ^ n, pow_pos p.2.pos n⟩
        have : a p = ((p.1 ^ n : ℕ) : ℤ_[p]) * c p := by simpa using congrFun hc p
        rw [this, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
        exact (map_zero _).symm
      rwa [this])
  exact ⟨N, N.2, fun a => h ⟨a, sub_zero _⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.R
