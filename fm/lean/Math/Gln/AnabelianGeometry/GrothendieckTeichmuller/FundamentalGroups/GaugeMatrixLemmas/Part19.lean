import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Matrix

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem int_dvd_of_profinite_dvd (N : ℕ) (n : ℤ) (h : (N : ProfiniteIntegerRing₂) ∣ (n : ProfiniteIntegerRing₂)) : (N : ℤ) ∣ n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := hk
  have h1 := congrFun hc ⟨p, hp⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (n : ℤ_[p]) = (N : ℤ_[p]) * c ⟨p, hp⟩ := h1
  have h3 : (p : ℤ_[p]) ^ k ∣ (n : ℤ_[p]) := by
    rw [h2, hd]; push_cast; exact (dvd_mul_right _ _).mul_right _
  rw [PadicInt.pow_p_dvd_int_iff] at h3
  rw [← Int.natCast_dvd]; exact_mod_cast h3

theorem isOpen_profinite_multiples (N : ℕ) (hN : 0 < N) : IsOpen {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a} := by
  have c0 : IsClosed {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a} := by
    have : {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a} = Set.range fun c : ProfiniteIntegerRing₂ => (N : ProfiniteIntegerRing₂) * c := by
      ext a; exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩
    rw [this]; exact (isCompact_range (by fun_prop)).isClosed
  have c1 : ∀ n : ℤ, IsClosed {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a - n} := fun n =>
    c0.preimage (f := fun a : ProfiniteIntegerRing₂ => a - n) (by fun_prop)
  have all : ∀ a : ProfiniteIntegerRing₂, a ∈ ⋃ n ∈ Set.Ico (0 : ℤ) N, {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a - n} := fun a => by
    refine denseRange_intCast_profinite.induction_on a ((Set.finite_Ico _ _).isClosed_biUnion fun n _ => c1 n) ?_
    intro m
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN
    refine Set.mem_biUnion (x := m % N) ⟨Int.emod_nonneg _ h0.ne', Int.emod_lt_of_pos _ h0⟩ ?_
    refine ⟨((m / N : ℤ) : ProfiniteIntegerRing₂), ?_⟩
    have : m - m % N = N * (m / N) := by rw [Int.emod_def]; ring
    exact_mod_cast congrArg (Int.cast : ℤ → ProfiniteIntegerRing₂) this
  rw [← isClosed_compl_iff]
  have : {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a}ᶜ =
      ⋃ n ∈ {n ∈ Set.Ico (0 : ℤ) N | ¬ (N : ProfiniteIntegerRing₂) ∣ (n : ProfiniteIntegerRing₂)}, {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a - n} := by
    ext a
    constructor
    · intro h
      obtain ⟨n, hn, ha⟩ := Set.mem_iUnion₂.1 (all a)
      exact Set.mem_biUnion (x := n) ⟨hn, fun c => h (by simpa using dvd_add ha c)⟩ ha
    · intro h c
      obtain ⟨n, hn, ha⟩ := Set.mem_iUnion₂.1 h
      exact hn.2 (by simpa using dvd_sub c ha)
  rw [this]
  exact ((Set.finite_Ico _ _).subset fun _ h => h.1).isClosed_biUnion fun n _ => c1 n

theorem cls_mul_eq_of_square (l : BaseFacts) {Y : Type} [TopologicalSpace Y] (F : C(unitInterval × unitInterval, Y))
    {a b c d a' b' c' d' : Y} (p : Path a a') (q : Path b b') (u : Path c c') (v : Path d d')
    (hp : ∀ s, p s = F (0, s)) (hq : ∀ s, q s = F (1, s)) (hu : ∀ s, u s = F (s, 0))
    (hv : ∀ s, v s = F (s, 1)) : cls q * cls u = cls v * cls p := by
  let Φ : p.toContinuousMap.Homotopy q.toContinuousMap :=
    ⟨F, fun s => (hp s).symm, fun s => (hq s).symm⟩
  have h := (l.ta.homotopy_holds _ _ _ _ Φ 0 1).2 _ (cls_mem ⟨ContinuousMap.id _, rfl, rfl⟩)
  rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map] at h
  rw [cls_congr u (Φ.evalAt 0) hu, cls_congr v (Φ.evalAt 1) hv]
  convert h using 2 <;> exact cls_congr _ _ fun _ => rfl

theorem ok_add_two_smul_rv {K : Type} {A : K → V} (t : K → Fin 2 → ℤ) (h : IsAdmissibleTuple A) :
    IsAdmissibleTuple fun i => A i + (2 : ℝ) • rv (t i) := by
  refine ⟨fun i c => h.1 i fun k => ?_, fun i j n => ⟨fun c => (h.2 i j n).1 fun k => ?_,
    fun c => (h.2 i j n).2 fun k => ?_⟩⟩ <;> obtain ⟨m, e⟩ := c k <;>
    simp only [rv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  · exact ⟨m - 2 * t i k, by push_cast at e ⊢; linear_combination e⟩
  · exact ⟨m - t i k + t j k, by push_cast at e ⊢; linear_combination e⟩
  · exact ⟨m - t i k - t j k, by push_cast at e ⊢; linear_combination e⟩

theorem admissible_add_smul_of_torsion {K : Type} (L : ℕ) (hL : Odd L) (x w : X K) (t : K → Fin 2 → ℤ) (hw : HasFreeRayToOrigin w)
    (hx : ∀ i, (L : ℝ) • x.1.2 i = (2 : ℝ) • rv (t i)) (r : unitInterval) :
    IsAdmissibleTuple (x.1.2 + ((1 - (r : ℝ)) / L) • w.1.2) := by
  by_cases h : (r : ℝ) = 1
  · simpa [h] using x.2
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  refine Ok_of_natCast_smul L ?_
  have := ok_add_two_smul_rv t (hw (1 - r) ⟨sub_pos.2 (lt_of_le_of_ne r.2.2 h), by linarith [r.2.1]⟩)
  convert this using 1
  funext i
  rw [← hx i, smul_add, smul_smul, mul_div_cancel₀ _ h0, add_comm]; rfl

theorem rowMul_one (v : V) : rm v 1 = v := by
  funext k; fin_cases k <;> simp [rm, vecMul, dotProduct]

end PadicSections.GrothendieckTeichmullerTheory.R
