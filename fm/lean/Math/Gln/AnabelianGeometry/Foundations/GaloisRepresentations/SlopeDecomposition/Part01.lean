import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.RamifiedWittVectors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
open HE HR DworkTheory DworkTheory.DworkRamifiedWittVectors
private theorem cyc {p : ℕ} [Fact p.Prime] (j : HR.Qb →+* PadicAlgCl p) {a : HR.Qb} (h : Cyc a) : ‖j a‖ ≤ 1 := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, h⟩ := hx
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega : n ≠ 0), ← norm_pow, ← map_pow, h]; simp
  | zero => simp
  | one => simp
  | add x y _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | neg x _ a => simpa using a
  | mul x y _ _ a b => rw [map_mul, norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
private theorem rng {p : ℕ} [Fact p.Prime] (j : HR.Qb →+* PadicAlgCl p) {E : ℤ[X]} (hE : Eis p E) {R : Type} [CommRing R] (em : RamifiedWittVector₂ p E R →+* PadicAlgCl p) :
    ∃ u : HR.Qbˣ, j u = em (la p E R) := by
  have h : aeval (em (la p E R)) E = 0 := by
    have := aeval_algHom_apply em.toIntAlgHom (la p E R) E
    rw [aeval_ramifiedRoot_eq_zero, map_zero] at this
    exact this
  have : em (la p E R) ∈ ((E.map (Int.castRingHom HR.Qb)).map j).roots := by
    rw [mem_roots ((hE.1.map _).map _).ne_zero, Polynomial.map_map, IsRoot, eval_map, ← h, aeval_def]
    congr 1; exact RingHom.ext_int _ _
  rw [(IsAlgClosed.splits _).roots_map, Multiset.mem_map] at this
  obtain ⟨u, -, hu⟩ := this
  refine ⟨Units.mk0 u fun e => hE.2.2.notMem ?_, hu⟩
  rw [← hu, e, map_zero, ← coeff_zero_eq_aeval_zero', eq_intCast, Int.cast_eq_zero] at h
  exact h ▸ zero_mem _
theorem j7_holds : J7 := by
  intro d2 d3 d4 ka K _ _ _ C hp S j e b h hOk he hR
  obtain ⟨N, a, ga, g, h1, h2⟩ := d2 ka K C S e hOk he j h hR
  have p1 : ‖(C.p : PadicAlgCl C.p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[C.p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have hB : ∀ i, ∃ B : ℕ, ‖j (ga i)‖ * ‖(C.p : PadicAlgCl C.p)‖ ^ B ≤ 1 := fun i => by
    have : 0 < ‖j (ga i)‖ := norm_pos_iff.2 (by simp)
    obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one (inv_pos.2 this) p1
    exact ⟨B, by rw [mul_comm, ← le_mul_inv_iff₀ this, one_mul]; exact hB.le⟩
  choose B hB using hB
  choose c1 E em Φ c2 c3 c4 using h1
  choose S' E' em' M d s U s1 s2 s3 s4 using fun i => d3 ka K C S e hOk he (E i) (em i) (Φ i) (g i) (b + B i) (c2 i) (c3 i) (c4 i)
  choose R r1 r2 using fun i k => d4 ka K C (S' i) e ⟨hOk.1, hOk.2.1, hOk.2.2.1, hOk.2.2.2.1, s2 i, fun V hV => hOk.2.2.2.2.2.1 V fun h => hV (s1 i h), hOk.2.2.2.2.2.2⟩
    he (E' i) (em' i) _ (U i k) (s3 i)
  choose u hu using fun i => rng j (s3 i).1 (em' i)
  let T : ValuationSubringSet K := S ∪ ⋃ i, S' i
  have hT : ∀ i, S' i ⊆ T := fun i => (Set.subset_iUnion S' i).trans Set.subset_union_right
  let R' : (i : Fin N) × Fin (M i) → Sys C C.p T := fun x => { R x.1 x.2 with unr := fun s a b => (R x.1 x.2).unr s a fun c => b (hT _ c) }
  let q := (Fintype.equivFin ((i : Fin N) × Fin (M i))).symm
  refine ⟨T, _, fun x => R' (q x), fun x => a (q x).1, fun x => ga (q x).1 * u (q x).1 ^ s (q x).1 (q x).2, Set.subset_union_left,
    hOk.2.2.2.2.1.union (Set.finite_iUnion s2), fun x => ⟨r1 _ _, c1 _⟩, fun n hn hen z hz => ?_⟩
  have m : ∀ S'' ⊆ T, z ∈ RationalChartPoints C S'' n := fun _ c => ⟨hz.1.imp fun _ x => ⟨x.1, fun y => x.2 (c y)⟩, hz.2⟩
  rw [h2 n hn hen z (m _ Set.subset_union_left), q.sum_comp fun x => j (a x.1 * ((ga x.1 * u x.1 ^ s x.1 x.2 : HR.Qbˣ) : HR.Qb) ^ (n / e)) * (R' x).tr n z,
    Fintype.sum_sigma, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  choose t t1 t2 using fun k => r2 i k n hn hen z (m _ (hT i))
  have := s4 i n hn hen z (m _ (hT i)) t t1
  rw [Finset.sum_congr rfl (g := fun k => j (a i * (ga i : HR.Qb) ^ (n / e)) * (em' i (AdjoinRoot.root _) ^ (s i k * (n / e)) * em' i (t k))) fun k _ => by
    rw [← t2, ← hu, show (R' ⟨i, k⟩).tr n z = (R i k).tr n z from rfl]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow, pow_mul]; ring, ← Finset.mul_sum, ← mul_sub, norm_mul, map_mul, norm_mul, map_pow, norm_pow]
  refine (mul_le_mul (mul_le_of_le_one_left (by positivity) (cyc j (c1 i))) this (norm_nonneg _) (by positivity)).trans ?_
  rw [add_mul, pow_add, mul_left_comm]
  refine mul_le_of_le_one_right (by positivity) (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) p1.le
    (Nat.mul_le_mul_left (B i) (Nat.div_le_self n e))) (by positivity)) ?_)
  rw [pow_mul, ← mul_pow]
  exact pow_le_one₀ (by positivity) (hB i)
end PadicSections.G.FunctionFieldLanglands
