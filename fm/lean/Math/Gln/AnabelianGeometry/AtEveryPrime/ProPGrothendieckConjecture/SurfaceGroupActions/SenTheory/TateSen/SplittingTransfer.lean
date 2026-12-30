import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.SplittingTransfer
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}
variable (ku : KummerTowerGroupAtEveryPrime) (hp : 2 ≤ p)
include ku hp

theorem tau_mem_Om_atEveryPrime (m : ℕ) : c.τ m ∈ c.UnramifiedElements := fun V hV s hs e => by
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
  have km := ((ku p X hp c).1 s (mem_chartGroup_iff_fixes_coord.2 a)).1 m
  have t := tau_add_pow_prime_pow_eq_tau c 0 m
  rw [zero_add] at t
  have q0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  have mem : c.τ m ∈ V := by
    rw [← V.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le q0, ← map_pow, t, V.valuation_le_one_iff]; exact hV.2.1
  have n0 : X.ev V (c.τ m) ≠ 0 := fun z => hV.2.2.2 (by rw [← t, place_ev_pow hV.1 mem, z, zero_pow q0]; rfl)
  have := ev_smul_apply_of_fixes_c hV.1 b mem
  rw [e, km, ← map_pow, place_ev_c_mul hV.1 _ mem, mul_eq_right₀ n0] at this
  rw [km, ← map_pow, this, map_one, one_mul]

theorem inv_mul_mem_of_kappa_eq_of_chi_eq_atEveryPrime {s t : X.Au} (hs : s ∈ c.G) (ht : t ∈ c.G) (a : c.κ s = c.κ t) (b : X.χ s = X.χ t) : s⁻¹ * t ∈ c.H := by
  have m := mul_mem (inv_mem hs) ht
  have := ((ku p X hp c).1 s hs).2.2.2 _ m
  rw [mul_inv_cancel_left, a, left_eq_add, Units.mul_right_eq_zero] at this
  exact ((ku p X hp c).1 _ m).2.1.2 ⟨this, by simp [b]⟩

theorem conj_mem_iff_mem_of_mem_group_atEveryPrime {g : X.Au} (hg : g ∈ c.G) (s : X.Au) : g * s * g⁻¹ ∈ c.H ↔ s ∈ c.H := by
  have k : ∀ g ∈ c.G, ∀ s ∈ c.H, g * s * g⁻¹ ∈ c.H := fun g hg s hs => by
    obtain ⟨a, b⟩ := ((ku p X hp c).1 s (h_le_g hs)).2.1.1 hs
    simpa [mul_assoc] using inv_mul_mem_of_kappa_eq_of_chi_eq_atEveryPrime ku hp (inv_mem hg) (mul_mem (h_le_g hs) (inv_mem hg)) (by rw [((ku p X hp c).1 s (h_le_g hs)).2.2.2 _ (inv_mem hg), a, b]; simp) (by simp [b])
  exact ⟨fun m => by simpa [mul_assoc] using k _ (inv_mem hg) _ m, k g hg s⟩

theorem smul_eq_self_of_smul_sub_fixed_atEveryPrime {s : X.Au} (hs : s ∈ c.G) (y : X.Ω) (h : s • (s • y - y) = s • y - y) : s • y = y := by
  obtain ⟨T, hT, st, -⟩ := ((ku p X hp c).2.1 {y} (Set.finite_singleton _)).1
  have : ∀ n : ℕ, y + n * (s • y - y) ∈ T := fun n => by
    induction n with
    | zero => simpa using hT rfl
    | succ n ih =>
      convert st.2 s hs _ ih using 1
      rw [map_add, map_mul, map_natCast, show s (s • y - y) = _ from h, show s y = s • y from rfl]; push_cast; ring
  by_contra n
  exact st.1.not_infinite (Set.infinite_of_injective_forall_mem (fun a b e => Nat.cast_injective (R := X.Ω) (mul_right_cancel₀ (sub_ne_zero.2 n) (add_left_cancel e))) this)

theorem completedRing_splitting_atEveryPrime {S : Set X.Ω} (hS : S ⊆ c.UnramifiedElements) (st : c.IsFiniteStableSet S) {n : ℕ} {a b : Fin n → X.Ω} (ha : ∀ i, c.Bd (a i) √p ∧ c.Bd (b i) 1)
    (id : ∀ s ∈ c.H, (s ∈ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 1) ∧ (s ∉ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 0)) {L K K' : Subgroup X.Au} (l1 : c.GeometricTowerGroup ≤ L) (l2 : L ≤ c.H)
    (lc : ∀ g ∈ c.G, ∀ s, g * s * g⁻¹ ∈ L ↔ s ∈ L) (k1 : L ⊓ X.PointwiseFixingSubgroup S ≤ K) (k2 : K ≤ K') (k3 : K ≤ c.G) (k4 : ∀ s ∈ K', ∃ g ∈ K, g⁻¹ * s ∈ L) {t : X.Au} (ht : t ∈ c.G)
    (fx : ∀ s, s ∈ K ∨ s = t → ∀ i, s • a i = a i ∧ s • b i = b i) (h : KernelImageSplittingBound c.Bd t (FixedElements₂ K' Set.univ) (p * √p)) : KernelImageSplittingBound c.Bd t (FixedElements₂ K c.Rb) (p ^ 2) := by
  refine ⟨fun f hf M hM => ?_, fun y _ => smul_eq_self_of_smul_sub_fixed_atEveryPrime ku hp ht y⟩
  have : Finite (L ⧸ (X.PointwiseFixingSubgroup S).subgroupOf L) := st_fin st L.subtype fun s => h_le_g (l2 s.2)
  have bz : ∀ {g N}, c.Bd g N → c.Bd 0 N := fun h => sub_self (G := X.Ω) _ ▸ chart_Bd_sub h h
  have e := eq_sum_mul_trc_of_dual_pair (H := L) (fun s hs => id s (l2 hs)) fun s hs => hf.2 s (k1 hs)
  have fk : ∀ i, ∀ s ∈ K, s • (a i * f) = a i * f := fun i s hs => by rw [smul_mul', (fx s (.inl hs) i).1, hf.2 s hs]
  choose u hu y hy h1 h2 h3 h4 using fun i => h.1 (trc L (X.PointwiseFixingSubgroup S) (a i * f)) ⟨trivial, fun s hs => by
      obtain ⟨g, hg, m⟩ := k4 s hs
      rw [← mul_inv_cancel_left g s, mul_smul, smul_trc_eq_of_mem (fun s hs => fk i s (k1 hs)) m, smul_trc_eq_of_conj_iff (fun s hs => fk i s (k1 hs)) (lc g (k3 hg)) (st_conj st (k3 hg)) (fk i g hg)]⟩ _
    (trc_induction (P := (c.Bd · (√p * M))) (bz (chart_Bd_mul (ha i).1 hM)) (fun _ _ => chart_Bd_add) fun s hs => Bd_apply_of_mem_G (h_le_g (l2 hs)) (chart_Bd_mul (ha i).1 hM))
  have key : ∀ v : Fin n → X.Ω, (∀ i, v i ∈ FixedElements₂ K' Set.univ) → (∀ i, c.Bd (v i) (p * √p * (√p * M))) → ∑ i, b i * v i ∈ FixedElements₂ K c.Rb ∧ c.Bd (∑ i, b i * v i) (p ^ 2 * M) := fun v v1 v2 => by
    have B : c.Bd (∑ i, b i * v i) (p ^ 2 * M) := Finset.sum_induction _ (c.Bd · _) (fun _ _ => chart_Bd_add) (bz (chart_Bd_mul (chart_Bd_zero (by positivity)) hM)) fun i _ => by
      convert chart_Bd_mul (ha i).2 (v2 i) using 1
      linear_combination -(p * M) * Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
    have F : ∀ s ∈ K, s • ∑ i, b i * v i = ∑ i, b i * v i := fun s hs => by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_mul', (fx s (.inl hs) i).2, (v1 i).2 s (k2 hs)]
    exact ⟨⟨⟨mem_chart_subfield_of_fixed (tau_mem_Om_atEveryPrime ku hp) hS fun s hs => F s (k1 ⟨l1 hs.1, hs.2⟩), _, B⟩, F⟩, B⟩
  refine ⟨_, (key u hu h3).1, _, (key y hy h4).1, ?_, ?_, (key u hu h3).2, (key y hy h4).2⟩
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_mul', (fx t (.inr rfl) i).2, h1]
  · rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact e.trans (Finset.sum_congr rfl fun i _ => by rw [smul_mul', (fx t (.inr rfl) i).2, h2]; ring)

end

end ProPGrothendieck.SenTheoryCharts
