import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SkewSaturation.CoordinateMembership
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.FiniteRepresentatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br DLe)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R : ℕ}
  {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin 2 → Finset (Fin h → ℤ_[p])}

theorem sa_xy_split (hr : ∀ i, 0 < r i) {g : PS 1 CC} (hg : IsRestricted r g) (h0 : constantCoeff g = 0) :
    ∃ a b : PS 1 CC, IsRestricted r a ∧ IsRestricted r b ∧ g = X 0 * a + X 1 * b := by
  classical
  obtain ⟨g1, hg1⟩ : ∃ g1 : PS 1 CC, ∀ I, coeff I g1 = if I 0 = 0 then coeff I g else 0 :=
    ⟨fun I => if I 0 = 0 then coeff I g else 0, fun _ => rfl⟩
  obtain ⟨K, -, hK⟩ := Le_of_restr hg
  have h1 : IsRestricted r g1 := (LeafAlmostInvariantDescent.R2.r2_Le_of_le (fun i => (hr i).le) zero_le_one hK fun I => by
    rw [hg1]; split_ifs <;> simp).1
  have h2 : IsRestricted r (g - g1) := by
    rw [sub_eq_add_neg]; exact isRestricted.add r hg (isRestricted.neg r h1)
  obtain ⟨a, ha⟩ : (X 0 : PS 1 CC) ∣ g - g1 := X_dvd_iff.2 fun I hI => by rw [map_sub, hg1, if_pos hI, sub_self]
  obtain ⟨b, hb⟩ : (X 1 : PS 1 CC) ∣ g1 := X_dvd_iff.2 fun I hI => by
    rw [hg1]
    split_ifs with hI0
    · have : I = 0 := by
        ext i; fin_cases i
        · exact hI0
        · exact hI
      rw [this, coeff_zero_eq_constantCoeff_apply, h0]
    · rfl
  exact ⟨a, b, isRestricted_of_X_mul hr 0 (ha ▸ h2), isRestricted_of_X_mul hr 1 (hb ▸ h1), by rw [← ha, ← hb]; ring⟩

def sa_M (S : thickLeafComponentSetting io β r Ξ) : Submodule (sa_O S) (PS 1 CC) := Submodule.span (sa_O S) {X 0, X 1}
def bracketAugmentationIdeal (S : thickLeafComponentSetting io β r Ξ) (δ : Fin R → Fin h → ℤ_[p]) : Submodule (sa_O S) (PS 1 CC) :=
  Submodule.span (sa_O S) (Set.range fun k => br β (δ k) - 1)

theorem sa_smul {S : thickLeafComponentSetting io β r Ξ} (N : Submodule (sa_O S) (PS 1 CC)) {f x : PS 1 CC} (hf : f ∈ sa_O S)
    (hx : x ∈ N) : f * x ∈ N := N.smul_mem ⟨f, hf⟩ hx

theorem sa_M_iff (S : thickLeafComponentSetting io β r Ξ) {f : PS 1 CC} :
    f ∈ sa_M S ↔ ∃ a ∈ sa_O S, ∃ b ∈ sa_O S, f = X 0 * a + X 1 * b := by
  rw [sa_M, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, a.2, b, b.2, by rw [mul_comm, mul_comm (X 1)]; rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, by rw [mul_comm, mul_comm (X 1)]; rfl⟩

theorem mem_M_of_isRestricted_of_constantCoeff_eq_zero (S : thickLeafComponentSetting io β r Ξ) {g : PS 1 CC} (hg : IsRestricted r g) (h0 : constantCoeff g = 0) :
    g ∈ sa_M S := by
  obtain ⟨a, b, ha, hb, e⟩ := sa_xy_split S.pos hg h0
  exact (sa_M_iff S).2 ⟨a, mem_O_of_isRestricted S ha, b, mem_O_of_isRestricted S hb, e⟩

theorem isRestricted_sub_C {g : PS 1 CC} (hg : IsRestricted r g) (c : CC) : IsRestricted r (g - C c) := by
  rw [sub_eq_add_neg]; exact isRestricted.add r hg (isRestricted.neg r (isRestricted_C r c))

theorem sa_small_M (S : thickLeafComponentSetting io β r Ξ) {a : Fin h → ℤ_[p]} (ha : ∀ i, r i * ‖β i a‖ < expConvergenceRadius p) :
    br β a - 1 ∈ sa_M S :=
  mem_M_of_isRestricted_of_constantCoeff_eq_zero S (by simpa [br] using isRestricted_sub_C (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) ha).1 1)
    (by simp [br, constantCoeff_expSeries₃])

theorem exists_norm_prime_pow_smul_lt_expConvergenceRadius (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) :
    ∃ k : ℕ, ∀ i a, r i * ‖β i ((p : ℤ_[p]) ^ k • a)‖ < expConvergenceRadius p := by
  obtain ⟨B, -, hB⟩ := exists_norm_linearForm_le S.hio S.lin
  refine DiscClassDeformation.ComponentNorms.exists_p_pow_norm_lt_expConvergenceRadius ⟨?_, Set_add S, ⟨B, hB⟩, hG⟩
  rw [extendsPadicNorm_of_thickLeaf S p, padicNorm.padicNorm_p (Fact.out : p.Prime).one_lt]; simp

theorem br_nsmul_eq_pow (S : thickLeafComponentSetting io β r Ξ) (a : Fin h → ℤ_[p]) (n : ℕ) : (br β (n • a) : PS 1 CC) = br β a ^ n := by
  induction n with
  | zero => simpa using character_zero₂ (Set_add S)
  | succ n ih => rw [succ_nsmul, character_add₂ (Set_add S), ih, pow_succ]

section
variable (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (hli : LinearIndependent CC β) {δ : Fin R → Fin h → ℤ_[p]}
  (hδ : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p], a = ∑ k, c k • δ k)
include hli hδ

theorem sa_M_le : sa_M S ≤ bracketAugmentationIdeal S δ := by
  have : ∀ j, (X j : PS 1 CC) ∈ bracketAugmentationIdeal S δ := fun j => by
    obtain ⟨u, hu, e⟩ := sa_X_mem_span S.hio S.lin S.pos hli δ hδ j
    rw [e]
    exact Submodule.sum_mem _ fun k _ => sa_smul _ (hu k) (Submodule.subset_span ⟨k, rfl⟩)
  rw [sa_M, Submodule.span_le]
  rintro x (rfl | rfl) <;> exact this _

include hG
theorem br_sub_one_mem_bracketAugmentationIdeal (a : Fin h → ℤ_[p]) : br β a - 1 ∈ bracketAugmentationIdeal S δ := by
  let J : AddSubmonoid (Fin h → ℤ_[p]) :=
    { carrier := {a | br β a - 1 ∈ bracketAugmentationIdeal S δ}
      zero_mem' := by
        show br β 0 - 1 ∈ bracketAugmentationIdeal S δ
        rw [character_zero₂ (Set_add S), sub_self]; exact zero_mem _
      add_mem' := fun {a b} ha hb => by
        show br β (a + b) - 1 ∈ bracketAugmentationIdeal S δ
        have e : (br β (a + b) - 1 : PS 1 CC) = br β a * (br β b - 1) + (br β a - 1) := by
          rw [character_add₂ (Set_add S)]; ring
        rw [e]; exact add_mem (sa_smul _ (br_mem_O S a) hb) ha }
  obtain ⟨c, rfl⟩ := hδ a
  obtain ⟨K, hK⟩ := exists_norm_prime_pow_smul_lt_expConvergenceRadius S hG
  refine J.sum_mem fun k _ => ?_
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec K (c k))
  have e : c k • δ k = (PadicInt.appr (c k) K) • δ k + (p : ℤ_[p]) ^ K • z • δ k := by
    rw [smul_smul, mul_comm, hz, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← add_smul, add_sub_cancel]
  rw [e]
  exact J.add_mem (J.nsmul_mem (Submodule.subset_span ⟨k, rfl⟩) _)
    (sa_M_le S hli hδ (sa_small_M S fun i => hK i _))

theorem sa_max {f : PS 1 CC} (hf : f ∈ sa_O S) : f - C (constantCoeff f) ∈ bracketAugmentationIdeal S δ := by
  obtain ⟨K, T, g, -, rfl, hg⟩ := hf
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : br β a * g a - C (constantCoeff (br β a * g a)) =
      br β a * (g a - C (constantCoeff (g a))) + C (constantCoeff (g a)) * (br β a - 1) := by
    rw [map_mul, br, constantCoeff_expSeries₃, one_mul]; ring
  rw [e]
  exact add_mem (sa_smul _ (br_mem_O S a) (sa_M_le S hli hδ (mem_M_of_isRestricted_of_constantCoeff_eq_zero S (isRestricted_sub_C (hg a ha).1 _) (by simp))))
    (sa_smul _ (sa_C S _) (br_sub_one_mem_bracketAugmentationIdeal S hG hli hδ a))

omit hG hli hδ in
theorem sa_mul_I {x f : PS 1 CC} (hx : ∀ k, x * (br β (δ k) - 1) ∈ sa_M S) (hf : f ∈ bracketAugmentationIdeal S δ) :
    x * f ∈ sa_M S := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (hx k)

theorem sa_mem_M {c : PS 1 CC} (hc : c ∈ sa_O S) (h0 : constantCoeff c = 0)
    (hx : ∀ k, c * (br β (δ k) - 1) ∈ sa_M S) : c ∈ sa_M S := by
  classical
  obtain ⟨K, hK⟩ := exists_norm_prime_pow_smul_lt_expConvergenceRadius S hG
  have hO : ∀ k, ∑ j ∈ Finset.range (p ^ K), (br β (δ k) : PS 1 CC) ^ j ∈ sa_O S := fun k =>
    (sa_O S).sum_mem fun j _ => (sa_O S).pow_mem (br_mem_O S _) j
  obtain ⟨N, hN⟩ : ∃ N : PS 1 CC, N = ∏ k, ∑ j ∈ Finset.range (p ^ K), (br β (δ k) : PS 1 CC) ^ j := ⟨_, rfl⟩
  have hNO : N ∈ sa_O S := hN ▸ (sa_O S).prod_mem fun k _ => hO k
  have hN0 : constantCoeff N ≠ 0 := by
    rw [hN, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    simp [br, constantCoeff_expSeries₃, (Fact.out : p.Prime).ne_zero]
  have hNk : ∀ k, N * (br β (δ k) - 1) ∈ sa_M S := fun k => by
    rw [hN, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_assoc, geom_sum_mul, ← br_nsmul_eq_pow S,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    exact sa_smul _ ((sa_O S).prod_mem fun k _ => hO k) (sa_small_M S fun i => hK i _)
  have h1 := sa_mul_I S hx (sa_max S hG hli hδ hNO)
  have h2 := sa_mul_I S hNk (sa_max S hG hli hδ hc)
  have e : c = C (constantCoeff N)⁻¹ * (N * (c - C (constantCoeff c)) - c * (N - C (constantCoeff N))) := by
    have : (C (constantCoeff N)⁻¹ : PS 1 CC) * C (constantCoeff N) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hN0, map_one]
    rw [h0, map_zero]; linear_combination (-c) * this
  rw [e]
  exact sa_smul _ (sa_C S _) (sub_mem h2 h1)
end

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
