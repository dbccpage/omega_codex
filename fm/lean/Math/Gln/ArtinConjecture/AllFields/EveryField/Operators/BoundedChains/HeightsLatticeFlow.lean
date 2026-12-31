import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.ContractingConjugates
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.HaarMeasure
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.BoundedChains
open _root_.ArtinAllFields.Cx Lc Filter Topology Function
open BorelIwasawa (borel₂)
open Sh.WeightEigenvalues (dst nat_pos nat_lt)
open Ch (GeneralLinearOver SubspaceFlagVertex)
variable {p N M : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [NumberField K] (X : Side p K) {C V : Set (GA K N)} {g u : GA K N}
local notation "𝔴" => part (wild p K)

variable (p N K) in
def WildIntegralSubgroup : Subgroup (GA K N) := (cong 1 K N).comap 𝔴

theorem isOpen_wildIntegralSubgroup : IsOpen (WildIntegralSubgroup p N K : Set (GA K N)) := isOpen_cong.preimage (continuous_part _)
theorem cong_nhds (ne : M ≠ 0) : (cong M K N : Set (GA K N)) ∈ 𝓝 1 := hasBasis_cong.mem_of_mem ne

theorem conj_wild (h : 𝔴 u = u) (g : GA K N) : 𝔴 (g⁻¹ * u * g) = g⁻¹ * u * g := by
  rw [← h]; clear h; exact ga_ext fun v => by by_cases v ∈ wild p K <;> simp [*]

theorem ev_conj (c : IsCompact C) (h : V ∈ 𝓝 1) : ∀ᶠ u in 𝓝 1, ∀ k ∈ C, k⁻¹ * u * k ∈ V := c.eventually_forall_of_forall_eventually fun k _ =>
  (show Continuous fun z : GA K N × GA K N => z.2⁻¹ * z.1 * z.2 by fun_prop).tendsto' (1, k) 1 (by simp) h

variable (p) in
theorem exists_nr (c : IsCompact C) (ne : M ≠ 0) : ∃ M' ≠ 0, ∀ g g' u, 𝔴 (g⁻¹ * g') ∈ C → IsWildOfLevelInFrame p M' g u → IsWildOfLevelInFrame p M g' u := by
  obtain ⟨M', n, h⟩ := hasBasis_cong.eventually_iff.1 (ev_conj c (cong_nhds ne))
  refine ⟨M', n, fun g g' u m k => ⟨k.1, ?_⟩⟩
  have := h (part_mem_cong (wild p K) k.2) _ m
  rwa [← map_inv, ← map_mul, ← map_mul, show (g⁻¹ * g')⁻¹ * (g⁻¹ * u * g) * (g⁻¹ * g') = g'⁻¹ * u * g' by group, conj_wild k.1] at this

theorem exists_rep (z : GA K N ⧸ WildIntegralSubgroup p N K) : ∃ γ, (X.emb γ : GA K N) = z := z.induction_on fun z => by
  obtain ⟨γ, h⟩ := ArtinAllFields.Bd.LatticeCount₂.exists_rat (finite_wild p K) (X.nat z) (V := (fun y => (X.nat y)⁻¹ * 𝔴 z) ⁻¹' cong 1 K N)
    ((isOpen_cong.preimage ((continuous_nat X).inv.mul_const _)).mem_nhds (by simp [X.nat_part, X.nat_nat]))
  exact ⟨γ, QuotientGroup.eq.2 (by simpa [WildIntegralSubgroup, X.nat_part, Side.emb] using h)⟩

theorem contract (e E : Fin N → (Af K)ˣ) (c : IsCompact C) (h : V ∈ 𝓝 1) : ∀ᶠ m : ℕ in atTop, ∀ g ∈ C,
    (∀ v ∈ wild p K, ∀ i j, ‖ev v (E j).1‖ ≤ ‖ev v (E i).1‖ → ((evG v g).val - 1) i j = 0) → 𝔴 (diag (e * E ^ m) * g * (diag (e * E ^ m))⁻¹) ∈ V := by
  obtain ⟨q, ne, le⟩ := hasBasis_cong.mem_iff.1 h
  have : NeZero q := ⟨ne⟩
  have bd (v i j) : BddAbove ((dst v · i j) '' C) := c.bddAbove_image
    (((ArtinSoluble.Z.K.Ad.continuous_ev v).comp (Units.continuous_val.matrix_elem i j)).sub continuous_const).norm.continuousOn
  choose B hB using bd
  have lim : ∀ᶠ m : ℕ in atTop, ∀ v ∈ wild p K, ∀ i j, ‖ev v (E i).1‖ < ‖ev v (E j).1‖ →
      (‖ev v (E i).1‖ / ‖ev v (E j).1‖) ^ m * (‖ev v (e i).1‖ / ‖ev v (e j).1‖ * B v i j) ≤ ‖((p * q : ℕ) : v.adicCompletion K)‖ := by
    simp only [(finite_wild p K).eventually_all, eventually_all]
    exact fun v _ i j l => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one ((norm_nonneg _).trans_lt l)).2 l)).mul_const _).eventually_le_const
      (by rw [zero_mul]; exact nat_pos v _)
  refine lim.mono fun m lim g mg z => le (cong_anti (dvd_mul_left q p) ((Sh.WeightEigenvalues.mem_cong_wild (dvd_mul_right p q)).2 fun v hv i j => ?_))
  have k (t g : GL (Fin N) (v.adicCompletion K)) : (t * g * t⁻¹).val - 1 = t.val * (g.val - 1) * t⁻¹.val := by simp [-Matrix.coe_units_inv, mul_sub, sub_mul]
  have d (t : Fin N → (Af K)ˣ) : (evG v (diag t)).val = .diagonal fun i => ev v (t i).val := map_diag ..
  refine le_of_eq_of_le (b := (‖ev v (E i).1‖ / ‖ev v (E j).1‖) ^ m * (‖ev v (e i).1‖ / ‖ev v (e j).1‖ * dst v g i j)) ?_ ?_
  · rw [dst, (evG v).map_mul, (evG v).map_mul, map_inv, k, ← map_inv, ← map_inv, d, d, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, ← dst]
    simp only [Pi.inv_apply, Pi.mul_apply, Pi.pow_apply, map_units_inv, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_inv, norm_mul, norm_pow]
    ring
  obtain l | l := le_or_gt ‖ev v (E j).1‖ ‖ev v (E i).1‖
  · rw [dst, z v hv i j l, norm_zero, mul_zero, mul_zero]; exact norm_nonneg _
  · exact le_trans (by gcongr; exact hB v i j ⟨g, mg, rfl⟩) (lim v hv i j l)

variable (p) in
structure IsGeo (P : Subgroup (GA K N)) (rep : GA K N ⧸ WildIntegralSubgroup p N K → GeneralLinearOver K N) (t : ι → ℤ) (ht : GA K N → ι → ℤ) (mv : GA K N → (ι → ℤ) → GeneralLinearOver K N) (a : (ι → ℤ) → ℕ → GA K N) : Prop where
  zero : ∀ z, mv z 0 = 1
  right : ∀ b ∈ P, ∃ β, ∀ z, mv (z * b) = mv z ∧ ht (z * b) = ht z + β
  lc : IsLocallyConstant ht
  lc' : ∀ μ, IsLocallyConstant (mv · μ)
  mem : ∀ μ m, a μ m ∈ P
  rel : ∀ μ μ' m, (a μ m)⁻¹ * a μ' m = a (μ' - μ) 0
  far : ∀ μ C, IsCompact C → ∀ᶠ m : ℕ in atTop, ∀ z ∈ C, mv z (μ + m • t + ht z) = rep ↑(z * a μ m)
  small : ∀ M ≠ 0, p ∣ M → ∀ μ, ∀ V ∈ 𝓝 1, ∀ᶠ m in atTop, ∀ u, IsWildOfLevelInFrame p M (a μ m) u → ∃ h ∈ P, IsWildOfLevelInFrame p M (a μ m) h ∧ u * h ∈ V

end ArtinAllFields.EF.Op.BoundedChains
