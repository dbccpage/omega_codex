import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.RoundLatticeTruncation
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedLatticeDuration
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.Main

namespace FormsAsCovers.Summit.Boundary
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Summit.Fibres Filter NumberField Set Topology
open FormsAsCovers.Boundary.Good (IsRapid InTube IsBase OnBoundary Norms IsSplit)
open Grand (HasField Fld frank)
open Grand.Limit
open FormsAsCovers.Graph (Pair graph IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Boundary (thetaProfileOrder)
open FormsAsCovers.Tube (view)

variable {P : Type} [Divisors P] {Z u : P → ℝ} {d : ℕ} [NeZero d] {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)]
  (pr : P → Pair n)

def base : PointedCone ℝ (P → ℝ) := .hull ℝ (insert (fun p => thetaProfileOrder (pr p))
  (range (fun N p => (pr p).chain.zp N) ∪ range fun N p => (pr p).chain.mirror.zp N))

variable {pr} (fam : IsFamily pr)
include fam

theorem base_convex {V} (h : V ∈ base pr) : IsConvex V ∧ 0 ≤ V := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨.zero, le_rfl⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, add_nonneg a.2 b.2⟩
  | smul c _ _ a => exact ⟨a.1.const_mul c.2, fun p => mul_nonneg c.2 (a.2 p)⟩
  | mem V m =>
    obtain rfl | ⟨N, rfl⟩ | ⟨N, rfl⟩ := m <;> refine ⟨IsConvex.max (Divisors.unit_mem ?_) .zero, fun _ => le_max_right ..⟩
    exacts [fam.dets.unit _, fam.chains.2 _, (FormsAsCovers.Boundary.Good.units_mirror ⟨fam.chains.2, fam.chains.3⟩).1 _]

variable (pr Z) in
def under : PointedCone ℝ ({p // 0 < Z p} → ℝ) where
  carrier := {V | 0 ≤ V ∧ ∃ W ∈ base pr, ∀ p, V p ≤ W p}
  zero_mem' := ⟨le_rfl, 0, zero_mem _, fun _ => le_rfl⟩
  add_mem' := fun ⟨a, _, b, c⟩ ⟨x, _, y, z⟩ => ⟨add_nonneg a x, _, add_mem b y, fun p => add_le_add (c p) (z p)⟩
  smul_mem' r _ := fun ⟨a, _, b, c⟩ => ⟨smul_nonneg r.2 a, _, Submodule.smul_mem _ r b, fun p => mul_le_mul_of_nonneg_left (c p) r.2⟩

omit fam [Divisors P] in
theorem base_congr {V p q} (h : V ∈ base pr) (e : pr p = pr q) : V p = V q := by
  induction h using Submodule.span_induction with
  | zero => rfl
  | add _ _ _ _ a b => exact congrArg₂ (· + ·) a b
  | smul c _ _ a => exact congrArg (c • ·) a
  | mem V m => obtain rfl | ⟨N, rfl⟩ | ⟨N, rfl⟩ := m <;> simp only [e]

theorem isBase (fin : ∀ p, 0 < Z p → (pr p).chain.z = 0 ∧ (pr p).chain.mirror.z = 0) : IsBase (under Z pr) fun p => view (pr p.1).chain 1 := by
  have self {V} (m : V ∈ base pr) : (fun p : {p // 0 < Z p} => V p) ∈ under Z pr := ⟨fun p => (base_convex fam m).2 p, V, m, fun _ => le_rfl⟩
  refine FormsAsCovers.Boundary.Good.isBase (fun p => (pr p.1).fixed) (fun p => fam.tropical p.1) (fun p => fin p p.2) (fun _ => And.left) (fun N _ => ?_) fun B => ?_
  · exact ⟨_, self (add_mem (Submodule.subset_span (.inr (.inl ⟨N, rfl⟩))) (Submodule.subset_span (.inr (.inr ⟨N, rfl⟩)))),
      fun p => ⟨le_add_of_nonneg_right (Grand.Chain.fibreWeight_nonneg ..), le_add_of_nonneg_left (Grand.Chain.fibreWeight_nonneg ..)⟩⟩
  obtain ⟨c, pos, le⟩ : ∃ c > 0, ∀ σ, |σ| ≤ B → c ≤ Graph.GraphBandOrders.profile (Graph.base n) σ := by
    obtain ⟨C, pos, le⟩ := Graph.GraphBandOrders.exists_le_profile (d := Graph.base n) (ψ := fun σ => max (B + 1 - |σ|) 0) (Graph.GraphBandOrders.le_two _) (by fun_prop)
      (.intro (isCompact_closedBall 0 (B + 1)) fun σ m => by simp at m ⊢; linarith)
    refine ⟨(C + 1)⁻¹, by positivity, fun σ l => (inv_le_iff_one_le_mul₀' (by positivity)).2 ?_⟩
    have := (le_max_left ..).trans (le_of_abs_le (le σ))
    nlinarith [nonneg_of_mul_nonneg_right (show 0 ≤ C * Graph.GraphBandOrders.profile (Graph.base n) σ by linarith) (pos.lt_of_ne (by rintro rfl; linarith))]
  refine ⟨_, self ((base pr).smul_mem (inv_pos.2 pos).le (Submodule.subset_span (.inl rfl))), fun p σ l => (le_inv_mul_iff₀' pos).2 ?_⟩
  exact (mul_le_mul_of_nonneg_left (le σ l) (Graph.graph_nonneg ..)).trans (FormsAsCovers.Boundary.graph_le_thetaProfileOrder ..)

variable [NeZero N] {b : ℝ} {f : ℤ → Lattices n N → ℝ} {g : Polynomial ℝ}

variable (pr Z f g) in
noncomputable def recurrence (j : ℤ) : Operator P := ∑ e ∈ g.support, g.coeff e • fun T => test pr T (f (j + e)) Z

variable (pr Z f g d) in
def norms (H : P → ℝ) (e : ℕ) : Norms {p // 0 < Z p} (Operator P) where
  le D Φ a := ∀ E ∈ (whole P).Div, (∀ p : {p // 0 < Z p}, E p ≤ max (D p) 0) →
    ∃ V ∈ base pr, ∃ Ψ ∈ Submodule.span ℝ (range (recurrence Z pr f g)), Clipped Z (E - V) H d e (Φ - Ψ) a
  mono h l le E div k := let ⟨V, m, Ψ, s, c⟩ := h E div fun p => (k p).trans (max_le_max_right _ (l p)); ⟨V, m, Ψ, s, c.mono (fun _ _ => le_rfl) le⟩
  pos h E div k := h E div (by simpa using k)
  add {_ Φ Φ' _ _} h k E div l := by
    obtain ⟨⟨V, m, Ψ, s, c⟩, V', m', Ψ', s', c'⟩ := And.intro (h E div l) (k E div l)
    refine ⟨_, add_mem m m', _, add_mem s s', add_sub_add_comm Φ Φ' Ψ Ψ' ▸ (c.mono (fun p _ => ?_) le_rfl).add (c'.mono (fun p _ => ?_) le_rfl)⟩
    exacts [sub_le_sub_left (le_add_of_nonneg_right ((base_convex fam m').2 p)) _, sub_le_sub_left (le_add_of_nonneg_left ((base_convex fam m).2 p)) _]
  smul {_ Φ _} r h E div l := let ⟨V, m, Ψ, s, c⟩ := h E div l; ⟨V, m, _, Submodule.smul_mem _ r s, smul_sub r Φ Ψ ▸ c.smul r⟩

variable (d) in
theorem exists_parts_over (h : IsSpecial Z N pr) (fin : ∀ p, 0 < Z p → (pr p).chain.mirror.z = 0) (hb : 1 < b) (rapid : IsRapid b f)
    (short : ∀ j, ∃ σ, IsShort (f j) σ) (ne : g ≠ 0) : ∃ H : P → ℝ, IsConvex H ∧ ∃ e, ∀ φ j, ∀ ε > (0 : ℝ), ∃ E : Fin 3 → P → ℝ,
      (∀ p, |(view (pr p).chain 1).val φ| ≤ ∑ i, E i p + ε * majorant p) ∧ ∀ i, E i ∈ (whole P).Div ∧ ∀ π : P → P,
        (∀ p, pr (π p) = pr p ∧ Z (π p) = Z p) → E i ∘ π ∈ (whole P).Div →
        ∃ V ∈ base pr, ∃ Ψ ∈ Submodule.span ℝ (range (recurrence Z pr f g)), Clipped Z (E i ∘ π - V) H d e ((fun T => test pr T (f j) Z) - Ψ) ε := by
  obtain ⟨H, cH, e, a, ha, decays⟩ := exists_clipped d h hb rapid short
  refine ⟨H, cH, e, fun φ j ε pε => ?_⟩
  have U : FormsAsCovers.Boundary.HasUnits fun p => view (pr p).chain 1 := ⟨(h.charts.units.smul _).unit, (h.charts.units.smul _).bound⟩
  have v := isBase fam fun p q => ⟨h.1.mem p q, fin p q⟩
  have pos : 0 < b := by positivity
  have grows := tendsto_pow_atTop_atTop_of_one_lt hb
  have unit : (fun p => (view (pr p).chain 1).val φ) ∈ units P := U.1 _
  obtain ⟨K, split⟩ := FormsAsCovers.Boundary.Good.exists_split (f := Subtype.val) (h := fun p => |(view (pr p).chain 1).val φ|) U v
    ⟨_, (IsConvex.max (Divisors.unit_mem unit) (Divisors.unit_mem (neg_mem unit))).dominates⟩ (FormsAsCovers.Boundary.Good.onBoundary_units {φ} (zero_mem _) (by simp)) 5
  obtain ⟨E, split⟩ := (grows.eventually (split 1)).choice
  let ν := norms Z d pr fam f g H e
  obtain ⟨A, hA, spreads⟩ := ν.exists_growth ne
  obtain ⟨l, small⟩ := FormsAsCovers.Boundary.Good.exists_absorb hb (A := A ^ 4 * a ^ 4) (by positivity) 1
  obtain ⟨C, hC, sees⟩ := decays (l + 1)
  obtain ⟨J, ⟨split, dom⟩, far, small, lε⟩ := (split.and <| (eventually_ge_atTop (g.natDegree + j.natAbs)).and <| (small C).and <|
    grows.inv_tendsto_atTop.eventually_le_const pε).exists
  rw [pow_one] at small split
  refine ⟨E J, fun p => (sub_le_iff_le_add.1 (split.le p)).trans (add_le_add_right (mul_le_mul_of_nonneg_right lε (majorant_pos p).le) _), fun i => ?_⟩
  have div : E J i ∈ (whole P).Div := (FormsAsCovers.Boundary.Good.dominates (f := id) (fun _ => id) (dom i).2.choose_spec.2).div
  have quot (i : ℤ) : b ^ i / b ^ J = b ^ (i - J) := by rw [zpow_sub₀ pos.ne', zpow_natCast]
  have long {i : ℤ} (l : 2 * J ≤ i) : b ^ J ≤ b ^ i / b ^ J := by rw [quot, ← zpow_natCast]; exact zpow_le_zpow_right₀ hb.le (by omega)
  have range {i : ℤ} (l : i.natAbs ≤ 4 * J) : b ^ i / b ^ J ∈ Icc ((b ^ J) ^ 5)⁻¹ ((b ^ J) ^ 5) := by
    rw [quot, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    constructor <;> exact zpow_le_zpow_right₀ hb.le (by omega)
  obtain ⟨s, abs, misses⟩ : ∃ s : ℤ, s.natAbs = 3 * J ∧ ∀ t ∈ Icc s (s + g.natDegree), ∃ V ∈ under Z pr,
      ∀ p : {p // 0 < Z p}, InTube (view (pr p).chain 1) (b ^ t / b ^ J) (b ^ (-t) / b ^ J) → E J i p ≤ V p := by
    fin_cases i
    · exact ⟨3 * J, by omega, fun t m => split.first.misses v.first (long (by grind)) (by positivity)⟩
    · refine ⟨-(3 * J), by omega, fun t m => ?_⟩
      exact (split.second.misses v.second (long (i := -t) (by grind)) (by positivity)).imp fun V h => ⟨h.1, fun p k => h.2 p k.mirror⟩
    · exact ⟨3 * J, by omega, fun t m => split.rest _ (range (by grind)) _ (range (by grind))⟩
  refine ⟨div, fun π same div => ν.mono (spreads (E J i <| π ·) (fun j T => test pr T (f j) Z) (fun j _ _ _ => ?_) s (C * a ^ (4 * J) / (b ^ J) ^ (l + 1)) (by positivity)
    (fun t m D div le => ?_) (4 * J) j ⟨by omega, by omega⟩) le_rfl ?_ _ div fun _ => le_max_left ..⟩
  · exact ⟨0, zero_mem _, _, Submodule.subset_span ⟨j, rfl⟩, .of_forall fun T _ _ _ _ _ _ => ⟨0, ⟨fun _ => by simp, by simp, by simp⟩, by simp [recurrence]⟩⟩
  · obtain ⟨_, ⟨-, V, mem, above⟩, miss⟩ := misses t m
    refine ⟨V, mem, 0, zero_mem _, (sub_zero (G := Operator P) _).symm ▸ (sees t J _ (sub_mem div (Space.mem_div (base_convex fam mem).1)) fun p q tube => ?_).mono
      (fun _ _ => le_rfl) (by gcongr; grind)⟩
    exact sub_nonpos.2 ((le ⟨p, q⟩).trans (max_le (((miss ⟨π p, (same p).2.symm ▸ q⟩ (by rwa [(same p).1])).trans (above _)).trans_eq (base_congr mem (same p).1))
      ((base_convex fam mem).2 p)))
  exact le_trans (le_of_eq (by ring)) (small.trans lε)

variable (d) in
theorem exists_parts (h : IsSpecial Z N pr) (fin : ∀ p, 0 < Z p → (pr p).chain.mirror.z = 0) (hb : 1 < b) (rapid : IsRapid b f)
    (short : ∀ j, ∃ σ, IsShort (f j) σ) (ne : g ≠ 0) : ∃ H : P → ℝ, IsConvex H ∧ ∃ e, ∀ φ j, ∀ ε > (0 : ℝ), ∃ E : Fin 3 → P → ℝ,
      (∀ p, |(view (pr p).chain 1).val φ| ≤ ∑ i, E i p + ε * majorant p) ∧ ∀ i, E i ∈ (whole P).Div ∧
        ∃ V ∈ base pr, ∃ Ψ ∈ Submodule.span ℝ (range (recurrence Z pr f g)), Clipped Z (E i - V) H d e ((fun T => test pr T (f j) Z) - Ψ) ε :=
  (exists_parts_over d fam h fin hb rapid short ne).imp fun _ => .imp_right <| .imp fun _ h φ j ε p => (h φ j ε p).imp fun _ => .imp_right fun h i =>
    ⟨(h i).1, (h i).2 id (fun _ => ⟨rfl, rfl⟩) (h i).1⟩

end FormsAsCovers.Summit.Boundary
