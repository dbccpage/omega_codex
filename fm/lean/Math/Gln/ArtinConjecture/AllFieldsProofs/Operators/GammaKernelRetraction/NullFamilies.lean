import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Filter Topology

namespace ArtinAllFieldsProofs.WittBasisExpansion
open ArtinSoluble.Z (WittSubring)

variable {p : ℕ} [hp : Fact p.Prime]

theorem null_iff {X : Type} {f : X → ℂ_[p]} : Tendsto f cofinite (𝓝 0) ↔ ∀ ε > 0, {x | ε ≤ ‖f x‖}.Finite := by
  simp only [Metric.tendsto_nhds, eventually_cofinite, dist_zero_right, not_lt]

theorem null_of_le {X : Type} {f g : X → ℂ_[p]} (hg : Tendsto g cofinite (𝓝 0)) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    Tendsto f cofinite (𝓝 0) :=
  null_iff.2 fun ε hε => (null_iff.1 hg ε hε).subset fun x hx => le_trans hx (h x)

theorem summable_of_null {X : Type} {f : X → ℂ_[p]} (h : Tendsto f cofinite (𝓝 0)) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h

theorem norm_le_one_of_mem {x : ℂ_[p]} (h : x ∈ WittSubring p) : ‖x‖ ≤ 1 := ArtinSoluble.Z.wittSubring_le_integers h

theorem norm_le_one (x : WittSubring p) : ‖(x : ℂ_[p])‖ ≤ 1 := norm_le_one_of_mem x.2

theorem tsum_mem_wittSubring {X : Type} {f : X → ℂ_[p]} (h : ∀ x, f x ∈ WittSubring p) : ∑' x, f x ∈ WittSubring p :=
  tsum_mem ArtinSoluble.Z.WittSubring.isClosed h

theorem norm_p_pos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem coe_p : (((p : WittSubring p)) : ℂ_[p]) = (p : ℂ_[p]) := by simp

theorem norm_unit (u : (WittSubring p)ˣ) : ‖((u : WittSubring p) : ℂ_[p])‖ = 1 := by
  refine le_antisymm (norm_le_one _) ?_
  have e : ((u : WittSubring p) : ℂ_[p]) * ((↑u⁻¹ : WittSubring p) : ℂ_[p]) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have h1 := norm_le_one (↑u⁻¹ : WittSubring p)
  have h2 : ‖((u : WittSubring p) : ℂ_[p])‖ * ‖((↑u⁻¹ : WittSubring p) : ℂ_[p])‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg ((u : WittSubring p) : ℂ_[p]), norm_nonneg ((↑u⁻¹ : WittSubring p) : ℂ_[p])]

theorem norm_le_p_of_lt_one (x : WittSubring p) (h : ‖(x : ℂ_[p])‖ < 1) : ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain ⟨y, rfl⟩ := ArtinSoluble.Z.WittSubring.dvd_iff.2 h
  rw [Subring.coe_mul, coe_p, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one y)

theorem pow_dvd_of_norm (n : ℕ) : ∀ x : WittSubring p, ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n → ∃ c : WittSubring p, x = (p : WittSubring p) ^ n * c := by
  induction n with
  | zero => exact fun x _ => ⟨x, by simp⟩
  | succ n ih =>
    intro x hx
    have hlt : ‖(x : ℂ_[p])‖ < 1 := by
      refine hx.trans_lt ?_
      rw [pow_succ]
      exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ (norm_nonneg _) ArtinSoluble.Z.WittSubring.norm_p.le) (norm_nonneg _)
        ArtinSoluble.Z.WittSubring.norm_p
    obtain ⟨y, rfl⟩ := ArtinSoluble.Z.WittSubring.dvd_iff.2 hlt
    rw [Subring.coe_mul, coe_p, norm_mul, pow_succ, mul_comm (‖(p : ℂ_[p])‖ ^ n)] at hx
    obtain ⟨c, rfl⟩ := ih y (le_of_mul_le_mul_left hx norm_p_pos)
    exact ⟨c, by ring⟩

theorem isUnit_iff_norm (x : WittSubring p) : IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩; exact norm_unit u
  · intro h
    exact ArtinSoluble.Z.WittSubring.isUnit fun d => by rw [ArtinSoluble.Z.WittSubring.dvd_iff] at d; linarith

theorem residue_eq_zero_iff_norm (x : WittSubring p) : IsLocalRing.residue (WittSubring p) x = 0 ↔ ‖(x : ℂ_[p])‖ < 1 := by
  rw [← not_iff_not, ← ne_eq, IsLocalRing.residue_ne_zero_iff_isUnit, isUnit_iff_norm, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (norm_le_one x) h⟩

theorem null_tsum_fst {X Y : Type} {g : X × Y → ℂ_[p]} (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun y => ∑' x, g (x, y)) cofinite (𝓝 0) := by
  refine null_iff.2 fun ε hε => ((null_iff.1 hg (ε / 2) (half_pos hε)).image Prod.snd).subset fun y hy => ?_
  by_contra hn
  have hle : ∀ x, ‖g (x, y)‖ ≤ ε / 2 := fun x => by
    by_contra hx
    exact hn ⟨(x, y), (not_le.1 hx).le, rfl⟩
  have := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le hle
  simp only [Set.mem_ofPred_eq] at hy
  linarith

theorem null_prod {X Y : Type} {a : X → Y → ℂ_[p]} {t : X → ℂ_[p]} (ha1 : ∀ x y, ‖a x y‖ ≤ 1) (ht1 : ∀ x, ‖t x‖ ≤ 1)
    (ha : ∀ x, Tendsto (a x) cofinite (𝓝 0)) (ht : Tendsto t cofinite (𝓝 0)) :
    Tendsto (fun z : X × Y => a z.1 z.2 * t z.1) cofinite (𝓝 0) := by
  refine null_iff.2 fun ε hε => ?_
  refine ((null_iff.1 ht ε hε).biUnion fun x _ => (Set.finite_singleton x).prod (null_iff.1 (ha x) ε hε)).subset ?_
  rintro ⟨x, y⟩ h
  simp only [Set.mem_ofPred_eq, norm_mul] at h
  have h1 : ε ≤ ‖t x‖ := h.trans (mul_le_of_le_one_left (norm_nonneg _) (ha1 x y))
  have h2 : ε ≤ ‖a x y‖ := h.trans (mul_le_of_le_one_right (norm_nonneg _) (ht1 x))
  exact Set.mem_biUnion h1 (Set.mk_mem_prod (Set.mem_singleton x) h2)

theorem tsum_sub_sum_small {X : Type} {f : X → WittSubring p} (hf : Summable fun i => (f i : ℂ_[p])) (S : Finset X)
    (hS : ∀ i ∉ S, ‖(f i : ℂ_[p])‖ < 1) :
    ∃ r : WittSubring p, ‖(r : ℂ_[p])‖ < 1 ∧ ∑' i, (f i : ℂ_[p]) = ((∑ i ∈ S, f i : WittSubring p) : ℂ_[p]) + r := by
  classical
  let g : X → ℂ_[p] := fun i => if i ∈ S then (f i : ℂ_[p]) else 0
  let h : X → ℂ_[p] := fun i => if i ∈ S then 0 else (f i : ℂ_[p])
  have hg : Summable g := summable_of_ne_finset_zero (s := S) fun i hi => by simp [g, hi]
  have hh : Summable h := (hf.sub hg).congr fun i => by by_cases hi : i ∈ S <;> simp [g, h, hi]
  have hmem : ∀ i, h i ∈ WittSubring p := fun i => by by_cases hi : i ∈ S <;> simp [h, hi, (f i).2, zero_mem]
  refine ⟨⟨∑' i, h i, tsum_mem_wittSubring hmem⟩, ?_, ?_⟩
  · refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg (p : ℂ_[p])) fun i => ?_)
      ArtinSoluble.Z.WittSubring.norm_p
    by_cases hi : i ∈ S
    · simp [h, hi]
    · simpa [h, hi] using norm_le_p_of_lt_one (f i) (hS i hi)
  · have e1 : ∑' i, g i = ∑ i ∈ S, (f i : ℂ_[p]) := by
      rw [tsum_eq_sum (s := S) fun i hi => by simp [g, hi]]
      exact Finset.sum_congr rfl fun i hi => by simp [g, hi]
    have e2 : ∑' i, (f i : ℂ_[p]) = ∑' i, (g i + h i) := tsum_congr fun i => by by_cases hi : i ∈ S <;> simp [g, h, hi]
    rw [e2, hg.tsum_add hh, e1]
    push_cast
    rfl

end ArtinAllFieldsProofs.WittBasisExpansion
