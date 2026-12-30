import Gln.GaussianModel.AllRanks.Volume.Defs
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace Grand.Volume

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Variety MulOpposite _root_.Grand.Count Filter Topology Toric
open QuaternionForms
open Submodule (span subset_span)
open scoped Pointwise

section

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {N P U V W : I → Finset F} {κ : I → ℝ} {v w θ ε : ℝ}

theorem Sep.exists_off {S T : Finset F} (h : Sep S T) (R : Finset F) : ∃ g : 𝔖, (∀ s ∈ S, g • s = s) ∧ Sep R (g • T) :=
  have ⟨g, f, a⟩ := h.exists_copy R
  ⟨g⁻¹, fun s m => inv_smul_eq_iff.2 (f s m).symm, by simpa using a.copy g⁻¹⟩

theorem Monos.Below.of_mem {E : Type} [AddCommGroup E] {𝓜 : Monos E 𝓒} {A} {σ : I → F} (h : 𝓜.Below V A) (m : ∀ n, σ n ∈ sp K (V n)) : 𝓜.Below (single σ) A :=
  h.of_sub (.of_span (.of_forall fun n => finsetSpan_le.2 (by simpa using m n)))

variable [Unbounded (𝒰 : Filter I)]

theorem Counter.HasMult.eventually_excess_lt (h : 𝓒.HasMult W v) (l : W ≤ U) (a : Reads K 𝒰 𝓒.tail P κ W) (b : Reads K 𝒰 𝓒.tail P κ U) (p : 0 < w)
    (near : (v + w) * 𝓒.tail U (v + w) < v + θ * w) : ∀ᶠ n in 𝒰, excess K (w * κ n) (↑(U n * P n) : Set F) ↑(W n * P n) < θ := by
  have z := h.nonneg
  obtain ⟨y, σ, -, s, c, -⟩ := b.exists_minimiser (Λ := v + w) (by positivity)
  obtain ⟨f, t, low⟩ : ∃ f : I → ℝ, Tendsto f 𝒰 (𝓝 (v - v * σ)) ∧ ∀ n, f n ≤ corank K (W n * P n) (ideal K (y n)) / κ n := by
    obtain rfl | z := z.eq_or_lt
    · exact ⟨0, by simp [Pi.zero_def], fun n => div_nonneg corank_nonneg (a.pos n).le⟩
    refine ⟨_, by simpa only [mul_sub _ _ σ, h v z, min_self] using ((a.tendsto z).sub s).const_mul v, fun n => ?_⟩
    grw [tail_le (mul_pos z (a.pos n)) _ (y n)]; simp [← mul_div_assoc, mul_div_mul_left _ _ z.ne']
  filter_upwards [(((c.sub t).div_const w).add s).eventually_lt_const (u := θ) (by field_simp; linarith)] with n lt
  have q := a.pos n
  grw [← lt, low n, corank_add (finsetSpan_mono (Finset.mul_subset_mul_right (l n))), add_div, add_sub_cancel_left, div_div, mul_comm (κ n)]
  exact excess_le (div_nonneg corank_nonneg (by positivity)) (by rw [mul_div_cancel₀ _ (by positivity), corank, ENNReal.ofReal_toReal Rk_finsetSpan_ne_top])

variable [Serves K F]

theorem exists_move (e : 0 < ε) : ∃ θ > 0, ∀ (𝓒 : Counter K F 𝒰) N V W P κ v w, 𝓒.HasMult W v → 𝓒.HasMult V w → 0 < w → 1 ≤ V * P → Apt N (V ⊔ W ⊔ P) →
    Reads K 𝒰 𝓒.tail P κ V → Reads K 𝒰 𝓒.tail P κ W → Reads K 𝒰 𝓒.tail P κ (N * V ⊔ W) → (v + w) * 𝓒.tail (N * V ⊔ W) (v + w) < v + θ * w →
    ∀ᶠ n in 𝒰, ∃ σ ∈ sp K (V n * P n), IsUnit σ ∧ Sep (N n) {σ} ∧ ∃ y : F, ‖y‖ ≤ ε ∧ sp K (N n * {σ}) ≤ sp K (W n * P n) ⊔ ideal K y := by
  obtain ⟨m, big⟩ := exists_nat_one_div_lt (half_pos e)
  refine ⟨ε / 2 / (m + 3), by positivity, fun 𝓒 N V W P κ v w hw hv p one d a b c near => ?_⟩
  have t := a.tendsto p
  rw [show 𝓒.tail V w = 1 by simpa [p.ne'] using hv w p] at t
  filter_upwards [hw.eventually_excess_lt le_sup_right b c p near, t.eventually_const_le (sub_lt_self 1 (show 0 < ε / 2 / (m + 3) by positivity))] with n ex full
  have sep := (show Apt N (V * P ⊔ W * P) by apt).1 n
  obtain ⟨σ, mem, rank, g, y, small, fix, h⟩ := exists_denominator (K := K) (N n).finite_toSet (V n * P n).finite_toSet (W n * P n).finite_toSet
    (fun s m t k => sep s m t (Finset.mem_union.2 k)) (mul_pos p (a.pos n))
    (ex.trans_le' (excess_mono le_rfl (by rw [← Finset.coe_mul, ← mul_assoc]; gcongr; exact Finset.subset_union_left) le_rfl)) m.succ_pos
  have back {S : Finset F} {x} (l : ↑S ⊆ (↑(V n * P n) ∪ ↑(W n * P n) : Set F)) (m : x ∈ sp K S) : g⁻¹ • x ∈ sp K S :=
    inv_smul_eq_iff.2 (copy_eq fun s m => fix s (l m)).symm ▸ hull_smul_mono_perm (S := {x}) (finsetSpan_le.2 (by simpa)) g⁻¹ (subset_span (by simp))
  have off : Sep {g⁻¹ • σ} (N n) := by simpa [Sep] using fun s m => by simpa using (h s m).1.symm.smul g⁻¹
  obtain ⟨c, le, unit⟩ := exists_isUnit_add (K := K) (g⁻¹ • σ)
  obtain ⟨j, f, off'⟩ := off.exists_copy {emb K F c}
  simp only [Sep, Finset.smul_finset_singleton, Finset.mem_singleton, forall_eq] at off off' f
  obtain ⟨z, u, u', sum⟩ := exists_ideal_sup K (g⁻¹ • y) (j • emb K F c)
  refine ⟨g⁻¹ • σ + j • emb K F c, add_mem (back (by simp) mem) (by simpa using (sp K _).smul_mem (op (j • c)) (subset_span (Finset.one_subset.1 (one n)))),
    by rwa [← f, ← smul_add, QuaternionForms.isUnit_copy_iff], by simpa [Sep] using fun s m => ((off s m).add (off' s m)).symm, z, ?_,
    finsetSpan_le.2 (Finset.forall_mem_image₂.2 fun s m _ e => ?_)⟩
  · simp only [rank_smul, OpHom.rank_map, Nat.cast_succ, one_div] at sum le rank small big
    linarith [show tail K _ _ ≤ _ from rank, mul_div_cancel₀ (ε / 2) (b := (m : ℝ) + 3) (by positivity)]
  · obtain ⟨x, i, _, ⟨t, rfl⟩, eq⟩ := Submodule.mem_sup.1 (h s m).2
    rw [Finset.mem_singleton.1 e, mul_add, ← (off' s m).commute, show s * g⁻¹ • σ = g⁻¹ • x + g⁻¹ • y * g⁻¹ • t by simpa using congrArg (g⁻¹ • ·) eq.symm, add_assoc]
    exact Submodule.add_mem_sup (back (by simp) i) (add_mem (u (by simp)) (u' (by simp)))

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I E : Type} [AddCommGroup E] [Module ℚ E] {φ : Scaling k} {H : Count.Sizes k}
  {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} {P : Val E → ℝ} {ε : ℝ}

local notation "K" => Op k.lin

namespace IsUnits

variable (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d) (p : IsPolytope P) (z : 0 ≤ P) (pos : 0 < vol (U.numbers 𝓢) P) (e : 0 < ε)
include p z pos e

theorem exists_move : ∃ δ > 0, ∀ (a : ℤ) (Y : I → Sys Ω) (N R : I → Finset (Op Ω)), (∀ n, Rep k (Y n) (N n)) → 1 ≤ N → H.Within 𝒰 Y (2 ^ a) (2 ^ a * δ) →
    ∃ V, (U.monos 𝓢).Fills V ((2 : ℚ) ^ a • points P) ∧ 1 ≤ V ∧ Apt V (N ⊔ R) ∧
      ∀ᶠ n in 𝒰, ∃ σ ∈ sp K (V n), IsUnit σ ∧ Sep (N n) {σ} ∧ ∃ y : Op Ω, ‖y‖ ≤ ε ∧ sp K (N n * {σ}) ≤ sp K (V n) ⊔ ideal K y := by
  obtain ⟨θ, t, move⟩ := Volume.exists_move («K» := K) (F := Op Ω) (𝒰 := 𝒰) e
  obtain ⟨X, f, -⟩ := U.exists_fills 𝓢 p z
  have eq Λ l := f.hull_eq (Λ := Λ) p l
  generalize vol (U.numbers 𝓢) P = v at pos eq
  refine (𝓢.small f.systems (Λ := v + v) (by positivity) (half_pos (mul_pos t pos))).imp fun δ => .imp_right fun small a Y N R r o w => ?_
  obtain ⟨W, s, one, fill, c⟩ : ∃ W, (∀ n, Rep k (φ.dyadic X a n) (W n)) ∧ 1 ≤ W ∧ (U.monos 𝓢).Fills W ((2 : ℚ) ^ a • points P) ∧ Apt W (N ⊔ R) :=
    have ⟨W, r, o, f⟩ := f (2 ^ a) (by positivity)
    have ⟨g, c⟩ := exists_separatedFamilies_smul W (N ⊔ R)
    ⟨g • W, fun n => by simpa [Scaling.dyadic] using (r n).copy _, one_le_copy o g, f.copy g, c⟩
  obtain ⟨Z, κ, i, neg, b⟩ := (counter 𝓢).bases (Set.toFinite {W, N * W ⊔ W, N ⊔ R}).countable
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at b
  obtain ⟨⟨b, -⟩, ⟨b', -⟩, ⟨-, off, -⟩, -⟩ := b
  have mult : (counter 𝓢).HasMult W ((2 ^ a) ^ d * v) := fun Λ l => (tail_eq 𝓢 s one l).trans (𝓢.hull_dyadic_min f.systems eq a l.le)
  have le := le_mul_of_one i W
  refine ⟨W * Z, fill.congr (.of_base i neg b.apart) (.of_le le), one.trans le, c.mul off.symm,
    move _ N W W Z κ _ _ mult mult (by positivity) (one.trans le) (by apt) b b b' ?_⟩
  have c : Apt N W := by apt
  have sub : W ≤ N * W := c.commute ▸ le_mul_of_one o W
  replace small := small (φ.dyadic Y (-a)) (by unfold Scaling.dyadic; simpa [zpow_ne_zero] using w.flow 𝓢.scales (zpow_pos two_pos (-a)) (by positivity))
  rw [sup_eq_left.2 sub, tail_eq 𝓢 (X := φ.dyadic (φ.dyadic Y (-a) * X) a) (fun n => by simpa [φ.dyadic_mul, φ.dyadic_dyadic] using (r n).mul (s n) (c.1 n)) (one.trans sub)
    (by positivity), ← mul_add, 𝓢.hull_dyadic ((w.systems.dyadic ..).mul f.systems) a (by positivity), mul_left_comm, ← mul_add]
  gcongr; linarith [eq (v + v) (by positivity), min_le_left v (v + v), mul_pos t pos]

theorem exists_fraction : ∃ δ > 0, ∀ (a : ℤ) (g : I → Op Ω) (R : I → Finset (Op Ω)), (∀ᶠ n in 𝒰, ∑ h ∈ H, tiltHt (2 ^ a) (h.emb (g n).graph) ≤ 2 ^ a * δ) →
    ∃ V, (U.monos 𝓢).Fills V ((2 : ℚ) ^ a • points P) ∧ 1 ≤ V ∧ Apt V (single g ⊔ R) ∧ ∃ σ β : I → Op Ω, (∀ n, σ n ∈ sp K (V n) ∧ β n ∈ sp K (V n) ∧ IsUnit (σ n)) ∧
      Apt (single g ⊔ R) (single σ) ∧ ∀ᶠ n in 𝒰, ‖g n * σ n - β n‖ ≤ ε := by
  refine (U.exists_move 𝓢 p z pos e).imp fun δ => .imp_right fun move a g R w => ?_
  choose f same using fun n => ofMap_surjective (g n)
  choose Y r using fun n => Lower.exists_spans (Exact.rich k) ![1, f n]
  have t := (zpow_pos (two_pos (α := ℝ)) a).le
  obtain ⟨V, fill, one, c, h⟩ := move a Y (1 ⊔ single g) 1 (fun n => by convert Rep.of_spans (r n); ext; simp [same, eq_comm, or_comm]) le_sup_left <| w.mono fun n l =>
    ⟨((r n).cost_over_top_and_sys_eq_rels (Exact.rich k) (b := 0) isUnit_one).1, (tilt_le_of_spans (r n) (o := 0) isUnit_one t).trans <| by
      simpa [← same, tiltHt_neutral t (Height.neutral _ (Class.HasMap.one (P := k.toClass)))] using l⟩
  have key n : ∃ (j : 𝔖) (σ β : Op Ω), (σ ∈ sp K (j • V n) ∧ β ∈ sp K (j • V n) ∧ IsUnit σ) ∧ Sep ({g n} ∪ R n) (j • V n ∪ {σ}) ∧
      ((∃ σ ∈ sp K (V n), IsUnit σ ∧ Sep (1 ∪ {g n}) {σ} ∧ ∃ y : Op Ω, ‖y‖ ≤ ε ∧ sp K ((1 ∪ {g n}) * {σ}) ≤ sp K (V n) ⊔ ideal K y) → ‖g n * σ - β‖ ≤ ε) := by
    generalize hq : (∃ σ ∈ sp K (V n), IsUnit σ ∧ _) = q
    obtain ⟨σ, β, m, m', unit, s, l⟩ : ∃ σ β, σ ∈ sp K (V n) ∧ β ∈ sp K (V n) ∧ IsUnit σ ∧ Sep {g n} {σ} ∧ (q → ‖g n * σ - β‖ ≤ ε) := by
      by_cases h : q
      · obtain ⟨σ, m, unit, s, y, l, sub⟩ := hq ▸ h
        obtain ⟨β, i, _, ⟨t, rfl⟩, eq⟩ := Submodule.mem_sup.1 (sub (subset_span (Finset.mul_mem_mul (a := g n) (b := σ) (by simp) (by simp))))
        exact ⟨σ, β, m, i, unit, (sep_union.1 s).2, fun _ => by grw [← eq, add_sub_cancel_left, rank_mul_le_left, l]⟩
      · exact ⟨1, 0, subset_span (Finset.one_subset.1 (one n)), by simp [Sep, h, Apart.one.symm]⟩
    obtain ⟨j, f, off⟩ := (sep_union'.2 ⟨(show Apt (single g) V by apt).1 n, s⟩).exists_off ({g n} ∪ R n)
    have mem {x} (m : x ∈ sp K (V n)) : j • x ∈ sp K (j • V n) := hull_smul_mono_perm (S := {x}) (finsetSpan_le.2 (by simpa)) j (subset_span (by simp))
    exact ⟨j, _, _, ⟨mem m, mem m', by simpa⟩, by rwa [Finset.smul_finset_union, Finset.smul_finset_singleton] at off,
      by rwa [← f (g n) (by simp), ← smul_mul', ← smul_sub, rank_smul]⟩
  choose j σ β mem off near using key
  exact ⟨j • V, fill.copy j, one_le_copy one j, .symm ⟨fun n => (sep_union'.1 (off n)).1⟩, σ, β, mem, ⟨fun n => (sep_union'.1 (off n)).2⟩, h.mono near⟩

end IsUnits

end Grand.Volume
