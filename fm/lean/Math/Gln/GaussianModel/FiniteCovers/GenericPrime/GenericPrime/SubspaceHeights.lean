import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.Cells
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.ShortIntervalPrimes
import Gln.GaussianModel.FiniteCovers.CostFunction.FineFunctions

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Cost
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {ι : Type} {k : Z → ι} {ψ : Z → ℝ} {w : ℕ} {E E' H t lo hi δ ξ : ℝ}

variable (P) in
structure CellEnergy (k : Z → ι) (ψ : Z → ℝ) (E : ℝ) : Prop where
  stepwise : Stepwise k
  fin : ∀ i ∈ stepwise.finite.toFinset, P.Fin ((cellOf k i).indicator ψ)
  le : ∑ i ∈ stepwise.finite.toFinset, P.E ((cellOf k i).indicator ψ) ≤ E

theorem CellEnergy.mono (h : CellEnergy P k ψ E) (l : E ≤ E') : CellEnergy P k ψ E' := ⟨h.1, h.2, h.3.trans l⟩

section
variable [Linear Z] (T : Target P)
include T

theorem exists_energy {χ : Z → ℝ} {K : ℝ} (one : 1 ≤ K) (mem : ∀ z, χ z ∈ Icc 0 1) (lip : ∀ x y, |χ x - χ y| ≤ K * dist x y) :
    ∃ C > 0, ∀ ⦃ι : Type⦄ ⦃k : Z → ι⦄ ⦃b m h ξ ℓ : ℝ⦄, Fine b m k → 0 < h → ℓ ∈ Ioc 0 1 → |ξ| + 1 ≤ b → 1 ≤ m → log ℓ⁻¹ ≤ m →
      CellEnergy P k (χ * constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ))) (C * m * h * (exp ξ * (h * ℓ / 2))) := by
  obtain ⟨C, pC, le⟩ := T.noDiffusion.strip_cells_le
  have lK := log_nonneg one
  refine ⟨2 * C * (3 + log K), by positivity, fun ι k b m h ξ ℓ f ph hℓ hb hm lg => ?_⟩
  have pℓ := hℓ.1
  have two : (1 : ℝ) ≤ 2 ^ m := one_le_rpow one_le_two (by linarith)
  have fine := (f.isFine.mono (B' := Z.pos ⁻¹' Ioo ξ (ξ + ℓ)) (preimage_mono fun x a => by grind) (le_mul_of_one_le_left (by positivity) one)).comp
    (e := fun i : f.1.finite.toFinset => i.1) Subtype.val_injective fun i z _ c => ⟨⟨i, by simpa using ⟨z, eq_of_mem_cellOf c⟩⟩, rfl⟩
  have e := le _ _ χ h ξ ℓ _ ph hℓ (one_le_mul_of_one_le_of_one_le one two) fine mem fun x y =>
    (lip x y).trans (by gcongr; exact le_mul_of_one_le_right (by linarith) two)
  rw [Finset.sum_coe_sort _ fun i => P.energy ((cellOf k i).indicator _)] at e
  have t := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e)
  have fin (i l) := P.energy_ne_top.1 (t i l)
  refine ⟨f.1, fin, le_trans ?_ (ENNReal.toReal_le_of_le_ofReal (by positivity) (e.trans (ENNReal.ofReal_le_ofReal ?_)))⟩
  · rw [ENNReal.toReal_sum t]; exact Finset.sum_le_sum fun i l => by simp [P.energy_eq (fin i l), ENNReal.toReal_ofReal']
  have : log (2 * (K * 2 ^ m) / ℓ) ≤ (3 + log K) * m := by
    rw [div_eq_mul_inv, log_mul (by positivity) (by positivity), log_mul two_ne_zero (by positivity), log_mul (by positivity) (by positivity),
      log_rpow two_pos]
    nlinarith [log_two_lt_d9]
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)

theorem exists_energy_strip : ∃ C > 0, ∀ ⦃ι : Type⦄ ⦃k : Z → ι⦄ ⦃b m h ξ ℓ : ℝ⦄, Fine b m k → 0 < h → ℓ ∈ Ioc 0 1 → |ξ| + 1 ≤ b → 1 ≤ m → log ℓ⁻¹ ≤ m →
    CellEnergy P k (stripOn T.H h ξ ℓ) (C * m * h * (exp ξ * (h * ℓ / 2))) := by
  obtain ⟨K, one, lip⟩ := exists_lipschitz_onGroup T.H
  simpa only [stripOn_eq_mul] using exists_energy T one (fun z => by rw [onGroup_apply]; split <;> simp) lip

theorem exists_energy_target : ∃ C > 0, ∀ ⦃ι : Type⦄ ⦃k : Z → ι⦄ ⦃b m : ℝ⦄, Fine b m k → 2 ≤ b → 1 ≤ m → CellEnergy P k T.B.ψ (C * m) := by
  obtain ⟨K, one, lip⟩ := exists_lipschitz_onGroup T.H
  obtain ⟨K', lip'⟩ := (halfIntervalBump.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport halfIntervalBump.hasCompactSupport (by simp)
  have e (z) : targetProfileOn T.H z = onGroup T.H 1 z * halfIntervalBump (Z.pos z) := by by_cases m : z ∈ T.H <;> simp [targetProfileOn, onGroup, m]
  have m (z) : onGroup T.H 1 z ∈ Icc 0 1 := by rw [onGroup_apply]; split <;> simp
  obtain ⟨C, p, h⟩ := exists_energy T (χ := targetProfileOn T.H) (K := K + K') (by linarith [K'.2, K'.coe_nonneg])
    (fun z => ⟨(isOpenProfile_targetProfileOn _).nonneg z, targetProfileOn_le_one _ z⟩) fun x y => by
      rw [e, e, add_mul, show ∀ a b c d : ℝ, a * b - c * d = (a - c) * b + c * (b - d) by intros; ring]
      refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact (mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg halfIntervalBump.nonneg]; exact halfIntervalBump.le_one)).trans (lip x y)
      · exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg (m y).1]; exact (m y).2)).trans
          ((lip'.dist_le_mul _ _).trans (by gcongr; exact Z.abs_pos_sub_le x y))
  refine ⟨C * (exp (-1 / 4) / 2), by positivity, fun ι k b m f l one => ?_⟩
  convert h (ξ := -1 / 4) (ℓ := 1) f one_pos (by simp) (by norm_num [abs_of_pos]; linarith) one (by simp; linarith) using 1
  · ext z
    by_cases n : targetProfileOn T.H z = 0
    · simp [n]
    · have := (targetProfileOn_ne_zero.1 n).2
      rw [Pi.mul_apply, constIndicatorProfile, indicator_of_mem (by simp only [mem_preimage]; grind), mul_one]; rfl
  · ring

end

theorem ht_K_le (f : P.Fin ψ) (m : mass ψ < w) (l : ∀ z, ψ z ≠ 0 → Z.exp z ≤ t) : ht (P.K w ψ) ≤ t * mass ψ + P.E ψ := by
  have p := f.isOpen.profile
  have n : 0 < w := mod_cast (mass_nonneg p).trans_lt m
  have one : (1 : ℝ) ≤ w := mod_cast n
  have : comass ψ ≤ t * mass ψ := by
    rw [mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (Z.exp_pos z).le (p.1 z)) (p.integrable.const_mul _) (.of_forall fun z => ?_)
    by_cases e : ψ z = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_right (l z e) (p.1 z)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le one)
  rw [P.ht_K n f m]; nlinarith [mul_nonneg (mass_nonneg p) (comass_nonneg p), f.nonneg]

namespace CellEnergy
variable {N : ι → L.Sub Unit} (n : ∀ z, P.IsSubspaceOfW (N (k z)) ∧ Bdl (N (k z)) ∧ ht (N (k z)) ≤ H)
include n

theorem ht_le (h : CellEnergy P k ψ E) (o : IsOpenProfile ψ) (m : mass ψ < w) (p : 0 ≤ t) (l : ∀ z, ψ z ≠ 0 → Z.exp z ≤ t)
    (r : ∀ z, ψ z ≠ 0 → lo ≤ rk (N (k z))) :
    Bdl (cellwise (P.K w) ψ fun z => N (k z)) ∧ ht (cellwise (P.K w) ψ fun z => N (k z)) ≤ ((1 - lo) * t + H) * mass ψ + E := by
  classical
  have f := P.fibred o m
  have c := h.stepwise.isPartition ψ
  have one : (1 : ℝ) ≤ w := Nat.one_le_cast.2 (mod_cast f.pos)
  have sum (s : Finset ι) (X : ι → L.Sub Unit) (a : ι → ℝ) : (∀ i ∈ s, Bdl (X i) ∧ ht (X i) ≤ a i) → Bdl (s.inf X) ∧ ht (s.inf X) ≤ ∑ i ∈ s, a i := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s out ih =>
      rw [Finset.forall_mem_insert, Finset.inf_insert, Finset.sum_insert out]
      exact fun ⟨a, b⟩ => ⟨Bdl.inf a.1 (ih b).1, (ht_inf_le a.1 (ih b).1).trans (add_le_add a.2 (ih b).2)⟩
  rw [f.cellwise_eq_glue (h.stepwise.comp N) (fun _ => (n _).1) c (X := N) fun i _ z a _ => by rw [eq_of_mem_cellOf a]]
  refine (sum _ _ (fun i => ((1 - lo) * t + H) * mass ((cellOf k i).indicator ψ) + P.E ((cellOf k i).indicator ψ)) fun i s => ?_).imp id
    fun a => a.trans (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_mass o.profile.integrable]; linarith [h.le])
  have fin := h.fin i s
  have n : P.IsSubspaceOfW (N i) ∧ Bdl (N i) ∧ ht (N i) ≤ H := by obtain ⟨z, rfl⟩ := h.stepwise.finite.mem_toFinset.1 s; exact n z
  have b := P.isBundle_K w fin
  have m₀ := mass_nonneg fin.isOpen.profile
  have m₁ := (mass_mono fin.isOpen.profile o.profile (indicator_le_self' fun z _ => o.nonneg z)).trans_lt m
  have hK := ht_K_le fin m₁ fun z e => l z (indicator_apply_ne_zero.1 e).2
  have r : lo * mass ((cellOf k i).indicator ψ) ≤ rk (N i) * mass ((cellOf k i).indicator ψ) := by
    by_cases e : (cellOf k i).indicator ψ = 0
    · simp [e]
    obtain ⟨z, e⟩ := Function.ne_iff.1 e
    obtain ⟨a, e⟩ := indicator_apply_ne_zero.1 e
    exact mul_le_mul_of_nonneg_right (eq_of_mem_cellOf a ▸ r z e) m₀
  refine ⟨Bdl.sup n.2.1 b, ?_⟩
  rw [Indep.ht_sup (.symm ⟨_, P.on_K w _, n.1⟩) n.2.1 b, f.rk_K (isOpen_cellOf k i), sub_sub_cancel]
  have := mul_le_mul (div_le_self m₀ one) n.2.2 (ht_nonneg n.2.1) m₀
  nlinarith [mul_le_mul_of_nonneg_left hK (sub_nonneg.2 (rk_le_one (N i))), mul_le_mul_of_nonneg_left r p, mul_nonneg (rk_nonneg (N i)) fin.nonneg]

end CellEnergy

theorem exp_le_of_strip {G : OpenSubgroup Z} {h ℓ : ℝ} {z} (m : ℓ ∈ Icc 0 1) (n : stripOn G h ξ ℓ z ≠ 0) : Z.exp z ≤ (1 + 2 * ℓ) * exp ξ := by
  have a := (abs_le.1 (abs_exp_sub_one_le (x := ℓ) (by grind))).2
  refine (exp_le_exp.2 (stripOn_ne_zero.1 n).1.2.2.le).trans ?_
  rw [exp_add, mul_comm]; gcongr; grind

theorem CellEnergy.price (T : Target P) {N : ι → L.Sub Unit} (h : CellEnergy P k (stripOn T.H δ ξ δ) (E * (exp ξ * (δ * δ / 2))))
    (n : ∀ z, P.IsSubspaceOfW (N (k z)) ∧ Bdl (N (k z)) ∧ ht (N (k z)) ≤ H * exp ξ) (d : δ ∈ Ioc 0 1) (pw : 0 < w) (p : 0 ≤ H + E) (z : 0 ≤ lo)
    (r : ∀ z, stripOn T.H δ ξ δ z ≠ 0 → rk (N (k z)) ∈ Icc lo hi) :
    letI Y := cellwise (P.K w) (stripOn T.H δ ξ δ) fun z => N (k z)
    Bdl Y ∧ sh (P.K w (stripOn T.H δ ξ δ)) Y ∈ Icc lo hi ∧
      ht Y ≤ comass (stripOn T.H δ ξ δ) * (1 - sh (P.K w (stripOn T.H δ ξ δ)) Y + (hi - lo + 2 * δ + H + E)) := by
  have pδ := d.1
  have o := isOpenProfile_stripOn T.H (ξ := ξ) (ℓ := δ) pδ.le
  have e := T.mass_stripOn (h := δ) (ξ := ξ) pδ.le
  have m : mass (stripOn T.H δ ξ δ) < w := by rw [e]; nlinarith [d.2, (Nat.one_le_cast (α := ℝ)).2 pw]
  have pm : 0 < mass (stripOn T.H δ ξ δ) := by rw [e]; positivity
  obtain ⟨b, l⟩ := h.ht_le n o m (by positivity) (fun _ => exp_le_of_strip (Ioc_subset_Icc_self d)) fun z a => (r z a).1
  have s := h.stepwise.comp N
  have mem : sh (P.K w (stripOn T.H δ ξ δ)) (cellwise (P.K w) (stripOn T.H δ ξ δ) fun z => N (k z)) ∈ Icc lo hi := by
    rw [(P.fibred o m).sh_cellwise s fun _ => (n _).1]
    exact ⟨le_meanOver o pm (s.comp rk) (.of_forall fun z a => (r z a).1), meanOver_le o pm (s.comp rk) (.of_forall fun z a => (r z a).2)⟩
  refine ⟨b, mem, l.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (T.comass_stripOn pδ.le pδ.le).1 ?_))⟩
  · have q : 0 ≤ exp ξ * (δ * δ / 2) := by positivity
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left mem.2 q, mul_nonneg q (mul_nonneg z pδ.le)]
  · linarith [mem.1, mem.2, sh_le_one (P.K w (stripOn T.H δ ξ δ)) (cellwise (P.K w) (stripOn T.H δ ξ δ) fun z => N (k z))]

theorem excess_hat_cellwise_le {B : P.Band} {X : B.Crossing} {p v} (t : X.At p v) {N N' : Z → L.Sub Unit} (n : Stepwise N) (n' : Stepwise N')
    (o : ∀ z, P.IsSubspaceOfW (N z)) (o' : ∀ z, P.IsSubspaceOfW (N' z)) {d : ℝ} (l : ∀ z, X.β z ≠ 0 → exc (X.red p v (N (z * (P.θ (p, v))⁻¹))) (X.red p v (N' z)) ≤ d) :
    exc (X.hat p v (cellwise (P.K B.w) B.ψ N)) (X.hat p v (cellwise (P.K B.w) X.β N')) ≤ d := by
  have e {N : Z → L.Sub Unit} (n : Stepwise N) (o : ∀ z, P.IsSubspaceOfW (N z)) :
      (X.hat p v (cellwise (P.K B.w) X.β N)).1 = cellwise (fun φ => X.red p v (P.K B.w φ)) X.β fun z => X.red p v (N z) :=
    (sup_eq_left.2 (Lax.mono _ (le_cellwise ..))).trans
      (X.probe.fibred.map_cellwise n o (isSpec_redMap v _) t.high fun z => on_redAt (o z))
  have s := (n.mul_right (P.θ (p, v))⁻¹).comp fun A => X.red p v A
  have s' := n'.comp fun A => X.red p v A
  rw [t.hat_cellwise n o, Jets.excess_jets_eq_div_corank, e (n.mul_right _) fun _ => o _, e n' o', t.high.jetCorank_eq_mass_div₂, div_div_eq_mul_div, mul_comm,
    t.high.excess_cellwise s (fun _ => on_redAt (o _)) s' fun _ => on_redAt (o' _)]
  exact meanOver_le X.profile X.mass_mem.1 (s.map₂ s' exc) (.of_forall l)

end FiniteCoverTheory.Generic.Prime
