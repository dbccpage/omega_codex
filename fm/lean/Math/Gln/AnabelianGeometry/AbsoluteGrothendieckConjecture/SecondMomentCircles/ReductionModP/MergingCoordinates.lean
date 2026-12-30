import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ReductionModP.BinomialFunctions

namespace AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem mp_lc_sum_apply {X ι Y : Type} [TopologicalSpace X] [AddCommMonoid Y] (s : Finset ι)
    (f : ι → LocallyConstant X Y) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

theorem invPrimePow_le_invPrimePow {m n : ℕ} (h : m ≤ n) : InvPrimePow₂ p n ≤ InvPrimePow₂ p m := by
  unfold InvPrimePow₂
  apply zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le)
  exact neg_le_neg (by exact_mod_cast h)

theorem exists_invPrimePow_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, InvPrimePow₂ p N < ε := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / ε) (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
  refine ⟨N, ?_⟩
  have hpN : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by exact_mod_cast hp.out.pos) N
  unfold InvPrimePow₂
  rw [zpow_neg, zpow_natCast]
  rw [div_lt_iff₀ hε] at hN
  rw [inv_lt_comm₀ hpN hε]
  calc ε⁻¹ = ε⁻¹ * 1 := by ring
    _ < ε⁻¹ * ((p : ℝ) ^ N * ε) := by
        apply mul_lt_mul_of_pos_left _ (inv_pos.2 hε); linarith
    _ = (p : ℝ) ^ N := by field_simp

theorem mp_norm_sub_le_of {a b c : ℤ_[p]} {r : ℝ} (h1 : ‖a - b‖ ≤ r) (h2 : ‖b - c‖ ≤ r) :
    ‖a - c‖ ≤ r := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)

theorem mp_unif {X Z : Type} [TopologicalSpace X] [CompactSpace X]
    (h : LocallyConstant (X × ℤ_[p] × ℤ_[p]) Z) :
    ∃ N : ℕ, ∀ x y z y' z', ‖y - y'‖ ≤ InvPrimePow₂ p N → ‖z - z'‖ ≤ InvPrimePow₂ p N →
      h (x, y, z) = h (x, y', z') := by
  have loc : ∀ w : X × ℤ_[p] × ℤ_[p], ∃ (U : Set X) (N : ℕ), IsOpen U ∧ w.1 ∈ U ∧
      ∀ x ∈ U, ∀ y z, ‖y - w.2.1‖ ≤ InvPrimePow₂ p N → ‖z - w.2.2‖ ≤ InvPrimePow₂ p N → h (x, y, z) = h w := by
    intro w
    have ho := h.isLocallyConstant.isOpen_fiber (h w)
    obtain ⟨u, v, hu, hv, hwu, hwv, huv⟩ := isOpen_prod_iff.1 ho w.1 w.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv w.2 hwv
    obtain ⟨N, hN⟩ := exists_invPrimePow_lt p hε
    refine ⟨u, N, hu, hwu, fun x hx y z hy hz => ?_⟩
    have hyz : (y, z) ∈ v := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (lt_of_le_of_lt hy hN) (lt_of_le_of_lt hz hN)
    exact huv (Set.mk_mem_prod hx hyz)
  choose U Nw hUo hUm hU using loc
  let O : X × ℤ_[p] × ℤ_[p] → Set (X × ℤ_[p] × ℤ_[p]) := fun w =>
    U w ×ˢ (Metric.closedBall w.2.1 (InvPrimePow₂ p (Nw w)) ×ˢ Metric.closedBall w.2.2 (InvPrimePow₂ p (Nw w)))
  have hO : ∀ w, IsOpen (O w) := fun w =>
    (hUo w).prod ((IsUltrametricDist.isOpen_closedBall _ (invPrimePow_pos_nat p _).ne').prod
      (IsUltrametricDist.isOpen_closedBall _ (invPrimePow_pos_nat p _).ne'))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO (fun w _ => by
    refine Set.mem_iUnion.2 ⟨w, ?_⟩
    exact ⟨hUm w, Metric.mem_closedBall_self (invPrimePow_pos_nat p _).le,
      Metric.mem_closedBall_self (invPrimePow_pos_nat p _).le⟩)
  refine ⟨t.sup Nw, fun x y z y' z' hy hz => ?_⟩
  obtain ⟨w, hwt, hw⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (x, y, z)))
  obtain ⟨hx, hy0, hz0⟩ := hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hy0 hz0
  have hle : InvPrimePow₂ p (t.sup Nw) ≤ InvPrimePow₂ p (Nw w) := invPrimePow_le_invPrimePow p (Finset.le_sup hwt)
  rw [hU w x hx y z hy0 hz0, hU w x hx y' z' (mp_norm_sub_le_of p (by rw [norm_sub_rev]; exact hy.trans hle) hy0)
    (mp_norm_sub_le_of p (by rw [norm_sub_rev]; exact hz.trans hle) hz0)]

theorem mp_toZModPow_eq {N : ℕ} {y y' : ℤ_[p]} (h : ‖y - y'‖ ≤ InvPrimePow₂ p N) :
    PadicInt.toZModPow N y = PadicInt.toZModPow N y' := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact h

theorem mp_norm_sub_val (N : ℕ) (y : ℤ_[p]) :
    ‖y - ((PadicInt.toZModPow N y).val : ℤ_[p])‖ ≤ InvPrimePow₂ p N := by
  unfold InvPrimePow₂
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_natCast, ZMod.natCast_zmod_val, sub_self]

def residueIndicatorModP (N a : ℕ) (y : ℤ_[p]) : ZMod p :=
  if PadicInt.toZModPow N y = (a : ZMod (p ^ N)) then 1 else 0

theorem residueIndicatorModP_eq_ite (N a : ℕ) (ha : a < p ^ N) (y : ℤ_[p]) :
    residueIndicatorModP p N a y = if (PadicInt.toZModPow N y).val = a then 1 else 0 := by
  have : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  unfold residueIndicatorModP
  congr 1
  apply propext
  constructor
  · intro e; rw [e, ZMod.val_natCast_of_lt ha]
  · intro e; rw [← e, ZMod.natCast_zmod_val]

theorem sum_residueIndicatorModP_mul (N : ℕ) (y : ℤ_[p]) (F : ℕ → ZMod p) :
    ∑ a ∈ Finset.range (p ^ N), residueIndicatorModP p N a y * F a = F (PadicInt.toZModPow N y).val := by
  have : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  rw [Finset.sum_eq_single (PadicInt.toZModPow N y).val]
  · rw [residueIndicatorModP_eq_ite p N _ (ZMod.val_lt _), if_pos rfl, one_mul]
  · intro a ha hne
    rw [residueIndicatorModP_eq_ite p N a (Finset.mem_range.1 ha), if_neg (Ne.symm hne), zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (ZMod.val_lt _)) h

theorem sum_sum_sum_sum_comm {M : Type} [AddCommMonoid M] (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ i ∈ s, ∑ j ∈ s, f a b i j =
      ∑ i ∈ s, ∑ j ∈ s, ∑ a ∈ s, ∑ b ∈ s, f a b i j := by
  calc ∑ a ∈ s, ∑ b ∈ s, ∑ i ∈ s, ∑ j ∈ s, f a b i j
      = ∑ a ∈ s, ∑ i ∈ s, ∑ b ∈ s, ∑ j ∈ s, f a b i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ a ∈ s, ∑ b ∈ s, ∑ j ∈ s, f a b i j := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ a ∈ s, ∑ j ∈ s, ∑ b ∈ s, f a b i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ a ∈ s, ∑ b ∈ s, f a b i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

def doubleBinomialProductModP {X : Type} [TopologicalSpace X] (F : LocallyConstant X (ZMod p)) (i j : ℕ) :
    LocallyConstant (X × ℤ_[p] × ℤ_[p]) (ZMod p) :=
  F.comap ⟨Prod.fst, continuous_fst⟩ * (binomialModPLocConst p i).comap ⟨fun w => w.2.1, by fun_prop⟩ *
    (binomialModPLocConst p j).comap ⟨fun w => w.2.2, by fun_prop⟩

theorem mp_T3_apply {X : Type} [TopologicalSpace X] (F : LocallyConstant X (ZMod p)) (i j : ℕ)
    (w : X × ℤ_[p] × ℤ_[p]) : doubleBinomialProductModP p F i j w = F w.1 * PadicBinomialModP p i w.2.1 * PadicBinomialModP p j w.2.2 := rfl

theorem mp_decomp {X : Type} [TopologicalSpace X] [CompactSpace X]
    (h : LocallyConstant (X × ℤ_[p] × ℤ_[p]) (ZMod p)) :
    ∃ (N : ℕ) (F : ℕ → ℕ → LocallyConstant X (ZMod p)),
      h = ∑ i ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range (p ^ N), doubleBinomialProductModP p (F i j) i j := by
  obtain ⟨N, hN⟩ := mp_unif p h
  have hc : ∀ a : ℕ, ∃ c : ℕ → ZMod p, ∀ y, residueIndicatorModP p N a y = ∑ i ∈ Finset.range (p ^ N), c i * PadicBinomialModP p i y :=
    fun a => padicBinomialModP_span p N (residueIndicatorModP p N a) (fun y y' hyy => by unfold residueIndicatorModP; rw [mp_toZModPow_eq p hyy])
  choose c hc using hc
  let G : ℕ → ℕ → LocallyConstant X (ZMod p) := fun a b =>
    h.comap ⟨fun x => (x, (a : ℤ_[p]), (b : ℤ_[p])), by fun_prop⟩
  refine ⟨N, fun i j => ∑ a ∈ Finset.range (p ^ N), ∑ b ∈ Finset.range (p ^ N),
    (c a i * c b j) • G a b, ?_⟩
  ext ⟨x, y, z⟩
  rw [mp_lc_sum_apply]
  simp only [mp_lc_sum_apply, mp_T3_apply, LocallyConstant.smul_apply, smul_eq_mul]
  have rep : h (x, y, z) = ∑ a ∈ Finset.range (p ^ N), ∑ b ∈ Finset.range (p ^ N),
      residueIndicatorModP p N a y * (residueIndicatorModP p N b z * G a b x) := by
    have e1 : ∀ a, ∑ b ∈ Finset.range (p ^ N), residueIndicatorModP p N a y * (residueIndicatorModP p N b z * G a b x) =
        residueIndicatorModP p N a y * G a (PadicInt.toZModPow N z).val x := by
      intro a
      rw [← Finset.mul_sum, sum_residueIndicatorModP_mul p N z (fun b => G a b x)]
    simp only [e1]
    rw [sum_residueIndicatorModP_mul p N y (fun a => G a (PadicInt.toZModPow N z).val x)]
    exact hN x y z _ _ (mp_norm_sub_val p N y) (mp_norm_sub_val p N z)
  rw [rep]
  simp only [hc, Finset.sum_mul, Finset.mul_sum]
  refine (sum_sum_sum_sum_comm _ _).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem eq_zero_of_doubleBinomialProductModP {X : Type} [TopologicalSpace X] [CompactSpace X]
    (nub : LocallyConstant (X × ℤ_[p] × ℤ_[p]) (ZMod p) →+ ZMod p)
    (hall : ∀ j F i, nub (doubleBinomialProductModP p F i j) = 0) : nub = 0 := by
  refine AddMonoidHom.ext fun h => ?_
  obtain ⟨N, F, hF⟩ := mp_decomp p h
  rw [hF, map_sum, AddMonoidHom.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hall j _ i

theorem mergeTwoCoordinatesModP_holds : MergeTwoCoordinatesModP p := by
  intro X _ _ nub hker
  by_contra hne
  have hex : ∃ j, ∃ F i, nub (doubleBinomialProductModP p F i j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (eq_zero_of_doubleBinomialProductModP p nub hall)
  classical
  obtain ⟨F, i0, hne0⟩ := Nat.find_spec hex
  set j0 := Nat.find hex
  have hmin : ∀ j < j0, ∀ F i, nub (doubleBinomialProductModP p F i j) = 0 := fun j hj F i => by
    have := Nat.find_min hex hj
    push Not at this
    exact this F i
  have hi0 : i0 < p ^ i0 := Nat.lt_pow_self hp.out.one_lt
  have hpos : 0 < p ^ i0 := pow_pos hp.out.pos i0
  set k := i0 + p ^ i0 * j0 with hkdef
  have hk : k / p ^ i0 = j0 := by
    rw [hkdef, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi0, zero_add]
  let g : LocallyConstant (X × ℤ_[p]) (ZMod p) :=
    F.comap ⟨Prod.fst, continuous_fst⟩ * (binomialModPLocConst p k).comap ⟨Prod.snd, continuous_snd⟩
  have hg := hker i0 g
  have e : g.comap ⟨fun w => (w.1, w.2.1 + (p : ℤ_[p]) ^ i0 * w.2.2), by fun_prop⟩ =
      ∑ j ∈ Finset.range (j0 + 1), doubleBinomialProductModP p F (k - p ^ i0 * j) j := by
    ext w
    rw [mp_lc_sum_apply]
    simp only [mp_T3_apply]
    show F w.1 * PadicBinomialModP p k (w.2.1 + (p : ℤ_[p]) ^ i0 * w.2.2) = _
    rw [padicBinomialModP_add, hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, map_sum, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun j hj => hmin j (Finset.mem_range.1 hj) _ _), zero_add] at hg
  have hk0 : k - p ^ i0 * j0 = i0 := by omega
  rw [hk0] at hg
  exact hne0 hg

end
end AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃
