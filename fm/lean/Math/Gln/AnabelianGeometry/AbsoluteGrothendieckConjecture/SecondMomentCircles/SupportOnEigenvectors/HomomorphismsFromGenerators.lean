import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

def isAbelianPPowerBasis {ι : Type} (V : Subgroup F) (e : ι → V) : Prop :=
  ∀ (m : ℕ) (α : ι → ZMod (p ^ m)), ∃! t : V →* Multiplicative (ZMod (p ^ m)),
    IsLocallyConstant t ∧ ∀ i, t (e i) = Multiplicative.ofAdd (α i)

instance instNeZeroPrimePowGenerators (m : ℕ) : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem isPGroup_multiplicative_zmod_pow₃ (m : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ m))) := by
  apply IsPGroup.of_card (n := m)
  rw [show Nat.card (Multiplicative (ZMod (p ^ m))) = Nat.card (ZMod (p ^ m)) from rfl,
    Nat.card_zmod]

theorem isHom_map_one₂ {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) : lam 1 = 0 := by
  have := h.2 1 V.one_mem 1 V.one_mem
  simpa using this

theorem isHom_map_inv₃ {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) {x : F}
    (hx : x ∈ V) : lam x⁻¹ = -lam x := by
  have := h.2 x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, isHom_map_one₂ p h] at this
  linear_combination -this

theorem isHom_map_pow₂ {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) {x : F}
    (hx : x ∈ V) (n : ℕ) : lam (x ^ n) = n * lam x := by
  induction n with
  | zero => simp [isHom_map_one₂ p h]
  | succ n ih =>
    rw [pow_succ, h.2 _ (V.pow_mem hx n) _ hx, ih]
    push_cast; ring

def homReductionModPow {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) (m : ℕ) :
    V →* Multiplicative (ZMod (p ^ m)) where
  toFun y := Multiplicative.ofAdd (PadicInt.toZModPow m (lam y))
  map_one' := by simp [isHom_map_one₂ p h]
  map_mul' y y' := by
    simp only [Subgroup.coe_mul, h.2 y y.2 y' y'.2, map_add, ofAdd_add]

theorem homReductionModPow_apply {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) (m : ℕ) (y : V) :
    homReductionModPow p h m y = Multiplicative.ofAdd (PadicInt.toZModPow m (lam y)) := rfl

theorem isLocallyConstant_toZModPow₄ (m : ℕ) :
    IsLocallyConstant (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 : y - x ∈ RingHom.ker (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; exact hy.le
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  exact h1

theorem toZModPow_eq_zero_iff_norm_le {x : ℤ_[p]} {m : ℕ} :
    PadicInt.toZModPow m x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem red_lc {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) (m : ℕ) :
    IsLocallyConstant (homReductionModPow p h m) := by
  have hc : Continuous (fun y : V => lam y) := h.1.domRestrict
  show IsLocallyConstant (fun y : V => Multiplicative.ofAdd (PadicInt.toZModPow m (lam y)))
  exact ((isLocallyConstant_toZModPow₄ p m).comp_continuous hc).comp Multiplicative.ofAdd

theorem zmodHom_ext_of_isAbelianPPowerBasis {ι : Type} {V : Subgroup F} {e : ι → V} (hG : isAbelianPPowerBasis p V e) {m : ℕ}
    {t t' : V →* Multiplicative (ZMod (p ^ m))} (ht : IsLocallyConstant t)
    (ht' : IsLocallyConstant t') (he : ∀ i, t (e i) = t' (e i)) : t = t' := by
  obtain ⟨t0, -, hu⟩ := hG m (fun i => Multiplicative.toAdd (t (e i)))
  have h1 := hu t ⟨ht, fun i => rfl⟩
  have h2 := hu t' ⟨ht', fun i => by rw [← he i]; rfl⟩
  rw [h1, h2]

theorem isHom_ext_of_isAbelianPPowerBasis {ι : Type} {V : Subgroup F} {e : ι → V} (hG : isAbelianPPowerBasis p V e)
    {lam lam' : F → ℤ_[p]} (h : IsHom p V lam) (h' : IsHom p V lam')
    (he : ∀ i, lam (e i) = lam' (e i)) : ∀ x ∈ V, lam x = lam' x := by
  intro x hx
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  have := zmodHom_ext_of_isAbelianPPowerBasis p hG (red_lc p h m) (red_lc p h' m)
    (fun i => by rw [homReductionModPow_apply, homReductionModPow_apply, he i])
  have := DFunLike.congr_fun this ⟨x, hx⟩
  rw [homReductionModPow_apply, homReductionModPow_apply] at this
  exact Multiplicative.ofAdd.injective this

theorem exists_isHom_of_isAbelianPPowerBasis {ι : Type} {V : Subgroup F} {e : ι → V} (hG : isAbelianPPowerBasis p V e)
    (c : ι → ℤ_[p]) : ∃ lam : F → ℤ_[p], IsHom p V lam ∧ ∀ i, lam (e i) = c i := by
  classical
  choose t ht hu using fun m => hG m (fun i => PadicInt.toZModPow m (c i))
  have hcomp : ∀ (m : ℕ) (y : V),
      ((Multiplicative.toAdd (t (m + 1) y) : ZMod (p ^ (m + 1))).cast : ZMod (p ^ m)) =
        Multiplicative.toAdd (t m y) := by
    intro m y
    let cM : Multiplicative (ZMod (p ^ (m + 1))) →* Multiplicative (ZMod (p ^ m)) :=
      AddMonoidHom.toMultiplicative
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).toAddMonoidHom
    have hlc : IsLocallyConstant (cM.comp (t (m + 1))) := (ht (m + 1)).1.comp _
    have heq := hu m (cM.comp (t (m + 1))) ⟨hlc, fun i => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, (ht (m + 1)).2 i, cM]
      simp⟩
    have := DFunLike.congr_fun heq y
    simp only [MonoidHom.coe_comp, Function.comp_apply, cM] at this
    rw [← this]
    simp
  have hdvd : ∀ (y : V) (m : ℕ), (p : ℤ) ^ m ∣
      ((Multiplicative.toAdd (t (m + 1) y)).val : ℤ) - ((Multiplicative.toAdd (t m y)).val : ℤ) := by
    intro y m
    have h1 := hcomp m y
    rw [ZMod.cast_eq_val] at h1
    have h2 : (((Multiplicative.toAdd (t m y)).val : ℤ) : ZMod (p ^ m)) =
        (((Multiplicative.toAdd (t (m + 1) y)).val : ℤ) : ZMod (p ^ m)) := by
      push_cast; rw [ZMod.natCast_zmod_val, h1]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
    exact_mod_cast this
  let L : F → ℤ_[p] := fun x => if hx : x ∈ V then
      PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
        (fun m => ((Multiplicative.toAdd (t m ⟨x, hx⟩)).val : ℤ)) p (hdvd ⟨x, hx⟩)) else 0
  have hL : ∀ (y : V) (m : ℕ), PadicInt.toZModPow m (L y) = Multiplicative.toAdd (t m y) := by
    intro y m
    simp only [L, dif_pos y.2]
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (hdvd ⟨(y : F), y.2⟩)]
    simp
  have hadd : ∀ x ∈ V, ∀ y ∈ V, L (x * y) = L x + L y := by
    intro x hx y hy
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    have h1 := hL ⟨x * y, V.mul_mem hx hy⟩ m
    rw [map_add, hL ⟨x, hx⟩ m, hL ⟨y, hy⟩ m]
    rw [show (⟨x * y, V.mul_mem hx hy⟩ : V) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul,
      toAdd_mul] at h1
    exact h1
  have hcont : ContinuousOn L V := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    filter_upwards [(ht m).1.eventually_eq y] with y' hy'
    rw [dist_eq_norm]
    have : PadicInt.toZModPow m (L y' - L y) = 0 := by
      rw [map_sub, hL y' m, hL y m, hy', sub_self]
    rw [toZModPow_eq_zero_iff_norm_le] at this
    exact lt_of_le_of_lt this hm
  refine ⟨L, ⟨hcont, hadd⟩, fun i => ?_⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [hL (e i) m, (ht m).2 i]
  rfl

theorem padicInt_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → ℤ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (PadicInt.nonarchimedean _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isHom_comb {ι : Type} [Fintype ι] {V : Subgroup F} (f : ι → F → ℤ_[p])
    (hf : ∀ i, IsHom p V (f i)) (c : ι → ℤ_[p]) : IsHom p V (fun x => ∑ i, c i * f i x) :=
  ⟨continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hf i).1,
   fun x hx y hy => by simp only [(hf _).2 x hx y hy, mul_add, Finset.sum_add_distrib]⟩

theorem exists_dual_homs {ι : Type} [Fintype ι] [DecidableEq ι] {V : Subgroup F} {e : ι → V}
    (hG : isAbelianPPowerBasis p V e) :
    ∃ π : ι → F → ℤ_[p], (∀ i, IsHom p V (π i)) ∧ (∀ i j, π i (e j) = if j = i then 1 else 0) ∧
      ∀ lam, IsHom p V lam → ∀ x ∈ V, lam x = ∑ i, lam (e i) * π i x := by
  choose π hπ he using fun i => exists_isHom_of_isAbelianPPowerBasis p hG (fun j => if j = i then (1 : ℤ_[p]) else 0)
  refine ⟨π, hπ, he, fun lam hlam x hx => ?_⟩
  refine isHom_ext_of_isAbelianPPowerBasis p hG hlam (isHom_comb p π hπ _) (fun j => ?_) x hx
  simp [he]

theorem exists_coords_eq_of_dual_homs [IsTopologicalGroup F] [CompactSpace F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {e : ι → V} (π : ι → F → ℤ_[p])
    (hπ : ∀ i, IsHom p V (π i)) (he : ∀ i j, π i (e j) = if j = i then 1 else 0)
    (a : ι → ℤ_[p]) : ∃ x ∈ V, ∀ i, π i x = a i := by
  let P : V → (ι → ℤ_[p]) := fun y i => π i y
  have hPc : Continuous P := continuous_pi fun i => (hπ i).1.domRestrict
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hcl : IsClosed (Set.range P) := (isCompact_range hPc).isClosed
  let S : AddSubmonoid (ι → ℤ_[p]) :=
    { carrier := Set.range P
      zero_mem' := ⟨1, by funext i; simp [P, isHom_map_one₂ p (hπ i)]⟩
      add_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
        exact ⟨y * y', by funext i; simp [P, (hπ i).2 y y.2 y' y'.2]⟩ }
  have hmem : ∀ n : ι → ℕ, (fun i => ((n i : ℕ) : ℤ_[p])) ∈ Set.range P := by
    intro n
    have h1 : (fun i => ((n i : ℕ) : ℤ_[p])) = ∑ j, n j • P (e j) := by
      funext i; simp [P, he, Finset.sum_apply]
    show _ ∈ S
    rw [h1]
    exact AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ (by exact Set.mem_range_self (e j)) _
  have hlim : Filter.Tendsto (fun k : ℕ => fun i => ((PadicInt.appr (a i) k : ℕ) : ℤ_[p]))
      Filter.atTop (nhds a) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have h1 := PadicInt.appr_spec k (a i)
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at h1
    refine lt_of_le_of_lt (h1.trans ?_) hN
    apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    simpa using hk
  obtain ⟨y, hy⟩ := hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => hmem _)
  exact ⟨y, y.2, fun i => congr_fun hy i⟩

theorem hasAbelianisationCoordinates_of_isAbelianPPowerBasis [IsTopologicalGroup F] [CompactSpace F] {ι : Type} [Fintype ι]
    [DecidableEq ι] {V : Subgroup F} (hV : IsOpen (V : Set F)) {e : ι → V}
    (hG : isAbelianPPowerBasis p V e) : HasAbelianisationCoordinates p V := by
  obtain ⟨π, hπ, he, hrep⟩ := exists_dual_homs p hG
  refine ⟨⟨Fintype.card ι, fun i => π ((Fintype.equivFin ι).symm i), fun i => hπ _,
    fun a => ?_, fun lam hlam => ⟨fun i => lam (e ((Fintype.equivFin ι).symm i)),
      fun x hx => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx, hxa⟩ := exists_coords_eq_of_dual_homs p hV π hπ he (fun i => a (Fintype.equivFin ι i))
    exact ⟨x, hx, fun i => by simp [hxa]⟩
  · rw [hrep lam hlam x hx]
    exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => lam (e i) * π i x)).symm
  · intro n t ht x hx
    obtain ⟨lam, hlam, hle⟩ :=
      exists_isHom_of_isAbelianPPowerBasis p hG (fun i => (((Multiplicative.toAdd (t (e i))).val : ℕ) : ℤ_[p]))
    have heq : t = homReductionModPow p hlam n := zmodHom_ext_of_isAbelianPPowerBasis p hG ht (red_lc p hlam n) (fun i => by
      rw [homReductionModPow_apply, hle, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd])
    rw [heq, homReductionModPow_apply]
    have h1 := hx.2 lam hlam
    rw [← toZModPow_eq_zero_iff_norm_le] at h1
    rw [h1, ofAdd_zero]

end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
