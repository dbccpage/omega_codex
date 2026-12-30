import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.FromPresentations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.GroupEigenforms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions
open scoped Pointwise
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def hasTwoEigenformsAt (φ : MulAut F) (V : Subgroup F) (z : F) : Prop :=
  ∃ (j : ℕ) (lam lam' : F → ℤ_[p]) (u u' : ℤ_[p]), Keeps (φ ^ p ^ j : MulAut F) V ∧
    IsHom p V lam ∧ IsHom p V lam' ∧ (∀ x ∈ V, lam ((φ ^ p ^ j : MulAut F) x) = u * lam x) ∧
    (∀ x ∈ V, lam' ((φ ^ p ^ j : MulAut F) x) = u' * lam' x) ∧ u ∈ U2 p ∧ u' ∈ U2 p ∧
    u ≠ u' ∧ lam z ≠ 0 ∧ lam' z ≠ 0

theorem keeps_pow_of_keeps {V : Subgroup F} {T : MulAut F} (h : Keeps T V) (m : ℕ) :
    Keeps (T ^ m) V := by
  induction m with
  | zero => intro x; simp
  | succ m ih => intro x; rw [pow_succ, MulAut.mul_apply, ih, h]

theorem eigenform_pow_of_keeps {V : Subgroup F} {T : MulAut F} (hK : Keeps T V) {lam : F → ℤ_[p]}
    {u : ℤ_[p]} (h : ∀ x ∈ V, lam (T x) = u * lam x) (m : ℕ) :
    ∀ x ∈ V, lam ((T ^ m) x) = u ^ m * lam x := by
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [pow_succ, MulAut.mul_apply, ih _ ((hK x).mpr hx), h x hx]; ring

theorem isHom_mono₂ {V V' : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam)
    (hVV : V' ≤ V) : IsHom p V' lam :=
  ⟨h.1.mono fun _ hx => hVV hx, fun x hx y hy => h.2 x (hVV hx) y (hVV hy)⟩

end Group

theorem U2_mul {a b : ℤ_[p]} (ha : a ∈ U2 p) (hb : b ∈ U2 p) : a * b ∈ U2 p := by
  show ‖a * b - 1‖ ≤ _
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ha)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hb

theorem principalUnits_pow_mem {a : ℤ_[p]} (ha : a ∈ U2 p) (m : ℕ) : a ^ m ∈ U2 p := by
  induction m with
  | zero =>
    show ‖a ^ 0 - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)
    rw [pow_zero, sub_self, norm_zero]; positivity
  | succ m ih => rw [pow_succ]; exact U2_mul p ih ha

theorem U2_pow_inj (hU1 : U1_Cut p) {a b : ℤ_[p]} (ha : a ∈ U2 p) (hb : b ∈ U2 p) (m : ℕ)
    (h : a ^ m = b ^ m) (hm : m ≠ 0) : a = b := by
  have hb1 : ‖b‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    have h1 := PadicInt.nonarchimedean b (-(b - 1))
    rw [show b + -(b - 1) = 1 by ring, norm_one, norm_neg] at h1
    have h2 : ‖b - 1‖ < 1 := lt_of_le_of_lt hb (zpow_lt_one_of_neg₀
      (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num))
    rcases le_max_iff.mp h1 with h3 | h3
    · exact h3
    · linarith
  obtain ⟨v, hv⟩ := (PadicInt.isUnit_iff.mpr hb1).exists_left_inv
  set w := a * v with hw
  have hw1 : w ∈ U2 p := by
    show ‖w - 1‖ ≤ _
    have : w - 1 = ((a - 1) + -(b - 1)) * v := by
      rw [hw]; linear_combination hv
    rw [this, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
    refine (PadicInt.nonarchimedean _ _).trans (max_le ha ?_)
    rw [norm_neg]; exact hb
  have hwm : w ^ m = 1 := by
    rw [hw, mul_pow, h, ← mul_pow, mul_comm, hv, one_pow]
  have := hU1 w hw1 m
  rw [hwm, sub_self, norm_zero] at this
  have hm' : ‖(m : ℤ_[p])‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact_mod_cast hm
  have hw0 : ‖w - 1‖ = 0 := by
    rcases mul_eq_zero.mp this.symm with h4 | h4
    · exact absurd h4 hm'
    · exact h4
  rw [norm_eq_zero, sub_eq_zero] at hw0
  calc a = a * (v * b) := by rw [hv, mul_one]
    _ = w * b := by rw [hw]; ring
    _ = b := by rw [hw0, one_mul]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem hasTwoEigenformsAt_of_le (hU1 : U1_Cut p) {φ : MulAut F} {V V' : Subgroup F} {z : F}
    (h : hasTwoEigenformsAt p φ V z) (hVV : V' ≤ V) (c : ℕ) (hc : Keeps (φ ^ p ^ c : MulAut F) V') :
    hasTwoEigenformsAt p φ V' z := by
  obtain ⟨j, lam, lam', u, u', hK, hl, hl', he, he', hu, hu', hne, hz, hz'⟩ := h
  have hpow : (φ ^ p ^ (j + c) : MulAut F) = (φ ^ p ^ j) ^ (p ^ c) := by
    rw [← pow_mul, pow_add]
  have hpow' : (φ ^ p ^ (j + c) : MulAut F) = (φ ^ p ^ c) ^ (p ^ j) := by
    rw [← pow_mul, pow_add, mul_comm]
  refine ⟨j + c, lam, lam', u ^ p ^ c, u' ^ p ^ c, ?_, isHom_mono₂ p hl hVV,
    isHom_mono₂ p hl' hVV, ?_, ?_, principalUnits_pow_mem p hu _, principalUnits_pow_mem p hu' _, ?_, hz, hz'⟩
  · rw [hpow']; exact keeps_pow_of_keeps hc _
  · intro x hx; rw [hpow]; exact eigenform_pow_of_keeps p hK he _ x (hVV hx)
  · intro x hx; rw [hpow]; exact eigenform_pow_of_keeps p hK he' _ x (hVV hx)
  · intro h
    exact hne (U2_pow_inj p hU1 hu hu' _ h (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

theorem two_open {φ : MulAut F} {V : Subgroup F} {d : F} (h : hasTwoEigenformsAt p φ V d)
    (hV : IsOpen (V : Set F)) (hd : d ∈ V) :
    ∃ O : Set F, IsOpen O ∧ d ∈ O ∧ O ⊆ V ∧ ∀ z ∈ O, hasTwoEigenformsAt p φ V z := by
  obtain ⟨j, lam, lam', u, u', hK, hl, hl', he, he', hu, hu', hne, hz, hz'⟩ := h
  refine ⟨((V : Set F) ∩ lam ⁻¹' {0}ᶜ) ∩ lam' ⁻¹' {0}ᶜ, ?_, ⟨⟨hd, hz⟩, hz'⟩,
    fun x hx => hx.1.1, fun x hx => ⟨j, lam, lam', u, u', hK, hl, hl', he, he', hu, hu', hne,
      hx.1.2, hx.2⟩⟩
  have h1 : IsOpen ((V : Set F) ∩ lam ⁻¹' {0}ᶜ) :=
    hl.1.isOpen_inter_preimage hV isOpen_compl_singleton
  exact (hl'.1.mono Set.inter_subset_left).isOpen_inter_preimage h1 isOpen_compl_singleton

theorem levelSubgroup_anti {V : Subgroup F} {a n : ℕ} (han : a ≤ n) : NN p n V ⊆ NN p a V := by
  intro y hy
  refine ⟨hy.1, fun lam hlam => (hy.2 lam hlam).trans ?_⟩
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simpa using han

theorem exists_isOpen_subgroup_eq_levelSubgroup [IsTopologicalGroup F] {W : Subgroup F} (hW : IsOpen (W : Set F))
    (hAb : HasAbelianisationCoordinates p W) (n : ℕ) : ∃ K : Subgroup F, (K : Set F) = NN p n W ∧ IsOpen (K : Set F) := by
  obtain ⟨⟨h, π, hπ, -, hrep⟩, -⟩ := hAb
  set r : ℝ := (p : ℝ) ^ (-(n : ℤ)) with hr
  have hr0 : 0 < r := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  let K : Subgroup F :=
    { carrier := {y | y ∈ W ∧ ∀ i, ‖π i y‖ ≤ r}
      one_mem' := ⟨W.one_mem, fun i => by rw [isHom_map_one₂ p (hπ i), norm_zero]; exact hr0.le⟩
      mul_mem' := fun {x y} hx hy => ⟨W.mul_mem hx.1 hy.1, fun i => by
        rw [(hπ i).2 x hx.1 y hy.1]
        exact (PadicInt.nonarchimedean _ _).trans (max_le (hx.2 i) (hy.2 i))⟩
      inv_mem' := fun {x} hx => ⟨W.inv_mem hx.1, fun i => by
        rw [isHom_map_inv₃ p (hπ i) hx.1, norm_neg]; exact hx.2 i⟩ }
  have hKN : (K : Set F) = NN p n W := by
    ext y
    constructor
    · rintro ⟨hy, hyi⟩
      refine ⟨hy, fun lam hlam => ?_⟩
      obtain ⟨c, hc⟩ := hrep lam hlam
      rw [hc y hy]
      refine padicInt_norm_sum_le p _ _ hr0.le fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hyi i)
    · rintro ⟨hy, hyl⟩
      exact ⟨hy, fun i => hyl _ (hπ i)⟩
  refine ⟨K, hKN, ?_⟩
  apply Subgroup.isOpen_of_mem_nhds K (g := 1)
  have hV1 : (W : Set F) ∈ nhds (1 : F) := hW.mem_nhds W.one_mem
  have hev : ∀ᶠ y in nhds (1 : F), y ∈ W ∧ ∀ i, ‖π i y‖ ≤ r := by
    refine (Filter.eventually_mem_set.mpr hV1).and (Filter.eventually_all.mpr fun i => ?_)
    have hca : ContinuousAt (π i) 1 := (hπ i).1.continuousAt hV1
    have h0 : π i 1 = 0 := isHom_map_one₂ p (hπ i)
    have hball : Metric.closedBall (π i 1) r ∈ nhds (π i 1) := Metric.closedBall_mem_nhds _ hr0
    filter_upwards [hca.preimage_mem_nhds hball] with y hy
    rw [Set.mem_preimage, Metric.mem_closedBall, h0, dist_zero_right] at hy
    exact hy
  filter_upwards [hev] with y hy
  exact hy

theorem dist_eq_zero_of_coset_indicators [IsTopologicalGroup F] [CompactSpace F] (Q : Dist p F) (K : Subgroup F)
    (hK : IsOpen (K : Set F)) (g : LocallyConstant F ℂ_[p]) (hg : ∀ x, ∀ k ∈ K, g (x * k) = g x)
    (h : ∀ z, g z ≠ 0 → ∀ f : LocallyConstant F ℂ_[p], IsInd p f {x | z⁻¹ * x ∈ K} → Q f = 0) :
    Q g = 0 := by
  classical
  have : Finite (F ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  have := Fintype.ofFinite (F ⧸ K)
  have hKc : IsClopen (K : Set F) := ⟨K.isClosed_of_isOpen hK, hK⟩
  have hcl : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ K} := fun a =>
    hKc.preimage (continuous_const.mul continuous_id)
  let ind : F ⧸ K → LocallyConstant F ℂ_[p] := fun q =>
    LocallyConstant.charFn ℂ_[p] (hcl (Quotient.out q))
  have hind : ∀ q x, ind q x = if (QuotientGroup.mk x : F ⧸ K) = q then 1 else 0 := by
    intro q x
    simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_setOf_eq,
      Pi.one_apply]
    congr 1
    apply propext
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hdec : g = ∑ q, g (Quotient.out q) • ind q := by
    apply LocallyConstant.coe_injective
    have := map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun q => g (Quotient.out q) • ind q) Finset.univ
    have h3 : (⇑(∑ q, g (Quotient.out q) • ind q) : F → ℂ_[p]) =
        ∑ q, ⇑(g (Quotient.out q) • ind q) := this
    rw [h3]
    funext x
    simp only [Finset.sum_apply]
    symm
    refine (Fintype.sum_eq_single (QuotientGroup.mk x : F ⧸ K) fun q hq => ?_).trans ?_
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_neg (Ne.symm hq), smul_zero]
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_pos rfl, smul_eq_mul, mul_one]
      have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk x : F ⧸ K)) : F ⧸ K) =
          QuotientGroup.mk x := QuotientGroup.out_eq' _
      rw [QuotientGroup.eq] at h1
      have h2 := hg x _ (K.inv_mem h1)
      rw [show x * ((Quotient.out (QuotientGroup.mk x : F ⧸ K))⁻¹ * x)⁻¹ =
        Quotient.out (QuotientGroup.mk x : F ⧸ K) by group] at h2
      exact h2
  rw [hdec, map_sum]
  apply Finset.sum_eq_zero
  intro q _
  rw [map_smul, smul_eq_mul]
  by_cases hq : g (Quotient.out q) = 0
  · rw [hq, zero_mul]
  · rw [h _ hq (ind q) (fun x => by
      simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply]
      constructor
      · intro hx; rw [if_pos hx]; rfl
      · intro hx; rw [if_neg hx]), mul_zero]

theorem exists_openNormalSubgroup_mul_invariant [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] {Y : Type}
    (f : LocallyConstant F Y) :
    ∃ N : OpenNormalSubgroup F, ∀ x, ∀ k ∈ (N : Subgroup F), f (x * k) = f x := by
  classical
  have hW : ∀ y : Y, ∃ W ∈ nhds (1 : F), f ⁻¹' {y} * W ⊆ f ⁻¹' {y} := by
    intro y
    have hc := f.isLocallyConstant.isClopen_fiber y
    exact compact_open_separated_mul_right hc.isClosed.isCompact hc.isOpen le_rfl
  choose W hW1 hW2 using hW
  set T := f.range_finite.toFinset with hT
  have hmem : (⋂ y ∈ T, W y) ∈ nhds (1 : F) := (Filter.biInter_finset_mem T).mpr fun y _ => hW1 y
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_interior (s := ⋂ y ∈ T, W y)) (mem_interior_iff_mem_nhds.mpr hmem)
  refine ⟨N, fun x k hk => ?_⟩
  have hk' := interior_subset (hN hk)
  rw [Set.mem_iInter₂] at hk'
  have hk2 := hk' (f x) (by rw [hT, Set.Finite.mem_toFinset]; exact ⟨x, rfl⟩)
  have := hW2 (f x) (Set.mul_mem_mul (show x ∈ f ⁻¹' {f x} from rfl) hk2)
  exact this

end Group
end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
