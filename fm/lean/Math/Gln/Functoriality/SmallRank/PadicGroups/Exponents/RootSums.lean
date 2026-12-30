import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.AdjacentChambers
import Gln.Functoriality.SmallRank.PadicGroups.Exponents.JacquetModules
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G2
open AdelicSymplecticBasics G1 G4
variable {n : ℕ}
def mm (a b : DoubledIndex₂ n) : ℤ := if b = a.swap then 2 else 1
theorem rootSums_mm_comm (a b : DoubledIndex₂ n) : mm a b = mm b a := by
  unfold mm; congr 1; exact propext ⟨fun h => by simp [h], fun h => by simp [h]⟩
def ModulusRootSum (lam l₁ l₂ μ : Fin n → ℤ) : ℤ := ∑ a, ∑ b,
  if wtL lam b < wtL lam a ∧ wtL l₁ b ≤ wtL l₁ a ∧ wtL l₂ a = wtL l₂ b then (wtL μ a - wtL μ b) * mm a b else 0
@[simp] theorem doubledWeight_zero (a : DoubledIndex₂ n) : wtL (0 : Fin n → ℤ) a = 0 := by cases a <;> simp [wtL]
theorem sym_zero (g : DoubledIndex₂ n → DoubledIndex₂ n → ℤ) (h : ∀ a b, g a b + g b a = 0) : ∑ a, ∑ b, g a b = 0 := by
  have : ∑ a, ∑ b, g a b + ∑ a, ∑ b, g b a = 0 := by
    simp only [← Finset.sum_add_distrib, h, Finset.sum_const_zero]
  rw [Finset.sum_comm (f := fun a b => g b a)] at this; omega
theorem modulusRootSum_key {lam ν : Fin n → ℤ} (h : ∀ a b, wtL lam a = wtL lam b → wtL ν a = wtL ν b) (μ) :
    ModulusRootSum μ 0 ν μ + ModulusRootSum lam 0 ν μ + ModulusRootSum μ 0 lam μ = 2 * ModulusRootSum μ lam ν μ := by
  rw [← sub_eq_zero]
  simp only [ModulusRootSum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sym_zero _ fun a b => ?_
  have := h a b
  rw [rootSums_mm_comm b a]
  simp only [doubledWeight_zero, le_refl, true_and]
  generalize mm a b = m, wtL μ a = x, wtL μ b = y, wtL lam a = l, wtL lam b = l', wtL ν a = s, wtL ν b = s' at *
  by_cases e : s = s'
  · subst e
    rcases lt_trichotomy x y with c | c | c <;> rcases lt_trichotomy l l' with d | d | d <;>
      simp [c, d, d.le, lt_asymm, ne_of_lt, ne_of_gt, not_le_of_gt] <;> ring
  · have : l ≠ l' := fun c => e (this c)
    simp [e, Ne.symm e, this, this.symm]
theorem SM_eq_of_weight_perm (π : Equiv.Perm (DoubledIndex₂ n)) (hπ : ∀ a, π a.swap = (π a).swap) {a a' b b' c c' d d' : Fin n → ℤ}
    (ha : ∀ x, wtL a' x = wtL a (π x)) (hb : ∀ x, wtL b' x = wtL b (π x))
    (hc : ∀ x, wtL c' x = wtL c (π x)) (hd : ∀ x, wtL d' x = wtL d (π x)) :
    ModulusRootSum a' b' c' d' = ModulusRootSum a b c d := by
  unfold ModulusRootSum
  refine Fintype.sum_equiv π _ _ fun x => Fintype.sum_equiv π _ _ fun y => ?_
  simp only [ha, hb, hc, hd, mm, ← hπ, π.injective.eq_iff]
theorem SM_eq_of_weight_refinement {lam ν μ : Fin n → ℤ}
    (h : ∀ a b, wtL ν a = wtL ν b → wtL μ b < wtL μ a → wtL lam b < wtL lam a) :
    ModulusRootSum μ 0 ν μ = ModulusRootSum lam 0 ν μ := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 := h a b; have h2 := h b a
  simp only [doubledWeight_zero, le_refl, true_and]
  split_ifs with c d d
  · rfl
  · omega
  · rw [show wtL μ a = wtL μ b by omega]; simp
  · rfl
theorem SM_eq_two_mul_sum_sign (lam ν μ : Fin n → ℤ) : ModulusRootSum lam 0 ν μ = 2 * ∑ x, μ x * ∑ y,
    ((if ν x = ν y then (lam x - lam y).sign else 0) +
      if ν x = -ν y then (if y = x then 2 else 1) * (lam x + lam y).sign else 0) := by
  have : ModulusRootSum lam 0 ν μ = ∑ a, ∑ b, wtL μ a * if wtL ν a = wtL ν b then mm a b * (wtL lam a - wtL lam b).sign else 0 := by
    rw [← sub_eq_zero]
    simp only [ModulusRootSum, ← Finset.sum_sub_distrib]
    refine sym_zero _ fun a b => ?_
    rw [rootSums_mm_comm b a]
    simp only [doubledWeight_zero, le_refl, true_and]
    generalize mm a b = m, wtL μ a = x, wtL μ b = y, wtL lam a = l, wtL lam b = l', wtL ν a = s, wtL ν b = s' at *
    by_cases e : s = s'
    · subst e
      rcases lt_trichotomy l l' with d | d | d
      · simp [d, lt_asymm d, Int.sign_eq_one_of_pos (sub_pos.2 d), Int.sign_eq_neg_one_of_neg (sub_neg.2 d)]; ring
      · simp [d]
      · simp [d, lt_asymm d, Int.sign_eq_one_of_pos (sub_pos.2 d), Int.sign_eq_neg_one_of_neg (sub_neg.2 d)]; ring
    · simp [e, Ne.symm e]
  rw [this, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [wtL, mm, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, reduceCtorEq, if_false,
    Sum.inl.injEq, Sum.inr.injEq, neg_neg, neg_eq_iff_eq_neg (a := ν x), one_mul, sub_neg_eq_add]
  rw [show -lam x - lam y = -(lam x + lam y) by ring, show -lam x + lam y = -(lam x - lam y) by ring,
    Int.sign_neg, Int.sign_neg]
  split_ifs <;> ring
theorem SM_zero_zero_eq_sum_card {lam : Fin n → ℤ} (h : ∀ a, 0 ≤ lam a) (μ) : ModulusRootSum lam 0 0 μ = ∑ x, if 0 < lam x then μ x *
    (4 * (Finset.univ.filter fun a => lam a < lam x).card +
      2 * (Finset.univ.filter fun a => lam a = lam x).card + 2) else 0 := by
  rw [SM_eq_two_mul_sum_sign, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.zero_apply, neg_zero, if_true, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  split_ifs with c
  · have : (2 : ℤ) = ∑ y, if y = x then 2 else 0 := by simp
    rw [mul_left_comm]; congr 1
    nth_rewrite 4 [this]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Int.sign_eq_one_of_pos (show 0 < lam x + lam y by have := h y; omega)]
    by_cases e : y = x
    · simp [e]
    rcases lt_trichotomy (lam y) (lam x) with d | d | d
    · simp [e, d, d.ne, Int.sign_eq_one_of_pos (sub_pos.2 d)]
    · simp [e, d]
    · simp [e, d.ne', lt_asymm d, Int.sign_eq_neg_one_of_neg (sub_neg.2 d)]
  · rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    intro y _
    have : lam x = 0 := by have := h x; omega
    by_cases e : y = x <;> simp [e, this]
theorem SM_zero_one_eq_sum_card_sub (lam μ : Fin n → ℤ) : ModulusRootSum lam 0 (fun _ => 1) μ = ∑ x, μ x * 2 *
    ((Finset.univ.filter fun a => lam a < lam x).card - (Finset.univ.filter fun a => lam x < lam a).card) := by
  rw [SM_eq_two_mul_sum_sign, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [if_true, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  rw [← mul_assoc, mul_comm 2]; congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy (lam y) (lam x) with d | d | d
  · simp [d, lt_asymm d, Int.sign_eq_one_of_pos (sub_pos.2 d)]
  · simp [d]
  · simp [d, lt_asymm d, Int.sign_eq_neg_one_of_neg (sub_neg.2 d)]
def rg (n : ℕ) : Fin n → ℤ := fun a => (n : ℤ) - a
theorem card_filter_regularWeight_lt (x : Fin n) : ((Finset.univ.filter fun a => rg n a < rg n x).card : ℤ) = n - 1 - x := by
  rw [show (Finset.univ.filter fun a => rg n a < rg n x) = Finset.Ioi x by
    ext a; simp [rg], Fin.card_Ioi]
  have := x.2; omega
theorem card_filter_rg_lt_eq (x : Fin n) : ((Finset.univ.filter fun a => rg n x < rg n a).card : ℤ) = x := by
  rw [show (Finset.univ.filter fun a => rg n x < rg n a) = Finset.Iio x by
    ext a; simp [rg], Fin.card_Iio]
theorem regularWeight_lt_of_fundamentalWeight_lt (i : ℕ) (a b : DoubledIndex₂ n) (h : wtL (om n i) b < wtL (om n i) a) : wtL (rg n) b < wtL (rg n) a := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [wtL, om, rg, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> split_ifs at h <;> omega
theorem SM_om_zero_zero_eq_sum (i : ℕ) : ModulusRootSum (om n i) 0 0 (om n i) = ∑ x : Fin n, 4 * ((n : ℤ) - x) * om n i x := by
  rw [SM_eq_of_weight_refinement fun a b _ => regularWeight_lt_of_fundamentalWeight_lt i a b, SM_zero_zero_eq_sum_card fun a => by have := a.2; simp only [rg]; omega]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (by have := x.2; simp only [rg]; omega), card_filter_regularWeight_lt,
    show (Finset.univ.filter fun a => rg n a = rg n x) = {x} by ext a; simp [rg, Fin.ext_iff]]
  simp; ring
theorem SM_om_zero_one_eq_sum (i : ℕ) : ModulusRootSum (om n i) 0 (fun _ => 1) (om n i) =
    ∑ x : Fin n, 2 * ((n : ℤ) - 1 - 2 * x) * om n i x := by
  rw [SM_eq_of_weight_refinement fun a b _ => regularWeight_lt_of_fundamentalWeight_lt i a b, SM_zero_one_eq_sum_card_sub]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [card_filter_regularWeight_lt, card_filter_rg_lt_eq]; ring
theorem SM_eq_two_mul_sum_blocks (β : Blocks n) {lam : Fin n → ℤ} (h : ∀ a, 0 < lam a)
    (h' : ∀ a b, lam a = lam b ↔ β.blk a = β.blk b) (μ) : ModulusRootSum μ 0 lam μ =
    2 * ∑ i, ∑ a : β.B i, ∑ b : β.B i, if μ b.1 < μ a.1 then μ a.1 - μ b.1 else 0 := by
  have e : ∑ i, ∑ a : β.B i, ∑ b : β.B i, (if μ b.1 < μ a.1 then μ a.1 - μ b.1 else 0) =
      ∑ a, ∑ b, if μ b < μ a ∧ lam a = lam b then μ a - μ b else 0 := by
    rw [← Fintype.sum_fiberwise β.blk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_subtype (Finset.univ.filter fun b => β.blk b = i) (by simp)
      (fun b => if μ b < μ a.1 then μ a.1 - μ b else 0), Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [h', a.2, eq_comm (a := i)]
    split_ifs <;> tauto
  rw [e, two_mul]
  nth_rewrite 2 [Finset.sum_comm]
  simp only [ModulusRootSum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have := h x; have := h y
  simp only [wtL, mm, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, reduceCtorEq, if_false,
    Pi.zero_apply, neg_zero, le_refl, true_and, mul_one]
  split_ifs <;> omega
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem mod_eq (hm : StMod n v) (lam l₁ l₂ μ : Fin n → ℤ) :
    ∃ c, IsMod (localUnipotentRadicalSp v lam ⊓ parabolicSp v l₁ ⊓ leviSp v l₂) (tt v μ) c ∧
      (c : ℝ) = qv v ^ (-(ModulusRootSum lam l₁ l₂ μ : ℝ) / 2) := by
  obtain ⟨c, a, b⟩ := hm.1 lam l₁ l₂ μ
  refine ⟨c, a, ?_⟩
  have : (c : ℝ) ^ 2 = qv v ^ (-ModulusRootSum lam l₁ l₂ μ) := by
    rw [b, ModulusRootSum, ← Finset.sum_neg_distrib, ← q_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, ← q_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs <;> simp [mm, *, ← neg_mul]
  rw [← Real.sqrt_sq c.coe_nonneg, this, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ v).le]
  congr 1; push_cast; ring
end SymplecticTransfer.G2
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G2
open AdelicSymplecticBasics G1 G4
open Polynomial
theorem isMod_comap {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (φ : G →* H) (hφ : IsClosedEmbedding φ) {V : Subgroup H} (hV : ∀ g ∈ V, ∃ x, φ x = g) {t : G} {c}
    (h : IsMod V (φ t) c) : IsMod (V.comap φ) t c := by
  obtain ⟨μ, hμ, h⟩ := h
  let f : V.comap φ →* V := (φ.comp (V.comap φ).subtype).codRestrict V fun x => x.2
  have hf : Function.Bijective f := ⟨fun a b e => Subtype.ext (hφ.injective (congrArg Subtype.val e)),
    fun g => let ⟨x, hx⟩ := hV g g.2; ⟨⟨x, by rw [Subgroup.mem_comap, hx]; exact g.2⟩, Subtype.ext hx⟩⟩
  let e0 := (MulEquiv.ofBijective f hf).symm
  have k : ∀ y : V, φ (e0 y).1 = y.1 := fun y =>
    congrArg Subtype.val ((MulEquiv.ofBijective f hf).apply_symm_apply y)
  let e : V ≃ₜ* V.comap φ := { e0 with
    continuous_toFun := continuous_induced_rng.2 (hφ.isInducing.continuous_iff.2
      (continuous_subtype_val.congr fun y => (k y).symm))
    continuous_invFun := continuous_induced_rng.2 (hφ.continuous.comp continuous_subtype_val) }
  refine ⟨μ.map e, e.isHaarMeasure_map μ, fun s hs => ?_⟩
  have m := e.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ)
  change ∀ s, μ.map e s = μ (e0 ⁻¹' s) at m
  rw [m, m]
  convert h (φ '' s) (hφ.measurableEmbedding.measurableSet_image.2 hs) using 3 <;> ext y <;>
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] <;> rw [← k y]
  · rw [← map_inv, ← map_mul, ← map_mul, hφ.injective.mem_set_image]
  · rw [hφ.injective.mem_set_image]
theorem mem_doubleCoset_iff_exists_mul₂ {G : Type} [Group G] {P Q : Subgroup G} {w g : G} :
    g ∈ (P : Set G) * {w} * (Q : Set G) ↔ ∃ p ∈ P, ∃ q ∈ Q, g = p * w * q := by
  simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩; exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩; exact ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem wt_pw' {π : Equiv.Perm (DoubledIndex₂ n)} (h : ∀ a, π a.swap = (π a).swap) (lam : Fin n → ℤ) (a) :
    wtL (pw π.symm lam) a = wtL lam (π.symm a) := by
  rcases a with a | a
  · rfl
  · have : π.symm (.inr a) = (π.symm (.inl a)).swap := by
      apply π.injective; rw [h]; simp
    rw [this, doubledWeight_swap]; rfl
theorem signedPerm_conj_mem_parabolicSp_iff {w g : Sp n (Fv F v)} {π ε} (h : IsSignedPermutationOf w π ε) (lam) :
    w * g * w⁻¹ ∈ parabolicSp v lam ↔ g ∈ parabolicSp v (pw π.symm lam) := by
  simp only [mem_parabolicSp, h.conj, wt_pw' h.swap, mul_eq_zero, h.ne, false_or]
  exact ⟨fun H a b c => by simpa using H _ _ c, fun H a b c => H _ _ (by simpa using c)⟩
theorem pj_mem_leviSp_of_mem_leviSp {lam ν} {g : Sp n (Fv F v)} (hg : g ∈ parabolicSp v lam) (h : g ∈ leviSp v ν) :
    pj lam g ∈ leviSp v ν := mem_leviSp.2 fun a b c => by
  rw [leviProjection_apply hg, mem_leviSp.1 h a b c, ite_self]
theorem par_zero (g : Sp n (Fv F v)) : g ∈ parabolicSp v (0 : Fin n → ℤ) := mem_parabolicSp.2 fun a b c => by simp at c
theorem lev_zero (g : Sp n (Fv F v)) : g ∈ leviSp v (0 : Fin n → ℤ) := mem_leviSp.2 fun a b c => by simp at c
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : G →* Sp n (Fv F v)} {ν lam μ : Fin n → ℤ}
theorem exh (hφ : IsClosedEmbedding φ) (μ) (C : Set G) (hC : IsCompact C) (h : C ⊆ (localUnipotentRadicalSp v μ).comap φ) :
    ∃ J : Subgroup G, J ≤ (localUnipotentRadicalSp v μ).comap φ ∧ IsCompact (J : Set G) ∧ C ⊆ (J : Set G) := by
  obtain ⟨k, hk⟩ := cpt_conj (lam := μ) (hC.image hφ.continuous) (by rintro _ ⟨x, hx, rfl⟩; exact h hx)
  refine ⟨(localUnipotentRadicalSp v μ ⊓ (Kv n v).comap (MulAut.conj (tt v (k • μ))).toMonoidHom).comap φ,
    Subgroup.comap_mono inf_le_left, hφ.isCompact_preimage (IsCompact.inter_left ?_ (uSp_closed _)),
    fun x hx => ⟨h hx, hk _ ⟨x, hx, rfl⟩⟩⟩
  exact ((Homeomorph.mulLeft _).trans (Homeomorph.mulRight (tt v (k • μ))⁻¹)).isClosedEmbedding.isCompact_preimage
    isCompact_integralSp
theorem isClosed_parabolic_inf_mul_radical (hφ : IsClosedEmbedding φ) (hr : ∀ g, g ∈ leviSp v ν ↔ ∃ x, φ x = g) (l μ) :
    IsClosed ((((parabolicSp v μ).comap φ ⊓ (parabolicSp v l).comap φ : Subgroup G) : Set G) *
      ((localUnipotentRadicalSp v μ).comap φ : Set G)) := by
  have : (((parabolicSp v μ).comap φ ⊓ (parabolicSp v l).comap φ : Subgroup G) : Set G) * ((localUnipotentRadicalSp v μ).comap φ : Set G) =
      φ ⁻¹' (parabolicSp v μ ∩ ⋂ a, ⋂ b, ⋂ _ : wtL μ a = wtL μ b, ⋂ _ : wtL l a < wtL l b, {g | g.val a b = 0}) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, u, hu, rfl⟩
      have hu' : φ u ∈ localUnipotentRadicalSp v μ := hu
      have : φ (x * u) ∈ parabolicSp v μ := by rw [map_mul]; exact mul_mem h1 (uSp_le _ hu')
      refine ⟨this, fun a b c d => ?_⟩
      have e := leviProjection_apply this a b
      rw [if_pos c, map_mul, leviProjection_mul h1 (uSp_le _ hu'), pj_eq_one_of_mem_uSp hu', mul_one] at e
      rw [map_mul, ← e]
      exact mem_parabolicSp.1 (pj_mem_parabolicSp_of_mem_parabolicSp h1 h2) a b d
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := (hr _).1 (pj_mem_leviSp_of_mem_leviSp h1 ((hr _).2 ⟨g, rfl⟩))
      refine ⟨x, ⟨?_, ?_⟩, x⁻¹ * g, ?_, by simp⟩
      · change φ x ∈ parabolicSp v μ; rw [hx]; exact pj_mem_parabolicSp h1
      · change φ x ∈ parabolicSp v l; rw [hx]
        refine mem_parabolicSp.2 fun a b c => ?_
        rw [leviProjection_apply h1]; split_ifs with d
        exacts [h2 a b d c, rfl]
      · change φ (x⁻¹ * g) ∈ localUnipotentRadicalSp v μ
        rw [map_mul, map_inv, hx]; exact pj_inv_mul_mem_uSp h1
  rw [this]
  exact ((parabolicSp_closed _).inter (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (continuous_symplectic_entry a b) continuous_const)).preimage hφ.continuous
theorem mod_G (hm : StMod n v) (hφ : IsClosedEmbedding φ) (hr : ∀ g, g ∈ leviSp v ν ↔ ∃ x, φ x = g) {t : G}
    (ht : φ t = tt v μ) (l) : ∃ c, IsMod ((localUnipotentRadicalSp v μ).comap φ ⊓ (parabolicSp v l).comap φ) t c ∧
      (c : ℝ) = qv v ^ (-(ModulusRootSum μ l ν μ : ℝ) / 2) := by
  obtain ⟨c, a, b⟩ := mod_eq hm μ l ν μ
  refine ⟨c, ?_, b⟩
  convert isMod_comap φ hφ (V := localUnipotentRadicalSp v μ ⊓ parabolicSp v l ⊓ leviSp v ν) (fun g hg => (hr g).1 hg.2) (ht ▸ a) using 1
  ext x; exact ⟨fun h => ⟨h, (hr _).2 ⟨x, rfl⟩⟩, fun h => h.1⟩
theorem core (geo : InGeo) (bru : LeviBruhatDecomposition v n) (hm : StMod n v) (hφ : IsClosedEmbedding φ)
    (hr : ∀ g, g ∈ leviSp v ν ↔ ∃ x, φ x = g) (hν : ∀ a b, wtL lam a = wtL lam b → wtL ν a = wtL ν b)
    {t : G} (ht : φ t = tt v μ) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (E : Representation ℂ ((parabolicSp v lam).comap φ) Y) (hE : Smooth E) (R : ℂ → Prop)
    (H : ∀ (π : Equiv.Perm (DoubledIndex₂ n)) (μ' : Fin n → ℤ) (t' : (parabolicSp v lam).comap φ),
      (∀ a, wtL ν (π a) = wtL ν a) → (∀ a, wtL μ' a = wtL μ (π a)) → φ t' = tt v μ' →
      ∃ p : ℂ[X], (∀ x, p.eval x = 0 →
        R ((qv v ^ (((ModulusRootSum lam 0 ν μ' : ℝ) + ModulusRootSum μ' 0 lam μ' - ModulusRootSum μ 0 ν μ) / 4) : ℝ) * x)) ∧
      ∀ y, aeval (E t') p y ∈ Submodule.span ℂ
        {x | ∃ (u : (parabolicSp v lam).comap φ) (y' : Y), φ u ∈ localUnipotentRadicalSp v μ' ∧ x = E u y' - y'}) :
    ∃ p : ℂ[X], (∀ x, p.eval x = 0 → R x) ∧ ∀ f ∈ compactInductionSubmodule₂ _ E Set.univ,
      aeval (rtL t) p f ∈ JacquetKernel₂ (compactInductionSubmodule₂ _ E Set.univ) ((localUnipotentRadicalSp v μ).comap φ) := by
  obtain ⟨N, w0, hw, hne, hcov, hop⟩ := bru ν lam μ
  choose w ew using fun j => (hr _).1 (w0 j).2
  let P := (parabolicSp v lam).comap φ
  let Q := (parabolicSp v μ).comap φ
  let V := (localUnipotentRadicalSp v μ).comap φ
  let e : G → leviSp v ν := fun x => ⟨φ x, (hr _).2 ⟨x, rfl⟩⟩
  have he : Continuous e := hφ.continuous.subtype_mk _
  have hZ : ∀ j x, x ∈ (P : Set G) * {w j} * (Q : Set G) ↔
      e x ∈ (((parabolicSp v lam).subgroupOf (leviSp v ν) : Subgroup _) : Set (leviSp v ν)) * {w0 j} *
        (((parabolicSp v μ).subgroupOf (leviSp v ν) : Subgroup _) : Set (leviSp v ν)) := fun j x => by
    simp only [mem_doubleCoset_iff_exists_mul₂]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨e p, hp, e q, hq, Subtype.ext (by simp [e, ew])⟩
    · rintro ⟨p, hp, q, hq, h⟩
      obtain ⟨p', ep⟩ := (hr _).1 p.2
      obtain ⟨q', eq⟩ := (hr _).1 q.2
      refine ⟨p', show φ p' ∈ parabolicSp v lam from ep ▸ hp, q', show φ q' ∈ parabolicSp v μ from eq ▸ hq,
        hφ.injective ?_⟩
      simpa [e, ew, ep, eq] using congrArg Subtype.val h
  let O : ℕ → Set G := fun j => ⋃ i : Fin N, ⋃ _ : (i : ℕ) < j, (P : Set G) * {w i} * (Q : Set G)
  have hO : ∀ j, IsOpen (O j) := fun j => by
    convert (hop j).preimage he using 1
    ext x; simp only [O, Set.mem_preimage, Set.mem_iUnion, hZ]
  have hS : ∀ j : Fin N, O (j + 1) = O j ∪ (P : Set G) * {w j} * (Q : Set G) := fun j => by
    ext x; simp only [O, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, h⟩
      by_cases c : i = j
      · exact .inr (c ▸ h)
      · exact .inl ⟨i, by have := Fin.val_ne_of_ne c; omega, h⟩
    · rintro (⟨i, hi, h⟩ | h)
      exacts [⟨i, by omega, h⟩, ⟨j, by omega, h⟩]
  have hN : O N = Set.univ := Set.eq_univ_of_forall fun x =>
    let ⟨j, hj⟩ := hcov (e x); Set.mem_iUnion₂.2 ⟨j, j.2, (hZ j x).2 hj⟩
  have tQ : t ∈ Q := show φ t ∈ parabolicSp v μ from ht ▸ tt_par μ
  have nV : ∀ q ∈ Q, ∀ x ∈ V, q * x * q⁻¹ ∈ V := fun q hq x hx => by
    change φ _ ∈ localUnipotentRadicalSp v μ; rw [map_mul, map_mul, map_inv]; exact u_conj hq hx
  have st : ∀ h ∈ compactInductionSubmodule₂ P E Set.univ, rt t h ∈ compactInductionSubmodule₂ P E Set.univ := fun h ⟨a, b, ⟨C, c, d⟩, _⟩ =>
    ⟨a.rt t, fun p g => by simp only [rt, mul_assoc, b], ⟨C * {t⁻¹}, c.mul isCompact_singleton, fun g hg => by
      rw [← mul_assoc]; exact ⟨_, d _ hg, _, rfl, by simp⟩⟩, fun _ _ => trivial⟩
  conv => enter [1, p, 2, f, 1]; rw [← hN]
  refine filt (rtL_mem_JU_of_normalizes st (nV t tQ)) R (fun j => compactInductionSubmodule₂ P E (O j))
    (fun f hf => funext fun g => by_contra fun c => by simpa [O] using hf.2.2.2 g c) N fun j hj => ?_
  obtain ⟨j, rfl⟩ : ∃ j' : Fin N, j = j' := ⟨⟨j, hj⟩, rfl⟩
  obtain ⟨π, ε, sp⟩ := SPerm.sp (hw j)
  rw [← ew] at sp
  have ew' : φ (w j * t * (w j)⁻¹) = tt v (pw π μ) := by rw [map_mul, map_mul, map_inv, ht, signedPerm_conj_torusElement sp]
  have htw : w j * t * (w j)⁻¹ ∈ P := show φ _ ∈ parabolicSp v lam from ew' ▸ tt_par _
  have hπ : ∀ a, wtL ν (π a) = wtL ν a := fun a => by
    by_contra c
    have := mem_leviSp.1 ((hr _).2 ⟨w j, rfl⟩) a (π a) (Ne.symm c)
    rw [sp.2, if_pos rfl] at this; exact sp.ne a this
  obtain ⟨p, hp, hp'⟩ := H π _ ⟨_, htw⟩ hπ (doubledWeight_permWeight sp) ew'
  have cP : P.comap (MulAut.conj (w j)).toMonoidHom = (parabolicSp v (pw π.symm lam)).comap φ := by
    ext x
    change φ (w j * x * (w j)⁻¹) ∈ parabolicSp v lam ↔ φ x ∈ parabolicSp v _
    rw [map_mul, map_mul, map_inv, signedPerm_conj_mem_parabolicSp_iff sp]
  obtain ⟨cV, mV, eV⟩ := mod_G hm hφ hr ht 0
  rw [inf_eq_left.2 fun x _ => par_zero _] at mV
  obtain ⟨cw, mw, ew2⟩ := mod_G hm hφ hr ht (pw π.symm lam)
  have ec : ((cV / cw : ℝ≥0) : ℝ) = qv v ^ (((ModulusRootSum lam 0 ν (pw π μ) : ℝ) +
      ModulusRootSum (pw π μ) 0 lam (pw π μ) - ModulusRootSum μ 0 ν μ) / 4) := by
    have k := modulusRootSum_key hν (pw π μ)
    rw [SM_eq_of_weight_perm π sp.swap (doubledWeight_permWeight sp) (b := 0) (by simp) (fun a => (hπ a).symm) (doubledWeight_permWeight sp),
      SM_eq_of_weight_perm π sp.swap (doubledWeight_permWeight sp) (b' := lam) (b := pw π.symm lam) (by simp [wt_pw' sp.swap])
        (fun a => (hπ a).symm) (doubledWeight_permWeight sp)] at k
    have k' := congrArg (Int.cast (R := ℝ)) k
    push_cast at k'
    rw [NNReal.coe_div, eV, ew2, ← Real.rpow_sub (residueCard_pos₃ v)]
    congr 1; linarith
  set c : ℂ := (((cV / cw : ℝ≥0) : ℝ) : ℂ) with hc
  have c0 : c ≠ 0 := by
    rw [hc, ec]; exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).ne'
  have G := geo G (fun s hs => by
      rw [hφ.isInducing.nhds_eq_comap, map_one] at hs
      obtain ⟨s', hs', h⟩ := hs
      obtain ⟨m, hm⟩ := exists_Kvc hs'
      exact ⟨(Kvc n v m).comap φ, (Kvc_open m).preimage hφ.continuous, fun x hx => h (hm _ hx)⟩)
    P Q V (w j) t (O j) htw cV cw ((parabolicSp_closed _).preimage hφ.continuous)
    ((parabolicSp_closed _).preimage hφ.continuous) ((uSp_closed _).preimage hφ.continuous)
    (Subgroup.comap_mono (uSp_le _)) nV (exh hφ μ) (cP ▸ isClosed_parabolic_inf_mul_radical hφ hr _ μ) tQ
    (fun q hq => by
      have hq' : φ q ∈ parabolicSp v μ := hq
      change φ _ ∈ localUnipotentRadicalSp v μ
      simp only [map_mul, map_inv, ht]
      have a := inv_mem hq'
      have b := inv_mem (tt_par (v := v) (lam := μ) μ)
      refine mem_u_iff.2 ⟨mul_mem (mul_mem (mul_mem a b) hq') (tt_par _), ?_⟩
      rw [leviProjection_mul (mul_mem (mul_mem a b) hq') (tt_par _), leviProjection_mul (mul_mem a b) hq', leviProjection_mul a b, leviProjection_inv hq',
        leviProjection_inv (tt_par _), pj_eq_self_of_mem_leviSp (tt_lev _), mul_assoc, ← tt_comm (leviProjection_mem_leviSp hq')]
      group)
    (hO j) (fun p hp q hq g hg => by
      obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 hg
      obtain ⟨p', hp', q', hq', rfl⟩ := mem_doubleCoset_iff_exists_mul₂.1 h
      exact Set.mem_iUnion₂.2 ⟨i, hi, mem_doubleCoset_iff_exists_mul₂.2 ⟨_, mul_mem hp hp', _, mul_mem hq' hq, by group⟩⟩)
    (fun h => by
      obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 h
      refine hne j i (by rintro rfl; omega) ?_
      convert (hZ i _).1 h using 1
      exact Subtype.ext (ew j).symm)
    (hS j ▸ hO _) mV (cP ▸ mw) Y E hE (p.natDegree + 1) (fun i => p.coeff i • 1) (by simp)
    (fun y => by
      have := hp' y
      rw [aeval_eq_sum_range, Finset.sum_range, LinearMap.sum_apply] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨u, y', hu, rfl⟩
      refine ⟨u, y', ?_, rfl⟩
      change φ _ ∈ localUnipotentRadicalSp v μ
      rw [← signedPerm_conj_mem_unipotentRadical_iff sp]; simpa [mul_assoc] using hu)
  refine ⟨∑ i : Fin (p.natDegree + 1), C ((c ^ (i : ℕ))⁻¹ * p.coeff i) * X ^ (i : ℕ), fun x hx => ?_, fun f hf => ?_⟩
  · have := hp (x / c) (by
      rw [← hx, eval_eq_sum_range, Finset.sum_range, eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by simp [div_pow]; ring)
    rwa [← ec, ← hc, mul_div_cancel₀ _ c0] at this
  · simp only [hS] at hf
    refine (sup_le_sup_left (Submodule.span_mono ?_) _ : _ ≤ _ ⊔ JacquetKernel₂ _ V) (by
      convert G f hf using 1
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∀ k : ℕ, (rtL t : Module.End ℂ (_ → Y)) ^ k = rtL (t ^ k) := fun k => by
        induction k with
        | zero => ext f g; simp [rtL, rt]
        | succ k ih => rw [pow_succ, ih, pow_succ]; exact LinearMap.ext fun f => rightTranslate_rightTranslate _ _ _
      rw [map_mul, aeval_C, map_pow, aeval_X, this, Module.End.mul_apply, Module.algebraMap_end_apply,
        mul_smul]
      rfl)
    rintro _ ⟨y, hy, h, hh, rfl⟩
    exact ⟨y, hy, h, ⟨hh.1, hh.2.1, hh.2.2.1, fun _ _ => trivial⟩, rfl⟩
end SymplecticTransfer.G2
end
end
