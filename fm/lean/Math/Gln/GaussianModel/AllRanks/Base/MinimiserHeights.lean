import Gln.GaussianModel.AllRanks.Base.NeutralBasis
import Gln.GaussianModel.AllRanks.Base.Hulls

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent.Counting (target_sup)

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k const field : SubField Ω} {ν m ε Λ : ℝ} {Z a C E G P : Ω.Sub Unit} {S : Set Site}
  (h : Cell k const field ν m ε Z a C E G P)
include h

theorem Cell.map {k' const' field' : SubField Ω'} (σ : SitedFieldEmbedding Ω Ω') (n : ∀ {X : Ω.Sub Unit}, k X → k' (σ X)) (c : ∀ {X : Ω.Sub Unit}, const X → const' (σ X))
    (f : ∀ X : Ω.Sub Unit, field' (σ X)) (e : rawHull const' ν (σ Z) (σ a) = rawHull const ν Z a) :
    Cell k' const' field' ν m ε (σ Z) (σ a) (σ C) (σ E) (σ G) (σ P) :=
  ⟨c h.source, f _, f _, ⟨n h.neutral.1, n h.neutral.2.1, n h.neutral.2.2⟩, by simpa [lt_iff_le_not_ge] using h.lt, isCompl_hom h.compl σ.toHom, h.one_le,
    by simpa [e] using h.le_hull, by simpa using h.sites, σ.mono h.le, h.mult, by simpa using h.pos, by simpa only [← Hom.map_sup, Emb.rk_eq] using h.rank,
    let ⟨J, j, l⟩ := h.relations; ⟨σ J, c j, by simpa only [← Hom.map_sup, Emb.rk_eq, Emb.excess_hom_eq] using l⟩⟩

theorem Cell.hull_le {A : Ω.Sub Unit} (l : a ⊔ C ⊔ E ≤ A) (p : 0 ≤ Λ) : rawHull const (Λ * m) ⊤ A - ε * (1 + Λ) * rk P ≤ rawHull const (Λ * m) P A :=
  le_rawHull fun K x => by
    obtain ⟨J, j, c, s⟩ := h.relations
    have m0 := one_pos.trans_le h.mult
    have e : exc ⊤ (K ⊔ J) ≤ 1 - rk (P ⊔ J) + exc P K := by linarith [excess_triangle₄ ⊤ (P ⊔ J) (K ⊔ J), excess_sup_sup P J K J, excess_self₃ J, excess_top_unit₂ (P ⊔ J)]
    linear_combination rawHull_le (N := ⊤) (A := A) (mul_nonneg p m0.le) (const.sup x j) + e + c + Λ * s +
      Λ * m * (excess_sup_le₂ K J A + excess_mono₃ (le_refl J) l)

end

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {𝔾 : HaarGroup} {Pt : Type} [MulAction 𝔾 Pt] [Points 𝔾 Pt] {𝒞 : Curve Ω 𝔾 Pt} {v : 𝒞.Var}
  (H : General v L) {Λ μ τ ν m ε κ p : ℝ} {Z Y a b C E G P K X : Ω.Sub Unit} {S : Set Site}

noncomputable def neutralConstants : SubField Ω := H.emb.preimage (Integers.constants L)

def HasBoundedHeightMinimisers (μ m κ ε : ℝ) (A : Ω.Sub Unit) : Prop := ∃ S : Set Site, S.Countable ∧ On S A ∧ ∀ B, v.field B → On Sᶜ B → ∀ Λ ≥ 1, ∃ Λ' ∈ Set.Icc Λ (2 * Λ),
  ∃ K, v.const K ∧ 1 - rk K + Λ' * m * exc K (A ⊔ B) ≤ rawHull v.const (Λ' * m) ⊤ (A ⊔ B) + 4 * ε * Λ ∧
    tiltHt μ (H.emb K) ≤ 16 * Λ * (H.gauge μ B + κ * (1 - rk B)) + κ * ε

theorem tilt_down (c : Cancel S ⊥ P) (n : c.In (neutralConstants H).toClass) (k : v.const P) (x : v.const X) (o : On c.newᶜ X) (z : 0 ≤ μ) :
    tiltHt μ (H.emb (c.down X)) ≤ tiltHt μ (H.emb X) / rk P := by
  obtain ⟨d, n, new, e⟩ := exists_cancel_map (k' := Neutral) c H.emb n (fun _ _ _ h => h.1) k fun _ _ _ h => h.2
  obtain ⟨B, b, oB, eB⟩ := exists_tiltHt' z (H.emb X)
  replace o := new ▸ H.emb.on x o
  grw [← e X x, tiltHt_le z (d.down_mem_class n (Class.bot _) b), d.ht_down_le n (Class.bot _) b (oB _ o), d.dist_down_le (oB _ o) o, ← eB]
  simp [H.emb.rk_eq k, add_div, mul_div]

theorem exists_trimmed (z : 0 ≤ Λ) (t : 0 ≤ τ) (c : v.const Z) (s : S.Countable) (o : On S Z) : ∃ Y ∈ below v.const Z, On S Y ∧
    ∀ X ∈ below v.const Z, tiltHt Λ (H.emb Y) + τ * (rk X - rk Y) ≤ tiltHt Λ (H.emb X) := by
  have cont : Continuous (tiltHt Λ : L.Sub Unit → ℝ) := (LipschitzWith.of_le_add_mul' Λ (tiltHt_le_add z)).continuous
  have h := Hulls.supermodular (k := ⊤) (N := H.emb Z) (f := fun X => tiltHt Λ X + τ * (1 - rk X)) (by fun_prop)
    (fun X Y => by linear_combination tiltHt_sup_inf z X Y - τ * rk_sup_add_inf X Y) fun X => by linear_combination tiltHt_nonneg z X + τ * rk_le_one X
  have on := h.on_greatestMax s fun g f X x => ⟨⟨trivial, On.fixed (H.emb.on c o) f ▸ (perm g).mono x.2⟩, by simp⟩
  have max := h.greatest
  generalize greatestMax (L := L) (ι := Unit) _ _ = Y at on max
  obtain ⟨Y, y, rfl⟩ := H.surjective Y
  refine ⟨Y, ⟨y, (H.emb.le_iff y c).1 max.1.2⟩, (on_emb_iff H.emb y).1 on, fun X x => ?_⟩
  have := max.2 ⟨trivial, H.emb.mono x.1 c x.2⟩
  simp only [H.emb.rk_eq y, H.emb.rk_eq x.1] at this; linarith

variable [IsRich Ω]

theorem exists_light (z : v.const Z) (f : v.field b) (one : 1 ≤ ν) (above : ν * exc Z (Z ⊓ b) ≤ rawHull v.const ν Z (Z ⊓ b)) (s : S.Countable) (oZ : On S Z)
    (ob : On S b) (k : v.field K) (oK : On Sᶜ K) (n : neutralConstants H G) (oG : On Sᶜ G) (τ0 : 0 < τ) (μ0 : 0 < μ) (μΛ : μ ≤ Λ) (νΛ : τ * ν ≤ Λ)
    (light : burden (H.gauge Λ) ν Z (Z ⊓ b) ≤ τ * exc Z b) (p1 : 1 ≤ p) : ∃ Y ∈ below v.const Z, ∃ q ∈ Set.Icc p (2 * p), On S Y ∧
      τ * exc Z Y ≤ ν * burden (H.gauge Λ) ν Z (Z ⊓ b) ∧ tiltHt μ (H.emb (minimiser v.const q Y (b ⊔ K) ⊓ G)) ≤
        rk G * (ν * burden (H.gauge Λ) ν Z (Z ⊓ b)) + 8 * p * exc Z b * (τ * (1 - rk K) + H.gauge μ K) := by
  have Λ0 := μ0.trans_le μΛ
  have ν0 := one_pos.trans_le one
  have p0 := one_pos.trans_le p1
  have σ0 := exc_nonneg Z b
  have r0 := sub_nonneg.2 (rk_le_one K)
  have g := H.isGauge Λ0
  have fa := v.field.inf (v.const_le z) f
  obtain ⟨Y, ⟨y, YZ⟩, oY, trim⟩ := exists_trimmed H Λ0.le τ0.le z s oZ
  have fY := v.const_le y
  have fb := v.field.inf fY f
  have σ : exc Y b ≤ exc Z b := excess_mono₃ YZ le_rfl
  have hZ : tiltHt Λ (H.emb Z) ≤ ν * burden (H.gauge Λ) ν Z (Z ⊓ b) := by
    rw [← inv_mul_le_iff₀ ν0, ← H.gauge_const Λ0.le z, burden]; linarith [g.le_of_above z fa inf_le_left one above]
  have hY : tiltHt Λ (H.emb Y) ≤ ν * burden (H.gauge Λ) ν Z (Z ⊓ b) := by linear_combination trim Z ⟨z, le_rfl⟩ + hZ + τ * rk_mono YZ
  have target : H.gauge Λ (Y ⊓ b) - tiltHt Λ (H.emb Y) ≤ τ * exc Z b := by
    have := g.sup_inf fa fY
    rw [show Z ⊓ b ⊓ Y = Y ⊓ b by order, H.gauge_const Λ0.le y] at this
    unfold burden at light
    linear_combination this + light + g.le_of_above z (v.field.sup fa fY) (sup_le inf_le_left YZ) one
      ((isMinimiser_self z ν0.le above).unnormalisedHull_self ν0.le le_rfl le_sup_left).ge + ν⁻¹ * g.nonneg Z
  have convex := H.isConvex_tilt Λ0.le Y
  have self : Y ∈ below v.const Y := ⟨y, le_rfl⟩
  let d (X : Ω.Sub Unit) := tiltHt Λ (H.emb X) - tiltHt Λ (H.emb Y) + τ * (rk Y - rk X)
  have d0 (X) (x : X ∈ below v.const Y) : 0 ≤ d X := by linear_combination trim X ⟨x.1, x.2.trans YZ⟩
  have value {x} (r : v.Rational x) : moved (below v.const Y) d μ (v.val x (Y ⊓ (b ⊔ K))) ≤
      2 * (1 - rk K) * (H.tilt Λ (Y ⊓ b) x - tiltHt Λ (H.emb Y) + τ * exc Z b) + 4 * exc Z b * H.tilt μ K x := by
    have e := (v.val x).map_sup_inf_pow fY fb k (On.indep_compl oY oK) (On.indep_compl ((On S).inf oY ob) oK) inf_le_left
    simp only [pow_unit, v.val_const x y] at e
    obtain ⟨A, eA, a, AY, oA, rA⟩ : ∃ A, v.val x (Y ⊓ b) = A ∧ v.const A ∧ A ≤ Y ∧ On S A ∧ rk Y - rk A ≤ exc Z b := ⟨_, rfl, v.const_val r fb,
      ((v.val x).mono fb fY inf_le_left).trans (v.val_const x y).le, (v.val x).on fb ((On S).inf oY ob), by rwa [(v.val x).rk_eq fb, ← excess_eq_rank_sub_rank_inf₂]⟩
    obtain ⟨V, eV, c, oV, rV⟩ : ∃ V, v.val x K = V ∧ v.const V ∧ On Sᶜ V ∧ rk V = rk K := ⟨_, rfl, v.const_val r k, (v.val x).on k oK, (v.val x).rk_eq k⟩
    obtain ⟨B, bdl, oB, eB⟩ := exists_tiltHt' μ0.le (H.emb V)
    obtain ⟨B, cB, rfl⟩ := H.surjective B
    replace oB := oB _ (H.emb.on c oV)
    have mem : A ⊔ Y ⊓ B ∈ below v.const Y := ⟨v.const.sup a (v.const.inf y cB), sup_le AY inf_le_left⟩
    have h₁ := tiltHt_layer Λ0 (H.emb.mono a y AY) bdl (H.emb.on a oA) (H.emb.on y oY) oB
    have top := tiltHt_le_target μ0.le (H.emb V)
    have b0 := ht_nonneg bdl
    rw [on_emb_iff H.emb cB] at oB
    rw [← H.emb.map_inf y cB, ← H.emb.map_sup a (v.const.inf y cB), H.emb.rk_eq a, H.emb.rk_eq y, H.emb.rk_eq cB] at h₁
    rw [H.emb.dist_eq cB c] at eB
    rw [H.emb.rk_eq c, rV] at top
    have rank {B : Ω.Sub Unit} (o : On Sᶜ B) : rk (A ⊔ Y ⊓ B) = rk A + rk B * (rk Y - rk A) := by
      simpa using rk_sup_inf_pow (On.indep_compl oY o) (On.indep_compl oA o) AY
    have h₂ : dist (A ⊔ Y ⊓ B) (A ⊔ Y ⊓ V) = dist B V * (rk Y - rk A) := by
      simp only [dist_eq_two_mul_excess, exc]
      rw [← sup_sup_distrib_left, ← (On.indep_compl oY oB).inf_sup (On.indep_compl oY oV), rank ((On _).sup oB oV), rank oB, rank oV]; ring
    have h₃ : 1 - rk B ≤ 2 * (1 - rk K) :=
      le_of_mul_le_mul_left (by linear_combination eB + top + b0 + μ * (neg_le_of_abs_le (abs_rk_sub_le B V) - rV)) μ0
    have h₄ : tiltHt Λ (H.emb Y) / Λ ≤ exc Z b := (div_le_iff₀ Λ0).2 (by linear_combination hY + ν * light + exc Z b * νΛ)
    have dA := d0 A ⟨a, AY⟩
    rw [inf_sup_off oY ob oK, e, General.tilt, General.tilt, eA, eV, ← eB]
    linear_combination moved_le d0 μ0.le mem (A ⊔ Y ⊓ V) + h₁ + μ * h₂ - τ * rank oB + d A * h₃ + 2 * ht (H.emb B) * (h₄ + rA) +
      μ * dist B V * (rA + 3 * σ0) + 2 * τ * (1 - rk K) * rA
  obtain ⟨int, J⟩ := (H.samples y (v.field.inf fY (v.field.sup f k)) inf_le_left).jensen (s := 4 * exc Z b * (τ * (1 - rk K) + H.gauge μ K)) isSublattice_below
    ⟨Class.bot _, bot_le⟩ ⟨self, fun _ => And.right⟩
    (isConvex_moved d0 μ0.le isSublattice_below ⟨Y, self⟩ (fun U u V w => by linear_combination convex.sup_inf u w - τ * rk_sup_add_inf U V) _)
    (fun s lt => ((H.linear_frequently (f := (2 * (1 - rk K)) • H.tilt Λ (Y ⊓ b) + (4 * exc Z b) • H.tilt μ K)
      (s := s + 2 * (1 - rk K) * (tiltHt Λ (H.emb Y) - τ * exc Z b))
      (add_mem (Submodule.smul_mem _ _ (H.bounded_tilt Λ0.le _)) (Submodule.smul_mem _ _ (H.bounded_tilt μ0.le _))) (by
        simp only [map_add, map_smul, smul_eq_mul, General.gauge] at target lt ⊢
        linear_combination lt + 2 * (1 - rk K) * target)).and_eventually H.rational).mono fun x ⟨l, r⟩ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at l; linarith [value r])
    fun t m => isStep_of_isMinimiser (isMinimiser y (inv_nonneg.2 m.1.le) (b ⊔ K)) m.1
  have lt : (2 * p)⁻¹ < p⁻¹ := inv_strictAnti₀ p0 (by linarith)
  have lo : 0 < (2 * p)⁻¹ := by positivity
  have hi := inv_le_one_of_one_le₀ p1
  obtain ⟨t, mt, le⟩ := exists_mul_le_integral (int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨lo.le, lt.le.trans hi⟩)
    (Set.Icc_subset_uIcc ⟨by positivity, hi⟩))) lt
  replace le := le.trans ((intervalIntegral.integral_mono_interval lo.le lt.le hi (.of_forall fun _ => moved_nonneg d0 μ0.le _) int).trans J)
  rw [show p⁻¹ - (2 * p)⁻¹ = (2 * p)⁻¹ by ring, inv_mul_le_iff₀ (by positivity)] at le
  have t0 := lo.trans mt.1
  refine ⟨Y, ⟨y, YZ⟩, t⁻¹, ⟨le_inv_of_le_inv₀ t0 mt.2.le, inv_le_of_inv_le₀ (by positivity) mt.1.le⟩, oY,
    by rw [excess_of_ge₂ YZ]; linarith [trim Z ⟨z, le_rfl⟩, tiltHt_nonneg Λ0.le (H.emb Y)], ?_⟩
  have r := (isMinimiser y (inv_nonneg.2 t0.le) (b ⊔ K)).mem
  generalize minimiser v.const t⁻¹ Y (b ⊔ K) = R at r le
  suffices tiltHt μ (H.emb (R ⊓ G)) - rk G * tiltHt Λ (H.emb Y) ≤ moved (below v.const Y) d μ R by
    linarith [mul_le_mul_of_nonneg_left hY (rk_nonneg G)]
  have : Nonempty (below v.const Y) := ⟨Y, self⟩
  refine le_ciInf fun ⟨U, u⟩ => ?_
  have mem : Y ⊓ G ∈ below v.const Y := ⟨v.const.inf y n.1, inf_le_left⟩
  have h₁ := convex.sup_inf u mem
  have h₂ := tiltHt_inf_pow_le Λ0.le n.2 (On.indep_compl (H.emb.on y oY) (H.emb.on n.1 oG))
  have h₃ := (H.isConvex_tilt μ0.le ⊤).le_add ⟨v.const.inf r n.1, le_top⟩ ⟨v.const.inf u.1 n.1, le_top⟩
  rw [← inf_assoc, inf_eq_left.2 u.2] at h₁
  rw [pow_unit, ← H.emb.map_inf y n.1, H.emb.rk_eq n.1] at h₂
  linear_combination h₁ + h₂ + h₃ + d0 _ (isSublattice_below.1 u mem) + tiltHt_mono μ0.le μΛ (H.emb (U ⊓ G)) +
    μ * (dist_inf_inf R G U G + dist_self G + dist_comm R U) + τ * rk_mono (le_sup_left : U ≤ U ⊔ Y ⊓ G)

theorem Cell.hasBoundedHeightMinimisers_down (h : Cell (neutralConstants H) v.const v.field ν m ε Z a C E G P) (ε1 : ε ≤ 1) (τ0 : 0 < τ) (μ0 : 0 < μ) (κ0 : 0 ≤ κ) (μΛ : μ ≤ Λ) (νΛ : τ * ν ≤ Λ)
    (light : burden (H.gauge Λ) ν Z a ≤ τ * (rk Z - rk a)) (small : rk G * (ν * burden (H.gauge Λ) ν Z a) ≤ τ * (ε * rk P))
    (size : H.gauge μ E ≤ κ * (1 - rk E)) (c : Cancel S ⊥ P) (n : c.In (neutralConstants H).toClass) (s : S.Countable)
    (o : On S Z ∧ On S a ∧ On S C ∧ On S E ∧ On S G) : HasBoundedHeightMinimisers H μ m (τ + 2 * κ) ε (c.down (a ⊔ C ⊔ E)) := by
  have ⟨nC, nG, nP⟩ := h.neutral
  have oA : On S (a ⊔ C ⊔ E) := (On S).sup ((On S).sup o.2.1 o.2.2.1) o.2.2.2.1
  refine ⟨S ∪ c.new, s.union c.countable, c.on_down_of_subset (On.inl oA) (by simp) (by simp), fun B f oB p p1 => ?_⟩
  obtain ⟨U, u, sub, oZ, ob, oE, oG, oC⟩ : ∃ U : Set Site, U.Countable ∧ U ⊆ S ∧ On U Z ∧ On U (a ⊔ C) ∧ On Uᶜ E ∧ On Uᶜ G ∧ On U C :=
    let ⟨U, z, a, C, e, g⟩ := h.sites
    ⟨S ∩ U, s.mono (by simp), by simp, On.inter o.1 z, (On _).sup (On.inter o.2.1 a) (On.inter o.2.2.1 C), On.mono e (by simp), On.mono g (by simp),
      On.inter o.2.2.1 C⟩
  have ea : Z ⊓ (a ⊔ C) = a := by rw [inf_comm, sup_inf_assoc_of_le _ h.lt.le, h.compl.symm.inf_eq_bot, sup_bot_eq]
  have σ : exc Z (a ⊔ C) = rk Z - rk a := by rw [excess_eq_rank_sub_rank_inf₂, ea]
  have m0 := one_pos.trans_le h.mult
  have p0 := one_pos.trans_le p1
  have P0 := h.pos
  have ε0 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.rank) P0
  obtain ⟨Y, y, q, mq, oY, trim, tilt⟩ := exists_light H (b := a ⊔ C) h.source (v.field.sup h.kernel (v.const_le nC.1)) h.one_le (ea.symm ▸ h.le_hull) u oZ ob
    (v.field.sup h.factor f) ((On _).sup oE (On.mono oB (by grind))) nG oG τ0 μ0 μΛ νΛ (by rwa [ea, σ]) (one_le_mul_of_one_le_of_one_le p1 h.mult)
  obtain ⟨q, rfl⟩ : ∃ x, x * m = q := ⟨_, div_mul_cancel₀ q m0.ne'⟩
  replace mq : q ∈ Set.Icc p (2 * p) := ⟨le_of_mul_le_mul_right mq.1 m0, le_of_mul_le_mul_right (by linarith [mq.2]) m0⟩
  have q0 := p0.trans_le mq.1
  have min := isMinimiser y.1 (mul_pos q0 m0).le (a ⊔ C ⊔ E ⊔ B)
  have oAB : On c.newᶜ (a ⊔ C ⊔ E ⊔ B) := (On _).sup (c.off_new oA) (On.mono oB (by simp))
  have oR := on_minimiser (k := v.const) min.nonneg (c.off_new (On.mono oY sub)) oAB
  rw [ea] at trim tilt
  rw [← sup_assoc] at tilt
  generalize minimiser v.const (q * m) Y (a ⊔ C ⊔ E ⊔ B) = R at min oR tilt
  have x : v.const ((R ⊓ G ⊔ C) ⊓ P) := v.const.inf (v.const.sup (v.const.inf min.mem nG.1) nC.1) nP.1
  have oX : On c.newᶜ ((R ⊓ G ⊔ C) ⊓ P) := (On _).inf ((On _).sup ((On _).inf oR (c.off_new o.2.2.2.2)) (c.off_new o.2.2.1)) (c.off_new c.on_top)
  have k : c.In v.const.toClass := ⟨n.1.1, n.2.1⟩
  refine ⟨q, mq, _, k.down (Class.bot _) x, ?_, ?_⟩
  · have h₁ : exc P ((R ⊓ G ⊔ C) ⊓ P) ≤ exc Z Y * rk G + exc Y R := by
      have le : P ≤ Z ⊓ G ⊔ C := by
        have := (On.indep_compl oZ oG).sup_inf (On.indep_compl oC oG)
        rw [h.compl.sup_eq_top, top_inf_eq] at this
        exact h.le.trans (this.trans_le (sup_le_sup_left inf_le_left _))
      rw [Hulls.excess_inf_self₂, ← excess_inf_eq_mul_rk₂ oZ oY oG]
      have e : exc (Z ⊓ G) (R ⊓ G) = exc (Z ⊓ G) R := inf_comm G R ▸ Hulls.excess_inf_right_of_le₂ inf_le_right R
      linarith [excess_mono₃ le (le_refl (R ⊓ G ⊔ C)), excess_sup_sup (Z ⊓ G) C (R ⊓ G) C, excess_self₃ C, excess_triangle₄ (Z ⊓ G) Y R]
    have h₂ : exc ((R ⊓ G ⊔ C) ⊓ P) (a ⊔ C ⊔ E ⊔ B) ≤ exc R (a ⊔ C ⊔ E ⊔ B) :=
      (excess_mono₃ (inf_le_left.trans (sup_le_sup_right inf_le_left C)) le_rfl).trans
        ((excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂.2 (le_sup_right.trans (le_sup_left.trans le_sup_left) : C ≤ _), add_zero]))
    have h₃ : exc Z Y * rk G ≤ ε * rk P := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left trim (rk_nonneg G)]) τ0
    grw [← down_mul c oA oB, rawHull_down v.rich s c k nP.1 oAB min.nonneg, ← excess_top_unit₂, c.excess_down_right_eq_div (Class.top _) oX, c.excess_down_le oX oAB]
    simp only [pow_unit, top_inf_eq, sup_bot_eq, rk_bot, sub_zero]
    rw [mul_div, ← add_div, div_add' _ _ _ P0.ne', div_le_div_iff_of_pos_right P0]
    linear_combination h₁ + q * m * h₂ + h₃ - min.eq + unnormalisedHull_mono (k := v.const) min.nonneg le_rfl (le_top (a := Y)) (le_refl (a ⊔ C ⊔ E ⊔ B)) +
      h.hull_le (le_sup_left (b := B)) q0.le + ε * rk P * (mq.2 + 2 * p1)
  refine (tilt_down H c n nP.1 x oX μ0.le).trans ((div_le_iff₀ P0).2 ?_)
  have r := v.const.inf min.mem nG.1
  grw [H.emb.map_inf (v.const.sup r nC.1) nP.1, H.emb.map_sup r nC.1, tiltHt_inf_neutral μ0.le nP.2, tiltHt_sup_neutral μ0.le nC.2]
  have i : Indep E B := On.indep_compl (On.inl o.2.2.2.1) oB
  have rank := le_of_abs_le h.rank
  have σ0 := sub_nonneg.2 (rk_mono h.lt.le)
  have r0 := sub_nonneg.2 (rk_le_one B)
  have g0 := (H.isGauge μ0).nonneg B
  rw [target_sup (On.indep_compl ob oE), show 1 - rk (a ⊔ C) = rk Z - rk a by simp [← σ, exc, sup_left_comm Z, h.compl.sup_eq_top]] at rank
  rw [target_sup i, σ] at tilt
  linear_combination tilt + small + 8 * p * m * (rk Z - rk a) * ((H.isGauge μ0).mul f h.factor i.symm + 2 * (1 - rk B) * size + congrArg (H.gauge μ) (sup_comm E B)) +
    8 * p * (H.gauge μ B + (τ + 2 * κ) * (1 - rk B)) * (rank + rk P * ε1) + 2 * ε * rk P * κ0

end Grand.Base
