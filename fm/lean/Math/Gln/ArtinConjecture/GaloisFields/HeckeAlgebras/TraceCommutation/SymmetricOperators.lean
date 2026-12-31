import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.TorusDoubleCosets
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44
variable {x : LocalCorrespondence.LF} {n : ℕ} {B : Type} [CommRing B]

def vec (S : Finset (Fin n)) : Fin n → ℤ := fun a => if a ∈ S then 1 else 0

def low (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun a => a.val < m

theorem mem_low {m : ℕ} {a : Fin n} : a ∈ low n m ↔ a.val < m := by simp [low]

theorem card_low {m : ℕ} (h : m ≤ n) : (low n m).card = m := by
  rw [low, Fin.card_filter_val_lt]
  omega

theorem vec_inj {S T : Finset (Fin n)} (h : vec S = vec T) : S = T := by
  ext a
  have := congrFun h a
  unfold vec at this
  split_ifs at this with h1 h2 h2 <;> simp_all

theorem vec_union {S T : Finset (Fin n)} (h : Disjoint S T) : vec (S ∪ T) = vec S + vec T := by
  funext a
  by_cases h1 : a ∈ S
  · simp [vec, h1, Finset.disjoint_left.1 h h1]
  · by_cases h2 : a ∈ T <;> simp [vec, h1, h2]

theorem vec_comp (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (fun c => vec S (σ c)) = vec (S.image σ.symm) := by
  funext c
  exact if_congr (by simp [Finset.mem_image, Equiv.symm_apply_eq]) rfl rfl

theorem lp_eq (m : ℕ) (ϖ : x.Kˣ) : (ArtinGalois.CyclicBaseChangeInputs.lp m ϖ : G x n) = te ϖ (vec (low n m)) := by
  unfold ArtinGalois.CyclicBaseChangeInputs.lp te
  congr 1
  funext a
  by_cases h : a.val < m <;> simp [vec, mem_low, h]

variable {i : ℕ} {ϖ : x.Kˣ}

theorem exists_preservesBlocks_image_eq {S S0 : Finset (Fin n)} (h1 : (S ∩ low n i).card = (S0 ∩ low n i).card)
    (h2 : (S \ low n i).card = (S0 \ low n i).card) : ∃ σ : Equiv.Perm (Fin n), PreservesBlocks₂ i σ ∧ S0.image σ.symm = S := by
  let f : Finset (Fin n) → Fin n → Bool × Bool := fun T a => (decide (a ∈ T), decide (a ∈ low n i))
  have hc : ∀ c, (Finset.univ.filter fun a => f S a = c).card = (Finset.univ.filter fun a => f S0 a = c).card := by
    have key : ∀ T : Finset (Fin n), ∀ c, (Finset.univ.filter fun a => f T a = c).card =
        if c.1 then (if c.2 then (T ∩ low n i).card else (T \ low n i).card)
        else (if c.2 then (low n i).card - (T ∩ low n i).card
          else ((Finset.univ : Finset (Fin n)) \ low n i).card - (T \ low n i).card) := by
      rintro T ⟨c1, c2⟩
      cases c1 <;> cases c2 <;> simp only [Bool.false_eq_true, if_true, if_false]
      · rw [← Finset.card_sdiff_of_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ T) subset_rfl)]
        congr 1
        ext a
        simp [f]
        tauto
      · rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := T))]
        congr 1
        ext a
        simp [f]
        tauto
      · congr 1
        ext a
        simp [f]
      · congr 1
        ext a
        simp [f]
    intro c
    rw [key, key, h1, h2]
  let E : ∀ c, {a // f S a = c} ≃ {a // f S0 a = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hc c)
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv E
  have hσ : ∀ a, f S0 (σ a) = f S a := fun a => Equiv.ofFiberEquiv_map E a
  refine ⟨σ, fun b hb => ?_, ?_⟩
  · have h' : decide (σ b ∈ low n i) = decide (b ∈ low n i) := congrArg Prod.snd (hσ b)
    rw [decide_eq_decide, mem_low, mem_low] at h'
    exact h'.2 hb
  · ext a
    have h' : decide (σ a ∈ S0) = decide (a ∈ S) := congrArg Prod.fst (hσ a)
    rw [decide_eq_decide] at h'
    simp [Finset.mem_image, Equiv.symm_apply_eq, h']

theorem preservesBlocks_apply_lt_iff {σ : Equiv.Perm (Fin n)} (h : PreservesBlocks₂ i σ) (b : Fin n) : (σ b).val < i ↔ b.val < i := by
  refine ⟨fun hb => ?_, h b⟩
  have hi' : (low n i).image σ = low n i := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      exact mem_low.2 (h c (mem_low.1 hc))
    · rw [Finset.card_image_of_injective _ σ.injective]
  obtain ⟨c, hc, he⟩ := Finset.mem_image.1 (hi'.symm ▸ mem_low.2 hb : σ b ∈ (low n i).image σ)
  rw [σ.injective he] at hc
  exact mem_low.1 hc

theorem isOrb_vec (S0 : Finset (Fin n)) : IsOrb i (vec S0)
    ((Finset.univ.filter fun S : Finset (Fin n) => (S ∩ low n i).card = (S0 ∩ low n i).card ∧
      (S \ low n i).card = (S0 \ low n i).card).image vec) := by
  intro e
  constructor
  · intro he
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨σ, hσ, hσ'⟩ := exists_preservesBlocks_image_eq (i := i) (Finset.mem_filter.1 hS).2.1 (Finset.mem_filter.1 hS).2.2
    exact ⟨σ, hσ, by rw [vec_comp, hσ']⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine Finset.mem_image.2 ⟨S0.image σ.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, (vec_comp _ _).symm⟩
    · rw [← Finset.card_image_of_injective (S0 ∩ low n i) σ.symm.injective]
      congr 1
      ext a
      simp [Finset.mem_image, Equiv.symm_apply_eq, mem_low, preservesBlocks_apply_lt_iff hσ]
    · rw [← Finset.card_image_of_injective (S0 \ low n i) σ.symm.injective]
      congr 1
      ext a
      simp [Finset.mem_image, Equiv.symm_apply_eq, mem_low]
      intro _
      have := preservesBlocks_apply_lt_iff hσ a
      omega

theorem isOrb_negLow : IsOrb i (-vec (low n i)) {-vec (low n i)} := by
  intro e
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨1, preservesBlocks_one i, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    funext c
    simp only [Pi.neg_apply, vec, mem_low, preservesBlocks_apply_lt_iff hσ]

variable (i ϖ) in
def prodF (B : Type) [CommRing B] (j k : ℕ) : G x n → B :=
  conv (J1g i) (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ))
    (conv (J1g i) (ind (J1g i) B (te ϖ (-vec (low n i)))) (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp (i + k) ϖ)))

variable (i ϖ) in
def idxs (n l : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (i + 1) ×ˢ Finset.range (n - i + 1)).filter fun p => p.1 + p.2 = l

variable (i ϖ) in
def symmetricTorusFunction (B : Type) [CommRing B] (l : ℕ) : G x n → B := ∑ p ∈ idxs i n l, prodF i ϖ B p.1 p.2

variable (hϖ : RamanujanSelberg.Unif x.v ϖ) (hi : i ≤ n) (hq : (x.q : B) = 1) (hF : ParahoricHeckeRestrictionBijective)

include hϖ hi hq hF in
theorem res_prodF {j k : ℕ} (hj : j ≤ i) (hk : k ≤ n - i) : Res i ϖ (prodF i ϖ B j k)
    ((Finset.univ.filter fun S : Finset (Fin n) => (S ∩ low n i).card = j ∧ (S \ low n i).card = k).image vec) := by
  have ha : Res i ϖ (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ))
      ((Finset.univ.filter fun S : Finset (Fin n) => (S ∩ low n i).card = j ∧ (S \ low n i).card = 0).image vec) := by
    have h := res_ind (B := B) hϖ hi hq hF (isOrb_vec (i := i) (low n j))
    have e1 : low n j ∩ low n i = low n j := by ext a; simp [mem_low]; omega
    have e2 : low n j \ low n i = ∅ := by ext a; simp [mem_low]; omega
    rw [← lp_eq, e1, e2, card_low (by omega), Finset.card_empty] at h
    exact h
  have hc : Res i ϖ (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp (i + k) ϖ))
      ((Finset.univ.filter fun S : Finset (Fin n) => (S ∩ low n i).card = i ∧ (S \ low n i).card = k).image vec) := by
    have h := res_ind (B := B) hϖ hi hq hF (isOrb_vec (i := i) (low n (i + k)))
    have e1 : low n (i + k) ∩ low n i = low n i := by ext a; simp [mem_low]; omega
    have e2 : (low n (i + k) \ low n i).card = k := by
      rw [Finset.card_sdiff, Finset.inter_comm, e1, card_low hi, card_low (by omega)]
      omega
    rw [← lp_eq, e1, e2, card_low hi] at h
    exact h
  have hz : Res i ϖ (ind (J1g i) B (te ϖ (-vec (low n i)))) {-vec (low n i)} :=
    res_ind hϖ hi hq hF isOrb_negLow
  have hzc : Res i ϖ (conv (J1g i) (ind (J1g i) B (te ϖ (-vec (low n i)))) (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp (i + k) ϖ)))
      ((Finset.univ.filter fun S : Finset (Fin n) => (S ∩ low n i).card = 0 ∧ (S \ low n i).card = k).image vec) := by
    refine res_conv hϖ hi hq hF hz hc (fun a ha a' ha' _ _ _ _ _ => by
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 ha']) fun e => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
      have hd : Disjoint (low n i) S :=
        (Finset.disjoint_iff_inter_eq_empty).2 (by rw [Finset.inter_comm]; exact Finset.card_eq_zero.1 h1)
      refine ⟨vec (low n i ∪ S), ⟨low n i ∪ S, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [Finset.union_inter_cancel_left, card_low hi]
      · rw [Finset.union_sdiff_left, h2]
      · rw [vec_union hd, neg_add_cancel_left]
    · rintro ⟨_, ⟨S, ⟨h1, h2⟩, rfl⟩, rfl⟩
      have hs : low n i ⊆ S := Finset.inter_eq_right.1
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h1, card_low hi]))
      refine ⟨S \ low n i, ⟨by simp, by rw [Finset.sdiff_idem, h2]⟩, ?_⟩
      conv_rhs => rw [← Finset.union_sdiff_of_subset hs, vec_union Finset.disjoint_sdiff]
      rw [neg_add_cancel_left]
  refine res_conv hϖ hi hq hF ha hzc (fun a ha a' ha' b hb b' hb' he => ?_) fun e => ?_
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hb'
    simp only [Finset.mem_filter, Finset.card_eq_zero] at hS hS' hT hT'
    congr 1
    ext a
    have h := congrFun he a
    have k : ∀ {U : Finset (Fin n)}, U ∩ low n i = ∅ → a ∈ low n i → a ∉ U := fun hU g hg => by
      have := Finset.mem_inter.2 ⟨hg, g⟩
      simp [hU] at this
    by_cases g0 : a ∈ low n i
    · have g3 : a ∉ T := k (by simp_all) g0
      have g4 : a ∉ T' := k (by simp_all) g0
      by_cases g1 : a ∈ S <;> by_cases g2 : a ∈ S' <;> simp [vec, g1, g2, g3, g4] at h ⊢
    · have g1 : a ∉ S := fun g => g0 (by simp_all [Finset.subset_iff])
      have g2 : a ∉ S' := fun g => g0 (by simp_all [Finset.subset_iff])
      exact ⟨fun g => absurd g g1, fun g => absurd g g2⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
      refine ⟨_, ⟨S ∩ low n i, ⟨?_, ?_⟩, rfl⟩, _, ⟨S \ low n i, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [Finset.inter_assoc, Finset.inter_self, h1]
      · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact Finset.inter_subset_right
      · simp
      · rw [Finset.sdiff_idem, h2]
      · rw [← vec_union (Finset.disjoint_sdiff_inter S (low n i)).symm, Finset.union_comm,
          Finset.sdiff_union_inter]
    · rintro ⟨_, ⟨S, ⟨h1, h2⟩, rfl⟩, _, ⟨T, ⟨h3, h4⟩, rfl⟩, rfl⟩
      rw [Finset.card_eq_zero] at h2 h3
      have hd : Disjoint S T := Finset.disjoint_left.2 fun a ha hb => by
        have k1 := Finset.sdiff_eq_empty_iff_subset.1 h2 ha
        have k2 := Finset.mem_inter.2 ⟨hb, k1⟩
        rw [h3] at k2
        simp at k2
      refine ⟨S ∪ T, ⟨?_, ?_⟩, vec_union hd⟩
      · rw [Finset.union_inter_distrib_right, h3, Finset.union_empty, h1]
      · rw [Finset.union_sdiff_distrib, h2, Finset.empty_union, h4]

include hϖ hi hq hF in
theorem restriction_symmetricTorusFunction (l : ℕ) : Res i ϖ (symmetricTorusFunction i ϖ B l)
    ((Finset.univ.filter fun S : Finset (Fin n) => S.card = l).image vec) := by
  have hp : ∀ p ∈ idxs i n l, p.1 ≤ i ∧ p.2 ≤ n - i ∧ p.1 + p.2 = l := fun p hp => by
    simp [idxs, Nat.lt_succ_iff] at hp
    omega
  refine ⟨biInv_sum _ fun p h => (res_prodF hϖ hi hq hF (hp p h).1 (hp p h).2.1).1,
    finiteSupport_sum _ fun p h => (res_prodF hϖ hi hq hF (hp p h).1 (hp p h).2.1).2.1, fun e σ => ?_⟩
  rw [symmetricTorusFunction, Finset.sum_apply,
    Finset.sum_congr rfl fun p h => (res_prodF hϖ hi hq hF (hp p h).1 (hp p h).2.1).2.2 e σ]
  by_cases hs : PreservesBlocks₂ i σ ∧ e ∈ (Finset.univ.filter fun S : Finset (Fin n) => S.card = l).image vec
  · rw [if_pos hs]
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hs.2
    have hl : S.card = l := (Finset.mem_filter.1 hS).2
    rw [Finset.sum_eq_single ((S ∩ low n i).card, (S \ low n i).card)]
    · exact if_pos ⟨hs.1, Finset.mem_image.2 ⟨S, by simp, rfl⟩⟩
    · intro p _ hne
      refine if_neg fun h => hne ?_
      obtain ⟨T, hT, he⟩ := Finset.mem_image.1 h.2
      rw [vec_inj he] at hT
      rw [(Finset.mem_filter.1 hT).2.1, (Finset.mem_filter.1 hT).2.2]
    · intro h
      refine absurd ?_ h
      have k1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := low n i))
      have k2 := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ S) (subset_refl (low n i)))
      have k3 := Finset.card_inter_add_card_sdiff S (low n i)
      rw [card_low hi] at k1
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_low hi, Finset.card_univ, Fintype.card_fin] at k2
      simp only [idxs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun p hp' => if_neg fun h => hs ⟨h.1, ?_⟩
    obtain ⟨T, hT, he⟩ := Finset.mem_image.1 h.2
    refine Finset.mem_image.2 ⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, he⟩
    have := Finset.card_inter_add_card_sdiff T (low n i)
    have := (hp p hp').2.2
    have := (Finset.mem_filter.1 hT).2
    omega

include hϖ hi hq hF in
theorem symmetricTorusFunction_conv_comm (l : ℕ) :
    conv (J1g i) (symmetricTorusFunction i ϖ B l) (maximalCompactIndicator₂ x n B) = conv (J1g i) (maximalCompactIndicator₂ x n B) (symmetricTorusFunction i ϖ B l) := by
  refine conv_maximalCompactIndicator_comm hϖ hi hq hF (restriction_symmetricTorusFunction hϖ hi hq hF l) fun e σ he => ?_
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 he
  refine Finset.mem_image.2 ⟨S.image σ.symm, ?_, (vec_comp S σ).symm⟩
  simpa [Finset.card_image_of_injective _ σ.symm.injective] using hS

include hϖ hi hq hF in
theorem z_inv : conv (J1g i) (ind (J1g i) B (te ϖ (-vec (low n i)))) (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) =
      (fun g => if g ∈ J1g i then 1 else 0) ∧
    conv (J1g i) (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) (ind (J1g i) B (te ϖ (-vec (low n i)))) =
      (fun g => if g ∈ J1g i then 1 else 0) := by
  have hz : Res i ϖ (ind (J1g i) B (te ϖ (-vec (low n i)))) {-vec (low n i)} :=
    res_ind hϖ hi hq hF isOrb_negLow
  have hz' : Res i ϖ (ind (J1g i) B (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) {vec (low n i)} := by
    rw [lp_eq]
    refine res_ind hϖ hi hq hF fun e => ?_
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, preservesBlocks_one i, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      funext c
      simp only [vec, mem_low, preservesBlocks_apply_lt_iff hσ]
  have h1 : Res i ϖ _ ({0} : Finset (Fin n → ℤ)) := res_conv hϖ hi hq hF hz hz'
    (fun a ha a' ha' _ _ _ _ _ => by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 ha']) (fun e => by simp)
  have h2 : Res i ϖ _ ({0} : Finset (Fin n → ℤ)) := res_conv hϖ hi hq hF hz' hz
    (fun a ha a' ha' _ _ _ _ _ => by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 ha']) (fun e => by simp)
  have h0 := res_one (B := B) (i := i) (n := n) hϖ
  exact ⟨eq_of_mono hϖ hi hq hF h1.1 h1.2.1 h0.1 h0.2.1 fun e σ => (h1.2.2 e σ).trans (h0.2.2 e σ).symm,
    eq_of_mono hϖ hi hq hF h2.1 h2.2.1 h0.1 h0.2.1 fun e σ => (h2.2.2 e σ).trans (h0.2.2 e σ).symm⟩

end ArtinGaloisProofs.TraceMapHeckeCommute
