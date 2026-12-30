import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.GenusOneRelation.Basic

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions MonoidAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]

def liftsCrossedPair (x : Fin 2 → (⊤ : Subgroup Φ)) (W : Subgroup Φ) [W.Normal]
    (dd : Fin 2 → Φ → QuotientGroupAlgebra p W) (g : Φ) (a : QuotientGroupAlgebra p W) : Prop :=
  dd 0 g = a * (1 - bar p W (x 1 : Φ)) ∧ dd 1 g = a * (bar p W (x 0 : Φ) - 1)

def crossedPairLiftSubgroup (x : Fin 2 → (⊤ : Subgroup Φ)) (W : Subgroup Φ) [W.Normal] (dd : Fin 2 → Φ → QuotientGroupAlgebra p W)
    (hdd : ∀ j, Crossed p W (dd j)) : Subgroup Φ where
  carrier := {g | g ∈ W ∧ ∃ a, liftsCrossedPair p x W dd g a}
  one_mem' := ⟨W.one_mem, 0, by simp [liftsCrossedPair, crossed_apply_one p (hdd _)]⟩
  mul_mem' := by
    rintro g h ⟨hg, a, ha0, ha1⟩ ⟨hh, b, hb0, hb1⟩
    exact ⟨W.mul_mem hg hh, a + b, by rw [crossed_mul_of_mem p (hdd 0) hg, ha0, hb0, add_mul],
      by rw [crossed_mul_of_mem p (hdd 1) hg, ha1, hb1, add_mul]⟩
  inv_mem' := by
    rintro g ⟨hg, a, ha0, ha1⟩
    exact ⟨W.inv_mem hg, -a, by rw [crossed_inv_of_mem p (hdd 0) hg, ha0, neg_mul],
      by rw [crossed_inv_of_mem p (hdd 1) hg, ha1, neg_mul]⟩

variable {x : Fin 2 → (⊤ : Subgroup Φ)} {W : Subgroup Φ} [W.Normal] {dd : Fin 2 → Φ → QuotientGroupAlgebra p W}

theorem crossedPairLiftSubgroup_normal (hdd : ∀ j, Crossed p W (dd j)) : (crossedPairLiftSubgroup p x W dd hdd).Normal :=
  ⟨fun g ⟨hg, a, ha0, ha1⟩ k => ⟨(inferInstance : W.Normal).conj_mem g hg k, bar p W k * a,
    by rw [crossed_conj_of_mem p (hdd 0) hg, ha0, mul_assoc],
    by rw [crossed_conj_of_mem p (hdd 1) hg, ha1, mul_assoc]⟩⟩

theorem isClosed_crossedPairLiftSubgroup (hdd : ∀ j, Crossed p W (dd j)) (hW : IsOpen (W : Set Φ)) :
    IsClosed (crossedPairLiftSubgroup p x W dd hdd : Set Φ) := by
  have hF : IsLocallyConstant (fun g => (dd 0 g, dd 1 g)) :=
    lc_of2 (hdd 0).1 (hdd 1).1 (fun a b h1 h2 => by rw [h1, h2])
  have hT : IsClosed ((fun g => (dd 0 g, dd 1 g)) ⁻¹'
      {q : QuotientGroupAlgebra p W × QuotientGroupAlgebra p W | ∃ a, q.1 = a * (1 - bar p W (x 1 : Φ)) ∧
        q.2 = a * (bar p W (x 0 : Φ) - 1)}) := by
    rw [← isOpen_compl_iff, ← Set.preimage_compl]
    exact hF _
  have e : (crossedPairLiftSubgroup p x W dd hdd : Set Φ) = (W : Set Φ) ∩ ((fun g => (dd 0 g, dd 1 g)) ⁻¹'
      {q : QuotientGroupAlgebra p W × QuotientGroupAlgebra p W | ∃ a, q.1 = a * (1 - bar p W (x 1 : Φ)) ∧
        q.2 = a * (bar p W (x 0 : Φ) - 1)}) := rfl
  rw [e]
  exact (W.isClosed_of_isOpen hW).inter hT

theorem commutatorClosure_le_crossedPairLiftSubgroup (hdd : ∀ j, Crossed p W (dd j)) (hdv : ∀ i j, dd j (x i) = if i = j then 1 else 0)
    (hW : IsOpen (W : Set Φ)) (hρ : generatorCommutator₂ x ∈ W) :
    (Subgroup.normalClosure {generatorCommutator₂ x}).topologicalClosure ≤ crossedPairLiftSubgroup p x W dd hdd := by
  have := crossedPairLiftSubgroup_normal p (x := x) hdd
  apply Subgroup.topologicalClosure_minimal _ _ (isClosed_crossedPairLiftSubgroup p hdd hW)
  apply Subgroup.normalClosure_le_normal
  rintro _ rfl
  refine ⟨hρ, 1, ?_, ?_⟩
  · rw [crossed_apply_rho p hρ (hdd 0), hdv, hdv]; simp
  · rw [crossed_apply_rho p hρ (hdd 1), hdv, hdv]; simp

theorem exists_liftsCrossedPair_of_mem_commutatorClosure (hdd : ∀ j, Crossed p W (dd j)) (hdv : ∀ i j, dd j (x i) = if i = j then 1 else 0)
    (hW : IsOpen (W : Set Φ)) (hρ : generatorCommutator₂ x ∈ W) {r : Φ}
    (hr : r ∈ (Subgroup.normalClosure {generatorCommutator₂ x}).topologicalClosure) :
    r ∈ W ∧ ∃ a, liftsCrossedPair p x W dd r a :=
  commutatorClosure_le_crossedPairLiftSubgroup p hdd hdv hW hρ hr
end

section Kill
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]

theorem quotientAlgebraTransition_smul (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) (c : ZMod p)
    (a : QuotientGroupAlgebra p V) : quotientAlgebraTransition p V U h (c • a) = c • quotientAlgebraTransition p V U h a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [smul_add, map_add, map_add, ha, ha', smul_add]
  | single s r => rw [smul_single, quotientAlgebraTransition_single, quotientAlgebraTransition_single, smul_single]

theorem quotientAlgebraTransition_eq_zero_of_invariant (hP : ProP p Φ) (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U)
    (hV : IsOpen (V : Set Φ)) (hU : IsOpen (U : Set Φ))
    (hcomm : ∀ a b : Φ ⧸ V, a * b = b * a) (u : Φ) (hu : u ∈ U) (hu' : u ∉ V) (b : QuotientGroupAlgebra p V)
    (hb : ∀ g : Φ, bar p V g * b = b) : quotientAlgebraTransition p V U h b = 0 := by
  classical
  obtain ⟨hfin, hpg⟩ := finite_and_isPGroup_quotient_of_proP₃ p hP V hV
  obtain ⟨hfinU, -⟩ := finite_and_isPGroup_quotient_of_proP₃ p hP U hU
  letI : Fintype (Φ ⧸ V) := Fintype.ofFinite _
  letI : Fintype (Φ ⧸ U) := Fintype.ofFinite _
  have hb' : ∀ s : Φ ⧸ V, single s (1 : ZMod p) * b = b := by
    intro s
    induction s using QuotientGroup.induction_on with
    | H g => exact hb g
  have hN : quotientAlgebraTransition p V U h (pi_norm p (Φ ⧸ V)) = 0 := by
    have hinv : ∀ t : Φ ⧸ U, single t (1 : ZMod p) * quotientAlgebraTransition p V U h (pi_norm p (Φ ⧸ V)) =
        quotientAlgebraTransition p V U h (pi_norm p (Φ ⧸ V)) := by
      intro t
      induction t using QuotientGroup.induction_on with
      | H g =>
        rw [show single (g : Φ ⧸ U) (1 : ZMod p) = bar p U g from rfl, ← pi_bar p V U h,
          ← map_mul, monoidAlgebra_mul_comm_of_mul_comm p hcomm, pi_norm_mul, bar, pi_aug_single, one_smul]
    rw [pi_fixed_eq _ hinv]
    have hc : (quotientAlgebraTransition p V U h (pi_norm p (Φ ⧸ V))).coeff 1 = 0 := by
      rw [pi_norm, map_sum, coeff_sum, Finset.sum_apply']
      simp only [quotientAlgebraTransition_single, coeff_single, Finsupp.single_apply]
      rw [Finset.sum_boole]
      have hk : (Finset.univ.filter (fun s : Φ ⧸ V => quotientTransitionHom V U h s = 1)).card =
          Nat.card (quotientTransitionHom V U h).ker := by
        rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun s => MonoidHom.mem_ker.symm))
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (hpg.to_subgroup (quotientTransitionHom V U h).ker)
      have hn0 : n ≠ 0 := by
        rintro rfl
        have hbot := Subgroup.eq_bot_of_card_eq _ (by rw [hn, pow_zero])
        have hm : ((u : Φ) : Φ ⧸ V) ∈ (quotientTransitionHom V U h).ker := by
          rw [MonoidHom.mem_ker, quotientMap_mk_of_le]; exact (QuotientGroup.eq_one_iff u).2 hu
        rw [hbot, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hm
        exact hu' hm
      rw [hk, hn, Nat.cast_pow, ZMod.natCast_self, zero_pow hn0]
    rw [hc, zero_smul]
  rw [pi_fixed_eq b hb', quotientAlgebraTransition_smul, hN, smul_zero]

variable {x : Fin 2 → (⊤ : Subgroup Φ)}

theorem quotientAlgebraTransition_eq_of_liftsCrossedPair (hP : ProP p Φ) (hx : FreeSys p ⊤ 2 x) (V U : Subgroup Φ) [V.Normal]
    [U.Normal] (h : V ≤ U) (hV : IsOpen (V : Set Φ)) (hU : IsOpen (U : Set Φ))
    (hρ : generatorCommutator₂ x ∈ V) (u : Φ) (hu : u ∈ U) (hu' : u ∉ V) (dd : Fin 2 → Φ → QuotientGroupAlgebra p V)
    (hF : ∀ c, Crossed p V c → ∀ g, c g = ∑ j, dd j g * c (x j)) {g : Φ} {a a' : QuotientGroupAlgebra p V}
    (ha : liftsCrossedPair p x V dd g a) (ha' : liftsCrossedPair p x V dd g a') :
    quotientAlgebraTransition p V U h a = quotientAlgebraTransition p V U h a' := by
  have hG := quotient_mul_comm_of_commutator_mem p hP hx V hV hρ
  have hcomm := monoidAlgebra_mul_comm_of_mul_comm p hG
  have h0 : (a - a') * (1 - bar p V (x 1 : Φ)) = 0 := by rw [sub_mul, ← ha.1, ← ha'.1, sub_self]
  have h1 : (a - a') * (bar p V (x 0 : Φ) - 1) = 0 := by rw [sub_mul, ← ha.2, ← ha'.2, sub_self]
  have h0' : (a - a') * (bar p V (x 1 : Φ) - 1) = 0 := by
    rw [← neg_sub (1 : QuotientGroupAlgebra p V) (bar p V (x 1 : Φ)), mul_neg, h0, neg_zero]
  have key : ∀ g' : Φ, bar p V g' * (a - a') = a - a' := by
    intro g'
    have e := hF _ (crossed_bar_sub_one p V hV) g'
    simp only [Fin.sum_univ_two] at e
    have e2 : (a - a') * (bar p V g' - 1) = 0 := by
      rw [e, mul_add, ← mul_assoc, ← mul_assoc, hcomm (a - a') (dd 0 g'),
        hcomm (a - a') (dd 1 g'), mul_assoc, mul_assoc, h1, h0', mul_zero, mul_zero, add_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at e2
    rw [hcomm, e2]
  have := quotientAlgebraTransition_eq_zero_of_invariant p hP V U h hV hU hG u hu hu' (a - a') key
  rwa [map_sub, sub_eq_zero] at this
end Kill

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
