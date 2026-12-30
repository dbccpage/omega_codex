import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormGroup
import Gln.ForMathlib.NumberTheory.NumberField.UnramifiedNorms

noncomputable section
namespace ClassFieldTheory
open NumberField WithZero AlgebraicNumberTheory
open scoped Classical

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_div_normUnits_mem_rayElements [IsGalois K L] (m t : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ht : t ≠ ⊥) (hc : IsCoprime m t)
    (hu : ∀ v : NonzeroPrime K, v.asIdeal ∣ t → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) (a : Kˣ) (ha : a ∈ rayElements m)
    (hat : ∀ v : NonzeroPrime K, v.asIdeal ∣ t → v.valuation K (a : K) = 1) :
    ∃ b : Lˣ, b ∈ rayElements (extendIdeal L m) ∧ (∀ w : NonzeroPrime L, w.asIdeal ∣ extendIdeal L t → w.valuation L (b : L) = 1) ∧
      a / normUnits K L b ∈ rayElements (m * t) := by
  have hmt : m * t ≠ ⊥ := mul_ne_zero hm ht
  obtain ⟨k₁, hk₁⟩ := exists_forall_multiplicity_le (m * t) hmt
  obtain ⟨k₂, hk₂⟩ := exists_forall_multiplicity_le (extendIdeal L m) (extendIdeal_ne_bot m hm)
  set k := k₁ + k₂ + 1 with hk
  have hex : ∀ v : NonzeroPrime K, ∃ b : L, v.asIdeal ∣ t →
      (∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.valuation L b = 1) ∧
        v.valuation K (Algebra.norm K b - a) ≤ exp (-(k : ℤ)) := by
    intro v
    by_cases h : v.asIdeal ∣ t
    · obtain ⟨b, hb⟩ := exists_valuation_norm_sub_le v (hu v h) k a (hat v h)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose bv hbv using hex
  have hT : {w : NonzeroPrime L | w.asIdeal ∣ extendIdeal L (m * t)}.Finite := Ideal.finite_factors (extendIdeal_ne_bot _ hmt)
  obtain ⟨b, hb0, hb, hbs⟩ := exists_valuation_sub_le_and_signs hT.toFinset
    (fun w : NonzeroPrime L => if (w.under (𝓞 K)).asIdeal ∣ t then bv (w.under (𝓞 K)) else 1) k (fun _ => true)
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, dvd_extendIdeal_iff] at hb
  have hbt : ∀ w : NonzeroPrime L, (w.under (𝓞 K)).asIdeal ∣ t → w.valuation L (b - bv (w.under (𝓞 K))) ≤ exp (-(k : ℤ)) := by
    intro w hw
    have := hb w (hw.trans (dvd_mul_left _ _))
    rwa [if_pos hw] at this
  have hunit : ∀ w : NonzeroPrime L, (w.under (𝓞 K)).asIdeal ∣ t → w.valuation L b = 1 := by
    intro w hw
    have h1 := (hbv _ hw).1 w rfl
    exact ((w.valuation L).map_eq_of_sub_lt
      ((valuation_lt_one_of_le_exp_neg (by omega) (hbt w hw)).trans_eq h1.symm)).trans h1
  have hpos : IsTotallyPositive b := isTotallyPositive_of_signs hbs
  have hB : Units.mk0 b hb0 ∈ rayElements (extendIdeal L m) := by
    rw [mem_rayElements _ (extendIdeal_ne_bot m hm)]
    refine ⟨fun w hw => ?_, hpos⟩
    have hw' := (dvd_extendIdeal_iff m w).1 hw
    have := hb w (hw'.trans (dvd_mul_right _ _))
    rw [if_neg fun h => (w.under (𝓞 K)).prime.not_isUnit (hc.isUnit_of_dvd' hw' h)] at this
    exact this.trans (exp_neg_natCast_anti (by have := hk₂ w hw; rw [untopD_emultiplicity_eq_multiplicity w (extendIdeal_ne_bot m hm)]; omega))
  refine ⟨Units.mk0 b hb0, hB, fun w hw => hunit w ((dvd_extendIdeal_iff t w).1 hw), ?_⟩
  have hN : normUnits K L (Units.mk0 b hb0) ∈ rayElements m := normUnits_mem_rayElements m hm _ hB
  have hq : a / normUnits K L (Units.mk0 b hb0) ∈ rayElements m := (rayElements m).div_mem ha hN
  rw [mem_rayElements m hm] at hq
  rw [mem_rayElements _ hmt]
  refine ⟨fun v hv => ?_, hq.2⟩
  by_cases hvt : v.asIdeal ∣ t
  · have hvu := hu v hvt
    have h1 : v.valuation K (Algebra.norm K b - Algebra.norm K (bv v)) ≤ exp (-(k : ℤ)) :=
      valuation_norm_sub_norm_le v hvu k b (bv v) (fun w hw => ((hbv v hvt).1 w hw).le)
        (fun w hw => by have := hbt w (hw.symm ▸ hvt); rwa [hw] at this)
    have h2 : v.valuation K ((a : K) - Algebra.norm K b) ≤ exp (-(k : ℤ)) := by
      rw [show (a : K) - Algebra.norm K b
        = -((Algebra.norm K (bv v) - a) + (Algebra.norm K b - Algebra.norm K (bv v))) by ring, Valuation.map_neg]
      exact (v.valuation K).map_add_le (hbv v hvt).2 h1
    have hNb : v.valuation K (Algebra.norm K b) = 1 := by
      have h := (v.valuation K).map_sub_eq_of_lt_left (x := (a : K)) (y := (a : K) - Algebra.norm K b)
        (by rw [hat v hvt]; exact h2.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega))
      rwa [sub_sub_cancel, hat v hvt] at h
    have hne : Algebra.norm K b ≠ 0 := fun h => by simp [h] at hNb
    have e : ((a / normUnits K L (Units.mk0 b hb0) : Kˣ) : K) - 1
        = ((a : K) - Algebra.norm K b) / Algebra.norm K b := by
      rw [Units.val_div_eq_div_val, sub_div, div_self hne]; rfl
    rw [e, map_div₀, hNb, div_one]
    exact h2.trans (exp_neg_natCast_anti (by have := hk₁ v hv; rw [untopD_emultiplicity_eq_multiplicity v hmt]; omega))
  · rw [untopD_emultiplicity_eq_multiplicity v hmt, multiplicity_asIdeal_mul v hm ht, multiplicity_asIdeal_eq_zero hvt,
      add_zero, ← untopD_emultiplicity_eq_multiplicity v hm]
    exact hq.1 v ((v.prime.dvd_mul.1 hv).resolve_right hvt)

theorem normGroup_inf_coprimeIdeals_le [IsGalois K L] (m t : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ht : t ≠ ⊥) (hc : IsCoprime m t)
    (hu : ∀ v : NonzeroPrime K, v.asIdeal ∣ t → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) : normGroup L m ⊓ coprimeIdeals (m * t) ≤ normGroup L (m * t) := by
  have hmt : m * t ≠ ⊥ := mul_ne_zero hm ht
  intro d hd
  obtain ⟨hd, hdI⟩ := Subgroup.mem_inf.1 hd
  obtain ⟨p, hp, _, ⟨B, hB, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hd
  obtain ⟨B', hB', p', hp', rfl⟩ := Subgroup.mem_sup.1
    (coprimeIdeals_le_inf_sup_rayIdeals (extendIdeal L m) (extendIdeal L (m * t)) (extendIdeal_ne_bot m hm) (extendIdeal_ne_bot _ hmt) hB)
  have hN' : idealNorm K L B' ∈ coprimeIdeals (m * t) := idealNorm_mem_coprimeIdeals _ _ (Subgroup.mem_inf.1 hB').2
  have hq : p * idealNorm K L p' ∈ rayIdeals m :=
    (rayIdeals m).mul_mem hp (map_idealNorm_rayIdeals_le m hm (Subgroup.mem_map_of_mem _ hp'))
  have hqI : p * idealNorm K L p' ∈ coprimeIdeals (m * t) := by
    have e : p * idealNorm K L p' = p * idealNorm K L (B' * p') / idealNorm K L B' := by
      rw [map_mul, mul_comm (idealNorm K L B'), ← mul_assoc, mul_div_cancel_right]
    rw [e]; exact (coprimeIdeals (m * t)).div_mem hdI hN'
  obtain ⟨a, ha, hqa⟩ := (mem_rayIdeals m hm _).1 hq
  have hat : ∀ v : NonzeroPrime K, v.asIdeal ∣ t → v.valuation K (a : K) = 1 := by
    exact fun v hv => (valuation_eq_one_iff_ord_principalIdeal_eq_zero v a.ne_zero).2
      ((mem_coprimeIdeals _ _).1 (hqa ▸ hqI) v (hv.trans (dvd_mul_left _ _)))
  obtain ⟨b, hb, hbt, hab⟩ := exists_div_normUnits_mem_rayElements m t hm ht hc hu a ha hat
  have hbI : principalIdeal (b : L) ∈ coprimeIdeals (extendIdeal L (m * t)) := by
    rw [mem_coprimeIdeals]
    intro w hw
    rw [extendIdeal, Ideal.map_mul] at hw
    rcases w.prime.dvd_mul.1 hw with h | h
    · exact (mem_coprimeIdeals _ _).1 (rayIdeals_le_coprimeIdeals _ ((mem_rayIdeals _ (extendIdeal_ne_bot m hm) _).2 ⟨b, hb, rfl⟩)) w h
    · exact (valuation_eq_one_iff_ord_principalIdeal_eq_zero w b.ne_zero).1 (hbt w h)
  have e : p * idealNorm K L p' = principalIdeal ((a / normUnits K L b : Kˣ) : K) * idealNorm K L (principalIdeal (b : L)) := by
    have hn : Algebra.norm K (b : L) ≠ 0 := (normUnits K L b).ne_zero
    rw [idealNorm_principalIdeal _ b.ne_zero, ← principalIdeal_mul _ _ (Units.ne_zero _) hn, hqa, Units.val_div_eq_div_val]
    exact congrArg principalIdeal (div_mul_cancel₀ _ hn).symm
  refine Subgroup.mem_sup.2 ⟨_, (mem_rayIdeals _ hmt _).2 ⟨_, hab, rfl⟩, idealNorm K L (principalIdeal (b : L) * B'),
    Subgroup.mem_map_of_mem _ ((coprimeIdeals _).mul_mem hbI (Subgroup.mem_inf.1 hB').2), ?_⟩
  rw [map_mul, map_mul, ← mul_assoc, ← e, mul_assoc, mul_comm (idealNorm K L p')]

theorem exists_ramified_modulus_finrank_le_relIndex [IsGalois K L] (h : ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m₀ ∣ m →
      Module.finrank K L ≤ (normGroup L m).relIndex (coprimeIdeals m)) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m₀ ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      Module.finrank K L ≤ (normGroup L m₀).relIndex (coprimeIdeals m₀) := by
  obtain ⟨m₀, hm₀, h⟩ := h
  obtain ⟨r, hr, hr'⟩ := exists_ideal_dvd_iff_not_isUnramifiedIn (K := K) (L := L)
  obtain ⟨m, t, rfl, h1, h2⟩ := exists_eq_ramified_mul_unramified (L := L) m₀ hm₀
  have hm : m ≠ ⊥ := fun e => hm₀ (by simp [e])
  have ht : t ≠ ⊥ := fun e => hm₀ (by simp [e])
  have hM : r * m ≠ ⊥ := mul_ne_zero hr hm
  have hiff : ∀ v : NonzeroPrime K, v.asIdeal ∣ r * m ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := fun v =>
    ⟨fun hv => (v.prime.dvd_mul.1 hv).elim (hr' v).1 (h1 v), fun hv => ((hr' v).2 hv).trans (dvd_mul_right _ _)⟩
  refine ⟨r * m, hM, hiff, ?_⟩
  have hc : IsCoprime (r * m) t := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨hle1, hle2⟩ := sup_le_iff.1 hle
    let v : NonzeroPrime K := ⟨P, hP.isPrime, fun e => ht (le_bot_iff.1 (e ▸ hle2))⟩
    exact (hiff v).1 (Ideal.dvd_iff_le.2 hle1) (h2 v (Ideal.dvd_iff_le.2 hle2))
  have hb := h (r * m * t) (mul_ne_zero hM ht) ⟨r, by rw [mul_comm (m * t), mul_assoc]⟩
  have hI : coprimeIdeals (r * m * t) ≤ coprimeIdeals (r * m) := coprimeIdeals_anti _ _ (dvd_mul_right _ _)
  have hne := (relIndex_normGroup_le_and_ne_zero (L := L) (r * m) (r * m) hM dvd_rfl).2
  refine hb.trans (le_trans ?_ (Subgroup.relIndex_le_of_le_right hI hne))
  rw [← Subgroup.inf_relIndex_right (H := normGroup L (r * m))]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero ?_)
    (Subgroup.relIndex_dvd_of_le_left _ (normGroup_inf_coprimeIdeals_le _ _ hM ht hc h2))
  rw [Subgroup.inf_relIndex_right]
  exact fun e => hne (Subgroup.relIndex_eq_zero_of_le_right hI e)

end ClassFieldTheory
