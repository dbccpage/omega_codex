import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Disc

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v w z : ValuationSubring X.Ω}
  {A : Subring X.Ω} {t f c : X.Ω}

def openDisc (v : ValuationSubring X.Ω) : Set X.Ω := {c | IsAlgebraic X.k c ∧ c ∈ v.nonunits}

structure IsLocalModel (Y : X.Cover) (v : ValuationSubring X.Ω) (A : Subring X.Ω) (t : X.Ω) : Prop where
  isEtale : X.IsEtale Y
  isPadic : X.IsPadic v
  mem_cover : ∀ f ∈ A, f ∈ Y ⊔ X.geometric
  mem : ∀ f ∈ A, f ∈ v
  coord_mem : t ∈ A
  saturated : ∀ a, IsAlgebraic X.k a → ∀ f ∈ A, a * f ∈ v → a * f ∈ A
  scale : ∀ f ∈ Y ⊔ X.geometric, f ≠ 0 → ∃ a, IsAlgebraic X.k a ∧ v.valuation (a * f) = 1
  fraction : ∀ f ∈ Y ⊔ X.geometric, ∃ b ∈ A, b ≠ 0 ∧ b * f ∈ A
  point : ∀ c ∈ openDisc v, ∃ w, IsParameter w (t - c) ∧ ∀ f ∈ A, f ∈ w
  division : ∀ c ∈ openDisc v, ∀ f ∈ A, ∃ b, IsAlgebraic X.k b ∧ ∃ g ∈ A, f = b + (t - c) * g
  preparation : ∀ f ∈ A, v.valuation f = 1 → ∃ u ∈ A, u⁻¹ ∈ A ∧
    ∃ l : Multiset X.Ω, (∀ c ∈ l, c ∈ openDisc v) ∧ f = u * (l.map (t - ·)).prod

namespace IsLocalModel

private theorem valuation_eq_one (h₀ : f ≠ 0) (h : f ∈ w) (h' : f⁻¹ ∈ w) : w.valuation f = 1 := by
  rw [← w.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (w.valuation.pos_iff.2 h₀)] at h'
  exact le_antisymm h h'

private theorem constant_mem_cover (hc : IsAlgebraic X.k c) : c ∈ Y ⊔ X.geometric :=
  (le_sup_right : X.geometric ≤ _) (mem_geometric_of_isAlgebraic hc)

private theorem param_mem_nonunits (ht : IsParameter z t) : t ∈ z.nonunits :=
  (ht.hasOrder.mem_nonunits_iff ht.isPlace).2 one_pos

private theorem zero_mem_openDisc : (0 : X.Ω) ∈ openDisc v := ⟨isAlgebraic_zero, zero_mem _⟩

private theorem eq_zero_of_mul_eq_C {P : PowerSeries ℂ_[p]} {b c : ℂ_[p]} {M : ℝ} (hc : ‖c‖ < 1)
    (hP : ∀ i, ‖coeff i P‖ ≤ M) (h : (.X - .C c) * P = .C b) : P = 0 := by
  have step (i : ℕ) : coeff i P = c * coeff (i + 1) P := by
    simpa [sub_mul, PowerSeries.coeff_C, sub_eq_zero] using congrArg (coeff (i + 1)) h
  have bound (n : ℕ) : ∀ i, ‖coeff i P‖ ≤ ‖c‖ ^ n * M := by
    induction n with
    | zero => simpa using hP
    | succ n ih =>
      intro i
      rw [step, norm_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)
  ext i
  simpa using ge_of_tendsto'
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc).mul_const M) (bound · i)

variable (H : IsLocalModel Y v A t)
include H

theorem mem_universalCover (hf : f ∈ Y ⊔ X.geometric) : f ∈ X.universalCover :=
  sup_le H.isEtale.le X.geometric_le_universalCover hf

theorem coord_sub_mem (hc : c ∈ openDisc v) : t - c ∈ A :=
  sub_mem H.coord_mem (by
    simpa using H.saturated c hc.1 1 (one_mem _) (by simpa using v.nonunits_subset hc.2))

theorem exists_unit_multiple (hf : f ∈ A) (h₀ : f ≠ 0) :
    ∃ a, IsAlgebraic X.k a ∧ a * f ∈ A ∧ v.valuation (a * f) = 1 :=
  let ⟨a, ha, h⟩ := H.scale f (H.mem_cover f hf) h₀
  ⟨a, ha, H.saturated a ha f hf ((v.valuation_le_one_iff _).1 h.le), h⟩

theorem pole_induction (Q : X.Ω → Prop) (base : ∀ f ∈ A, Q f)
    (step : ∀ c ∈ openDisc v, ∀ f, Q ((t - c) * f) → Q f) (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v) :
    Q f := by
  obtain ⟨b, hb, hb₀, hbf⟩ := H.fraction f hf
  obtain ⟨a, ha, hab, h₁⟩ := H.exists_unit_multiple hb hb₀
  obtain ⟨u, -, hu, l, hl, e⟩ := H.preparation _ hab h₁
  have hu₀ : u ≠ 0 := by rintro rfl; simp [e] at h₁
  have h := mul_mem hu (H.saturated a ha _ hbf (mul_assoc a b f ▸ mul_mem (H.mem _ hab) hv))
  rw [← mul_assoc a, e, mul_assoc, inv_mul_cancel_left₀ hu₀] at h
  replace h := base _ h
  clear e
  induction l using Multiset.induction with
  | empty => simpa using h
  | cons c l ih =>
    rw [Multiset.forall_mem_cons] at hl
    exact ih hl.2 (step c hl.1 _ (by simpa [mul_assoc] using h))

theorem mem_of_forall_mem (hf : f ∈ Y ⊔ X.geometric)
    (h : ∀ w : ValuationSubring X.Ω, (∀ a ∈ A, a ∈ w) → f ∈ w) : f ∈ A := by
  refine H.pole_induction (fun f => (∀ w : ValuationSubring X.Ω, (∀ a ∈ A, a ∈ w) → f ∈ w) → f ∈ A)
    (fun _ h _ => h) (fun c hc f ih h => ?_) hf (h v H.mem) h
  obtain ⟨w, hw, hA⟩ := H.point c hc
  obtain ⟨b, hb, g, hg, e⟩ := H.division c hc _
    (ih fun w hw => mul_mem (hw _ (H.coord_sub_mem hc)) (h w hw))
  obtain rfl : b = 0 := eq_zero_of_mem_nonunits hw.isPlace hb (by
    rw [show b = (t - c) * (f - g) by linear_combination -e]
    exact mul_mem_nonunits (param_mem_nonunits hw) (sub_mem (h w hA) (hA _ hg)))
  rwa [mul_left_cancel₀ (hw.hasOrder.ne_zero hw.isPlace) (e.trans (zero_add _))]

theorem mem_of_pow_mem (hf : f ∈ Y ⊔ X.geometric) {n : ℕ} (hn : n ≠ 0) (h : f ^ n ∈ A) : f ∈ A :=
  H.mem_of_forall_mem hf fun w hw => by
    rw [← w.valuation_le_one_iff, ← pow_le_one_iff hn, ← map_pow, w.valuation_le_one_iff]
    exact hw _ h

section Seidenberg
open Polynomial hiding X coeff
variable {K : Type} [Field K] (π : A →+* K) (hπ : ∀ a : A, π a ≠ 0 → (a : X.Ω)⁻¹ ∈ A)
  (hf : f ∈ Y ⊔ X.geometric)
include hπ hf

theorem map_coeff_eq_zero (h : f ∉ A) (h' : f⁻¹ ∉ A) (i : ℕ) {P : Polynomial A} {a : A}
    (e : aeval f P = a) (ha : π a = 0) : π (P.coeff i) = 0 := by
  induction i using Nat.strong_induction_on generalizing P a with | _ i ih =>
  have h₀ : f ≠ 0 := fun e => h (e ▸ zero_mem _)
  have mem (S : Subring X.Ω) (hA : ∀ a ∈ A, a ∈ S) (hf : f ∈ S) : aeval f P.divX ∈ S := by
    rw [aeval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (hA _ (P.divX.coeff j).2) (pow_mem hf j)
  obtain ⟨d, rfl⟩ : ∃ d, a = d + P.coeff 0 := ⟨_, (sub_add_cancel _ _).symm⟩
  have hd : f * aeval f P.divX = d := by
    conv_lhs at e => rw [← P.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact add_right_cancel e
  obtain ⟨b, hb⟩ : ∃ b : A, aeval f P.divX = b :=
    ⟨⟨_, H.mem_of_forall_mem (mem (Y ⊔ X.geometric).toSubring H.mem_cover hf) fun w hw =>
      (w.mem_or_inv_mem f).elim (mem w.toSubring hw) fun h => by
        simpa [← hd, h₀] using mul_mem h (hw _ d.2)⟩, rfl⟩
  rw [hb] at hd
  have ne {a : A} (h : π a ≠ 0) : (a : X.Ω) ≠ 0 := fun e => h (by simp [show a = 0 from Subtype.ext e])
  cases i with
  | zero =>
    have : π d = 0 := not_not.1 fun hu => h' (by
      have := mul_mem b.2 (hπ d hu)
      rwa [← hd, mul_inv_rev, mul_inv_cancel_left₀ (right_ne_zero_of_mul (hd ▸ ne hu))] at this)
    simpa [this] using ha
  | succ i =>
    refine P.coeff_divX ▸ ih i i.lt_succ_self hb (not_not.1 fun hu => h ?_)
    have := mul_mem d.2 (hπ b hu)
    rwa [← hd, mul_inv_cancel_right₀ (ne hu)] at this

theorem mem_or_inv_mem (ht : π ⟨t, H.coord_mem⟩ = 0) (ht₀ : t ≠ 0) {Q : Polynomial X.Ω}
    (hQ : ∀ i, Q.coeff i ∈ A) {j : ℕ} (hj : Q.coeff j = 1)
    (h : ∀ S : Subring X.Ω, A ≤ S → f ∈ S → IsIntegral S (Q.eval f / t)) : f ∈ A ∨ f⁻¹ ∈ A := by
  by_contra! hne
  obtain ⟨Q, rfl⟩ := (mem_lifts (f := algebraMap A X.Ω) Q).1
    (Q.lifts_iff_coeff_lifts.2 fun i => ⟨⟨_, hQ i⟩, rfl⟩)
  let S := (aeval (R := A) f).toRingHom.range
  have hS : A ≤ S := fun a ha => ⟨C ⟨a, ha⟩, aeval_C _ _⟩
  obtain ⟨M, hM, e⟩ := h S hS ⟨.X, aeval_X _⟩
  rw [eval_map_algebraMap] at e
  obtain ⟨⟨_, P, rfl⟩, hP⟩ := dvd_pow_natDegree_of_eval₂_eq_zero (f := algebraMap S X.Ω)
    Subtype.val_injective hM ⟨t, hS H.coord_mem⟩ ⟨aeval f Q, Q, rfl⟩ _ e (mul_div_cancel₀ _ ht₀)
  have zero : (Q ^ M.natDegree - C (⟨t, H.coord_mem⟩ : A) * P).map π = 0 := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    refine H.map_coeff_eq_zero π hπ hf hne.1 hne.2 i ?_ (map_zero π)
    rw [map_sub, map_pow, map_mul, aeval_C]
    exact sub_eq_zero.2 (congrArg Subtype.val hP)
  replace zero : Q.map π ^ M.natDegree = 0 := by simpa [ht] using zero
  replace hj : Q.coeff j = 1 := Subtype.ext ((Q.coeff_map _ j).symm.trans hj)
  simpa [hj] using congrArg (Polynomial.coeff · j) (eq_zero_of_pow_eq_zero zero)

end Seidenberg

theorem exists_pow_eq_unit {s : X.Ω} (hs : s ∈ X.universalCover) (hs₀ : s ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (hsn : s ^ n ∈ Y ⊔ X.geometric) : ∃ f ∈ Y ⊔ X.geometric, ∃ u ∈ A, u⁻¹ ∈ A ∧ u ≠ 0 ∧
      ∃ a, IsAlgebraic X.k a ∧ a * (s * f) ^ n = u := by
  classical
  obtain ⟨b, hb, hb₀, hbs⟩ := H.fraction _ hsn
  have h₀ := mul_ne_zero hs₀ hb₀
  have hA : (s * b) ^ n ∈ A := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    convert mul_mem hbs (pow_mem hb m) using 1
    ring
  obtain ⟨a, ha, hab, h₁⟩ := H.exists_unit_multiple hA (pow_ne_zero _ h₀)
  obtain ⟨u, hu, hu', l, hl, e⟩ := H.preparation _ hab h₁
  have hne : a * (s * b) ^ n ≠ 0 := fun h => by simp [h] at h₁
  have hu₀ : u ≠ 0 := left_ne_zero_of_mul (e ▸ hne)
  obtain ⟨l', rfl⟩ : ∃ l', l = n • l' := l.exists_smul_of_dvd_count fun c hc => by
    obtain ⟨w, hw, hwA⟩ := H.point c (hl c hc)
    have hp := hw.isPlace
    have count (m : Multiset X.Ω) (hm : ∀ d ∈ m, IsAlgebraic X.k d) :
        X.HasOrder w (m.map (t - ·)).prod (m.count c) := by
      induction m using Multiset.induction with
      | empty => simpa using (hasOrder_zero_iff hp).2 (map_one _)
      | cons d m ih =>
        rw [Multiset.forall_mem_cons] at hm
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.count_cons, add_comm, Nat.cast_add]
        refine .mul ?_ (ih hm.2) hp
        split_ifs with h
        · exact h ▸ hw.hasOrder
        have h₁ := valuation_eq_one_of_isAlgebraic hp ((hl c hc).1.sub hm.1) (sub_ne_zero.2 h)
        rw [Nat.cast_zero, hasOrder_zero_iff hp, ← sub_add_sub_cancel t c d,
          Valuation.map_add_eq_of_lt_right _ (h₁ ▸ param_mem_nonunits hw), h₁]
    obtain ⟨m, hm⟩ := exists_hasOrder hp (mul_mem hs (H.mem_universalCover (H.mem_cover _ hb))) h₀
    have h := (hasOrder_of_isAlgebraic hp ha (left_ne_zero_of_mul hne)).mul (hm.pow n) hp
    rw [e] at h
    have := (((hasOrder_zero_iff hp).2 (valuation_eq_one hu₀ (hwA _ hu) (hwA _ hu'))).mul
      (count l fun d hd => (hl d hd).1) hp).unique h hp
    exact Int.natCast_dvd_natCast.1 ⟨m, by simpa using this⟩
  rw [Multiset.map_nsmul, Multiset.prod_nsmul] at e
  refine ⟨b / (l'.map (t - ·)).prod, div_mem (H.mem_cover _ hb) (H.mem_cover _ ?_), u, hu, hu', hu₀,
    a, ha, ?_⟩
  · exact multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun c hc =>
      H.coord_sub_mem (hl c (Multiset.mem_nsmul.2 ⟨hn, hc⟩)))
  · rw [← mul_div_assoc, div_pow, ← mul_div_assoc, div_eq_iff (right_ne_zero_of_mul (e ▸ hne)), e]

theorem exists_eq_add_mul (hf : f ∈ A) : ∃ b : X.constants, (b : X.Ω) ∈ A ∧ ∃ g ∈ A, f = b + t * g := by
  obtain ⟨b, hb, g, hg, e⟩ := H.division 0 zero_mem_openDisc f hf
  rw [sub_zero] at e
  exact ⟨⟨b, mem_algebraicClosure_iff.2 hb⟩,
    (add_mem_cancel_right (mul_mem H.coord_mem hg)).1 (e ▸ hf), g, hg, e⟩

variable (ht : IsParameter z t) (hz : ∀ f ∈ A, f ∈ z)
include hz

theorem mem_germs (hf : f ∈ A) : f ∈ germs z := ⟨H.mem_universalCover (H.mem_cover f hf), hz f hf⟩

include ht

theorem norm_coeff_le (hf : f ∈ A) (i : ℕ) : ‖coeff i (expansion z t f)‖ ≤ 1 := by
  induction i using Nat.strong_induction_on generalizing f with | _ i ih =>
  obtain ⟨b, hb, g, hg, rfl⟩ := H.exists_eq_add_mul hf
  rw [ht.expansion_add (H.mem_germs hz hb) (mul_mem ht.mem_germs (H.mem_germs hz hg)),
    ht.expansion_mul ht.mem_germs (H.mem_germs hz hg), ht.expansion_self, ht.expansion_constant]
  cases i with
  | zero => simpa using (mem_iff_norm_le H.isPadic b).1 (H.mem _ hb)
  | succ i => simpa [PowerSeries.coeff_C] using ih i i.lt_succ_self hg

theorem mem_bounded (hf : f ∈ A) : f ∈ ht.bounded :=
  ht.mem_bounded.2 ⟨H.mem_germs hz hf, 1, H.norm_coeff_le ht hz hf⟩

theorem mem_fibre (hw : IsGaussPoint ht w) : w ∈ X.fibre (Y ⊔ X.geometric) v := by
  have le {f : X.Ω} : f ∈ Y ⊔ X.geometric → f ∈ v → f ∈ w := by
    refine H.pole_induction (· ∈ w)
      (fun f hf => (hw.mem_iff (H.mem_bounded ht hz hf)).2 (H.norm_coeff_le ht hz hf))
      fun c hc f h => ?_
    have h₁ : 1 ≤ w.valuation (t - c) := not_lt.1 fun h => by
      have := (hw.mem_nonunits_iff (H.mem_bounded ht hz (H.coord_sub_mem hc))).1 h 1
      lift c to X.constants using mem_algebraicClosure_iff.2 hc.1
      rw [ht.expansion_sub ht.mem_germs (constant_mem_germs ht.isPlace c), ht.expansion_self,
        ht.expansion_constant] at this
      simp at this
    rw [← w.valuation_le_one_iff] at h ⊢
    rw [map_mul] at h
    exact (le_mul_of_one_le_left' h₁).trans h
  refine fun f hf => ⟨fun h => ?_, le hf⟩
  obtain rfl | h₀ := eq_or_ne f 0
  · exact zero_mem _
  obtain ⟨a, ha, h₁⟩ := H.scale f hf h₀
  have ha₀ : a ≠ 0 := by rintro rfl; simp at h₁
  have := mul_mem h (le (inv_mem (mul_mem (constant_mem_cover ha) hf))
    ((v.valuation_le_one_iff _).1 (by rw [map_inv₀, h₁, inv_one])))
  rw [mul_inv_rev, mul_inv_cancel_left₀ h₀, hw.isPadic.mem_iff H.isPadic ha.inv] at this
  exact inv_mul_cancel_left₀ ha₀ f ▸ mul_mem this ((v.valuation_le_one_iff _).1 h₁.le)

theorem mem_iff : f ∈ A ↔ f ∈ Y ⊔ X.geometric ∧ f ∈ z ∧ ∀ i, ‖coeff i (expansion z t f)‖ ≤ 1 := by
  refine ⟨fun h => ⟨H.mem_cover f h, hz f h, H.norm_coeff_le ht hz h⟩, fun ⟨hf, hfz, h⟩ => ?_⟩
  have hb : f ∈ ht.bounded := ht.mem_bounded.2 ⟨⟨H.mem_universalCover hf, hfz⟩, 1, h⟩
  obtain ⟨w, hw⟩ := ht.exists_isGaussPoint
  refine H.pole_induction (fun f => f ∈ ht.bounded → f ∈ A) (fun _ h _ => h) (fun c hc f ih h => ?_) hf
    ((H.mem_fibre ht hz hw f hf).1 ((hw.mem_iff hb).2 h)) hb
  have htc := H.coord_sub_mem hc
  obtain ⟨b, hb, g, hg, e⟩ := H.division c hc _ (ih (mul_mem (H.mem_bounded ht hz htc) h))
  obtain ⟨hfg, M, hM⟩ := ht.mem_bounded.1 (sub_mem h (H.mem_bounded ht hz hg))
  lift c to X.constants using mem_algebraicClosure_iff.2 hc.1
  lift b to X.constants using mem_algebraicClosure_iff.2 hb
  replace e := congrArg (expansion z t) (show (t - c) * (f - g) = b by linear_combination e)
  rw [ht.expansion_mul (H.mem_germs hz htc) hfg,
    ht.expansion_sub ht.mem_germs (constant_mem_germs ht.isPlace c), ht.expansion_self,
    ht.expansion_constant, ht.expansion_constant] at e
  rwa [sub_eq_zero.1 ((ht.expansion_eq_zero hfg).1
    (eq_zero_of_mul_eq_C ((mem_nonunits_iff_norm_lt H.isPadic c).1 hc.2) hM e))]

theorem normalize {s : X.Ω} (hs : s ∈ X.universalCover) (hs₀ : s ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (hsn : s ^ n ∈ Y ⊔ X.geometric) :
    ∃ f ∈ Y ⊔ X.geometric, (s * f) ^ n ∈ A ∧ s * f - 1 ∈ z.nonunits := by
  obtain ⟨f, hf, u, hu, hu', hu₀, a, ha, e⟩ := H.exists_pow_eq_unit hs hs₀ hn hsn
  have hp := ht.isPlace
  have ha₀ : a ≠ 0 := left_ne_zero_of_mul (e ▸ hu₀)
  have hsf : s * f ≠ 0 := ne_zero_pow hn (right_ne_zero_of_mul (e ▸ hu₀))
  have h₁ : z.valuation (s * f) = 1 := by
    have := valuation_eq_one hu₀ (hz _ hu) (hz _ hu')
    rwa [← e, map_mul, valuation_eq_one_of_isAlgebraic hp ha ha₀, one_mul, map_pow,
      pow_eq_one_iff_left hn] at this
  have hinv : (s * f)⁻¹ ∈ z := (z.valuation_le_one_iff _).1 (by rw [map_inv₀, h₁, inv_one])
  obtain ⟨d, hd, h⟩ := exists_value hp hinv
  have const {d : X.Ω} (hd : IsAlgebraic X.k d) : d ∈ z :=
    (constant_mem_germs hp ⟨d, mem_algebraicClosure_iff.2 hd⟩).2
  obtain ⟨b, hb, g, hg, e'⟩ := H.exists_eq_add_mul hu'
  have value : (b : X.Ω) = d ^ n * a⁻¹ := by
    refine value_unique (f := u⁻¹) hp (mem_algebraicClosure_iff.1 b.2) ((hd.pow n).mul ha.inv) ?_ ?_
    · rw [e', add_sub_cancel_left]
      exact mul_mem_nonunits (param_mem_nonunits ht) (hz _ hg)
    rw [← e, mul_inv_rev, ← sub_mul, ← inv_pow, ← (Commute.all _ _).mul_geom_sum₂]
    exact mul_mem_nonunits (mul_mem_nonunits h
      (sum_mem fun i _ => mul_mem (pow_mem hinv _) (pow_mem (const hd) _))) (const ha.inv)
  refine ⟨f * d, mul_mem hf (constant_mem_cover hd), ?_, ?_⟩
  · convert mul_mem hb hu using 1
    rw [value, ← e, mul_assoc, inv_mul_cancel_left₀ ha₀]
    ring
  · convert neg_mem (mul_mem_nonunits h ((z.valuation_le_one_iff _).1 h₁.le)) using 1
    rw [sub_mul, inv_mul_cancel₀ hsf]
    ring

end IsLocalModel

end MainClauses.AnabelianReciprocity.PadicSection.Forms
