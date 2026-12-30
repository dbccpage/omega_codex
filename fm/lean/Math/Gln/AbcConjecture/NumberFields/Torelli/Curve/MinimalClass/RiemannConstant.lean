import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped InnerProductSpace ComplexConjugate
open Module (finrank)

namespace RiemannConstantZeroFamilies

private lemma not_countable_univ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {Λ : AddSubgroup W} (c : Curve Λ) : ¬ (univ : Set c.C).Countable := by
  intro hc
  obtain ⟨P⟩ : Nonempty c.C := inferInstance
  have ht : (chartAt ℂ P).target.Countable := by
    rw [← (chartAt ℂ P).image_source_eq_target]
    exact (hc.mono (subset_univ _)).image _
  exact (chartAt ℂ P).open_target.measure_ne_zero MeasureTheory.volume
    ⟨_, (chartAt ℂ P).map_source (mem_chart_source ℂ P)⟩ (ht.measure_zero _)

private lemma sum_map_cl {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {Λ : AddSubgroup W} (c : Curve Λ) (R : Multiset c.C) :
    (R.map c.cl).sum = ((c.sum R : W) : W ⧸ Λ) := by
  induction R using Multiset.induction_on with
  | empty => simp [Curve.sum]
  | cons P R ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp [Curve.sum, Curve.cl]

variable [UptoConverse]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]

private lemma exists_point_sum {c : Curve Λ} {s : W → ℂ} {κ : W} [Nontrivial W]
    (hκ : c.RConst s κ) (h : Level Λ 1 s) (hm : c.Minimal) (Q : c.C) :
    ∃ P : c.C, ∃ T : Multiset c.C, T.card = finrank ℂ W - 1 ∧ s (c.x P - c.x Q - κ - c.sum T) ≠ 0 := by
  classical
  by_contra! H
  have hg : 0 < finrank ℂ W := Module.finrank_pos
  have hΛ : ∀ z l, l ∈ Λ → (s (z + l) = 0 ↔ s z = 0) := fun z l hl => by
    rw [← norm_eq_zero, h.norm_add hl, norm_eq_zero]
  have step : ∀ y, s y = 0 → ∀ P, s (y + c.x P - c.x Q) = 0 := by
    intro y hy P
    obtain ⟨T, hT, hl⟩ := (hκ.theta y).1 hy
    have e : y + c.x P - c.x Q = (c.x P - c.x Q - κ - c.sum T) + (y + c.sum T + κ) := by abel
    rw [e, hΛ _ _ hl]
    exact H P T (by omega)
  have iter : ∀ R : Multiset c.C, ∀ y, s y = 0 → s (y + c.sum R - R.card • c.x Q) = 0 := by
    intro R
    induction R using Multiset.induction_on with
    | empty => intro y hy; simpa [Curve.sum] using hy
    | cons P R ih =>
      intro y hy
      have e : y + c.sum (P ::ₘ R) - (P ::ₘ R).card • c.x Q =
          (y + c.sum R - R.card • c.x Q) + c.x P - c.x Q := by
        simp only [Curve.sum, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul]
        abel
      rw [e]
      exact step _ (ih y hy) P
  obtain ⟨P₀⟩ : Nonempty c.C := inferInstance
  set y₀ : W := -(c.sum (Multiset.replicate (finrank ℂ W - 1) P₀) + κ) with hy₀
  have h0 : s y₀ = 0 := by
    rw [hκ.theta]
    refine ⟨Multiset.replicate (finrank ℂ W - 1) P₀, by simp only [Multiset.card_replicate]; omega, ?_⟩
    rw [show y₀ + c.sum (Multiset.replicate (finrank ℂ W - 1) P₀) + κ = 0 by rw [hy₀]; abel]
    exact Λ.zero_mem
  refine h.2.2 (funext fun z => ?_)
  have hmem : ((z - y₀ + finrank ℂ W • c.x Q : W) : W ⧸ Λ) ∈ sums c.cl (finrank ℂ W) := by
    rw [(Curve.onto (c := c) h hm).1]
    trivial
  obtain ⟨R, hR, hRs⟩ := hmem
  rw [sum_map_cl, QuotientAddGroup.eq] at hRs
  have e : z = (y₀ + c.sum R - R.card • c.x Q) + (-c.sum R + (z - y₀ + finrank ℂ W • c.x Q)) := by
    rw [hR]; abel
  show s z = 0
  rw [e, hΛ _ _ hRs]
  exact iter R y₀ h0

private lemma zeros_cons {c : Curve Λ} {s : W → ℂ} {κ : W} (hκ : c.RConst s κ) (h : Level Λ 1 s)
    (hm : c.Minimal) {Q : c.C} {T : Finset c.C} (hQ : Q ∉ T) (hT : T.card + 1 = finrank ℂ W)
    {P : c.C} (hP : s (c.x P - (c.x Q + c.sum T.val + κ)) ≠ 0) :
    c.Zeros 1 s (c.x Q + c.sum T.val + κ) (Q ::ₘ T.val) := by
  classical
  obtain ⟨Z, hZ⟩ := (Curve.exists_zeros c h _).2 ⟨P, hP⟩
  have hmin : c.MinimalIn ⊤ := (Curve.minimal_iff c).1 hm
  have hnd : (Q ::ₘ T.val).Nodup := Multiset.nodup_cons.2 ⟨hQ, T.nodup⟩
  have mem0 : ∀ {a : W}, a = 0 → a ∈ Λ := fun ha => ha ▸ Λ.zero_mem
  have h0 : ∀ R ∈ Q ::ₘ T.val, s (c.x R - (c.x Q + c.sum T.val + κ)) = 0 := by
    intro R hR
    rw [hκ.theta]
    rcases Multiset.mem_cons.1 hR with rfl | hR
    · exact ⟨T.val, by simpa using hT, mem0 (by abel)⟩
    · have hpos : 0 < T.card := Finset.card_pos.2 ⟨R, hR⟩
      refine ⟨Q ::ₘ T.val.erase R, ?_, mem0 ?_⟩
      · rw [Multiset.card_cons, Multiset.card_erase_of_mem hR]
        simp only [Finset.card_val, Nat.pred_eq_sub_one] at hT ⊢
        omega
      · have e : c.sum T.val = c.x R + c.sum (T.val.erase R) := by
          conv_lhs => rw [← Multiset.cons_erase hR]
          simp [Curve.sum]
        simp only [Curve.sum, Multiset.map_cons, Multiset.sum_cons] at e ⊢
        rw [e]
        abel
  have hc := Curve.Zeros.eq_of_subset h hmin hZ hnd h0
  rw [← hc.2.2 (by rw [finrank_top, Multiset.card_cons, Finset.card_val, hT])]
  exact hZ

private lemma good {c : Curve Λ} {s : W → ℂ} {κ : W} [Nontrivial W] (hκ : c.RConst s κ)
    (h : Level Λ 1 s) (hm : c.Minimal) : c.Good s κ := by
  classical
  intro F
  have hg : 0 < finrank ℂ W := Module.finrank_pos
  choose P₀ T₀ hT₀ hs₀ using fun Q => exists_point_sum hκ h hm Q
  have hO : ¬ ((F : Set c.C)ᶜ).Countable := fun hc =>
    not_countable_univ c (by simpa using F.finite_toSet.countable.union hc)
  obtain ⟨P, hinj, hPO, hP⟩ := avoid (ι := F) (fun P => -c.x P) {y | s y = 0}
    (fun a => by simpa [sub_eq_add_neg] using (Curve.finite_or_all (c := c) h a).2)
    (finrank ℂ W - 1) (fun _ => (F : Set c.C)ᶜ) (fun _ => hO)
    (fun Q => c.x (P₀ Q) - c.x Q - κ)
    (fun Q => ⟨((T₀ Q).map fun P => -c.x P).sum, ⟨T₀ Q, hT₀ Q, rfl⟩, by
      simpa [Multiset.sum_map_neg, Curve.sum, sub_eq_add_neg] using hs₀ Q⟩)
  let T : Finset c.C := Finset.univ.map ⟨P, hinj⟩
  have hsum : c.sum T.val = ∑ j, c.x (P j) := by
    rw [Curve.sum, ← Finset.sum_eq_multiset_sum, Finset.sum_map]
    rfl
  refine ⟨T, Finset.disjoint_left.2 fun Q hQ hQT => ?_, fun Q hQ => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hQT
    exact hPO j hQ
  · refine zeros_cons hκ h hm (fun hQT => ?_) ?_ (P := P₀ Q) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hQT
      exact hPO j hQ
    · simp only [T, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    · have := hP ⟨Q, hQ⟩
      simp only [Set.mem_ofPred_eq] at this
      rw [hsum]
      convert this using 2
      simp only [Finset.sum_neg_distrib]
      abel

private lemma emb {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s) :
    c.Emb := by
  classical
  refine ⟨fun P Q hPQ => ?_, fun P hP => ?_⟩
  · obtain ⟨T, -, hT⟩ := hg {P, Q}
    have h1 := hT P (by simp)
    have h2 := hT Q (by simp)
    have e : c.x P + c.sum T.val + κ = c.x Q + c.sum T.val + κ + (c.x P - c.x Q) := by abel
    rw [e] at h1
    exact (Multiset.cons_inj_left _).1 (Curve.Zeros.unique h1 (Curve.Zeros.add h h2 hPQ))
  · obtain ⟨T, hd, hT⟩ := hg {P}
    have hPT : P ∉ T := Finset.disjoint_left.1 hd (Finset.mem_singleton_self P)
    have hz := hT P (Finset.mem_singleton_self P)
    rw [← Finset.insert_val_of_notMem hPT] at hz
    obtain ⟨ρ, hρ, -⟩ := Curve.Zeros.dual h hz
    have h1 := hρ P (Finset.mem_insert_self P T)
    rw [hP, map_zero] at h1
    exact zero_ne_one h1

open Classical in
private lemma exists_dual {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s)
    (hm : c.Minimal) (Q : c.C) :
    ∃ (T : Finset c.C) (ρ : c.C → W →L[ℂ] ℂ), Q ∈ T ∧
      (∀ P ∈ T, ∀ P' ∈ T, ρ P (c.vel P') = if P = P' then 1 else 0) ∧
      ∀ a, (∀ P, c.HolAt 1 a P) → ∀ v,
        ∑ P ∈ T, ρ P v * a P = c.int fun P => a P * conj (c.form v P) := by
  classical
  have hmin : c.MinimalIn ⊤ := (Curve.minimal_iff c).1 hm
  obtain ⟨T₀, hd, hT₀⟩ := hg {Q}
  have hQT : Q ∉ T₀ := Finset.disjoint_left.1 hd (Finset.mem_singleton_self Q)
  have hz := hT₀ Q (Finset.mem_singleton_self Q)
  rw [← Finset.insert_val_of_notMem hQT] at hz
  set T := insert Q T₀
  have hli : LinearIndepOn ℂ c.vel (T : Set c.C) :=
    (Curve.simple W Λ c ⊤ s ∅ h hmin).2.2 _ T hz
  obtain ⟨ρ, -, hρ⟩ := Curve.Zeros.dual h hz
  have hρ' : ∀ a, (∀ P, c.HolAt 1 a P) → ∀ v,
      ∑ P ∈ T, ρ P v * a P = c.int fun P => a P * conj (c.form v P) := fun a ha v => by
    simpa using hρ a ha v
  have hsum : ∀ v, ∑ P ∈ T, ρ P v • c.vel P = v := by
    intro v
    refine ext_inner_left ℂ fun w => ?_
    rw [inner_sum]
    have := hρ' (c.form w) (fun P => Curve.form_hol c w P) v
    simp only [inner_smul_right]
    rw [show ∑ P ∈ T, ρ P v * ⟪w, c.vel P⟫_ℂ = ∑ P ∈ T, ρ P v * c.form w P from rfl, this]
    exact hm w v
  refine ⟨T, ρ, Finset.mem_insert_self Q T₀, fun P hP P' hP' => ?_, hρ'⟩
  have e : ∑ P ∈ T, ρ P (c.vel P') • c.vel P =
      ∑ P ∈ T, (if P = P' then (1 : ℂ) else 0) • c.vel P := by
    rw [hsum]
    simp [hP']
  exact linearIndepOn_finset_iffₛ.1 hli _ _ e P hP

private lemma forms {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s)
    (hm : c.Minimal) : c.AllForms ⊤ := by
  classical
  intro a ha
  obtain ⟨Q₀⟩ : Nonempty c.C := inferInstance
  obtain ⟨T₁, ρ₁, -, -, h₁⟩ := exists_dual hg h hm Q₀
  set w : W := (InnerProductSpace.toDual ℂ W).symm (∑ P ∈ T₁, a P • ρ₁ P)
  have hw : ∀ v, ⟪w, v⟫_ℂ = c.int fun P => a P * conj (c.form v P) := by
    intro v
    rw [InnerProductSpace.toDual_symm_apply, ← h₁ a ha v]
    simp [mul_comm]
  refine ⟨w, Submodule.mem_top, funext fun Q => ?_⟩
  obtain ⟨T, ρ, hQ, hδ, hT⟩ := exists_dual hg h hm Q
  have e := hT a ha (c.vel Q)
  rw [← hw, ← hm w, Curve.gram, ← hT _ (fun P => Curve.form_hol c w P)] at e
  have e' : ∀ b : c.C → ℂ, ∑ P ∈ T, ρ P (c.vel Q) * b P = b Q := by
    intro b
    rw [Finset.sum_congr rfl fun P hP => by rw [hδ P hP Q hQ]]
    simp [hQ]
  rw [e', e'] at e
  exact e

end RiemannConstantZeroFamilies

theorem allHolomorphicFormsLemmas_holds : AllHolomorphicFormsLemmasOf := fun {_} =>
  ⟨RiemannConstantZeroFamilies.good, RiemannConstantZeroFamilies.emb, RiemannConstantZeroFamilies.forms⟩

end AbcNumberFields.Torelli
