import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
open NumberField Filter
open RamanujanSelberg (Pl RealIsobaricSum Sat)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal.Mem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent
variable {K : Type} [Field K] [NumberField K] {α β γ γ' δ δ' ε : Sys K} {e e' : Pl K → ℂ} {m n : ℕ}

theorem bd (h : IsWeaklyAutomorphic γ) : Bd (LanglandsGroupStatements.tr γ) := (auxiliary_assembly_step_holds K).tm γ ((was K).tm γ h)
theorem tr_add (γ δ : Sys K) : LanglandsGroupStatements.tr (γ + δ) = LanglandsGroupStatements.tr γ + LanglandsGroupStatements.tr δ := funext fun v => by simp [LanglandsGroupStatements.tr]
theorem tr_zero : LanglandsGroupStatements.tr (0 : Sys K) = 0 := funext fun v => by simp [LanglandsGroupStatements.tr]
theorem tr_sum {ι : Type} (s : Finset ι) (c : ι → Sys K) : LanglandsGroupStatements.tr (∑ i ∈ s, c i) = ∑ i ∈ s, LanglandsGroupStatements.tr (c i) := funext fun v => by
  simp [LanglandsGroupStatements.tr, Multiset.sum_sum]
theorem trace_rankOneSystem (e : Pl K → ℂ) : LanglandsGroupStatements.tr (ch e) = e := funext fun v => by simp [LanglandsGroupStatements.tr, ch]
theorem tr_congr (h : γ =ᶠ[cofinite] δ) : LanglandsGroupStatements.tr γ =ᶠ[cofinite] LanglandsGroupStatements.tr δ := h.mono fun _ hv => congrArg Multiset.sum hv
theorem rankOneSystem_congr : ch e =ᶠ[cofinite] ch e' ↔ e =ᶠ[cofinite] e' := by simp [EventuallyEq, ch]
theorem cuspidalSum_zero : IsWeaklyAutomorphic (0 : Sys K) := ⟨∅, 0, by simp, by simp⟩

theorem isCuspidalSystem_iff_exists_cus : IsCuspidalSystem γ ↔ ∃ S, IsUnimodularCuspidalOff S γ :=
  ⟨fun ⟨f, h⟩ => (exists_par_cus_of_eventually_sat (h.mono fun v hv => ⟨hv, unr K f v _ hv⟩)).imp fun _ h => h.2, fun ⟨S, ⟨f, h⟩, _⟩ => ⟨f, (ev_notMem S).mono h⟩⟩
theorem wa_of_cuspidal (h : IsCuspidalSystem γ) : IsWeaklyAutomorphic γ := (isCuspidalSystem_iff_exists_cus.1 h).elim fun _ h => h.wa
theorem isCuspidalSystem_congr (h : IsCuspidalSystem γ) (q : γ =ᶠ[cofinite] δ) : IsCuspidalSystem δ := h.imp fun _ h => (h.and q).mono fun _ hv => hv.2 ▸ hv.1
theorem isCuspidalSystem_one : IsCuspidalSystem (ch 1 : Sys K) := (allFieldsUnramifiedCharacterRules_holds K).one.imp fun _ h => .of_forall fun v => h v (by simp)
theorem member_congr (h : Member α γ) (q : α =ᶠ[cofinite] β) (r : γ =ᶠ[cofinite] δ) : Member β δ :=
  ⟨isCuspidalSystem_congr h.1 q, h.2.imp fun _ h => ⟨h.1, r.symm.trans (h.2.trans (q.add .rfl))⟩⟩
theorem cuspidalSum_of_member (h : Member α γ) : IsWeaklyAutomorphic γ := h.2.elim fun _ k => ((wa_of_cuspidal h.1).add k.1).congr k.2.symm
theorem fam (h : IsWeaklyAutomorphic γ) : ∃ (r : ℕ) (c : Fin r → Sys K), (∀ i, IsCuspidalSystem (c i)) ∧ γ =ᶠ[cofinite] ∑ i, c i :=
  have ⟨S, r, c, a, b⟩ := h.fam
  ⟨r, c, fun i => isCuspidalSystem_iff_exists_cus.2 ⟨S, a i⟩, (ev_notMem S).mono fun v hv => (b v hv).trans (Finset.sum_apply ..).symm⟩
theorem eq_of_tr (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) (q : LanglandsGroupStatements.tr γ =ᶠ[cofinite] LanglandsGroupStatements.tr δ) : γ =ᶠ[cofinite] δ :=
  (waP K γ δ h h').2.1 (hasDirichletMean_zero_of_eventually_zero (q.mono fun v hv => by simp [hv]))

theorem pair_unique (h : Pair γ δ m) (h' : Pair γ δ n) : m = n := Nat.cast_injective (Pair.unique h h')
theorem pair_symm (h : Pair γ δ m) : Pair δ γ m := by simpa [Pair] using Pair.symm (auxiliary_assembly_step_holds K) h
def pr (γ δ : Sys K) : ℕ := if h : ∃ m, Pair γ δ m then h.choose else 0
theorem pairing_eq_of_pair (h : Pair γ δ m) : pr γ δ = m := by
  rw [pr, dite_eq_left ⟨m, h⟩]; exact pair_unique (Exists.choose_spec (⟨m, h⟩ : ∃ m, Pair γ δ m)) h
theorem pair_pairing (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : Pair γ δ (pr γ δ) := (waP K γ δ h h').1.elim fun _ k => (pairing_eq_of_pair k).symm ▸ k
theorem pair_iff (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : Pair γ δ m ↔ pr γ δ = m := ⟨pairing_eq_of_pair, fun k => k ▸ pair_pairing h h'⟩
theorem pairing_comm₄ (γ δ : Sys K) : pr γ δ = pr δ γ := by
  by_cases h : ∃ m, Pair γ δ m
  · exact h.elim fun _ k => (pairing_eq_of_pair k).trans (pairing_eq_of_pair (pair_symm k)).symm
  · rw [pr, pr, dite_eq_right h, dite_eq_right fun k => h (k.imp fun _ => pair_symm)]
theorem pairing_eq_of_tr_mul_conj_eq (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) (q : ∀ᶠ v in cofinite, LanglandsGroupStatements.tr γ v * conj (LanglandsGroupStatements.tr δ v) = LanglandsGroupStatements.tr γ' v * conj (LanglandsGroupStatements.tr δ' v)) : pr γ δ = pr γ' δ' :=
  (pairing_eq_of_pair (hasDirichletMean_congr_cofinite ((bd h).mul (bd h')) q (pair_pairing h h'))).symm
theorem pairing_congr₂ (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) (q : γ =ᶠ[cofinite] γ') (r : δ =ᶠ[cofinite] δ') : pr γ δ = pr γ' δ' :=
  pairing_eq_of_tr_mul_conj_eq h h' (((tr_congr q).and (tr_congr r)).mono fun v hv => by rw [hv.1, hv.2])
theorem pairing_add_left₆ (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic γ') (k : IsWeaklyAutomorphic δ) : pr (γ + γ') δ = pr γ δ + pr γ' δ := pairing_eq_of_pair (by
  rw [Pair, tr_add, Nat.cast_add]; exact Pair.add_l (auxiliary_assembly_step_holds K) (bd h) (bd h') (bd k) (pair_pairing h k) (pair_pairing h' k))
theorem pairing_add_right₅ (h : IsWeaklyAutomorphic γ) (k : IsWeaklyAutomorphic δ) (k' : IsWeaklyAutomorphic δ') : pr γ (δ + δ') = pr γ δ + pr γ δ' := by
  rw [pairing_comm₄, pairing_add_left₆ k k' h, pairing_comm₄ δ, pairing_comm₄ δ']
theorem pairing_sum_left {ι : Type} (s : Finset ι) (c : ι → Sys K) (h : ∀ i ∈ s, IsWeaklyAutomorphic (c i)) (k : IsWeaklyAutomorphic δ) : pr (∑ i ∈ s, c i) δ = ∑ i ∈ s, pr (c i) δ := pairing_eq_of_pair (by
  rw [Pair, tr_sum, Nat.cast_sum]; exact Pair.sum_l (auxiliary_assembly_step_holds K) s _ _ (bd k) fun i hi => ⟨bd (h i hi), pair_pairing (h i hi) k⟩)
theorem pairing_sum_right {ι : Type} (s : Finset ι) (c : ι → Sys K) (k : IsWeaklyAutomorphic δ) (h : ∀ i ∈ s, IsWeaklyAutomorphic (c i)) : pr δ (∑ i ∈ s, c i) = ∑ i ∈ s, pr δ (c i) := by
  simp only [pairing_comm₄ δ, pairing_sum_left s c h k]
theorem pairing_eq_zero_of_left_eventuallyEq_zero (k : IsWeaklyAutomorphic δ) (q : γ =ᶠ[cofinite] 0) : pr γ δ = 0 := by
  have := pairing_add_left₆ cuspidalSum_zero cuspidalSum_zero k
  rw [add_zero] at this
  rw [← pairing_congr₂ cuspidalSum_zero k q.symm .rfl]; omega
theorem pairing_self_of_cuspidal (h : IsCuspidalSystem γ) : pr γ γ = 1 := (isCuspidalSystem_iff_exists_cus.1 h).elim fun S k => pairing_eq_of_pair (by simpa [Pair] using ((was K).cuspCondition₂ S γ k).2)
theorem pairing_of_cuspidal_eq_ite (h : IsCuspidalSystem γ) (h' : IsCuspidalSystem δ) : pr γ δ = if γ =ᶠ[cofinite] δ then 1 else 0 := by
  split_ifs with q
  · rw [← pairing_congr₂ (wa_of_cuspidal h) (wa_of_cuspidal h) .rfl q, pairing_self_of_cuspidal h]
  · obtain ⟨S, a⟩ := isCuspidalSystem_iff_exists_cus.1 h
    obtain ⟨T, b⟩ := isCuspidalSystem_iff_exists_cus.1 h'
    have := (a.mono (Finset.subset_union_left (s₂ := T))).ip (auxiliary_assembly_step_holds K) (b.mono Finset.subset_union_right)
    rw [ite_eq_right fun z : EqOff _ γ δ => q ((ev_notMem _).mono z)] at this
    exact pairing_eq_of_pair (by simpa [Pair] using this)
theorem pairing_pos_iff_of_cuspidal (h : IsCuspidalSystem γ) (h' : IsCuspidalSystem δ) : 0 < pr γ δ ↔ γ =ᶠ[cofinite] δ := by
  rw [pairing_of_cuspidal_eq_ite h h']; split_ifs with q <;> simp [q]

theorem member_iff (h : IsCuspidalSystem α) (k : IsWeaklyAutomorphic γ) : Member α γ ↔ 0 < pr α γ := by
  refine ⟨fun ⟨_, ε, a, b⟩ => ?_, fun p => ⟨h, ?_⟩⟩
  · rw [pairing_congr₂ (wa_of_cuspidal h) k .rfl b, pairing_add_right₅ (wa_of_cuspidal h) (wa_of_cuspidal h) a, pairing_self_of_cuspidal h]; omega
  · obtain ⟨r, c, a, b⟩ := fam k
    rw [pairing_congr₂ (wa_of_cuspidal h) k .rfl b, pairing_sum_right _ _ (wa_of_cuspidal h) fun i _ => wa_of_cuspidal (a i)] at p
    obtain ⟨i, hi, p⟩ := Finset.exists_ne_zero_of_sum_ne_zero p.ne'
    refine ⟨_, IsWeaklyAutomorphic.sum (Finset.univ.erase i) c fun i _ => wa_of_cuspidal (a i), b.trans ?_⟩
    rw [← Finset.add_sum_erase _ _ hi]
    exact ((pairing_pos_iff_of_cuspidal h (a i)).1 (Nat.pos_of_ne_zero p)).symm.add .rfl
theorem member_iff_of_isCuspidalSystem (k : IsCuspidalSystem γ) : Member α γ ↔ α =ᶠ[cofinite] γ :=
  ⟨fun h => (pairing_pos_iff_of_cuspidal h.1 k).1 ((member_iff h.1 (wa_of_cuspidal k)).1 h), fun q => ⟨isCuspidalSystem_congr k q.symm, 0, cuspidalSum_zero, by rw [add_zero]; exact q.symm⟩⟩
theorem member_add (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : Member α (γ + δ) ↔ Member α γ ∨ Member α δ := by
  by_cases c : IsCuspidalSystem α
  · rw [member_iff c (h.add h'), member_iff c h, member_iff c h', pairing_add_right₅ (wa_of_cuspidal c) h h']; omega
  · simp [Member, c]
theorem member_sum {ι : Type} (s : Finset ι) (c : ι → Sys K) (h : ∀ i ∈ s, IsWeaklyAutomorphic (c i)) : Member α (∑ i ∈ s, c i) ↔ ∃ i ∈ s, Member α (c i) := by
  by_cases a : IsCuspidalSystem α
  · rw [member_iff a (IsWeaklyAutomorphic.sum s c h), pairing_sum_right s c (wa_of_cuspidal a) h, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
    push Not
    exact exists_congr fun i => and_congr_right fun hi => by rw [member_iff a (h i hi), Nat.pos_iff_ne_zero]
  · simp [Member, a]
theorem pairing_pos_iff_exists_member (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : 0 < pr γ δ ↔ ∃ α, Member α γ ∧ Member α δ := by
  refine ⟨fun p => ?_, fun ⟨α, ⟨c, ε, a, b⟩, k⟩ => ?_⟩
  · obtain ⟨r, c, a, b⟩ := fam h
    have w := fun i (_ : i ∈ Finset.univ) => wa_of_cuspidal (a i)
    rw [pairing_congr₂ h h' b .rfl, pairing_sum_left _ _ w h'] at p
    obtain ⟨i, hi, p⟩ := Finset.exists_ne_zero_of_sum_ne_zero p.ne'
    exact ⟨c i, member_congr ((member_sum _ _ w).2 ⟨i, hi, (member_iff_of_isCuspidalSystem (a i)).2 .rfl⟩) .rfl b.symm, (member_iff (a i) h').2 (Nat.pos_of_ne_zero p)⟩
  · have := (member_iff c h').1 k
    rw [pairing_congr₂ h h' b .rfl, pairing_add_left₆ (wa_of_cuspidal c) a h']; omega
theorem zero_or_member (h : IsWeaklyAutomorphic γ) : γ =ᶠ[cofinite] 0 ∨ ∃ α, Member α γ := by
  obtain ⟨_ | r, c, a, b⟩ := fam h
  · exact .inl (by simpa using b)
  · exact .inr ⟨c 0, member_congr ((member_sum _ _ fun i _ => wa_of_cuspidal (a i)).2 ⟨0, Finset.mem_univ _, (member_iff_of_isCuspidalSystem (a 0)).2 .rfl⟩) .rfl b.symm⟩
theorem pairing_self_eq_zero_iff (h : IsWeaklyAutomorphic γ) : pr γ γ = 0 ↔ γ =ᶠ[cofinite] 0 :=
  ⟨fun p => (zero_or_member h).resolve_right fun ⟨α, a⟩ => ((pairing_pos_iff_exists_member h h).2 ⟨α, a, a⟩).ne' p, pairing_eq_zero_of_left_eventuallyEq_zero h⟩
theorem isCuspidalSystem_iff_pairing_eq_one (h : IsWeaklyAutomorphic γ) : IsCuspidalSystem γ ↔ pr γ γ = 1 := by
  refine ⟨pairing_self_of_cuspidal, fun p => ?_⟩
  obtain ⟨α, ⟨c, ε, a, b⟩, -⟩ := (pairing_pos_iff_exists_member h h).1 (by omega)
  have w := wa_of_cuspidal c
  rw [pairing_congr₂ h h b b, pairing_add_left₆ w a (w.add a), pairing_add_right₅ w w a, pairing_add_right₅ a w a, pairing_self_of_cuspidal c] at p
  exact isCuspidalSystem_congr c (by simpa using (b.trans (EventuallyEq.add .rfl ((pairing_self_eq_zero_iff a).1 (by omega)))).symm)
theorem not_eventuallyEq_zero_of_cuspidal (h : IsCuspidalSystem γ) : ¬ γ =ᶠ[cofinite] 0 := fun z => by
  have := (pairing_self_eq_zero_iff (wa_of_cuspidal h)).2 z
  rw [pairing_self_of_cuspidal h] at this; omega
theorem isCuspidalSystem_sum_iff_card_eq_one {ι : Type} (s : Finset ι) (c : ι → Sys K) (h : ∀ i ∈ s, IsCuspidalSystem (c i)) : IsCuspidalSystem (∑ i ∈ s, c i) ↔ s.card = 1 := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have w := fun i hi => wa_of_cuspidal (h i hi)
    have p := pairing_self_of_cuspidal a
    rw [pairing_sum_left s c w (wa_of_cuspidal a), Finset.sum_congr rfl (g := fun _ => 1) fun i hi => ?_] at p
    · simpa using p
    · rw [pairing_of_cuspidal_eq_ite (h i hi) a, ite_eq_left ((member_iff_of_isCuspidalSystem a).1 ((member_sum s c w).2 ⟨i, hi, (member_iff_of_isCuspidalSystem (h i hi)).2 .rfl⟩))]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 a
    simpa using h

def hom (γ δ : Sys K) : Sys K := fun v => ten (γ v) (cj δ v)
theorem endo_eq (γ : Sys K) : tensorDualSystem γ = hom γ γ := rfl
theorem tr_hom (γ δ : Sys K) (v : Pl K) : LanglandsGroupStatements.tr (hom γ δ) v = LanglandsGroupStatements.tr γ v * conj (LanglandsGroupStatements.tr δ v) := Uniq.trace_tensor_conj γ δ v
theorem tr_tw (γ : Sys K) (e : Pl K → ℂ) (v : Pl K) : LanglandsGroupStatements.tr (tw γ e) v = LanglandsGroupStatements.tr γ v * e v := Uniq.tr_tw γ e v
theorem tw_congr (q : γ =ᶠ[cofinite] δ) (r : e =ᶠ[cofinite] e') : tw γ e =ᶠ[cofinite] tw δ e' := (q.and r).mono fun v hv => by simp only [tw, hv.1, hv.2]
theorem tw_one (γ : Sys K) : tw γ 1 = γ := funext fun v => by simp [tw]
theorem tw_tw (γ : Sys K) (e e' : Pl K → ℂ) : tw (tw γ e) e' = tw γ (e * e') := funext fun v => by simp [tw, mul_assoc]
theorem tw_add (γ δ : Sys K) (e : Pl K → ℂ) : tw (γ + δ) e = tw γ e + tw δ e := funext fun v => by simp [tw]
theorem twist_rankOneSystem (e e' : Pl K → ℂ) : tw (ch e) e' = ch (e * e') := funext fun v => by simp [tw, ch]
theorem eventually_mul_conj_eq_one_of_cuspidalSum (h : IsWeaklyAutomorphic (ch e)) : ∀ᶠ v in cofinite, e v * conj (e v) = 1 := ((was K).tm _ h).elim fun _ k => k.mono fun v hv => by
  rw [Complex.mul_conj', hv.2 (e v) (by simp [ch])]; simp
theorem isCuspidalSystem_rankOneSystem (h : IsWeaklyAutomorphic (ch e)) : IsCuspidalSystem (ch e) := (isCuspidalSystem_iff_pairing_eq_one h).2 ((pairing_eq_of_tr_mul_conj_eq h h ((eventually_mul_conj_eq_one_of_cuspidalSum h).mono fun v hv => by simpa [trace_rankOneSystem] using hv)).trans (pairing_self_of_cuspidal isCuspidalSystem_one))
theorem pairing_one_hom (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : pr (ch 1) (hom δ γ) = pr γ δ := (pairing_eq_of_tr_mul_conj_eq h h' (.of_forall fun v => by simp [trace_rankOneSystem, tr_hom, mul_comm])).symm
theorem pairing_twist₂ (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) (k : IsWeaklyAutomorphic (ch e)) : pr (tw γ e) (tw δ e) = pr γ δ := (pairing_eq_of_tr_mul_conj_eq h h' ((eventually_mul_conj_eq_one_of_cuspidalSum k).mono fun v hv => by
  rw [tr_tw, tr_tw, map_mul, mul_mul_mul_comm, hv, mul_one])).symm

variable (A : CuspidalMembershipRules K)
include A
theorem cuspidalSum_hom (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : IsWeaklyAutomorphic (hom γ δ) := (A.ring γ _ h (A.ring δ δ h' h').1).2.1
theorem cuspidalSum_twist (h : IsWeaklyAutomorphic γ) (k : IsWeaklyAutomorphic (ch e)) : IsWeaklyAutomorphic (tw γ e) := by
  convert (A.ring γ _ h k).2.1 using 2 with v
  simp [tw, ten, ch, Multiset.bind_singleton]
theorem isCuspidalSystem_twist_iff (h : IsWeaklyAutomorphic γ) (k : IsWeaklyAutomorphic (ch e)) : IsCuspidalSystem (tw γ e) ↔ IsCuspidalSystem γ := by rw [isCuspidalSystem_iff_pairing_eq_one (cuspidalSum_twist A h k), isCuspidalSystem_iff_pairing_eq_one h, pairing_twist₂ h h k]
theorem pairing_ch_hom_eq_pairing_tw (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) (k : IsWeaklyAutomorphic (ch e)) : pr (ch e) (hom δ γ) = pr (tw γ e) δ :=
  pairing_eq_of_tr_mul_conj_eq k (cuspidalSum_hom A h' h) (.of_forall fun v => by simp only [trace_rankOneSystem, tr_hom, tr_tw, map_mul, Complex.conj_conj]; ring)
theorem wa_ch_star_of_wa_ch (k : IsWeaklyAutomorphic (ch e)) : IsWeaklyAutomorphic (ch (star e)) := by
  convert (A.ring _ _ k k).1 using 1
  funext v
  simp [ch, cj]
theorem member_tw (k : IsWeaklyAutomorphic (ch e)) (h : Member α γ) : Member (tw α e) (tw γ e) :=
  ⟨(isCuspidalSystem_twist_iff A (wa_of_cuspidal h.1) k).2 h.1, h.2.elim fun ε b => ⟨_, cuspidalSum_twist A b.1 k, tw_add α ε e ▸ tw_congr b.2 .rfl⟩⟩
theorem member_tw_iff (k : IsWeaklyAutomorphic (ch e)) : Member α (tw γ e) ↔ ∃ β, Member β γ ∧ α =ᶠ[cofinite] tw β e := by
  refine ⟨fun h => ⟨_, member_congr (member_tw A (wa_ch_star_of_wa_ch A k) h) .rfl ?_, ?_⟩, fun ⟨β, a, b⟩ => member_congr (member_tw A k a) b.symm .rfl⟩
  · rw [tw_tw]; exact (tw_congr .rfl (e' := 1) (eventually_mul_conj_eq_one_of_cuspidalSum k)).trans (by rw [tw_one])
  · rw [tw_tw, mul_comm]; exact ((tw_congr .rfl (e' := 1) (eventually_mul_conj_eq_one_of_cuspidalSum k)).trans (by rw [tw_one])).symm
end GeneralLinearForms.Cuspidal.Mem
