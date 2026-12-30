import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open BaseChangeAndInduction WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {x y z : Pt}
theorem noSelfTwist_iff (S : Multiset (Cl x)) : NoSelfTwist S ↔ ∀ a ∈ S, NoSelfTwist {a} := by
  constructor
  · intro h a ha b hb; rw [Multiset.mem_singleton] at hb; subst hb; exact h b ha
  · intro h a ha; exact h a ha a (Multiset.mem_singleton_self a)
theorem not_noSelfTwist {S : Multiset (Cl x)} (h : ¬ NoSelfTwist S) : ∃ a ∈ S, ∃ η : Chr x, Continuous η ∧ tw η a = a ∧ η ≠ 1 := by
  unfold NoSelfTwist at h; push_neg at h; exact h
structure Gd (sp : Prop) (S : Multiset (Cl x)) (T : Multiset (Cl y)) : Prop where
  le : mu T ≤ mu S
  ps : PS S → PS T
  st : ¬ NoSelfTwist S → NoSelfTwist T → mu T < mu S
  pr : ∀ a, S = {a} → (dm a).Prime → PS T ∨ ∃ a', T = {a'} ∧ dm a' = dm a
  projectionDatum : ∀ a, S = {a} → (dm a).Prime → ¬ NoSelfTwist {a} → NoSelfTwist T → PS T
  one : sp → ∀ a, S = {a} → ∃ a', T = {a'}
theorem Gd.trans {p q r : Prop} {S : Multiset (Cl x)} {U : Multiset (Cl y)} {T : Multiset (Cl z)} (g : Gd p S U)
    (g' : Gd q U T) (h : r → p ∧ q) : Gd r S T where
  le := g'.le.trans g.le
  ps := fun s => g'.ps (g.ps s)
  st := fun s t => by
    by_cases hU : NoSelfTwist U
    · exact lt_of_le_of_lt g'.le (g.st s hU)
    · exact lt_of_lt_of_le (g'.st hU t) g.le
  pr := fun a e hp => by
    rcases g.pr a e hp with h1 | ⟨a', e', hd⟩
    · exact Or.inl (g'.ps h1)
    · rcases g'.pr a' e' (hd ▸ hp) with h2 | ⟨a'', e'', hd'⟩
      · exact Or.inl h2
      · exact Or.inr ⟨a'', e'', hd'.trans hd⟩
  projectionDatum := fun a e hp hn t => by
    by_cases hU : NoSelfTwist U
    · exact g'.ps (g.projectionDatum a e hp hn hU)
    · rcases g.pr a e hp with h1 | ⟨a', e', hd⟩
      · exact g'.ps h1
      · exact g'.projectionDatum a' e' (hd ▸ hp) (e' ▸ hU) t
  one := fun hr a e => by
    obtain ⟨a', e'⟩ := g.one (h hr).1 a e
    exact g'.one (h hr).2 a' e'
theorem Gd.refl (sp : Prop) (S : Multiset (Cl x)) : Gd sp S S where
  le := le_rfl
  ps := id
  st := fun s t => absurd t s
  pr := fun a e _ => Or.inr ⟨a, e, rfl⟩
  projectionDatum := fun a e _ hn t => absurd (e ▸ t) hn
  one := fun _ a e => ⟨a, e⟩
theorem oneStepRelation_map (sp : Prop) (S : Multiset (Cl x)) (P : Cl x → Cl y) (hdm : ∀ a ∈ S, dm (P a) = dm a)
    (hst : ∀ a ∈ S, ¬ NoSelfTwist {a} → ¬ NoSelfTwist {P a}) : Gd sp S (S.map P) where
  le := (mu_map S P hdm).le
  ps := fun h b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb; rw [hdm a ha]; exact h a ha
  st := fun s t => by
    exfalso; obtain ⟨a, ha, hn⟩ : ∃ a ∈ S, ¬ NoSelfTwist {a} := by
      by_contra hc; push_neg at hc; exact s ((noSelfTwist_iff S).2 hc)
    exact hst a ha hn ((noSelfTwist_iff _).1 t (P a) (Multiset.mem_map_of_mem P ha))
  pr := fun a e _ => Or.inr ⟨P a, by rw [e, Multiset.map_singleton], hdm a (e ▸ Multiset.mem_singleton_self a)⟩
  projectionDatum := fun a e _ hn t => by
    exfalso; subst e; rw [Multiset.map_singleton] at t; exact hst a (Multiset.mem_singleton_self a) hn t
  one := fun _ a e => ⟨P a, by rw [e, Multiset.map_singleton]⟩
end AutomorphicTensorProduct
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open BaseChangeAndInduction WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {x y : Pt}
section ns
variable {d : ℕ} (hd : d.Prime) {ξ : Chr x} (hξ : ξ ^ d = 1) (B : Cl x → Multiset (Cl y)) (N : Chr x → Chr y)
  (hB : ∀ a, Cu a → AllCuspidal (B a) ∧ rk (B a) = dm a ∧ ∀ χ : Chr x, Continuous χ → B (tw χ a) = (B a).map (tw (N χ)))
  (hip : ∀ a b, Cu a → Cu b → ip (B a) (B b) = ((Finset.range d).filter fun j => a = tw (ξ ^ j) b).card)
  (hch : ∀ χ : Chr x, Continuous χ → B (ch χ) = {ch (N χ)})
  (hbr : ∀ a, Cu a → tw ξ a = a → ∀ b ∈ B a, dm a = d * dm b)
  (hN : ∀ χ : Chr x, Continuous χ → (N χ = 1 ↔ ∃ i : ℕ, χ = ξ ^ i))
  (hNc : ∀ χ : Chr x, Continuous χ → Continuous (N χ))
include hd hξ hB hip in
theorem exists_eq_singleton_of_tw_ne {a : Cl x} (ha : Cu a) (hn : ¬ tw ξ a = a) : ∃ b, B a = {b} := by
  have hξ1 : ξ ≠ 1 := by rintro rfl; exact hn (tw_one a)
  have : Fact d.Prime := ⟨hd⟩
  have ho : orderOf ξ = d := orderOf_eq_prime hξ hξ1
  have hf : ((Finset.range d).filter fun j => a = tw (ξ ^ j) a) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, e⟩
      by_contra hj0
      exact hn (tw_of_pow hd hξ (pow_ne_one_of_lt_orderOf hj0 (ho ▸ hj)) e.symm)
    · rintro rfl
      have e : ξ ^ 0 = 1 := pow_zero ξ
      exact ⟨hd.pos, by rw [e, tw_one]⟩
  have hi := hip a a ha ha
  rw [hf, Finset.card_singleton] at hi
  have hc := card_le_classScalarProduct_self (S := B a)
  have hne : B a ≠ 0 := by
    intro e; have := (hB a ha).2.1; rw [e] at this; simp [rk] at this; exact (Cu.pos ha).ne' this.symm
  have h1 : (B a).card = 1 := le_antisymm (hi ▸ hc) (Multiset.card_pos.2 hne)
  exact Multiset.card_eq_one.1 h1
include hd hξ hB hip hN hNc in
theorem twist_eq_self_of_noSelfTwist {a : Cl x} (ha : Cu a) {η : Chr x} (hc : Continuous η) (hη : η ≠ 1) (hfix : tw η a = a)
    (hno : NoSelfTwist (B a)) : tw ξ a = a := by
  by_contra hn
  obtain ⟨b, hb⟩ := exists_eq_singleton_of_tw_ne hd hξ B N hB hip ha hn
  have e := (hB a ha).2.2 η hc
  rw [hfix, hb, Multiset.map_singleton, Multiset.singleton_inj] at e
  have h1 : N η = 1 := hno b (hb ▸ Multiset.mem_singleton_self b) (N η) (hNc η hc) e.symm
  obtain ⟨i, rfl⟩ := (hN η hc).1 h1
  exact hn (tw_of_pow hd hξ hη hfix)
include hd hB hbr in
theorem dm_lt_and_two_le_card_of_tw_eq {a : Cl x} (ha : Cu a) (hfix : tw ξ a = a) : (∀ b ∈ B a, dm b < dm a) ∧ 2 ≤ (B a).card := by
  have hlt : ∀ b ∈ B a, dm b < dm a := fun b hb => by
    have e := hbr a ha hfix b hb
    have := Cu.pos ((hB a ha).1 b hb)
    have := hd.two_le
    rw [e]; nlinarith
  refine ⟨hlt, ?_⟩
  by_contra h2; push Not at h2
  have hrk := (hB a ha).2.1
  interval_cases hcard : (B a).card
  · rw [Multiset.card_eq_zero.1 hcard] at hrk; simp [rk] at hrk; exact (Cu.pos ha).ne' hrk.symm
  · obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 hcard
    rw [hb] at hrk hlt; simp [rk] at hrk
    exact (hlt b (Multiset.mem_singleton_self b)).ne hrk
include hd hB hbr in
theorem mu_lt_dm_sq_of_tw_eq {a : Cl x} (ha : Cu a) (hfix : tw ξ a = a) : mu (B a) < dm a ^ 2 := by
  obtain ⟨-, h2⟩ := dm_lt_and_two_le_card_of_tw_eq hd B N hB hbr ha hfix
  rw [← (hB a ha).2.1]
  exact mu_lt_rk _ (fun b hb => Cu.pos ((hB a ha).1 b hb)) h2
include hd hB hbr in
theorem principalSeries_of_dm_prime_of_tw_eq {a : Cl x} (ha : Cu a) (hp : (dm a).Prime) (hfix : tw ξ a = a) : PS (B a) := fun b hb => by
  have e := hbr a ha hfix b hb
  rw [e] at hp
  rcases Nat.prime_mul_iff.1 hp with h | h
  · exact h.2
  · exact absurd h.2 hd.one_lt.ne'
include hd hξ hB hip hch hbr hN hNc in
theorem oneStepRelation_bind (S : Multiset (Cl x)) (hS : AllCuspidal S) : Gd False S (S.bind B) where
  le := by
    rw [mu_bind]
    show _ ≤ (S.map fun a => dm a ^ 2).sum
    exact Multiset.sum_map_le_sum_map _ _ fun a ha => by
      have := mu_le_rk (B a); rwa [(hB a (hS a ha)).2.1] at this
  ps := fun h b hb => by
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨χ, hc, rfl⟩ := exists_charClass_of_dim_eq_one (h a ha)
    rw [hch χ hc, Multiset.mem_singleton] at hb
    rw [hb]; exact dim_charClass (hNc χ hc)
  st := fun s t => by
    obtain ⟨a, ha, η, hc, hfix, hη⟩ := not_noSelfTwist s
    have hno : NoSelfTwist (B a) := fun b hb => t b (Multiset.mem_bind.2 ⟨a, ha, hb⟩)
    have hξa := twist_eq_self_of_noSelfTwist hd hξ B N hB hip hN hNc (hS a ha) hc hη hfix hno
    have hlt := mu_lt_dm_sq_of_tw_eq hd B N hB hbr (hS a ha) hξa
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [mu_bind, Multiset.map_cons, Multiset.sum_cons]
    show _ < ((a ::ₘ S').map fun a => dm a ^ 2).sum
    rw [Multiset.map_cons, Multiset.sum_cons]
    have : (S'.map fun a => mu (B a)).sum ≤ (S'.map fun a => dm a ^ 2).sum :=
      Multiset.sum_map_le_sum_map _ _ fun c hc => by
        have := mu_le_rk (B c); rwa [(hB c (hS c (Multiset.mem_cons_of_mem hc))).2.1] at this
    omega
  pr := fun a e hp => by
    subst e
    rw [Multiset.singleton_bind]
    have ha := hS a (Multiset.mem_singleton_self a)
    by_cases hfix : tw ξ a = a
    · exact Or.inl (principalSeries_of_dm_prime_of_tw_eq hd B N hB hbr ha hp hfix)
    · obtain ⟨b, hb⟩ := exists_eq_singleton_of_tw_ne hd hξ B N hB hip ha hfix
      refine Or.inr ⟨b, hb, ?_⟩
      have := (hB a ha).2.1; rw [hb] at this; simpa [rk] using this
  projectionDatum := fun a e hp hn t => by
    subst e
    rw [Multiset.singleton_bind] at t ⊢
    have ha := hS a (Multiset.mem_singleton_self a)
    obtain ⟨a', ha', η, hc, hfix, hη⟩ := not_noSelfTwist hn
    rw [Multiset.mem_singleton] at ha'; subst ha'
    exact principalSeries_of_dm_prime_of_tw_eq hd B N hB hbr ha hp (twist_eq_self_of_noSelfTwist hd hξ B N hB hip hN hNc ha hc hη hfix t)
  one := fun h => h.elim
end ns
end AutomorphicTensorProduct
end
end
