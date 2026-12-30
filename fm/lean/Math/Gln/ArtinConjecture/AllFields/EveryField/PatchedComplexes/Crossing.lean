import Gln.ArtinConjecture.AllFields.EveryField.OrdinaryHypotheses
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Crossing.Main
namespace ArtinAllFields.EF.Sh
open ArtinSoluble Fld.Lev
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O B : Type} [CommRing O] [IsCoef p O] [CommRing B] [CA.IsCNL B]

def endsAt (n : ℕ) (b : Bool) : ℕ → Bool := Function.update (fun _ => true) n !b

def faceFam (S : F.Lev) (N n : ℕ) (b : Bool) : S.Fam N := fun _ => {i | i.1 < n ↔ b}

theorem cross {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O} (re : CyclicPatchedModules.IsReal Pa Th) (large : S.Large) {x : Pt O (S.Tor (N + 1)) B} (seed : S.IsSeedPt x.centre)
    (tf : tors O _ ≤ RingHom.ker x) (fl : (Ideal.Quotient.lift _ x tf).Flat) {n : ℕ} (pos : 0 < n) (le : n ≤ N) (𝔦 : Ideal B) [𝔦.IsPrime]
    (jump : n = N ∨ ∃ t : Fin N → B, (∀ j : Fin N, Th.sheet x ⊔ (S.famIdeal O (faceFam S _ (j + 1) false)).map x = Th.sheet x ⊔ .span {t j}) ∧
      (∀ (J : Finset (Fin (N + 1))) (j : Fin N), ¬ (j.castSucc ∈ J ↔ j.succ ∈ J) → t j ∈ (Th.sheet x ⊔ (S.famIdeal O fun _ => J).map x).radical) ∧
      ∃ 𝔮 : ℕ → Ideal B, Antitone 𝔮 ∧ 𝔦 ≤ 𝔮 N ∧ ∀ k ≥ n, (𝔮 k).IsPrime ∧ (p : B) ∉ 𝔮 k ∧ ∀ j, t j ∈ 𝔮 k ↔ j + 1 = n ∨ k ≤ j)
    (on : Th.sheet x ≤ 𝔦) (h0 : (p : B) ∉ 𝔦) (edge : ∀ I, S.IsFamily I → (S.famIdeal O I ≤ 𝔦.comap x ↔ ∃ b, I = faceFam S _ n b)) :
    letI T b := (Pa.toEnds.hat (endsAt n b) x).map (algebraMap B (Localization.AtPrime 𝔦))
    T true ⊔ T false = (Th.sheet x).map (algebraMap _ _) ∧ ∀ b, ∃ k ∉ T b, T true ⊔ T false = T b ⊔ .span {k} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 (pos.trans_le le)
  replace le : m ≤ N := by omega
  have nr : S.Near x := .of_complete seed
  have hat (e) : Pa.toEnds.hat e x = Pa.toEnds.hat₀ e x := by rw [Ends.hat₀, (Ideal.map_eq_bot_iff_le_ker x).2 tf, sup_bot_eq]
  have face (j) : faceFam S (N + 2) (j + 1) false = fun _ => ({i | decide (j < i.1)} : Finset _) := by ext; simp [faceFam]
  have ed (J : ℕ → Bool) (h : ¬ ∀ i ≤ N + 1, J i = J 0) : PatchedCrossing.fam x J ≤ 𝔦 ↔ _ := have k := PatchedCrossing.proper_iff.2 h
    Ideal.map_le_iff_le_comap.trans (edge _ ⟨_, Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 k.1), ((Finset.card_lt_iff_ne_univ _).2 k.2).trans_eq (by simp), fun _ => rfl⟩)
  have cut : PatchedCrossing.edge x m ≤ 𝔦 := (ed _ fun h => by simpa using h (m + 1) (by omega)).2 ⟨_, (face m).symm⟩
  obtain ⟨jmp, 𝔮, an, pr, l, flag⟩ : (m < N → ∀ J, J (m + 1) ≠ J m → PatchedCrossing.edge x m ≤ (Th.sheet x ⊔ PatchedCrossing.fam x J).radical) ∧
      ∃ 𝔮 : ℕ → Ideal B, Antitone 𝔮 ∧ (∀ k, (𝔮 k).IsPrime) ∧ 𝔦 ≤ 𝔮 (N + 1) ∧ PatchedCrossing.Flag x m 𝔮 := by
    obtain e | ⟨t, ht, jmp, 𝔮, an, l, h⟩ := jump
    · refine ⟨fun _ => by omega, fun _ => 𝔦, antitone_const, fun _ => ‹_›, le_rfl, fun k _ _ => ⟨h0, fun j _ _ => (by omega : m = j) ▸ cut, fun J l j _ _ => ?_⟩⟩
      by_cases c : ∀ i ≤ N + 1, J i = J 0
      · rw [c j (by omega), c _ (by omega)]
      obtain ⟨b, e⟩ := (ed J c).1 l
      obtain ⟨v⟩ : Nonempty S.primes := E.P_nonempty.elim fun _ h => ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset h))⟩⟩
      have (i) (l : i ≤ m) : J i = b := by simpa [faceFam, l] using Finset.ext_iff.1 (congrFun e v) ⟨i, by omega⟩
      rw [this j (by omega), this _ (by omega)]
    replace ht (j) (lt : j < N + 1) {K} (on : Th.sheet x ≤ K) (k : t ⟨j, lt⟩ ∈ K) : PatchedCrossing.edge x j ≤ K := by
      have := le_sup_right.trans ((ht ⟨j, lt⟩).le.trans (sup_le on ((Ideal.span_singleton_le_iff_mem _).2 k)))
      rwa [face] at this
    replace jmp (J : ℕ → Bool) (j) (lt : j < N + 1) (ne : J (j + 1) ≠ J j) : t ⟨j, lt⟩ ∈ (Th.sheet x ⊔ PatchedCrossing.fam x J).radical := jmp _ _ (by simpa using ne.symm)
    refine ⟨fun _ J ne => ht m (by omega) (le_sup_left.trans Ideal.le_radical) (jmp J m _ ne), fun k => 𝔮 (max k (m + 1)), fun _ _ _ => an (by omega),
      fun k => (h _ (le_max_right ..)).1, l.trans (an (by omega)), fun k lt le => ?_⟩
    simp only [max_eq_left (show m + 1 ≤ k from lt)]
    obtain ⟨pr, p0, h⟩ := h k lt
    replace on := on.trans (l.trans (an le))
    refine ⟨p0, fun j lt o => ht j lt on ((h _).2 (by simpa using o)), fun J l j _ _ => not_not.1 fun ne => ?_⟩
    have : j + 1 = m + 1 ∨ k ≤ j := (h _).1 (pr.radical_le_iff.2 (sup_le on l) (jmp J j (by omega) ne))
    omega
  have M := PatchedCrossing.meet re large nr (fun _ => true) le an pr (on.trans l) flag
  have L := PatchedCrossing.hat₀_le re large nr
  have eq {Z} (h : PatchedCrossing.LeAt (𝔮 (N + 1)) (Th.sheet x) Z) (k : Z ≤ Th.sheet x) := (PatchedCrossing.LeAt.iff_map.1 (h.anti l)).antisymm (Ideal.map_mono k)
  simp only [hat, endsAt, ← Ideal.map_sup, ← eq M.sum (sup_le (L _) (L _)), true_and]
  intro b
  obtain ⟨k, mem, h⟩ := M.cyc b
  replace h := eq h (sup_le (L _) ((Ideal.span_singleton_le_iff_mem _).2 mem))
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at h
  exact ⟨_, fun c => PatchedCrossing.branch re large nr tf fl _ le jmp 𝔦 (sup_le on cut) (PatchedCrossing.LeAt.iff_map.2 (h.le.trans (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).2 c)))), h⟩

end ArtinAllFields.EF.Sh
