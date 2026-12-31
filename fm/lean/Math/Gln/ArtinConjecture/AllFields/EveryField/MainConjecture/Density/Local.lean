import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Word
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.OneRelation
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {B : Type} [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)]

variable (D) in
theorem exists_local {w : Place p} (hw : w ∈ pPlaces p) : ∃ g : Fin (w.locDeg D.k + 2) → 𝔾 p, Generates (w.D ⊓ D.k) .univ (.range g) ∧
    ∀ (A : Type) [CommRing A] [IsCNL A] [PComplete p A] [Finite (ResidueField A)] (t : Fin n → A) (y : _ → Mat n A), (∀ a, Near (y a)) →
    ∃ eq : Fin ((w.locDeg D.k + 3) * (n + 1).choose 2 + (n + 1)) → A,
    ∀ (B : Type) [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)] (z : A →+* B) [IsLocalHom z],
      (∀ i, z (eq i) = 0) ↔ ∃ C, IsTri (w.D ⊓ D.k) (z ∘ t) C ∧ ∀ a, C (g a) = (y a).map z := by
  obtain ⟨b, h⟩ := OneRelation.exists_dem_generators_local_group D hw
  generalize w.D ⊓ D.k = H at *
  generalize w.locDeg D.k = r at *
  refine ⟨_, h.gen, fun A _ _ _ _ t y near => ?_⟩
  have ex (g) (m : g ∈ H) : ∃ X, Word H .univ t (fun a => (b a).1) y g X ∧ ∀ a, (b a).1 = g → X = y a := by
    by_cases k : ∃ a, (b a).1 = g
    · obtain ⟨a, rfl⟩ := k
      obtain ⟨χ, -, d⟩ := h.dual a
      exact ⟨y a, ⟨m, fun _ _ _ _ _ _ _ => ⟨[a], by simp [Cong]⟩⟩, fun c e => congrArg y (by simpa [d] using congrArg χ (Subtype.ext e))⟩
    exact (h.gen.exists_word near m).imp fun _ w => ⟨w, fun a e => (k ⟨a, e⟩).elim⟩
  choose! X word val using ex
  let E : Fin (r + 2) × (Σ i : Fin (n + 1), Set.Iio i) ⊕ Fin (n + 1) → A := Sum.elim (fun a => y a.1 a.2.1 a.2.2) fun i => y 0 i i - 1
  have su : OneRelation.IsTriangularModIdeal b 0 (.span (.range E)) t y X := ⟨h, near, word, fun a => val _ (b a).2 a rfl, fun a i k l => Ideal.subset_span ⟨.inl (a, ⟨i, k, l⟩), rfl⟩, fun i => Ideal.subset_span ⟨.inr i, rfl⟩⟩
  obtain ⟨o, ho⟩ := su.eqs
  have card : Fintype.card (Σ i : Fin (n + 1), Set.Iio i) = (n + 1).choose 2 := by
    rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range]; simp
  have j : (Fin (r + 2) × (Σ i : Fin (n + 1), Set.Iio i) ⊕ Fin (n + 1)) ⊕ (Σ i : Fin (n + 1), Set.Iio i) ≃ Fin ((r + 3) * (n + 1).choose 2 + (n + 1)) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, card, Fintype.card_fin]; ring)
  refine ⟨fun a => Sum.elim E (fun a => o a.2 a.1) (j.symm a), fun B _ _ _ _ z _ => ?_⟩
  rw [j.surjective.forall, Sum.forall]
  simp only [j.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have le (k : ∀ a, z (E a) = 0) (e : ℕ) : .span (.range E) ⊔ maximalIdeal A ^ e ≤ (maximalIdeal B ^ e).comap z :=
    sup_le (span_range_le.2 fun a => by simp [k]) ((Ideal.pow_right_mono (map_nonunit z) e).trans (Ideal.le_comap_pow z e))
  have eq {a b} (k : ∀ e : ℕ, a - b ∈ (maximalIdeal B ^ e).comap z) : z a = z b := DensityLemmas.eq_of_cong (by simpa using k)
  constructor
  · rintro ⟨k, zo⟩
    have ok (e) := (ho e _ (le k e)).2 fun i k l => Ideal.ker_le_comap z (zo ⟨k, i, l⟩)
    choose χ _ tors tr dg using fun e => su.diag (le k e)
    refine ⟨fun g => (X g).map z, ⟨⟨fun g m => DensityLemmas.map_near z (WordLimits.word_near (word g m) near), fun g a h b => ?_,
      fun i k => isCont_self_iff.2 fun e g => ((ok e).lc g).mono fun _ h => by simpa using h i k, by simp⟩,
      fun g m i k l => (eq fun e => Ideal.Quotient.eq.1 (tr e 0 ⟨g, m⟩ i k l)).trans z.map_zero,
      fun g m l i => (eq fun e => Ideal.Quotient.eq.1 ((dg e i ⟨g, m⟩).trans (tors e i _ l))).trans z.map_one⟩, fun a => by simp only [su.val]⟩
    rw [← Gal.map_orderMul]; exact Matrix.ext fun i k => (eq fun e => (ok e).mul ⟨g, a⟩ ⟨h, b⟩ i k).symm
  rintro ⟨C, hC, val⟩
  have k : ∀ a, z (E a) = 0 := Sum.rec (fun a => (val a.1 ▸ hC.upper _ (b a.1).2) _ _ a.2.2.2) fun i => by simpa [E, val, sub_eq_zero] using hC.tors _ (b 0).2 h.tors i
  exact ⟨k, fun a => (eq fun e => by rw [sub_zero]; exact (ho e _ (le k e)).1 (su.ok z hC.1 val e) _ _ a.2.2).trans z.map_zero⟩

end ArtinAllFields.EF.MC.ParallelDensity
