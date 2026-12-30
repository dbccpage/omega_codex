import Gln.GaussianModel.FiniteCovers.Companions.RealTraces
import Gln.GaussianModel.FiniteCovers.Companions.Representations.UnitaryCharacters
import Gln.GaussianModel.FiniteCovers.Companions.Representations.InducedTrace

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Packets Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {S : Stage L Z} {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_matches {R : Rep Z} {E : Subfield ℂ} [NumberField E] (ex : S.Existence) (e : R.H.1 = pre S.T k.fixingSubgroup)
    (weil : ∀ᶠ z in cofiniteFrobeniusFilter S.T, ∀ n > 0, Join.WeilAt R E (z ^ (n : ℕ))) (ι : ℚ_[ℓ] →+* ℂ) : ∃ s : Multiset (GalQ → ℂ),
      (∀ u ∈ s, IsMotive ι k.fixingSubgroup u ∧ OfWeight u R.a) ∧ s.card = (pieces R.H.1 (character R)).card ∧ Matches S.T R.a s.sum (character R) := by
  obtain ⟨F, r, f⟩ := exists_weilFunction weil
  obtain ⟨χ, mot, agree⟩ := f.exists_motives ex ι
  choose! u motive weight partner using fun ψ (m : ψ ∈ pieces R.H.1 (character R)) =>
    exists_motive (S := S) (k := k) (a := R.a) (ψ := ψ) (e ▸ (isChar_doubled R).restrict (H := R.H.1) le_top) (restrict_periodic R) mot
      (eventually_frobs.2 <| agree.mono fun p h z c i => by
        rw [Pi.mul_apply, e, unit_of_mem i, one_mul]; exact (coe_realTrace R z).symm.trans (by simpa using h z c 1 one_pos))
      (by rw [← e]; exact mem_pieces_restrict R m)
  refine ⟨(pieces R.H.1 (character R)).map u, Multiset.forall_mem_map_iff.2 fun ψ m => ⟨motive ψ m, weight ψ m⟩, Multiset.card_map .., ?_⟩
  nth_rw 2 [← (isChar_character R).sum_pieces]
  generalize pieces R.H.1 (character R) = s at partner
  induction s using Multiset.induction with
  | empty => exact .zero
  | cons ψ s ih => rw [Multiset.forall_mem_cons] at partner; simpa using partner.1.add (ih partner.2)

theorem exists_sum {q : Motives.Onto Z Z'} {Λ : Local Z'} {R : Rep Z'} (h : S.HasClasses q Λ) (ex : S.Existence)
    (mem : ∀ z, q z ∈ R.H ↔ S.T.galois z ∈ k.fixingSubgroup) (weil : R.IsWeil Λ) (ι : ℚ_[ℓ] →+* ℂ) : ∃ s : Multiset (GalQ → ℂ),
      (∀ u ∈ s, IsMotive ι k.fixingSubgroup u ∧ OfWeight u R.a) ∧ dim s.sum = R.d ∧ (IsIrreducible (fun x => (R.ρ x).1) → s.card = 1) ∧
        ∀ᶠ p in cofinite, ∀ z, S.T.InClass p z → ∀ n : ℕ, R.tr (q (z ^ n)) = s.sum (S.T.galois (z ^ n)) := by
  obtain ⟨E, _, rational⟩ := weil.rational
  let f : Z.Hom Z' := ⟨q.hom, q.surjective, q.pos_hom, h.real⟩
  obtain ⟨s, mot, card, agree⟩ := exists_matches (R := Join.comap R f) (E := E) (k := k) ex (Subgroup.ext mem) (ι := ι) <| eventually_frobs.2 <| by
    filter_upwards [Λ.eventually_good, weil.pure] with p good pure z ⟨g, i⟩ n pos
    have e : q g * q (S.T.cls p) * (q g)⁻¹ = q z := by simpa only [map_mul, map_inv, inv_mul_eq_one] using h.good p good _ i
    have power : Λ.IsPower p (q (z ^ n)) := ⟨n, pos, by rw [map_pow]; exact ((h.cls p good).symm.trans (isConj_iff.2 ⟨_, e⟩)).pow n⟩
    exact (Join.weilAt_comap R f).2 ⟨rational p good _ power, fun α m => ⟨weil.integral p good _ power α m, pure _ power α m⟩⟩
  refine ⟨s, mot, agree.dim_eq.trans ((dim_char _).trans (Fintype.card_fin _)), fun irr => ?_,
    (eventually_frobs.1 agree).mono fun p h z c n => (Join.tr_comap R f _).symm.trans ((tr_eq ..).trans (h z c n).symm)⟩
  rw [card, IsIrr.pieces_eq (u := character _) ⟨_, matrices (Join.comap R f).ρ, ⟨irr.1, fun V stable => irr.2 V fun ⟨x, m⟩ => ?_⟩, rfl⟩,
    Multiset.card_singleton]
  obtain ⟨z, rfl⟩ := q.surjective x
  exact stable ⟨z, m⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
