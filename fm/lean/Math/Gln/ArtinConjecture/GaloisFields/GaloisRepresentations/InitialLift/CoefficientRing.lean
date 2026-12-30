import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.InitialLiftForm

theorem isComplete_coefficientRing {p : ℕ} [Fact p.Prime] (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) : IsCompleteNoetherianLocal₅ p (OE E) := by
  have hj : Ring.jacobson (OE E) = IsLocalRing.maximalIdeal (OE E) := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  refine ⟨noethO fd, inferInstance, hj ▸ complO' fd, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := net fd (one_pos : (0 : ℝ) < 1)
    refine Finite.of_surjective (fun t : T => Ideal.Quotient.mk _ (t : OE E)) fun q => ?_
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨t, ht, h⟩ := hT o
    refine ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
    rw [hj, mem_lam]; exact h
  · rw [hj, mem_lam]; exact norm_natCast_coefficientRing_lt_one

theorem notMem_adjoinField {δ s : Qb} {F : Fld} (h : Ok δ s F) : s ∉ kF δ F := by
  obtain ⟨d, hd, hδ⟩ := h.im
  obtain ⟨l, hl, hs⟩ := h.re
  have := h.tr.1
  have := h.tr.2
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have real : ∀ b : F, (φ b).im = 0 := fun b => by
    have h1 : NumberField.ComplexEmbedding.IsReal φ :=
      NumberField.InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal _)
    have h2 := RingHom.congr_fun h1 b
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at h2
    exact Complex.conj_eq_iff_im.1 h2
  intro hm
  have hle : kF δ F ≤ (IntermediateField.adjoin F ({δ} : Set Qb)).restrictScalars ℚ := by
    refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · exact (IntermediateField.adjoin F ({δ} : Set Qb)).algebraMap_mem ⟨x, hx⟩
    · exact Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self F δ)
  have hm' : s ∈ (IntermediateField.adjoin F ({δ} : Set Qb)).toSubalgebra := hle hm
  have hint : IsIntegral F δ := (Algebra.IsAlgebraic.isAlgebraic (R := F) δ).isIntegral
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hm'
  have hform : ∀ x ∈ Algebra.adjoin F ({δ} : Set Qb), ∃ a b : F, x = (a : Qb) + (b : Qb) * δ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff] at hy; exact ⟨0, 1, by simp [hy]⟩
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a, b, rfl⟩ := ihx; obtain ⟨c, e, rfl⟩ := ihy
      exact ⟨a + c, b + e, by push_cast; ring⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨a, b, rfl⟩ := ihx; obtain ⟨c, e, rfl⟩ := ihy
      refine ⟨a * c - b * e * (algebraMap ℚ F d), a * e + b * c, ?_⟩
      have : ((algebraMap ℚ F d : F) : Qb) = (d : Qb) := by simp
      push_cast
      (try (simp only [this]))
      linear_combination (b : Qb) * (e : Qb) * hδ
  obtain ⟨a, b, hab⟩ := hform s hm'
  have sqneg : ∀ (z : F) (q : ℚ), 0 < q → (z : Qb) ^ 2 ≠ -(q : Qb) := fun z q hq e => by
    have h1 : z ^ 2 = -(q : F) := Subtype.ext (by simpa using e)
    have h2 := congrArg (fun w => w.re) (congrArg φ h1)
    simp only [pow_two, map_mul, map_neg, map_ratCast, pow_two, Complex.mul_re, Complex.neg_re, Complex.ratCast_re, real] at h2
    nlinarith [mul_self_nonneg (φ z).re, (Rat.cast_pos (K := ℝ)).2 hq]
  have hδF : δ ∉ F := fun hF => sqneg ⟨δ, hF⟩ d hd hδ
  have e : (2 * a * b : Qb) * δ = (l : Qb) - (a:Qb) ^ 2 + (b:Qb) ^ 2 * (d : Qb) := by
    linear_combination hs - (s + (a : Qb) + (b : Qb) * δ) * hab - (b : Qb) ^ 2 * hδ
  by_cases hab0 : a * b = 0
  · rcases mul_eq_zero.1 hab0 with rfl | rfl
    · refine sqneg b (l / d) (div_pos hl hd) ?_
      have hd0 : (d : Qb) ≠ 0 := Rat.cast_ne_zero.2 hd.ne'
      push_cast
      simp only [ZeroMemClass.coe_zero, mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero] at e
      field_simp
      linear_combination -e
    · exact h.out (by rw [hab]; simp)
  · refine hδF ?_
    have hne : (2 * a * b : Qb) ≠ 0 := by
      intro hh; apply hab0; exact Subtype.ext (by simpa [mul_assoc] using hh)
    have hd' : δ = ((l : Qb) - (a:Qb) ^ 2 + (b:Qb) ^ 2 * (d : Qb)) / (2 * a * b : Qb) := by
      rw [eq_div_iff hne, mul_comm, e]
    rw [hd']
    have hq : ∀ q : ℚ, (q : Qb) ∈ F := fun q => SubfieldClass.ratCast_mem F q
    exact div_mem (add_mem (sub_mem (hq l) (pow_mem a.2 2)) (mul_mem (pow_mem b.2 2) (hq d)))
      (mul_mem (mul_mem (by simpa using hq (2 : ℚ)) a.2) b.2)

theorem exists_move {δ s : Qb} {F : Fld} (h : Ok δ s F) : ∃ g ∈ Gal (kF δ F), g s ≠ s := by
  by_contra hc
  push Not at hc
  refine notMem_adjoinField h ?_
  rw [← InfiniteGalois.fixedField_fixingSubgroup (kF δ F)]
  exact fun g => hc g.1 g.2

theorem chi_k' {δ s : Qb} {F : Fld} {g : G} (hg : g ∈ Gal (compositumField δ s F)) :
    chi δ g = 1 ∧ chi s g = 1 ∧ g ∈ Gal (kF δ F) ∧ g ∈ Gal F := by
  have hsub : ∀ x : Qb, x ∈ ({δ, s} : Set Qb) → g x = x := fun x hx =>
    hg ⟨x, (le_sup_right : IntermediateField.adjoin ℚ {δ, s} ≤ compositumField δ s F) (IntermediateField.subset_adjoin ℚ _ hx)⟩
  refine ⟨if_pos (hsub δ (by simp)), if_pos (hsub s (by simp)), ?_, ?_⟩
  · exact IntermediateField.fixingSubgroup_antitone
      (sup_le_sup_left (IntermediateField.adjoin.mono ℚ _ _ (by simp)) F) hg
  · exact IntermediateField.fixingSubgroup_antitone le_sup_left hg

theorem chi_eq_one_of_mem_gal_adjoin {δ : Qb} {F : Fld} {g : G} (hg : g ∈ Gal (kF δ F)) : chi δ g = 1 ∧ g ∈ Gal F :=
  ⟨if_pos (hg ⟨δ, (le_sup_right : IntermediateField.adjoin ℚ {δ} ≤ kF δ F)
      (IntermediateField.mem_adjoin_simple_self ℚ δ)⟩), IntermediateField.fixingSubgroup_antitone le_sup_left hg⟩

end ArtinGaloisProofs.InitialLiftForm
