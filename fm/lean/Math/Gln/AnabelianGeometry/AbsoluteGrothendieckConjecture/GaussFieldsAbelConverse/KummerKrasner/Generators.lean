import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

section Gen

variable {CC : Type} [NormedField CC]

theorem range_alg (K : Subfield CC) : Set.range (algebraMap K CC) = (K : Set CC) := by
  ext z; constructor
  · rintro ⟨a, rfl⟩; exact a.2
  · intro hz; exact ⟨⟨z, hz⟩, rfl⟩

theorem adjoin_simple_toSubfield_eq_closure (K : Subfield CC) (x : CC) :
    (IntermediateField.adjoin K {x}).toSubfield = Subfield.closure ((K : Set CC) ∪ {x}) := by
  rw [IntermediateField.adjoin_toSubfield, range_alg]

theorem mem_lifts_of_coeff_mem_subfield {K : Subfield CC} {F : Polynomial CC} (h : ∀ n, F.coeff n ∈ K) :
    F ∈ Polynomial.lifts (algebraMap K CC) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n; exact ⟨⟨F.coeff n, h n⟩, rfl⟩

theorem isIntegral_of_genOver {K L : Subfield CC} {x : CC} {F : Polynomial CC} (h : GenOver K L x F) :
    IsIntegral K x := by
  obtain ⟨q, hq, -, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (mem_lifts_of_coeff_mem_subfield fun n => (h.2.1 n).1) h.1
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact h.2.2.1⟩

theorem natDegree_eq_minpoly_of_genOver {K L : Subfield CC} {x : CC} {F : Polynomial CC} (h : GenOver K L x F) :
    F.natDegree = (minpoly K x).natDegree := by
  obtain ⟨q, hq, hqd, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (mem_lifts_of_coeff_mem_subfield fun n => (h.2.1 n).1) h.1
  have hint : IsIntegral K x := isIntegral_of_genOver h
  apply le_antisymm
  · refine (h.2.2.2.1 ((minpoly K x).map (algebraMap K CC)) ?_ ?_ ?_).trans ?_
    · exact (Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 (minpoly.ne_zero hint)
    · intro n; rw [Polynomial.coeff_map]; exact ((minpoly K x).coeff n).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    · rw [Polynomial.natDegree_map]
  · rw [← hqd]
    apply Polynomial.natDegree_le_natDegree
    apply minpoly.min K x hqm
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq]; exact h.2.2.1

theorem natDegree_eq_of_genOver {K L : Subfield CC} {x x' : CC} {F F' : Polynomial CC}
    (h : GenOver K L x F) (h' : GenOver K L x' F') : F.natDegree = F'.natDegree := by
  rw [natDegree_eq_minpoly_of_genOver h, natDegree_eq_minpoly_of_genOver h', ← IntermediateField.adjoin.finrank (isIntegral_of_genOver h),
    ← IntermediateField.adjoin.finrank (isIntegral_of_genOver h')]
  have : IntermediateField.adjoin K {x} = IntermediateField.adjoin K {x'} := by
    rw [← IntermediateField.toSubfield_inj, adjoin_simple_toSubfield_eq_closure, adjoin_simple_toSubfield_eq_closure, ← h.2.2.2.2,
      ← h'.2.2.2.2]
  rw [this]

end Gen

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem genOver_FF0_FF (S : gaussFieldSetting p CC) : GenOver S.FF0 S.FF S.x S.F :=
  ⟨S.F_monic, S.F_coeff, S.F_root, S.F_min, S.FF_eq⟩

theorem isAlgebraicOverSubfield_FF0_of_FF (S : gaussFieldSetting p CC) {s : CC} (hs : isAlgebraicOverSubfield S.FF s) :
    isAlgebraicOverSubfield S.FF0 s := by
  have hint : IsIntegral S.FF0 S.x := isIntegral_of_genOver (genOver_FF0_FF S)
  set M := IntermediateField.adjoin S.FF0 {S.x}
  have : FiniteDimensional S.FF0 M := IntermediateField.adjoin.finiteDimensional hint
  have hFF : ∀ a ∈ S.FF, a ∈ M := by
    intro a ha
    rw [S.FF_eq, ← adjoin_simple_toSubfield_eq_closure] at ha
    exact (IntermediateField.mem_toSubfield _ _).1 ha
  obtain ⟨q, hq0, hqc, hqs⟩ := hs
  have hl : q ∈ Polynomial.lifts (algebraMap M CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hFF _ (hqc n)⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
  have hM : IsAlgebraic M s := by
    refine ⟨q', ?_, ?_⟩
    · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']; exact hqs
  rw [isAlgebraicOverSubfield_iff_isIntegral, ← isAlgebraic_iff_isIntegral]
  exact hM.restrictScalars S.FF0

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
