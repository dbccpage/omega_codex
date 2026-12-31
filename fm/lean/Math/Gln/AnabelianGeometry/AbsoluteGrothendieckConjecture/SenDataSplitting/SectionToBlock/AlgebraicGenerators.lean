import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem adjoin_singleton_toSubfield_eq_closure {CC : Type} [NormedField CC] (K : Subfield CC) (x : CC) :
    (IntermediateField.adjoin K {x}).toSubfield = Subfield.closure ((K : Set CC) ∪ {x}) := by
  rw [IntermediateField.adjoin_toSubfield]
  congr 2
  ext z; constructor
  · rintro ⟨a, rfl⟩; exact a.2
  · intro hz; exact ⟨⟨z, hz⟩, rfl⟩

theorem isIntegral_of_genOver₂ {CC : Type} [NormedField CC] {K L : Subfield CC} {x : CC} {F : Polynomial CC}
    (h : GaussFieldAbelConverse.GenOver K L x F) : IsIntegral K x := by
  have hl : F ∈ Polynomial.lifts (algebraMap K CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨F.coeff n, (h.2.1 n).1⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl h.1
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact h.2.2.1⟩

theorem isAlgebraicOverSubfield_trans_of_genOver {CC : Type} [NontriviallyNormedField CC] {K L : Subfield CC} {x : CC}
    {F : Polynomial CC} (h : GaussFieldAbelConverse.GenOver K L x F) {s : CC} (hs : isAlgebraicOverSubfield L s) : isAlgebraicOverSubfield K s := by
  have hint : IsIntegral K x := isIntegral_of_genOver₂ h
  set M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hint
  have hFF : ∀ a ∈ L, a ∈ M := by
    intro a ha
    rw [h.2.2.2.2, ← adjoin_singleton_toSubfield_eq_closure] at ha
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
  exact hM.restrictScalars K

theorem ringAut_fixes_of_genOver {CC : Type} [NontriviallyNormedField CC] {K L : Subfield CC} {x : CC}
    {F : Polynomial CC} (h : GaussFieldAbelConverse.GenOver K L x F) (σ : RingAut CC) (hK : ∀ a ∈ K, σ a = a)
    (hx : σ x = x) : ∀ a ∈ L, σ a = a := by
  intro a ha
  rw [h.2.2.2.2] at ha
  have hle : Subfield.closure ((K : Set CC) ∪ {x}) ≤ RingHom.eqLocusField (σ : CC →+* CC) (RingHom.id CC) := by
    rw [Subfield.closure_le]
    rintro b (hb | hb)
    · exact hK b hb
    · rw [Set.mem_singleton_iff] at hb; subst hb; exact hx
  exact hle ha

theorem isAlgebraicOverSubfield_generator_of_genOver {CC : Type} [NontriviallyNormedField CC] {K L : Subfield CC} {x : CC}
    {F : Polynomial CC} (h : GaussFieldAbelConverse.GenOver K L x F) : isAlgebraicOverSubfield K x :=
  ⟨F, h.1.ne_zero, fun n => (h.2.1 n).1, h.2.2.1⟩

end
end AbsoluteGrothendieck.W71.Pn
