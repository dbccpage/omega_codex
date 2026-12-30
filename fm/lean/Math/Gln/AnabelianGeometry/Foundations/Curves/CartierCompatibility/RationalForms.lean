import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.ThreeClauses
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Roots
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.TopCoefficient
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cartierCommutesOnRationalForms_of_localTermRelation (hKa : KodairaSpencerStatement) (hAv : LocalEquationExistence₂) (hGv : GenericValuesStatement) (q1 : LiftKillsRationalFunctions)
    (q2 : LiftIteratePEqZero) (q3 : LocalTermCartierRelation) : CartierCommutesOnRationalForms := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hGp X A hGX hIsA h h' hhk hh'
  have : IsAlgClosed Ω := hU.2.2.1
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have hchΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C'.F p := charP_of_injective_algebraMap (algebraMap K C'.F).injective p
  have hF' : B.IsFunField Ω C'.F := hC'.1
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hD2 := derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hD2' := derivationStatementTwo_holds p K k Ω hp hU C' hC' Δ'
  have hCa' := cartierOperatorStatement_of_derivation derivationStatementTwo_holds p K k Ω hp hU C' hC' Δ'
  set L := C'.ptF (k0 K k Ω) P with hLdef
  have hkL : k0 K k Ω ≤ L := fun y hy => IntermediateField.subset_adjoin _ _ (Or.inl hy)
  have hmem := mem_genericPlace_of_mem_functionField C' (k0 K k Ω) P hGp
  have hr : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), DerivationReductionDef1 C' P f := fun f hf =>
    Cv.exists_valuation_sub_algebraMap_lt_one_of_isUnif (hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C' hC') (isUnif_un C' hF' P) (hmem f hf)
  have hdrk : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), Δ'.dr f ∈ C'.FunctionSubfieldOver (k0 K k Ω) :=
    (hD2'.2.2.2 (k0 K k Ω)).2
  have hvL : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), C'.vl P f ∈ L := fun f hf =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, hf, hmem f hf, rfl⟩)
  have himg : ∀ a ∈ L, ∃ f, f ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P f = a := fun a ha =>
    ((hGv p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).2.1 hGp a ha |>.1.exists
  let D : Ω → Ω := fun a =>
    if hx : ∃ f, f ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P f = a then C'.vl P (Δ'.dr (Classical.choose hx))
    else 0
  have hFl : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), D (C'.vl P f) = C'.vl P (Δ'.dr f) := by
    intro f hf
    have hx : ∃ g, g ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P g = C'.vl P f := ⟨f, hf, rfl⟩
    simp only [D, dif_pos hx]
    have hs := Classical.choose_spec hx
    rw [function_eq_of_value_eq C' (k0 K k Ω) P hGp hs.1 hf (hr _ hs.1) (hr f hf) hs.2]
  have hDer : DerOn L.toSubfield D := by
    intro a ha b hb
    obtain ⟨f, hf, rfl⟩ := himg a ha
    obtain ⟨g, hg, rfl⟩ := himg b hb
    refine ⟨by rw [hFl f hf]; exact hvL _ (hdrk f hf), ?_, ?_⟩
    · rw [← (derivationReduction_lemma1 C' P (hr f hf) (hr g hg)).2, hFl _ (Subfield.add_mem _ hf hg),
        hFl f hf, hFl g hg, map_add]
      exact (derivationReduction_lemma1 C' P (hr _ (hdrk f hf)) (hr _ (hdrk g hg))).2
    · rw [← (derivationReduction_lemma6 C' P (hr f hf) (hr g hg)).2, hFl _ (Subfield.mul_mem _ hf hg),
        hFl f hf, hFl g hg, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [(derivationReduction_lemma1 C' P (derivationReduction_lemma6 C' P (hr f hf) (hr _ (hdrk g hg))).1
        (derivationReduction_lemma6 C' P (hr g hg) (hr _ (hdrk f hf))).1).2,
        (derivationReduction_lemma6 C' P (hr f hf) (hr _ (hdrk g hg))).2,
        (derivationReduction_lemma6 C' P (hr g hg) (hr _ (hdrk f hf))).2]
  have hit : ∀ (n : ℕ) (f : C'.F), f ∈ C'.FunctionSubfieldOver (k0 K k Ω) →
      (⇑Δ'.dr)^[n] f ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ D^[n] (C'.vl P f) = C'.vl P ((⇑Δ'.dr)^[n] f) := by
    intro n
    induction n with
    | zero => intro f hf; exact ⟨hf, rfl⟩
    | succ n ih =>
      intro f hf
      obtain ⟨h1, h2⟩ := ih f hf
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h2]
      exact ⟨hdrk _ h1, hFl _ h1⟩
  have hDp : ∀ a ∈ L, D^[p] a = 0 := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := himg a ha
    rw [(hit p f hf).2, iterate_dr_char_eq_zero Δ' p hD2'.2.1 f]
    exact (derivationReduction_lemma2 C' P 0).2 ▸ by simp
  obtain ⟨δ, x, hx, hLf, -⟩ := (hKa p K k Ω hp hU C hC Δ L D hDer).1
  have hdrL : ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L := (hD2.2.2.2 L).2
  have ht0L : Δ.t₀ ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl Δ.h₀)
  set c := δ Δ.t₀ with hc
  have hcL : c ∈ C.FunctionSubfieldOver L := (hLf.1 _ ht0L _ ht0L).1
  let δ₁ : C.F → C.F := fun f => δ f - c * Δ.dr f
  have hLf₁ : IsDerivationLiftToFunctions C L D δ₁ := by
    refine ⟨fun a ha b hb => ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
    · exact Subfield.sub_mem _ (hLf.1 a ha b hb).1 (Subfield.mul_mem _ hcL (hdrL a ha))
    · simp only [δ₁, (hLf.1 a ha b hb).2.1, map_add]; ring
    · simp only [δ₁, (hLf.1 a ha b hb).2.2, Derivation.leibniz, smul_eq_mul]; ring
    · simp only [δ₁, hLf.2 a ha, Derivation.map_algebraMap, mul_zero, sub_zero]
  have hδt : δ₁ Δ.t₀ = 0 := by simp only [δ₁, Δ.h₁, mul_one, sub_self, c]
  obtain ⟨γ, hγ⟩ := hAv p K k Ω hp hU C hC L X hGX.1
  have hk1 := q1 p K k Ω hp hU C hC Δ L D δ₁ hkL hLf₁ hδt
  have hk2 := q2 p K k Ω hp hU C hC Δ L D δ₁ hDer hLf₁ hδt hDp
  have hhk' : (h' : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    rw [hh']; exact cartierPreservesFunctions_holds p K k Ω hp hU C hC Δ (k0 K k Ω) hCl h hhk
  have hq3 := q3 p K k Ω hp hU C hC Δ L D δ₁ X γ h hkL hDer hLf₁ hδt hk1 hk2 hGX.1 hGX.2 hγ
    h.2 hhk
  have hA1 := hIsA D δ₁ γ hFl hLf₁ hδt hγ h hhk
  have hA2 := hIsA D δ₁ γ hFl hLf₁ hδt hγ h' hhk'
  have hCk : Δ'.CartierOperator p (A h : C'.F) ∈ C'.FunctionSubfieldOver (k0 K k Ω) :=
    cartierPreservesFunctions_holds p K k Ω hp hU C' hC' Δ' (k0 K k Ω) hCl _ hA1.1
  apply function_eq_of_value_eq C' (k0 K k Ω) P hGp hA2.1 hCk (hr _ hA2.1) (hr _ hCk)
  apply frobenius_inj Ω p
  simp only [frobenius_def]
  have hy := hit (p - 1) _ hA1.1
  rw [hA2.2, hh', hq3, ← (value_pow_at_place C' P (hr _ hCk) p).2, hCa'.1 (A h : C'.F),
    (derivationReduction_lemma7 C' P (hr _ hy.1)).2, ← hy.2, hA1.2]

end PadicSections.G.Mv
