import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.ConjugateSatakeParameters
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped NumberField Polynomial Matrix Pointwise
open NumberField DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem place_of {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ v : RamanujanSelberg.Pl K, v.asIdeal = P.under (𝓞 K) := by
  have hm : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 K), hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩, rfl⟩

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (c : AbsGaloisRat) (h : Off B P) : Off B (c • P) := by
  intro l hl hlp hm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat] at hm
  exact h l hl hlp hm

theorem exponent_eq_and_conjSelfDual_of_attached {K : Fld} [NumberField K] [IsCMField K] (ι : Ql p ≃+* ℂ) {φ : RamanujanSelberg.G K p → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (e : ℤ) (r : Rep p p) (hcsd : IsConjugateSelfDual₃ K r) (hatt : RegularReciprocity.St.AttachedAlmostEverywhere ι φ e r) :
    e = (p : ℤ) - 1 ∧ UnitaryTraceFormula.ConjSelfDual (⟨p, Nat.Prime.pos Fact.out, φ, hφ⟩ : RamanujanSelberg.Form K) := by
  have B := RegularReciprocity.basic
  have fd : RegularReciprocity.IsFiniteOverRat K := inferInstance
  obtain ⟨c, hc⟩ := B.cm.1
  have hcc := (B.cm.2.1 c hc).1
  have nice : RegularReciprocity.Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have hmov : RegularReciprocity.Moves c K K := (((B.cm.2.2.2.2 K fd).2.2.2 nice).2 c hc).1
  obtain ⟨Bs, hB⟩ := hatt
  have FR := B.frob K fd
  have loc : ∀ Q : Ideal Zb, Q.IsMaximal → Off Bs Q → ∀ v : RamanujanSelberg.Pl K, v.asIdeal = Q.under (𝓞 K) →
      ∃ a, RamanujanSelberg.Sat v φ a ∧ (p : ℤ) - 1 - e = 0 ∧ ∀ v' : RamanujanSelberg.Pl K, UnitaryTraceFormula.IsConjugatePlace v v' → RamanujanSelberg.Sat v' φ (a.map (·⁻¹)) := by
    intro Q hQ hoff v hv
    obtain ⟨a, hsa, hma⟩ := hB Q v hQ hoff hv
    obtain ⟨f, hf⟩ := (FR.1 Q hQ).2.2.2.1
    obtain ⟨hcQ, -, -, hfr, -⟩ := (FR.1 Q hQ).2.2.2.2.2.1 c K hmov
    obtain ⟨v', hv'⟩ := place_of (K := K) hcQ
    obtain ⟨a', hsa', hma'⟩ := hB (c • Q) v' hcQ (off_smul c hoff) hv'
    have key := conj_local ι hφ e r hcsd hc hcc hf (hfr f hf) hsa hsa' hma hma'
    refine ⟨a, hsa, key.1, fun v'' hcp => ?_⟩
    have hv'' := conjPl_under hc hcc Q hv hcp
    have : v'' = v' := IsDedekindDomain.HeightOneSpectrum.ext (hv''.trans hv'.symm)
    rw [this, ← key.2]
    exact hsa'
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hoff⟩ := (FR.2.2 (fun P => Off Bs P) ⟨Bs, fun P _ h => h⟩).1
    obtain ⟨v, hv⟩ := place_of (K := K) hQ
    obtain ⟨-, -, h0, -⟩ := loc Q hQ hoff v hv
    linarith
  · show ∀ᶠ v in Filter.cofinite, _
    rw [Filter.eventually_cofinite]
    refine (Set.Finite.biUnion (s := ((Bs.filter Nat.Prime : Finset ℕ) : Set ℕ)) (Finset.finite_toSet _)
      (t := fun l => {v : RamanujanSelberg.Pl K | v.asIdeal ∣ Ideal.span {(l : 𝓞 K)}})
      fun l hl => Ideal.finite_factors ?_).subset ?_
    · have hl' : l.Prime := (Finset.mem_filter.1 hl).2
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast hl'.ne_zero
    · intro v hv
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      by_contra hne
      push Not at hne
      apply hv
      have hinj : Function.Injective (algebraMap (𝓞 K) Zb) := FaithfulSMul.algebraMap_injective _ _
      have : v.asIdeal.IsMaximal := v.isMaximal
      obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
        (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
      have hoff : Off Bs Q := by
        intro l hlB hlp hlQ
        refine hne l (by simp [hlB, hlp]) ?_
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← hQv, Ideal.mem_comap]
        simpa using hlQ
      obtain ⟨a, hsa, -, hconj⟩ := loc Q hQ hoff v hQv.symm
      exact ⟨a, hsa, hconj⟩

end ArtinGaloisProofs.StepWeightsRepresentation
