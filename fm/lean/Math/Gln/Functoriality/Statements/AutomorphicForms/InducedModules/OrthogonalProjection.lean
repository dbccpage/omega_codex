import Gln.Functoriality.Statements.Statements.LanglandsQuotients.UnitaryConstituents
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.IrreducibleQuotient
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.InvariantPairing
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.ParameterUnique
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.Slices
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieStable
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.ArchimedeanExtension
import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.Main
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.Exactness
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.ArchimedeanSpan
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.LocalComponent
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.CyclicSection
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.LanglandsExternalTensorProducts
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.ImagesFinitelyGenerated
import Gln.Functoriality.Statements.RealGroups.InvariantForm.DeterminantDerivative
import Gln.Functoriality.Statements.RealGroups.InvariantForm.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.UnitarySumConstituent
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (Fa InIndI IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule InducedModuleAdmissible HasDeterminantExponent InfinitePlaceQuotientCondition)
open AutomorphicRepComparison.InvariantPairing (isCompactStable_of_adelicSubmodule fin_K)
open RamanujanSelberg (GK GLFin Pl)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
section proj
variable {n : ℕ} {I V₀ V₁ : Submodule ℂ (Fa K n)} {B : Fa K n →ₗ⋆[ℂ] Fa K n →ₗ[ℂ] ℂ}
  {p : Fa K n →ₗ[ℂ] Fa K n}
theorem eq_of_forall_form_eq (hP : PosOn I B) (hle : V₁ ≤ I) {s t : Fa K n} (hs : s ∈ V₁) (ht : t ∈ V₁)
    (e : ∀ b ∈ V₁, B b s = B b t) : s = t :=
  AutomorphicRepComparison.InvariantPairing.uniq B.flip (S := V₁) (fun b hb z => by
    by_contra c
    have := hP.2 b (hle hb) c
    rw [show B b b = 0 from z] at this
    simp at this) hs ht e
theorem projection_translate_adelicCompact (hP : PosOn I B) (hle : V₁ ≤ I) (sI : AutomorphicRepComparison.InvariantPairing.IsCompactStable (StandardMaximalCompactAdelic K n) I) (s1 : AutomorphicRepComparison.InvariantPairing.IsCompactStable (StandardMaximalCompactAdelic K n) V₁)
    (iv : ∀ k ∈ StandardMaximalCompactAdelic K n, ∀ a ∈ I, ∀ b ∈ I, B (rt k a) (rt k b) = B a b)
    (hp : ∀ a ∈ I, p a ∈ V₁ ∧ ∀ b ∈ V₁, B b (p a) = B b a) {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) {a : Fa K n} (ha : a ∈ I) :
    p (rt k a) = rt k (p a) := by
  refine eq_of_forall_form_eq hP hle (hp _ (sI k hk a ha)).1 (s1 k hk _ (hp a ha).1) fun b hb => ?_
  have hb' := s1 _ (inv_mem hk) b hb
  have e : b = rt k (rt k⁻¹ b) := by rw [AutomorphicRepComparison.InvariantPairing.rightTranslate_rightTranslate₉, mul_inv_cancel, AutomorphicRepComparison.InvariantPairing.rightTranslate_one₁₃]
  rw [(hp _ (sI k hk a ha)).2 b hb, e, iv k hk _ (hle hb') a ha, iv k hk _ (hle hb') _ (hle (hp a ha).1),
    (hp a ha).2 _ hb']
theorem p_lie {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {X : Matrix (Fin n) (Fin n) 𝕜} {c : ℂ}
    (hP : PosOn I B) (hle : V₁ ≤ I) (lI : ∀ a ∈ I, lieDerivativeAlong j X a ∈ I) (l1 : ∀ a ∈ V₁, lieDerivativeAlong j X a ∈ V₁)
    (hc : ∀ a ∈ I, ∀ b ∈ I, B (lieDerivativeAlong j X a) b + B a (lieDerivativeAlong j X b) = c * B a b)
    (hp : ∀ a ∈ I, p a ∈ V₁ ∧ ∀ b ∈ V₁, B b (p a) = B b a) {a : Fa K n} (ha : a ∈ I) :
    p (lieDerivativeAlong j X a) = lieDerivativeAlong j X (p a) := by
  refine eq_of_forall_form_eq hP hle (hp _ (lI a ha)).1 (l1 _ (hp a ha).1) fun b hb => ?_
  have e1 := hc b (hle hb) a ha
  have e2 := hc b (hle hb) _ (hle (hp a ha).1)
  rw [(hp a ha).2 b hb, (hp a ha).2 _ (l1 b hb)] at e2
  rw [(hp _ (lI a ha)).2 b hb]
  exact add_left_cancel (e1.trans e2.symm)
theorem recv {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {M : Set (GLFin n 𝕜 → ℂ)}
    (h1 : ∀ a ∈ I, p a ∈ V₁)
    (cK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ I, rt (j k) a ∈ I ∧ p (rt (j k) a) = rt (j k) (p a))
    (cL : ∀ X, ∀ a ∈ I, lieDerivativeAlong j X a ∈ I ∧ p (lieDerivativeAlong j X a) = lieDerivativeAlong j X (p a))
    (hr : SubquotientReceivesModule (I ⊓ V₀.comap p) I j M) : SubquotientReceivesModule V₀ V₁ j M := by
  obtain ⟨T, ⟨f, hf, hn⟩, hT⟩ := hr
  refine ⟨p ∘ₗ T, ⟨f, hf, fun c => hn ⟨(hT f hf).1, c⟩⟩, fun φ hφ => ⟨h1 _ (hT φ hφ).1, fun k hk => ?_, fun X => ?_⟩⟩
  · have e : p (T (rt k φ) - rt (j k) (T φ)) ∈ V₀ := ((hT φ hφ).2.1 k hk).2
    rw [map_sub, (cK k hk _ (hT φ hφ).1).2] at e
    exact e
  · have e : p (T (lieDerivativeAlong (.id _) X φ) - lieDerivativeAlong j X (T φ)) ∈ V₀ := ((hT φ hφ).2.2 X).2
    rw [map_sub, (cL X _ (hT φ hφ).1).2] at e
    exact e
end proj
theorem exP (hI : InducedModuleBasicProperties) (hS : IndSt) (hA : InducedModuleAdmissible) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
    {V₀ V₁ : Submodule ℂ (Fa K (∑ i, m i))} (hi : IsIrreducibleAdelicSubquotient V₀ V₁) (hin : ∀ f ∈ V₁, InIndI π f)
    {B : Fa K (∑ i, m i) →ₗ⋆[ℂ] Fa K (∑ i, m i) →ₗ[ℂ] ℂ} (hP : PosOn (globalInducedModule π) B)
    (iv : ∀ k ∈ StandardMaximalCompactAdelic K _, ∀ a ∈ globalInducedModule π, ∀ b ∈ globalInducedModule π, B (rt k a) (rt k b) = B a b) :
    ∃ p : Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i), ∀ a ∈ globalInducedModule π, p a ∈ V₁ ∧ ∀ b ∈ V₁, B b (p a) = B b a := by
  have hle := InducedIrreducibleQuotient.le_inducedModule hI h π hin
  have sI := isCompactStable_of_adelicSubmodule (hS K r m h π)
  have s1 := isCompactStable_of_adelicSubmodule hi.2.1
  exact AutomorphicRepComparison.InvariantPairing.exists_linearMap_representing_pairing (StandardMaximalCompactAdelic K _) B.flip
    (fun b hb z => by
      by_contra c
      have := hP.2 b (hle hb) c
      rw [show B b b = 0 from z] at this
      simp at this) s1 sI (fun f hf => fin_K (hin f hf).1) (fun f hf => fin_K (((hI K r m h π).1 f).1 hf).1)
    (fun k hk a ha b hb => iv k hk _ (hle hb) _ (hle ha))
    (fun k hk a ha b hb => iv k hk _ (hle hb) _ ha)
    fun T hT => let ⟨U, a, b⟩ := hA K r m π h T hT; ⟨U, a, fun φ hφ c => b φ (hin φ hφ) c⟩
end InducedModule.UnitarySumConstituent
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (Fa InIndI IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule InducedModuleAdmissible HasDeterminantExponent InfinitePlaceQuotientCondition)
open AutomorphicRepComparison.InvariantPairing (isCompactStable_of_adelicSubmodule)
open RamanujanSelberg (GK GLFin Pl)
theorem asAny : AsAny := by
  intro hFC hPl hI hS hA hF hIA hRc hT4 hT5 K _ _ r m π x V₀ V₁ h hi hin w
  have hm : ∀ i, 0 < m i := fun i => (h i).1
  have hx : ∀ i, HasDeterminantExponent (π i) ((fun _ => x : Fin r → ℝ) i) := fun i => (h i).2
  have ha : Antitone (fun _ => x : Fin r → ℝ) := fun _ _ _ => le_rfl
  obtain ⟨B, hP, iv, hL⟩ := hF K r m hm π x hx
  obtain ⟨p, hp⟩ := UnitarySumConstituent.exP hI hS hA hm π hi hin hP iv
  have hle := InducedIrreducibleQuotient.le_inducedModule hI hm π hin
  have sI : IsAdelicLieCompactSubmodule (globalInducedModule π) := hS K r m hm π
  have kI := isCompactStable_of_adelicSubmodule sI
  have k1 := isCompactStable_of_adelicSubmodule hi.2.1
  have cK : ∀ k ∈ StandardMaximalCompactAdelic K _, ∀ a ∈ globalInducedModule π, p (rt k a) = rt k (p a) := fun k hk a ha' =>
    UnitarySumConstituent.projection_translate_adelicCompact hP hle kI k1 iv hp hk ha'
  have hlt : globalInducedModule π ⊓ V₀.comap p < globalInducedModule π := by
    obtain ⟨f, hf, hn⟩ := SetLike.exists_of_lt hi.2.2.1
    have e : p f = f := UnitarySumConstituent.eq_of_forall_form_eq hP hle (hp f (hle hf)).1 hf (hp f (hle hf)).2
    refine lt_of_le_of_ne inf_le_left fun c => hn ?_
    have : f ∈ globalInducedModule π ⊓ V₀.comap p := by rw [c]; exact hle hf
    exact e ▸ this.2
  obtain ⟨hR, hC⟩ := (hIA K r m hm π).2 _ hx ha _ hlt
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨β, a, ε, hc, he, hv, hn, hr⟩ := hR ⟨w, hw⟩
    have gk : IsGK (realStandardModule β a ε) := AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span β a ε ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
    have hJ := ((hPl K).1.1 ⟨w, hw⟩).kJ (∑ i, m i)
    have hr' : SubquotientReceivesModule V₀ V₁ (jR ⟨w, hw⟩) (realStandardModule β a ε) := UnitarySumConstituent.recv (fun a ha' => (hp a ha').1)
      (fun k hk a ha' => ⟨kI _ (hJ k hk) a ha', cK _ (hJ k hk) a ha'⟩)
      (fun X a ha' => ⟨(InducedIrreducibleQuotient.stable_real_place sI _ a ha').2 X, by
        obtain ⟨c, hc'⟩ := hL.1 ⟨w, hw⟩ X
        exact UnitarySumConstituent.p_lie hP hle (fun a ha => (InducedIrreducibleQuotient.stable_real_place sI _ a ha).2 X)
          (fun a ha => (InducedIrreducibleQuotient.stable_real_place hi.2.1 _ a ha).2 X) hc' hp ha'⟩) hr
    obtain ⟨N, hN, gN, hM⟩ := hRc ℝ _ (GK K _) (jR ⟨w, hw⟩) V₀ V₁ (realStandardModule β a ε) gk (InducedIrreducibleQuotient.stable_real_place hi.1 _) hr'
    obtain ⟨β', a', ε', hc', ha', he', hq⟩ := hT4 _ β a ε x hc (fun t => (hn t).elim fun _ e => e) N hN gN
    exact ⟨β', a', ε', hc', ha', he.symm.trans he', hM _ hq⟩
  · obtain ⟨a, he, hv, hr⟩ := hC ⟨w, hw⟩
    have gk : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ AutomorphicRepresentationsGL.Loc.isGK_span_prin
    have hJ := ((hPl K).1.2 ⟨w, hw⟩).kJ (∑ i, m i)
    have hr' : SubquotientReceivesModule V₀ V₁ (jC ⟨w, hw⟩) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := UnitarySumConstituent.recv (fun a ha' => (hp a ha').1)
      (fun k hk a ha' => ⟨kI _ (hJ k hk) a ha', cK _ (hJ k hk) a ha'⟩)
      (fun X a ha' => ⟨(InducedIrreducibleQuotient.stable_complex_place sI _ a ha').2 X, by
        obtain ⟨c, hc'⟩ := hL.2 ⟨w, hw⟩ X
        exact UnitarySumConstituent.p_lie hP hle (fun a ha => (InducedIrreducibleQuotient.stable_complex_place sI _ a ha).2 X)
          (fun a ha => (InducedIrreducibleQuotient.stable_complex_place hi.2.1 _ a ha).2 X) hc' hp ha'⟩) hr
    obtain ⟨N, hN, gN, hM⟩ := hRc ℂ _ (GK K _) (jC ⟨w, hw⟩) V₀ V₁ _ gk (InducedIrreducibleQuotient.stable_complex_place hi.1 _) hr'
    obtain ⟨a', ha', he', hq⟩ := hT5 _ a hv N hN gN
    exact ⟨a', ha', he.symm.trans he', hM _ hq⟩
end InducedModule
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa IsIrreducibleAdelicSubquotient A2I HasDeterminantExponent FinitePlaceQuotientCondition)
theorem InducedIrreducibleQuotient.pack (hI : InducedModuleBasicProperties) (hFS : FinitePlaceSpanning) (hLF : LocFin) (hLQ : FinitePlaceLocalStatements) (hA : A2I) (hM : InducedHasIrreducibleQuotient) (hF : FgFin) (hIA : InducedArchimedeanParameters)
    (S : SupercuspidalCorrespondenceExists) {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i)
    (π : ∀ i, Cusp K (Fin (m i))) (x : Fin r → ℝ) (hx : ∀ i, HasDeterminantExponent (π i) (x i)) (ha : Antitone x) :
    ∃ V₀, IsIrreducibleAdelicSubquotient V₀ (globalInducedModule π) ∧ FinitePlaceQuotientCondition π V₀ (globalInducedModule π) := by
  obtain ⟨V₀, hi⟩ := InducedIrreducibleQuotient.exQ hI hFS hLQ hA hM hF hIA S h π x hx ha
  exact ⟨V₀, hi, InducedIrreducibleQuotient.finite_component_quotient hFS hLF hLQ S h π x hx ha hi⟩
theorem asEnd : AsEnd := by
  intro hI hSt hFS hLF hLQ
  refine ⟨⟨InducedIrreducibleQuotient.l2I hI hFS hLF hLQ, InducedIrreducibleQuotient.lSup hI hFS hLF hLQ⟩, fun hA hM hF hIA hRc => ?_⟩
  have P := @InducedIrreducibleQuotient.pack hI hFS hLF hLQ hA hM hF hIA
  refine ⟨⟨?_, ?_⟩, fun hTC => ⟨fun hT4 => ?_, fun hT5 => ?_⟩⟩
  · intro S K _ _ r m π x h ha
    have hm : ∀ i, 0 < m i := fun i => (h i).1
    obtain ⟨V₀, hi, hq⟩ := P S hm π x (fun i => (h i).2) ha
    exact ⟨V₀, globalInducedModule π, hi, (hI K r m hm π).1, hq⟩
  · intro S K _ _ r m π x h ha
    have hm : ∀ i, 0 < m i := fun i => (h i).1
    have hx : ∀ i, HasDeterminantExponent (π i) (x i) := fun i => (h i).2
    obtain ⟨V₀, hi, hq⟩ := P S hm π x hx ha
    exact ⟨V₀, globalInducedModule π, hi, (hI K r m hm π).1, hq, InducedIrreducibleQuotient.infinityQuotientOfConstantRealPart_indM hIA hm π x hx ha hi.2.2.1⟩
  · intro S K _ _ r m π x h
    have hm : ∀ i, 0 < m i := fun i => (h i).1
    have hx : ∀ i, HasDeterminantExponent (π i) ((fun _ => x : Fin r → ℝ) i) := fun i => (h i).2
    have ha : Antitone (fun _ => x : Fin r → ℝ) := fun _ _ _ => le_rfl
    obtain ⟨V₀, hi, hq⟩ := P S hm π _ hx ha
    refine ⟨V₀, globalInducedModule π, hi, fun f hf => ((hI K r m hm π).1 f).1 hf, hq, fun w => ?_⟩
    refine InducedIrreducibleQuotient.infinite_component_quotient hIA hRc hTC hm π _ hx ha hi (fun β a ε hc hv hn N hN gN => ?_) w
    exact hT4 _ β a ε x hc (fun t => (hn t).elim fun _ e => e) N hN gN
  · intro S K _ _ r m π x h ha
    have hm : ∀ i, 0 < m i := fun i => (h i).1
    have hx : ∀ i, HasDeterminantExponent (π i) (x i) := fun i => (h i).2
    obtain ⟨V₀, hi, hq⟩ := P S hm π x hx ha
    refine ⟨V₀, globalInducedModule π, hi, (hI K r m hm π).1, hq, fun w => ?_⟩
    exact InducedIrreducibleQuotient.infinite_component_quotient hIA hRc hTC hm π x hx ha hi (fun β a ε hc hv hn N hN gN => hT5 _ β a ε hc hv N hN gN) w
end InducedModule
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleBlocks
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification

theorem low_mem {n : ℕ} (S : Finset (Fin n)) (hS : ∀ x y, y ≤ x → x ∈ S → y ∈ S) (x : Fin n) :
    x ∈ S ↔ x.val < S.card := by
  constructor
  · intro hx
    have h1 := Finset.card_le_card (show Finset.Iic x ⊆ S from fun y hy => hS x y (Finset.mem_Iic.1 hy) hx)
    rw [Fin.card_Iic] at h1; omega
  · intro h; by_contra hx
    have h1 := Finset.card_le_card (show S ⊆ Finset.Iio x from fun y hy =>
      Finset.mem_Iio.2 (not_le.1 fun hxy => hx (hS y x hxy hy)))
    rw [Fin.card_Iio] at h1; omega

theorem blk_key {n r : ℕ} (f : Fin n → Fin r) (hf : Monotone f) (i : Fin r) (x : Fin n) :
    f x ≤ i ↔ x.val < ∑ j ∈ Finset.Iic i, (Finset.univ.filter fun y => f y = j).card := by
  have e := low_mem (Finset.univ.filter fun y => f y ≤ i) (fun x y hyx hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact (hf hyx).trans hx) x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at e
  rw [e, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.Iic i) (fun y hy => by simpa using hy)]
  refine iff_of_eq (congrArg _ (Finset.sum_congr rfl fun j hj => congrArg Finset.card ?_))
  ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_Iic.1 hj, h⟩⟩

theorem blk_ext {n r : ℕ} (f g : Fin n → Fin r) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ i, (Finset.univ.filter fun x => f x = i).card = (Finset.univ.filter fun x => g x = i).card) : f = g := by
  have hs : ∀ i, ∑ j ∈ Finset.Iic i, (Finset.univ.filter fun x => f x = j).card =
      ∑ j ∈ Finset.Iic i, (Finset.univ.filter fun x => g x = j).card := fun i => Finset.sum_congr rfl fun j _ => h j
  funext x
  apply le_antisymm
  · rw [blk_key f hf, hs]; exact (blk_key g hg _ x).1 le_rfl
  · rw [blk_key g hg, ← hs]; exact (blk_key f hf _ x).1 le_rfl

theorem std_congr {n : ℕ} (β β' : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (a' : Fin β'.r → SymmetricPowerDeduction.RI × ℝ)
    (ε : Fin β.r → ℕ) (ε' : Fin β'.r → ℕ) (h : Card β a) (h' : Card β' a')
    (e : List.ofFn (fun i => (a i, ε i)) = List.ofFn (fun i => (a' i, ε' i))) : realStandardModule β a ε = realStandardModule β' a' ε' := by
  obtain ⟨r, f, hf, sf⟩ := β
  obtain ⟨r', g, hg, sg⟩ := β'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (List.ofFn_inj'.1 e)
  have e := eq_of_heq e
  obtain rfl : a = a' := funext fun i => congrArg Prod.fst (congrFun e i)
  obtain rfl : ε = ε' := funext fun i => congrArg Prod.snd (congrFun e i)
  obtain rfl : f = g := blk_ext f g hf hg fun i => by
    have h1 := h i; have h2 := h' i
    simp only [SymplecticTransfer.Blocks.B, Fintype.card_subtype] at h1 h2
    rw [h1, h2]
  rfl

theorem ofFn_sig {R q : ℕ} {k : Fin q → ℕ} {X : Type} (s : Fin R ≃ Σ i, Fin (k i))
    (hs : ∀ t t', t < t' → (s t).1 < (s t').1 ∨ ((s t).1 = (s t').1 ∧ (s t).2.val < (s t').2.val))
    (g : ∀ i, Fin (k i) → X) :
    List.ofFn (fun u => g (s u).1 (s u).2) = (List.ofFn fun i => List.ofFn (g i)).flatten := by
  let Rl : (Σ i, Fin (k i)) → (Σ i, Fin (k i)) → Prop := fun p p' => p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p.2.val < p'.2.val)
  haveI : Std.Irrefl Rl := ⟨fun p h => by
    simp only [Rl, Fin.lt_def] at h; omega⟩
  haveI : Std.Antisymm Rl := ⟨fun p p' h h' => by
    exfalso; simp only [Rl, Fin.lt_def, Fin.ext_iff] at h h'; omega⟩
  have e : List.ofFn s = (List.ofFn fun i => List.ofFn fun j => (⟨i, j⟩ : Σ i, Fin (k i))).flatten := by
    apply List.Pairwise.eq_of_mem_iff (r := Rl)
    · exact List.pairwise_ofFn.2 hs
    · rw [List.pairwise_flatten]; refine ⟨?_, ?_⟩
      · intro l hl; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
        exact List.pairwise_ofFn.2 fun j j' h => Or.inr ⟨rfl, h⟩
      · exact List.pairwise_ofFn.2 fun i i' h x hx y hy => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hy; exact Or.inl h
    · intro p
      refine iff_of_true (List.mem_ofFn.2 ⟨s.symm p, s.apply_symm_apply p⟩) (List.mem_flatten.2
        ⟨_, List.mem_ofFn.2 ⟨p.1, rfl⟩, List.mem_ofFn.2 ⟨p.2, rfl⟩⟩)
  have := congrArg (List.map fun p : Σ i, Fin (k i) => g p.1 p.2) e
  simpa [List.map_ofFn, List.map_flatten, Function.comp_def] using this

end InducedModule.StandardModuleBlocks
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleBlocks
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)
section crs
variable {n : ℕ} (β : SymplecticTransfer.Blocks n) {q : ℕ} (c : Fin β.r → Fin q) (hc : Monotone c) (sc : Function.Surjective c)

abbrev coarsenBlocks : SymplecticTransfer.Blocks n := ⟨q, fun x => c (β.blk x), hc.comp β.mono, sc.comp β.surj⟩

def fiberOrderIso (i : Fin q) : Fin (Fintype.card {j // c j = i}) ≃o {j // c j = i} := monoEquivOfFin _ rfl

def omO (i : Fin q) : Fin (Fintype.card ((coarsenBlocks β c hc sc).B i)) ≃o (coarsenBlocks β c hc sc).B i := monoEquivOfFin _ rfl

def fineBlockIndexInCoarseBlock (i : Fin q) (y : Fin (Fintype.card ((coarsenBlocks β c hc sc).B i))) : Fin (Fintype.card {j // c j = i}) :=
  (fiberOrderIso β c i).symm ⟨β.blk (omO β c hc sc i y).1, (omO β c hc sc i y).2⟩

theorem fineBlockIndexInCoarseBlock_iff (i : Fin q) (y) (j) : fineBlockIndexInCoarseBlock β c hc sc i y = j ↔ β.blk (omO β c hc sc i y).1 = (fiberOrderIso β c i j).1 := by
  rw [fineBlockIndexInCoarseBlock, OrderIso.symm_apply_eq]; exact Subtype.ext_iff

def gam (i : Fin q) : SymplecticTransfer.Blocks (Fintype.card ((coarsenBlocks β c hc sc).B i)) where
  r := Fintype.card {j // c j = i}
  blk := fineBlockIndexInCoarseBlock β c hc sc i
  mono := fun y y' h => (fiberOrderIso β c i).symm.monotone (show (⟨β.blk (omO β c hc sc i y).1, _⟩ : {j // c j = i}) ≤ ⟨_, _⟩ from
    β.mono ((omO β c hc sc i).monotone h))
  surj := fun j => by
    obtain ⟨x, hx⟩ := β.surj (fiberOrderIso β c i j).1
    have hxi : (coarsenBlocks β c hc sc).blk x = i := by
      show c (β.blk x) = i; rw [hx]; exact (fiberOrderIso β c i j).2
    refine ⟨(omO β c hc sc i).symm ⟨x, hxi⟩, (fineBlockIndexInCoarseBlock_iff β c hc sc i _ j).2 ?_⟩
    rw [OrderIso.apply_symm_apply]; exact hx

theorem gam_card (i : Fin q) (j : Fin (gam β c hc sc i).r) :
    Fintype.card ((gam β c hc sc i).B j) = Fintype.card (β.B (fiberOrderIso β c i j).1) :=
  Fintype.card_congr ((Equiv.subtypeEquiv (omO β c hc sc i).toEquiv fun y => fineBlockIndexInCoarseBlock_iff β c hc sc i y j).trans
    (Equiv.subtypeSubtypeEquivSubtype (p := fun x => (coarsenBlocks β c hc sc).blk x = i) (q := fun x => β.blk x = (fiberOrderIso β c i j).1)
      fun {x} hx => by show c (β.blk x) = i; rw [hx]; exact (fiberOrderIso β c i j).2))

theorem gam_Card (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (h : Card β a) (i : Fin q) :
    Card (gam β c hc sc i) fun j => a (fiberOrderIso β c i j).1 := fun j => (gam_card β c hc sc i j).trans (h _)

def eqv : Fin β.r ≃ Σ i, Fin (Fintype.card {j // c j = i}) :=
  (Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight fun i => (fiberOrderIso β c i).toEquiv.symm)

theorem eqv_ap (j : Fin β.r) : eqv β c j = ⟨c j, (fiberOrderIso β c (c j)).symm ⟨j, rfl⟩⟩ := rfl

include hc in
theorem eqv_mono (t t' : Fin β.r) (h : t < t') : (eqv β c t).1 < (eqv β c t').1 ∨
    ((eqv β c t).1 = (eqv β c t').1 ∧ (eqv β c t).2.val < (eqv β c t').2.val) := by
  rw [eqv_ap, eqv_ap]
  rcases (hc h.le).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    have tr : ∀ i i' (e : i = i') (x : {j // c j = i}), ((fiberOrderIso β c i).symm x).val =
        ((fiberOrderIso β c i').symm ⟨x.1, e ▸ x.2⟩).val := by rintro i _ rfl x; rfl
    dsimp only
    rw [tr (c t') (c t) h1.symm ⟨t', rfl⟩]
    exact (fiberOrderIso β c (c t)).symm.strictMono (show (⟨t, rfl⟩ : {j // c j = c t}) < ⟨t', _⟩ from h)

include hc in
theorem flat_fib {X : Type} (g : Fin β.r → X) :
    (List.ofFn fun i => List.ofFn fun j => g (fiberOrderIso β c i j).1).flatten = List.ofFn g := by
  rw [← ofFn_sig (eqv β c) (eqv_mono β c hc) fun i j => g (fiberOrderIso β c i j).1]
  congr 1; funext u; rw [eqv_ap]; simp only [OrderIso.apply_symm_apply]
end crs

theorem ind_list (hI : InductionInStages₂) {n : ℕ} (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i)
    (γ : ∀ i, SymplecticTransfer.Blocks (m i)) (a : ∀ i, Fin (γ i).r → SymmetricPowerDeduction.RI × ℝ) (ε : ∀ i, Fin (γ i).r → ℕ)
    (h : ∀ i, Card (γ i) (a i)) :
    ∃ (γ' : SymplecticTransfer.Blocks n) (a' : Fin γ'.r → SymmetricPowerDeduction.RI × ℝ) (ε' : Fin γ'.r → ℕ), Card γ' a' ∧
      List.ofFn (fun u => (a' u, ε' u)) = (List.ofFn fun i => List.ofFn fun j => (a i j, ε i j)).flatten ∧
      InducedFromLeviSubmodule o (tn fun i => realStandardModule (γ i) (a i) (ε i)) = realStandardModule γ' a' ε' := by
  obtain ⟨γ', s, hc, hs, he⟩ := hI.2 n β m o γ a ε h
  exact ⟨γ', _, _, hc, ofFn_sig s hs (fun i j => (a i j, ε i j)), he⟩

end InducedModule.StandardModuleBlocks
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleBlocks
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification

def inv {r : ℕ} (f : Fin r → SymmetricPowerDeduction.RI × ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ (f p.1).2 < (f p.2).2).card

def ExponentGapLtOne {r : ℕ} (f : Fin r → SymmetricPowerDeduction.RI × ℝ) : Prop := ∀ i j, i < j → (f j).2 < (f i).2 + 1

theorem swap_lt {r : ℕ} (tt tt1 : Fin r) (h : tt1.val = tt.val + 1) (i j : Fin r) (hij : i < j)
    (hne : ¬(i = tt ∧ j = tt1)) : Equiv.swap tt tt1 i < Equiv.swap tt tt1 j := by
  rw [Fin.lt_def] at hij ⊢; rw [Fin.ext_iff, Fin.ext_iff] at hne
  simp only [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp only [Fin.ext_iff] at * <;> omega

theorem inv_swap {r : ℕ} (f : Fin r → SymmetricPowerDeduction.RI × ℝ) (tt tt1 : Fin r) (h : tt1.val = tt.val + 1)
    (hf : (f tt).2 < (f tt1).2) : inv (f ∘ Equiv.swap tt tt1) < inv f := by
  let Φ : Fin r × Fin r → Fin r × Fin r := fun p => (Equiv.swap tt tt1 p.1, Equiv.swap tt tt1 p.2)
  have hΦ : Function.Injective Φ := fun p p' e => by
    simp only [Φ, Prod.mk.injEq] at e; exact Prod.ext ((Equiv.swap tt tt1).injective e.1) ((Equiv.swap tt tt1).injective e.2)
  unfold inv
  rw [← Finset.card_image_of_injective _ hΦ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(tt, tt1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by rw [Fin.lt_def]; omega, hf⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      rintro ⟨i, j⟩ ⟨hij, hv⟩ e
      simp only [Φ, Prod.mk.injEq] at e
      have hi := Equiv.swap_apply_eq_iff.1 e.1
      have hj := Equiv.swap_apply_eq_iff.1 e.2
      rw [Equiv.swap_apply_left] at hi; rw [Equiv.swap_apply_right] at hj
      have hij' : i < j := hij
      rw [hi, hj, Fin.lt_def] at hij'; omega
  · intro q hq
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.1 hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hp ⊢
    refine ⟨swap_lt tt tt1 h i j hp.1 fun e => ?_, hp.2⟩
    obtain ⟨rfl, rfl⟩ := e
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hp
    exact lt_asymm hf hp.2

theorem exponentGapLtOne_comp_swap {r : ℕ} (f : Fin r → SymmetricPowerDeduction.RI × ℝ) (tt tt1 : Fin r) (h : tt1.val = tt.val + 1)
    (hf : (f tt).2 < (f tt1).2) (hb : ExponentGapLtOne f) : ExponentGapLtOne (f ∘ Equiv.swap tt tt1) := by
  intro i j hij
  by_cases e : i = tt ∧ j = tt1
  · obtain ⟨rfl, rfl⟩ := e
    simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; linarith
  · exact hb _ _ (swap_lt tt tt1 h i j hij e)

theorem adj_asc {r : ℕ} (f : Fin r → ℝ) (hf : ¬ Antitone f) :
    ∃ t : ℕ, ∃ ht : t + 1 < r, f ⟨t, by omega⟩ < f ⟨t + 1, ht⟩ := by
  by_contra hc; push Not at hc; apply hf
  intro i j hij
  obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
  rw [Fin.mk_le_mk] at hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (hc k hj).trans (ih (by omega))

def mergeAdjacentIndex (r t : ℕ) (ht : t + 1 < r) (j : Fin r) : Fin (r - 1) :=
  ⟨if j.val ≤ t then j.val else j.val - 1, by have := j.isLt; split <;> omega⟩

theorem mergeAdjacentIndex_monotone (r t : ℕ) (ht : t + 1 < r) : Monotone (mergeAdjacentIndex r t ht) := fun j j' h => by
  rw [Fin.le_def] at h; simp only [mergeAdjacentIndex, Fin.le_def]; split_ifs <;> omega

theorem mergeAdjacentIndex_surjective (r t : ℕ) (ht : t + 1 < r) : Function.Surjective (mergeAdjacentIndex r t ht) := fun i =>
  ⟨⟨if i.val ≤ t then i.val else i.val + 1, by have := i.isLt; split <;> omega⟩,
    Fin.ext (by simp only [mergeAdjacentIndex]; split_ifs <;> omega)⟩

theorem mergeAdjacentIndex_eq_iff (r t : ℕ) (ht : t + 1 < r) (j : Fin r) :
    mergeAdjacentIndex r t ht j = ⟨t, by omega⟩ ↔ j.val = t ∨ j.val = t + 1 := by
  simp only [mergeAdjacentIndex, Fin.ext_iff]; split_ifs <;> omega

end InducedModule.StandardModuleBlocks
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleBlocks
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)

section mg
variable {n : ℕ} (β : SymplecticTransfer.Blocks n) (t : ℕ) (ht : t + 1 < β.r)

def iz : Fin (β.r - 1) := ⟨t, by omega⟩
def tz : Fin β.r := ⟨t, by omega⟩
def tz1 : Fin β.r := ⟨t + 1, ht⟩

theorem nextIndex_val_eq_succ : (tz1 β t ht).val = (tz β t ht).val + 1 := rfl

theorem ofFn_fiberOrderIso_merge_eq_pair : List.ofFn (fun j => (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1) = [tz β t ht, tz1 β t ht] := by
  have : Std.Antisymm (α := Fin β.r) (· < ·) := ⟨fun a b h h' => absurd (h.trans h') (lt_irrefl a)⟩
  have : Std.Irrefl (α := Fin β.r) (· < ·) := ⟨lt_irrefl⟩
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.pairwise_ofFn.2 fun j j' h => (fiberOrderIso β _ _).strictMono h
  · exact List.pairwise_pair.2 (Fin.mk_lt_mk.2 (by omega))
  · intro x
    rw [List.mem_ofFn]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨j, rfl⟩
      rcases (mergeAdjacentIndex_eq_iff β.r t ht _).1 (fiberOrderIso β _ _ j).2 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · intro h
      refine ⟨(fiberOrderIso β _ _).symm ⟨x, (mergeAdjacentIndex_eq_iff β.r t ht x).2 ?_⟩, by simp⟩
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem fiberOrderIso_merge_eq_or_eq (j : Fin (Fintype.card {x // mergeAdjacentIndex β.r t ht x = iz β t ht})) :
    (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1 = tz β t ht ∨ (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1 = tz1 β t ht := by
  rcases (mergeAdjacentIndex_eq_iff β.r t ht _).1 (fiberOrderIso β _ _ j).2 with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem fib_ne (i : Fin (β.r - 1)) (hi : i ≠ iz β t ht) (j : Fin (Fintype.card {x // mergeAdjacentIndex β.r t ht x = i})) :
    (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1 ≠ tz β t ht ∧ (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1 ≠ tz1 β t ht := by
  have h := (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).2
  constructor <;> intro e <;> rw [e] at h <;>
    exact hi (h.symm.trans ((mergeAdjacentIndex_eq_iff β.r t ht _).2 (by simp [tz, tz1])))

theorem update_eq_ofFn_comp_swap (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (i : Fin (β.r - 1)) :
    Function.update (fun i => List.ofFn fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1) (iz β t ht)
      [a (tz1 β t ht), a (tz β t ht)] i =
    List.ofFn fun j => (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1 := by
  by_cases hi : i = iz β t ht
  · rw [hi, Function.update_self]
    have e := congrArg (List.map (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht))) (ofFn_fiberOrderIso_merge_eq_pair β t ht)
    rw [List.map_ofFn] at e
    rw [show (List.ofFn fun j => (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1) =
      List.map (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) [tz β t ht, tz1 β t ht] from e]
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · rw [Function.update_of_ne hi]
    congr 1; funext j
    have h := fib_ne β t ht i hi j
    simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne h.1 h.2]

theorem flatten_update_eq_ofFn_comp_swap (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) :
    (List.ofFn fun i => Function.update (fun i => List.ofFn fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1)
      (iz β t ht) [a (tz1 β t ht), a (tz β t ht)] i).flatten =
    List.ofFn (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) := by
  rw [← flat_fib β (mergeAdjacentIndex β.r t ht) (mergeAdjacentIndex_monotone β.r t ht)]
  exact congrArg List.flatten (congrArg List.ofFn (funext (update_eq_ofFn_comp_swap β t ht a)))
end mg

theorem two_list {R : ℕ} (x y : SymmetricPowerDeduction.RI × ℝ) (hxy : x.2 < y.2) (f : Fin R → SymmetricPowerDeduction.RI × ℝ)
    (hA : Antitone fun i => (f i).2) (hm : Multiset.ofList (List.ofFn f) = Multiset.ofList [x, y]) :
    List.ofFn f = [y, x] := by
  have hp : List.Perm (List.ofFn f) [y, x] := (Multiset.coe_eq_coe.1 hm).trans (List.Perm.swap y x [])
  have hs : (List.ofFn f).Pairwise (fun u v => v.2 ≤ u.2) := List.pairwise_ofFn.2 fun i j h => hA h.le
  have hne : x ≠ y := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
  generalize List.ofFn f = l at hp hs ⊢
  match l, hp.length_eq, hp, hs with
  | [p, q], _, hp, hs =>
    have h1 : p ∈ [y, x] := hp.subset (by simp)
    have h2 : q ∈ [y, x] := hp.subset (by simp)
    have h3 : y ∈ [p, q] := hp.symm.subset (by simp)
    have h4 : x ∈ [p, q] := hp.symm.subset (by simp)
    have hqp : q.2 ≤ p.2 := by simpa using hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3 h4
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    all_goals first | rfl | (exfalso; linarith) | (exfalso; simp_all)

end InducedModule.StandardModuleBlocks
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleBlocks
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)

def StandardModuleDatum₂ (k : ℕ) : Type := Σ γ : SymplecticTransfer.Blocks k, (Fin γ.r → SymmetricPowerDeduction.RI × ℝ) × (Fin γ.r → ℕ)

theorem isGK_stdR {n : ℕ} (β : SymplecticTransfer.Blocks n) (a ε) : IsGK (realStandardModule β a ε) := by
  rw [AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span]; exact AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard

theorem receivesQuotient_refl {n : ℕ} {N P : Submodule ℂ (GLFunction n ℝ)} (h : N < P) : HasNonzeroMapToQuotient N P P := by
  obtain ⟨f, hf, hfN⟩ := SetLike.exists_of_lt h
  exact ⟨LinearMap.id, ⟨f, hf, hfN⟩, fun g hg => ⟨hg, fun k hk => by simp [N.zero_mem], fun X => by simp [N.zero_mem]⟩⟩

theorem fam_eq (hI : InductionInStages₂) {n : ℕ} (β : SymplecticTransfer.Blocks n) {q : ℕ} (c : Fin β.r → Fin q) (hc : Monotone c)
    (sc : Function.Surjective c) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (hC : Card β a) :
    InducedFromLeviSubmodule (omO β c hc sc) (tn (β := coarsenBlocks β c hc sc) fun i => realStandardModule (gam β c hc sc i)
      (fun j => a (fiberOrderIso β c i j).1)
      (fun j => ε (fiberOrderIso β c i j).1)) = realStandardModule β a ε := by
  obtain ⟨γ', a', ε', hC', hl, he⟩ := ind_list hI (coarsenBlocks β c hc sc) _ (omO β c hc sc) (gam β c hc sc)
    (fun i j => a (fiberOrderIso β c i j).1)
    (fun i j => ε (fiberOrderIso β c i j).1) (gam_Card β c hc sc a hC)
  rw [he]; exact std_congr _ _ _ _ _ _ hC' hC (hl.trans (flat_fib β c hc fun j => (a j, ε j)))

theorem perm_univ {r : ℕ} (a : Fin r → SymmetricPowerDeduction.RI × ℝ) (σ : Equiv.Perm (Fin r)) :
    Finset.univ.val.map (a ∘ σ) = Finset.univ.val.map a := by
  rw [← Multiset.map_map]
  congr 1
  have := congrArg Finset.val (Finset.map_univ_equiv σ)
  simpa [Finset.map_val] using this

end InducedModule.StandardModuleBlocks
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.StandardModuleBlocks
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)

def Goal (K : ℕ) : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ), Card β a → ExponentGapLtOne a →
  inv a < K → ∀ N < realStandardModule β a ε, IsGK N → HasOrderedRealStandardModule (HasNonzeroMapToQuotient N (realStandardModule β a ε)) (Finset.univ.val.map a)

theorem step (hR : QuotientMapComposition) (hT : T4R) (hI : InductionInStages₂) (hD : IndRed) (K : ℕ) (ih : Goal K) : Goal (K + 1) := by
  intro n β a ε hC hB hK N hN hgk
  by_cases hA : Antitone fun i => (a i).2
  · exact ⟨β, a, ε, hC, hA, rfl, receivesQuotient_refl hN⟩
  obtain ⟨t, ht, hlt⟩ := adj_asc _ hA
  have hlt' : (a (tz β t ht)).2 < (a (tz1 β t ht)).2 := hlt
  have hc := mergeAdjacentIndex_monotone β.r t ht
  have sc := mergeAdjacentIndex_surjective β.r t ht
  have hP := fam_eq hI β (mergeAdjacentIndex β.r t ht) hc sc a ε hC
  obtain ⟨N₀, hN₀, hgk₀, hrec⟩ := hD ℝ n (coarsenBlocks β (mergeAdjacentIndex β.r t ht) hc sc) _ (omO β (mergeAdjacentIndex β.r t ht) hc sc)
    (fun i => realStandardModule (gam β (mergeAdjacentIndex β.r t ht) hc sc i) (fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1)
      (fun j => ε (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1)) (iz β t ht)
    (fun i => isGK_stdR _ _ _) N (lt_of_lt_of_eq hN hP.symm) hgk
  have hb1 := hB _ _ (show tz β t ht < tz1 β t ht from Fin.mk_lt_mk.2 (by omega))
  obtain ⟨γ₂, a₂, ε₂, hC₂, hA₂, hm₂, hr₂⟩ := hT _ (gam β (mergeAdjacentIndex β.r t ht) hc sc (iz β t ht)) _ _
    (((a (tz β t ht)).2 + (a (tz1 β t ht)).2) / 2) (gam_Card β (mergeAdjacentIndex β.r t ht) hc sc a hC _) (fun j => by
      rcases fiberOrderIso_merge_eq_or_eq β t ht j with h | h <;> simp only [h] <;> rw [abs_sub_lt_iff] <;> constructor <;> linarith)
    N₀ hN₀ hgk₀
  have hl₀ : List.ofFn (fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1) = [a (tz β t ht), a (tz1 β t ht)] := by
    have e := congrArg (List.map a) (ofFn_fiberOrderIso_merge_eq_pair β t ht)
    rw [List.map_ofFn] at e; exact e
  have hl₂ : List.ofFn a₂ = [a (tz1 β t ht), a (tz β t ht)] :=
    two_list _ _ hlt' a₂ hA₂ (by rw [← Fin.univ_val_map, ← hm₂, Fin.univ_val_map]; exact congrArg Multiset.ofList hl₀)
  have hQ := hrec (realStandardModule γ₂ a₂ ε₂) (isGK_stdR _ _ _) hr₂
  let F : ∀ i, StandardModuleDatum₂ (Fintype.card ((coarsenBlocks β (mergeAdjacentIndex β.r t ht) hc sc).B i)) := fun i =>
    ⟨gam β (mergeAdjacentIndex β.r t ht) hc sc i, fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1, fun j => ε (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1⟩
  let F' := Function.update F (iz β t ht) ⟨γ₂, a₂, ε₂⟩
  have hCF : ∀ i, Card (F' i).1 (F' i).2.1 := fun i => by
    by_cases hi : i = iz β t ht
    · subst hi
      rw [show F' (iz β t ht) = ⟨γ₂, a₂, ε₂⟩ from Function.update_self _ _ _]; exact hC₂
    · rw [show F' i = F i from Function.update_of_ne hi _ _]; exact gam_Card β (mergeAdjacentIndex β.r t ht) hc sc a hC i
  obtain ⟨γ'', a'', ε'', hC'', hl'', he''⟩ := ind_list hI (coarsenBlocks β (mergeAdjacentIndex β.r t ht) hc sc) _ (omO β (mergeAdjacentIndex β.r t ht) hc sc)
    (fun i => (F' i).1) (fun i => (F' i).2.1) (fun i => (F' i).2.2) hCF
  have hupd : (fun i => realStandardModule (F' i).1 (F' i).2.1 (F' i).2.2) = Function.update
      (fun i => realStandardModule (F i).1 (F i).2.1 (F i).2.2) (iz β t ht) (realStandardModule γ₂ a₂ ε₂) :=
    funext fun i => Function.apply_update (fun i (x : StandardModuleDatum₂ _) => realStandardModule x.1 x.2.1 x.2.2) F (iz β t ht) _ i
  rw [hupd] at he''
  rw [he'', hP] at hQ
  have hla : List.ofFn a'' = List.ofFn (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) := by
    have h1 := congrArg (List.map Prod.fst) hl''
    simp only [List.map_ofFn, List.map_flatten, Function.comp_def] at h1
    rw [h1, ← flatten_update_eq_ofFn_comp_swap β t ht a]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    rw [← hl₂]
    exact Function.apply_update (fun i (x : StandardModuleDatum₂ _) => List.ofFn x.2.1) F (iz β t ht) _ i
  have hsig := List.ofFn_inj'.1 hla
  have hinv : inv a'' = inv (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) :=
    congrArg (fun p : Σ R, Fin R → SymmetricPowerDeduction.RI × ℝ => inv p.2) hsig
  have hbnd : ExponentGapLtOne a'' := (congrArg (fun p : Σ R, Fin R → SymmetricPowerDeduction.RI × ℝ => ExponentGapLtOne p.2) hsig).mpr
    (exponentGapLtOne_comp_swap a _ _ rfl hlt' hB)
  have hmul : Finset.univ.val.map a'' = Finset.univ.val.map a := by
    rw [Fin.univ_val_map, hla, ← Fin.univ_val_map, perm_univ]
  obtain ⟨N', hN', hgk', hcomp⟩ := hR ℝ n (GL (Fin n) ℝ) (MonoidHom.id _) N (realStandardModule β a ε) (realStandardModule γ'' a'' ε'')
    (isGK_stdR _ _ _) (fun φ h => ⟨fun k hk => (hgk φ h).2.2.1 k hk, fun X => (hgk φ h).2.2.2 X⟩) hQ
  have hlt2 := inv_swap a _ _ rfl hlt'
  obtain ⟨β₃, a₃, ε₃, hC₃, hA₃, hm₃, hr₃⟩ := ih n γ'' a'' ε'' hC'' hbnd (by omega) N' hN' hgk'
  exact ⟨β₃, a₃, ε₃, hC₃, hA₃, hmul.symm.trans hm₃, hcomp _ hr₃⟩

theorem goal_all (hR : QuotientMapComposition) (hT : T4R) (hI : InductionInStages₂) (hD : IndRed) (K : ℕ) : Goal K := by
  induction K with
  | zero => intro n β a ε _ _ h; omega
  | succ K ih => exact step hR hT hI hD K ih

end InducedModule.StandardModuleBlocks
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule

theorem asT5 : InducedModule.T5ROfInductionInStages := fun hR hT hI hD n β a ε hC hB N hN hgk =>
  InducedModule.StandardModuleBlocks.goal_all hR hT hI hD (InducedModule.StandardModuleBlocks.inv a + 1) n β a ε hC hB (Nat.lt_succ_self _) N hN hgk

end InducedModule

end
end
section
namespace InducedModule
open AutomorphicRepComparison (InducedModuleAdmissible A2I)
theorem t5R : T5R := asT5 quotientMapComposition_holds t4R induction_in_stages indRed
theorem ind0 : InducedModuleBasicProperties := asI0 grp finC
theorem indSt : IndSt := asSt grp finC placeStructure_holds ind0
theorem gExt : InducedSectionExtension := asEx grp finC ind0
theorem averagingAwayFromPlace₂ : AveragingAwayFromPlace := averagingImplication_holds grp finC ind0
theorem finSp : FinitePlaceSpanning := asFs grp finC placeStructure_holds ind0 gExt averagingAwayFromPlace₂
theorem infSp : InfinitePlaceSpanning := asIs grp finC placeStructure_holds ind0 indSt gExt averagingAwayFromPlace₂
theorem locFin : LocFin := localFiniteImplication_holds finC placeStructure_holds ind0
theorem locQ : FinitePlaceLocalStatements := asLq langF
theorem infA : InducedArchimedeanParameters := infinitePlaceImplication_holds flat principalSeriesFinitelyGenerated_holds induction_in_stages infSp
theorem l2I : AutomorphicRepComparison.L2I := (asEnd ind0 indSt finSp locFin locQ).1.1
theorem lSup : ConstituentCuspidalSupport := (asEnd ind0 indSt finSp locFin locQ).1.2
theorem l4A (h : InducedModuleAdmissible) : L4A := asAny finC placeStructure_holds ind0 indSt h (invariantFormImplication_holds grp finC placeStructure_holds ind0 indSt tensorPeterssonFormExists_holds) infA quotientMapComposition_holds t4R t5C
end InducedModule
end
