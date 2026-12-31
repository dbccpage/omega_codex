import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedElements.EmbeddingExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedElements.FixingCompositum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.PrincipalGenerator
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.BaseField
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Separability

noncomputable section

open Classical

namespace PadicSections.G.PowerSubfieldChain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def iterateFrobeniusPreimage (F : IntermediateField K Ω) (p J : ℕ) [ExpChar Ω p] : IntermediateField K Ω :=
  (F.toSubfield.comap (iterateFrobenius Ω p J)).toIntermediateField (fun c => by
    show (iterateFrobenius Ω p J) (algebraMap K Ω c) ∈ F
    rw [iterateFrobenius_def]
    exact pow_mem (F.algebraMap_mem c) _)

theorem mem_iterateFrobeniusPreimage (F : IntermediateField K Ω) (p J : ℕ) [ExpChar Ω p] (x : Ω) :
    x ∈ iterateFrobeniusPreimage F p J ↔ x ^ p ^ J ∈ F := by
  show (iterateFrobenius Ω p J) x ∈ F ↔ _
  rw [iterateFrobenius_def]

def iterateFrobeniusImage (F : IntermediateField K Ω) (p r : ℕ) [ExpChar Ω p]
    (hK : ∀ c : K, ∃ d ∈ F, d ^ p ^ r = algebraMap K Ω c) : IntermediateField K Ω :=
  (F.toSubfield.map (iterateFrobenius Ω p r)).toIntermediateField (fun c => by
    obtain ⟨d, hd, e⟩ := hK c
    exact ⟨d, hd, by rw [iterateFrobenius_def]; exact e⟩)

theorem mem_iterateFrobeniusImage (F : IntermediateField K Ω) (p r : ℕ) [ExpChar Ω p]
    (hK : ∀ c : K, ∃ d ∈ F, d ^ p ^ r = algebraMap K Ω c) (x : Ω) :
    x ∈ iterateFrobeniusImage F p r hK ↔ ∃ d ∈ F, d ^ p ^ r = x := by
  show x ∈ F.toSubfield.map (iterateFrobenius Ω p r) ↔ _
  simp only [Subfield.mem_map, iterateFrobenius_def]
  rfl

variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]

theorem fieldOfDefinition_nsmul_le₂ {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X : T.M) (n : ℕ) :
    T.fl (n • X) ≤ T.fl X := by
  induction n with
  | zero =>
    rw [zero_smul, hT.o5c _ T.Λ.zero_mem]; exact bot_le
  | succ n ih =>
    rw [succ_nsmul]
    exact (PadicSections.G.FieldOfSumSeparable.fieldOfDefinition_add_le_sup hT _ _).trans (sup_le ih le_rfl)

theorem chain [ExpChar Ω p] {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (J : ℕ) :
    ∀ (L : IntermediateField K Ω) (X : T.M), (∀ α ∈ T.fl X, α ^ p ^ J ∈ L) →
      ∃ e : ℕ, T.fl (p ^ e • X) ≤ L := by
  induction J with
  | zero =>
    intro L X hX
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul]
    intro α hα
    simpa using hX α hα
  | succ J ih =>
    intro L X hX
    obtain ⟨e, he⟩ := ih (iterateFrobeniusPreimage L p 1) X (fun α hα => by
      rw [mem_iterateFrobeniusPreimage, pow_one, ← pow_mul, ← pow_succ]; exact hX α hα)
    obtain ⟨e', he'⟩ := hT.o5g (p ^ e • X) L (fun β hβ => by
      have := (mem_iterateFrobeniusPreimage L p 1 β).mp (he hβ); rwa [pow_one] at this)
    refine ⟨e' + e, ?_⟩
    rw [pow_add, mul_smul]
    exact he'

theorem exists_pow_mem_of_mem_fieldOfDefinition (hPs : ThetaFunctionFourthStatement) (hS0b : S0b) (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (a : T.M) : ∃ J : ℕ, ∀ z ∈ T.fl a, z ^ p ^ J ∈ SectionRatioField₂ (k0 K k Ω) T a := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hUm).1
  obtain ⟨L', hCl, hFx⟩ := hT.o5h a
  have hQa : SectionRatioField₂ (k0 K k Ω) T a ≤ L' := qa_le_of_fx p K k Ω hp hUm h T hT hCl hFx
  have hfl : T.fl a ≤ L' :=
    PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T L' ((Products₂.c0 p K k Ω hp hUm).2.1 L' hCl).2 hT.o5f hFx
  have hk0Q : k0 K k Ω ≤ SectionRatioField₂ (k0 K k Ω) T a := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hrad : ∀ z ∈ T.fl a, ∃ e : ℕ, z ^ p ^ e ∈ SectionRatioField₂ (k0 K k Ω) T a := fun z hz =>
    fixedElementHasPowerInField_holds p K k Ω hp hUm _ L' z hk0Q hQa (hfl hz) hCl.2 (fun σ hσ =>
      fixes_sup_fieldOfDefinition hPs hS0b hp hUm hk0 hT a σ hσ z ((le_sup_right : T.fl a ≤ k0 K k Ω ⊔ T.fl a) hz))
  have : CharP K p := hUm.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hS⟩ := hT.o5a a
  let e : Ω → ℕ := fun s => if hs : s ∈ T.fl a then Classical.choose (hrad s hs) else 0
  refine ⟨S.sup e, ?_⟩
  have hle : T.fl a ≤ iterateFrobeniusPreimage (SectionRatioField₂ (k0 K k Ω) T a) p (S.sup e) := by
    rw [← hS, IntermediateField.adjoin_le_iff]
    intro s hs
    have hsf : s ∈ T.fl a := by rw [← hS]; exact IntermediateField.subset_adjoin K _ hs
    have h1 : s ^ p ^ e s ∈ SectionRatioField₂ (k0 K k Ω) T a := by
      simp only [e, dif_pos hsf]; exact Classical.choose_spec (hrad s hsf)
    rw [SetLike.mem_coe, mem_iterateFrobeniusPreimage]
    have hle' : e s ≤ S.sup e := Finset.le_sup hs
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle'
    rw [hd, pow_add, pow_mul]
    exact pow_mem h1 _
  exact fun z hz => (mem_iterateFrobeniusPreimage _ p _ z).mp (hle hz)

end PadicSections.G.PowerSubfieldChain
