import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.ConstantOnCosets

noncomputable section

namespace PadicSections
namespace G

def RootsFieldMapsOntoRootsOfUnity : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (K : Type) [Field K] (D : HE.Datum K) [CharP D.Om p], ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ b : ℕ,
  ∀ y : HE.RatFuncZModClosure p, y ^ (HE.Qb l D b - 1) = 1 → ∃ z ∈ HE.rootsField D.Om l b, e1 z = y

def KummerQuotientIsRootOfUnity : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p) (m b : ℕ),
  ∀ x ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b, ∀ P Q : Polynomial D.Om,
    (∀ n, P.coeff n ∈ HE.LevelConstants p l D m b ∧ Q.coeff n ∈ HE.LevelConstants p l D m b) →
    ∀ w : HE.RatFuncZModClosure p, w ≠ 0 →
    w ^ (HE.Qb l D b - 1) = (HE.cMapE1 p D e1 P).eval (HE.cX p) / (HE.cMapE1 p D e1 Q).eval (HE.cX p) →
    (x w / w) ^ (HE.Qb l D b - 1) = 1

def LevelCorrespondenceInProduct : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p) (t : D.Om)
    (m b : ℕ), ∀ g x, (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m b → g ∈ HE.GLa l D m b ∧ x ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b

def PartnerPairsApproximate : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p) (t : D.Om)
    (m b : ℕ), ∀ g x, (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m b → ∀ N : Subgroup (HE.GK K),
    IsOpen (N : Set (HE.GK K)) → ∀ w : HE.RatFuncZModClosure p, ∀ S : Set (ValuationSubring K), S.Finite →
    ∃ (g' : HE.GK K) (x' : HE.RatFuncZModGaloisGroup p) (u : ValuationSubring (HE.Cl K)) (n : ℕ),
      g' ∈ HE.GLa l D m b ∧ x' ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b ∧ u ∈ D.PL ∧ HE.below u ∉ S ∧
      HE.CPartner p D e1 t (HE.LevelConstants p l D m b) g' u n x' ∧ g⁻¹ * g' ∈ N ∧ x' w = x w

def KummerIdentityAtPartnerPairs : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ (t : D.Om) (m b : ℕ), t ∈ D.Omm m → 1 ≤ b →
    ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ HE.LevelConstants p l D m b ∧ Q.coeff n ∈ HE.LevelConstants p l D m b) →
      P.eval t ≠ 0 → Q.eval t ≠ 0 →
    HE.AA D fun u => ∀ (g' : HE.GK K) (n : ℕ) (x' : HE.RatFuncZModGaloisGroup p), g' ∈ HE.GLa l D m b →
      x' ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b → HE.CPartner p D e1 t (HE.LevelConstants p l D m b) g' u n x' →
      ∀ w : HE.RatFuncZModClosure p, w ≠ 0 →
      w ^ (HE.Qb l D b - 1) = (HE.cMapE1 p D e1 P).eval (HE.cX p) / (HE.cMapE1 p D e1 Q).eval (HE.cX p) →
      ∀ z ∈ HE.rootsField D.Om l b, e1 z = x' w / w → ch m b (P.eval t / Q.eval t) g' = io z

theorem mem_Omm_and_eval_div_eval_mem_Lf {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (hO : HE.OmAx l D) {t : D.Om}
    {m m' b : ℕ} (ht : t ∈ D.Omm m) (hm : m ≤ m') {P Q : Polynomial D.Om}
    (hPQ : ∀ n, P.coeff n ∈ HE.LevelConstants p l D m' b ∧ Q.coeff n ∈ HE.LevelConstants p l D m' b) :
    t ∈ D.Omm m' ∧ P.eval t / Q.eval t ∈ HE.LevelCompositumField l D m' b := by
  have ht' : t ∈ D.Omm m' := hO.2.1 hm ht
  refine ⟨ht', ?_⟩
  have htL : t ∈ HE.LevelCompositumField l D m' b := (le_sup_left : D.Omm m' ≤ HE.LevelCompositumField l D m' b) ht'
  have hev : ∀ R : Polynomial D.Om, (∀ n, R.coeff n ∈ HE.LevelCompositumField l D m' b) → R.eval t ∈ HE.LevelCompositumField l D m' b := by
    intro R hR
    rw [Polynomial.eval_eq_sum_range]
    exact Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ (hR n) (Subfield.pow_mem _ htL n)
  exact Subfield.div_mem _ (hev P fun n => (hPQ n).1.1) (hev Q fun n => (hPQ n).2.1)

theorem kummerCharacterIdentity_of_steps (hA1 : RootsFieldMapsOntoRootsOfUnity) (hA2 : KummerQuotientIsRootOfUnity) (hB1 : LevelCorrespondenceInProduct) (hB2 : PartnerPairsApproximate)
    (hC : KummerIdentityAtPartnerPairs) : KummerCharacterIdentity := by
  intro _ _ p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht _ e1 he1 MD
  intro m' b hm hb g x hgx P Q hPQ hP hQ w hw hwe
  obtain ⟨hg, hx⟩ := hB1 p l K D e1 t m' b g x hgx
  have hroot := hA2 p l K D e1 m' b x hx P Q hPQ w hw hwe
  haveI : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := HE.charP_of_evaluation (Fact.out : p.Prime) hR.1 hR.2.2.1
  obtain ⟨z, hzF, hz⟩ := hA1 p l hl hpl K D e1 he1 b (x w / w) hroot
  refine ⟨z, HE.rootsField_mem_constants p D l (Fact.out : p.Prime) hl hpl b z hzF, hz, ?_⟩
  obtain ⟨ht', hbeL⟩ := mem_Omm_and_eval_div_eval_mem_Lf p l D hR.2.1 ht hm hPQ
  have hbe0 : P.eval t / Q.eval t ≠ 0 := div_ne_zero hP hQ
  have hchF := hKo.2.1 m' b hb _ hbeL hbe0
  obtain ⟨N, hNo, hN1⟩ := hchF.2.1
  obtain ⟨S, hS, hSu⟩ := hC p l hl hpl ka K hK D hR io ch hKo e1 he1 t m' b ht' hb P Q hPQ hP hQ
  obtain ⟨g', x', u, n, hg', hx', hu, hbu, hpart, hgg, hxx⟩ :=
    hB2 p l K D e1 t m' b g x hgx N hNo.2.1 w S hS
  have h1 := hSu u hu hbu g' n x' hg' hx' hpart w hw hwe z hzF (by rw [hz, hxx])
  have h2 := HE.eq_of_inv_mul_mem_of_multiplicative hNo.1 hchF.1 hN1 hg hgg
  rw [← h2]; exact h1

end G
end PadicSections

end
