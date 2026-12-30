import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Powers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeFamily
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Level
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Limit
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Fourier

noncomputable section

namespace PadicSections
namespace G

open HE

theorem partners_oneClass_of_proL_degree_zero (hRt : C3Roots) (hMo : C3Mono) (hBar : GeometricPartInEveryLevelGroup) (hComp : AbsoluteGaloisCompact) (hF : ConstantDegreeExists) (hU : ConstantDegreeUnique) (hDE : C3DegEq) (hC1 : CyclicClassLocallyConstant)
    (hR1 : RootC1) {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l)
    {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) {D : HE.Datum K} (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → Cl K}
    {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) {m : ℕ} {t : D.Om}
    (ht : t ∈ D.Omm m) (htc : t ∉ HE.algebraicConstants p D) {e1 : D.Om → RatFuncZModClosure p} (he1 : HE.IsConstantFieldEmbedding p D e1)
    {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)} (hB : CoBasic p l D io ch t m e1 MD)
    {m' b : ℕ} (hm : m ≤ m') {g : GK K} (hg : g ∈ GLa l D m' b)
    (hLev : CoLev p l D io ch t m e1 MD) (hC2 : InducedCharacterClause p l D io ch t m e1 MD)
    (hpg : IsProLElement l g) (hbar : g ∈ barPart (K := K) p (GLa l D m' b))
    (x x' : LevelConstantsFixingSubgroup p l D e1 m' b) (hx : (g, (x : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b)
    (hx' : (g, (x' : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b) : IsConj x x' := by
  have := charP_of_algebra_field p ka K
  have := hComp (RatFunc (ZMod p))
  refine conjugateProLAcrossLevels_holds fourierConjugateOfInducedCharacters_holds conjugateOfFiniteQuotients_holds (RatFuncZModGaloisGroup p) (fun b => LevelConstantsFixingSubgroup p l D e1 m' b) b
    (isClosed_partnerLevelGroup p l D e1 m' b) x x' ?_
  intro M _ hMop
  obtain ⟨k, hk⟩ := exists_partner_mk_pow_prime_pow_eq_one hC1 hR1 hl hpl hK hR hKo ht htc he1 hB hm l hg hpg x hx M hMop
  obtain ⟨b0, hb0⟩ := hRt l hl K D hR.2.1 k
  have hbb' : b ≤ max (max b b0) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb0' : b0 ≤ max (max b b0) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb1 : 1 ≤ max (max b b0) 1 := le_max_right _ _
  have hle : LevelConstantsFixingSubgroup p l D e1 m' (max (max b b0) 1) ≤ LevelConstantsFixingSubgroup p l D e1 m' b := hMo p l K D e1 m' _ _ hbb'
  have hg' := hBar p l hl hpl K D m' b (max (max b b0) 1) g hbar
  obtain ⟨_, hiff⟩ := hLev.1 m' b m' (max (max b b0) 1) hm le_rfl hbb'
  obtain ⟨c, hc, y, hy, hxy⟩ := (hiff g hg'.1 x).mp hx
  obtain ⟨c', hc', y', hy', hxy'⟩ := (hiff g hg'.1 x').mp hx'
  have hyU := levelPartnersInLevelGroup_holds p l K D e1 t m' _ g y hy
  have hyU' := levelPartnersInLevelGroup_holds p l K D e1 t m' _ g y' hy'
  refine ⟨max (max b b0) 1, hle, ⟨y, hyU⟩, ⟨y', hyU'⟩, ?_, ?_, ?_⟩
  · refine isConj_iff.mpr ⟨(⟨c, hc⟩ : LevelConstantsFixingSubgroup p l D e1 m' b)⁻¹, ?_⟩
    apply Subtype.ext
    simp [hxy, mul_assoc]
  · refine isConj_iff.mpr ⟨(⟨c', hc'⟩ : LevelConstantsFixingSubgroup p l D e1 m' b)⁻¹, ?_⟩
    apply Subtype.ext
    simp [hxy', mul_assoc]
  · intro ψ
    have hopen : IsOpen ((M.comap (Subgroup.inclusion hle)) :
        Set (LevelConstantsFixingSubgroup p l D e1 m' (max (max b b0) 1))) :=
      hMop.preimage (Continuous.subtype_mk continuous_subtype_val (fun z => hle z.2))
    have hy1 : (QuotientGroup.mk (⟨y, hyU⟩ : LevelConstantsFixingSubgroup p l D e1 m' (max (max b b0) 1)) :
        LevelConstantsFixingSubgroup p l D e1 m' (max (max b b0) 1) ⧸ M.comap (Subgroup.inclusion hle)) ^ (l ^ k) = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_comap, map_pow]
      have hinc : Subgroup.inclusion hle ⟨y, hyU⟩ =
          (⟨c, hc⟩ : LevelConstantsFixingSubgroup p l D e1 m' b)⁻¹ * x * ((⟨c, hc⟩ : LevelConstantsFixingSubgroup p l D e1 m' b)⁻¹)⁻¹ :=
        Subtype.ext (by simp [hxy, mul_assoc])
      rw [hinc, conj_pow]
      have hxM : x ^ (l ^ k) ∈ M := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hk
      exact ‹M.Normal›.conj_mem _ hxM _
    refine hC2 m' (max (max b b0) 1) hm hb1 g hg'.1 hpg hg' y hy y' hy' hyU hyU'
      (M.comap (Subgroup.inclusion hle)) hopen ψ ?_
    intro z
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp z.2
    have hz0 : (z : LevelConstantsFixingSubgroup p l D e1 m' (max (max b b0) 1) ⧸ M.comap (Subgroup.inclusion hle)) ^ (l ^ k) = 1 := by
      rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy1, one_zpow]
    have hz : z ^ (l ^ k) = 1 := Subtype.ext (by simpa using hz0)
    obtain ⟨q, hq⟩ := hb0 _ hb0'
    rw [hq, pow_mul, ← map_pow, hz, map_one, one_pow]

end G
end PadicSections

end
