import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Powers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeFamily
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Degree
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Limit

noncomputable section

namespace PadicSections
namespace G

open HE

theorem partners_oneClass_of_proR (hComp : AbsoluteGaloisCompact) (hF : ConstantDegreeExists) (hU : ConstantDegreeUnique) (hDE : C3DegEq) (hC1 : CyclicClassLocallyConstant)
    (hR1 : RootC1) {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l)
    {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) {D : HE.Datum K} (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → Cl K}
    {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) {m : ℕ} {t : D.Om}
    (ht : t ∈ D.Omm m) (htc : t ∉ HE.algebraicConstants p D) {e1 : D.Om → RatFuncZModClosure p} (he1 : HE.IsConstantFieldEmbedding p D e1)
    {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)} (hB : CoBasic p l D io ch t m e1 MD)
    {m' b : ℕ} (hm : m ≤ m') {g : GK K} (hg : g ∈ GLa l D m' b)
    (r v : ℕ) (hr : r.Prime) (hpr : IsProLElement r g)
    (hv : ∀ a : ProfiniteInteger, CDegIs p g a → ∀ (j : ℕ) (n : ℕ+), (n : ℕ) = r ^ (j + v + 1) →
      ((r ^ j : ℕ) : ZMod n) * ProfiniteInteger.res a n ≠ 0)
    (x x' : LevelConstantsFixingSubgroup p l D e1 m' b) (hx : (g, (x : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b)
    (hx' : (g, (x' : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b) : IsConj x x' := by
  have := charP_of_algebra_field p ka K
  have := compactSpace_partnerLevelGroup hComp p l D e1 m' b
  obtain ⟨degA, hdA, hMA⟩ := hF p (RatFunc (ZMod p))
  obtain ⟨degK, hdK, _⟩ := hF p K
  have hxa : ∀ y : LevelConstantsFixingSubgroup p l D e1 m' b, (g, (y : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b →
      degA (y : RatFuncZModGaloisGroup p) = degK g := fun y hy =>
    hU p _ _ _ _ (hdA y) (hDE p l K D e1 t m' b g y hy (degK g) (hdK g))
  let dg : ∀ n : ℕ, LevelConstantsFixingSubgroup p l D e1 m' b →* Multiplicative (ZMod n) :=
    fun n => (degreeHomFamily degA hMA n).comp (LevelConstantsFixingSubgroup p l D e1 m' b).subtype
  have hker : ∀ n, IsOpen ((dg n).ker : Set (LevelConstantsFixingSubgroup p l D e1 m' b)) := by
    intro n
    have : ((dg n).ker : Set (LevelConstantsFixingSubgroup p l D e1 m' b)) =
        Subtype.val ⁻¹' ((degreeHomFamily degA hMA n).ker : Set (RatFuncZModGaloisGroup p)) := by
      ext y; simp [dg, MonoidHom.mem_ker]
    rw [this]; exact (isOpen_ker_degreeHomFamily degA hMA n).preimage continuous_subtype_val
  refine conjugateOfProRBoundedDegree_holds conjugateOfFiniteQuotients_holds (LevelConstantsFixingSubgroup p l D e1 m' b) r v hr dg hker x x' ?_ ?_ ?_ ?_
  · intro N _ hN
    exact exists_partner_mk_pow_prime_pow_eq_one hC1 hR1 hl hpl hK hR hKo ht htc he1 hB hm r hg hpr x hx N hN
  · intro n
    cases n with
    | zero => rfl
    | succ k =>
      show Multiplicative.ofAdd ((degA (x : RatFuncZModGaloisGroup p)).1 k.succPNat) =
        Multiplicative.ofAdd ((degA (x' : RatFuncZModGaloisGroup p)).1 k.succPNat)
      rw [hxa x hx, hxa x' hx']
  · intro j
    have hn : 0 < r ^ (j + v + 1) := pow_pos hr.pos _
    have h1 : Multiplicative.toAdd (dg (r ^ (j + v + 1)) x) = (degK g).1 ⟨_, hn⟩ := by
      show Multiplicative.toAdd (degreeHomFamily degA hMA _ (x : RatFuncZModGaloisGroup p)) = _
      rw [toAdd_degreeHomFamily degA hMA _ _ hn, hxa x hx]
    have h2 := hv (degK g) (hdK g) j ⟨_, hn⟩ rfl
    rw [h1]
    intro hc; apply h2
    exact (nsmul_eq_mul (r ^ j) _).symm.trans hc
  · intro N _ hN
    obtain ⟨N', _, hloc⟩ := hC1 hR1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm N hN
    exact hloc g g x x' hg (by rw [inv_mul_cancel]; exact one_mem _) hx hx'

theorem partners_oneClass_of_pos_degree (hNat : ConjugateOfPositiveDegree) (hComp : AbsoluteGaloisCompact) (hF : ConstantDegreeExists) (hU : ConstantDegreeUnique) (hDE : C3DegEq) (hC1 : CyclicClassLocallyConstant)
    (hR1 : RootC1) {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l)
    {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) {D : HE.Datum K} (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → Cl K}
    {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) {m : ℕ} {t : D.Om}
    (ht : t ∈ D.Omm m) (htc : t ∉ HE.algebraicConstants p D) {e1 : D.Om → RatFuncZModClosure p} (he1 : HE.IsConstantFieldEmbedding p D e1)
    {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)} (hB : CoBasic p l D io ch t m e1 MD)
    {m' b : ℕ} (hm : m ≤ m') {g : GK K} (hg : g ∈ GLa l D m' b)
    (d : ℕ) (hd : 0 < d) (hgd : CDegIs p g (ProfiniteInteger.ofNat d))
    (x x' : LevelConstantsFixingSubgroup p l D e1 m' b) (hx : (g, (x : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b)
    (hx' : (g, (x' : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b) : IsConj x x' := by
  have := charP_of_algebra_field p ka K
  have := compactSpace_partnerLevelGroup hComp p l D e1 m' b
  obtain ⟨degA, hdA, hMA⟩ := hF p (RatFunc (ZMod p))
  have hxa : ∀ y : LevelConstantsFixingSubgroup p l D e1 m' b, (g, (y : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b →
      degA (y : RatFuncZModGaloisGroup p) = ProfiniteInteger.ofNat d := fun y hy =>
    hU p _ _ _ _ (hdA y) (hDE p l K D e1 t m' b g y hy _ hgd)
  let dg : ∀ n : ℕ, LevelConstantsFixingSubgroup p l D e1 m' b →* Multiplicative (ZMod n) :=
    fun n => (degreeHomFamily degA hMA n).comp (LevelConstantsFixingSubgroup p l D e1 m' b).subtype
  have hker : ∀ n, IsOpen ((dg n).ker : Set (LevelConstantsFixingSubgroup p l D e1 m' b)) := by
    intro n
    have : ((dg n).ker : Set (LevelConstantsFixingSubgroup p l D e1 m' b)) =
        Subtype.val ⁻¹' ((degreeHomFamily degA hMA n).ker : Set (RatFuncZModGaloisGroup p)) := by
      ext y; simp [dg, MonoidHom.mem_ker]
    rw [this]; exact (isOpen_ker_degreeHomFamily degA hMA n).preimage continuous_subtype_val
  have hval : ∀ y : LevelConstantsFixingSubgroup p l D e1 m' b, (g, (y : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b →
      ∀ n, 0 < n → Multiplicative.toAdd (dg n y) = d := by
    intro y hy n hn
    show Multiplicative.toAdd (degreeHomFamily degA hMA n (y : RatFuncZModGaloisGroup p)) = _
    rw [toAdd_degreeHomFamily degA hMA _ _ hn, hxa y hy]
    rfl
  refine hNat conjugateOfFiniteQuotients_holds (LevelConstantsFixingSubgroup p l D e1 m' b) dg hker x x' d hd (hval x hx) (hval x' hx') ?_
  intro N _ hN
  obtain ⟨N', _, hloc⟩ := hC1 hR1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm N hN
  exact hloc g g x x' hg (by rw [inv_mul_cancel]; exact one_mem _) hx hx'

end G
end PadicSections

end
