import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

theorem isProfinitePow_ofNat {G : Type} [Group G] [TopologicalSpace G] (x : G) (k : ℕ) :
    IsProfinitePow x (ProfiniteInteger.ofNat k) (x ^ k) := by
  intro N _ hN
  exact ⟨k, rfl, by simp⟩

theorem one_one_mem_level_partners {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}
    {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} {t : D.Om} {m : ℕ}
    {e1 : D.Om → RatFuncZModClosure p} {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)}
    (hB : CoBasic p l D io ch t m e1 MD) {m' b : ℕ} (hm : m ≤ m') :
    ((1 : GK K), (1 : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b := by
  obtain ⟨_, hon, _, _, hpw⟩ := hB m' b hm
  obtain ⟨y, hy⟩ := hon 1 (one_mem _)
  have h := hpw 1 y (1 ^ 0) (y ^ 0) (ProfiniteInteger.ofNat 0) hy (isProfinitePow_ofNat _ _) (isProfinitePow_ofNat _ _)
  simpa using h

theorem pow_mem_partnerPairLimitSetOfLevel {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}
    {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} {t : D.Om} {m : ℕ}
    {e1 : D.Om → RatFuncZModClosure p} {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)}
    (hB : CoBasic p l D io ch t m e1 MD) {m' b : ℕ} (hm : m ≤ m') {g : GK K} {x : RatFuncZModGaloisGroup p}
    (h : (g, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b) (k : ℕ) :
    (g ^ k, x ^ k) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b := by
  obtain ⟨_, _, _, _, hpw⟩ := hB m' b hm
  exact hpw g x _ _ (ProfiniteInteger.ofNat k) h (isProfinitePow_ofNat _ _) (isProfinitePow_ofNat _ _)


theorem exists_partner_mk_pow_prime_pow_eq_one (hC1 : CyclicClassLocallyConstant) (hR1 : RootC1) {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l)
    {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) {D : HE.Datum K} (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → Cl K}
    {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) {m : ℕ} {t : D.Om}
    (ht : t ∈ D.Omm m) (htc : t ∉ HE.algebraicConstants p D) {e1 : D.Om → RatFuncZModClosure p} (he1 : HE.IsConstantFieldEmbedding p D e1)
    {MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p)} (hB : CoBasic p l D io ch t m e1 MD)
    {m' b : ℕ} (hm : m ≤ m') (r : ℕ) {g : GK K} (hg : g ∈ GLa l D m' b) (hpr : IsProLElement r g)
    (x : LevelConstantsFixingSubgroup p l D e1 m' b) (hx : (g, (x : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b)
    (M : Subgroup (LevelConstantsFixingSubgroup p l D e1 m' b)) [M.Normal] (hMo : IsOpen (M : Set (LevelConstantsFixingSubgroup p l D e1 m' b))) :
    ∃ a : ℕ, (QuotientGroup.mk x : LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) ^ (r ^ a) = 1 := by
  obtain ⟨N, hN, hloc⟩ := hC1 hR1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm M hMo
  obtain ⟨a, ha⟩ := hpr N hN.2.1
  refine ⟨a, ?_⟩
  have h1 := one_one_mem_level_partners (p := p) (l := l) (b := b) hB hm
  have h2 := pow_mem_partnerPairLimitSetOfLevel hB hm hx (r ^ a)
  obtain ⟨c, hc⟩ := hloc (g ^ (r ^ a)) 1 (x ^ (r ^ a)) 1 (pow_mem hg _)
    (by simpa using N.inv_mem ha) (by simpa using h2) (by simpa using h1)
  have hmem : c * QuotientGroup.mk (x ^ (r ^ a)) * c⁻¹ ∈
      Subgroup.zpowers (QuotientGroup.mk (1 : LevelConstantsFixingSubgroup p l D e1 m' b) : LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) := by
    rw [← hc]; exact Subgroup.mem_zpowers _
  simp only [QuotientGroup.mk_one, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hmem
  have : QuotientGroup.mk (x ^ (r ^ a)) = (1 : LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) := by
    have := congrArg (fun z => c⁻¹ * z * c) hmem
    simpa [mul_assoc] using this
  simpa [QuotientGroup.mk_pow] using this

end G
end PadicSections

end
