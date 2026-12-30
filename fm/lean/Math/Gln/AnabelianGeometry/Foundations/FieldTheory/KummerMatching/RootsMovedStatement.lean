import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.StabiliserIntersection

noncomputable section

namespace PadicSections
namespace G

def GeometricElementsMoveRoots : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D →
    ∀ (m : ℕ) (y : HE.Cl K), y ∉ HE.kSet (K := K) p → GeometricElementsFix p l D y m →
    ∀ m', m ≤ m' → ∀ U : Set (HE.GK K), IsOpen U → (1 : HE.GK K) ∈ U →
      ∃ g ∈ U, IsGeometricOfLevel p l D m' g ∧ ∃ (c : ℕ) (w : HE.Cl K), w ^ (l ^ c) = y ∧ g w ≠ w

namespace RootsMovedStatement

open HE Polynomial

theorem factE {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {K : Type} [Field K]
    (D : Datum K) [CharP D.Om p] (hR : DensityEvaluationRootConditions p l D) {io : D.Om → Cl K}
    {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : EmbeddingWithCharacters p l D io ch) {m : ℕ} {t : D.Om}
    (htm : t ∈ D.Omm m) (htk : t ∉ algebraicConstants p D) {y : Cl K} (hF : GeometricElementsFix p l D y m) {m' : ℕ}
    (hm : m ≤ m') {g : GK K} (hgD : IsGeometricOfLevel p l D m' g) {si si' : Cl K → Cl K}
    (hA : IsInverseConstantAutPair (K := K) p si si') (hE : KummerCharacterIdentityAt p l D io ch t y si si' m' g) {b : ℕ} (hb : 1 ≤ b)
    (hy0 : y ≠ 0) {r w : Cl K} (hw : w ^ ((Qb l D b - 1) / l ^ b) = r) (hr : r ^ (l ^ b) = y) :
    si (g r / r) = ch m b t g ^ ((Qb l D b - 1) / l ^ b) := by
  have hN := prime_pow_dvd_Qb_sub_one p l D Fact.out hl hpl hR.2.1 b hb
  set N := Qb l D b - 1 with hNd
  have hNd' : N = (N / l ^ b) * l ^ b := (Nat.div_mul_cancel hN.2).symm
  have hwN : w ^ N = y := by rw [hNd', pow_mul, hw, hr]
  have hgy : g y = y := hF m' hm g hgD
  have hj1 : (si' ∘ io) 1 = 1 := by
    simp only [Function.comp_apply, hKo.1.2.2.1, ConstantAutomorphismPowers.si'_one hA]
  have h0O : (0 : D.Om) ∈ algebraicConstants p D :=
    ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  have h1O : (1 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, one_pow _⟩
  have htm' : t ∈ D.Omm m' := hR.2.1.2.1 hm htm
  have hgb := ConstantAutomorphismPowers.mem_GLa_of_isGeometricOfLevel D hl hpl hgD b hb
  have key := hE X 1
    (fun n ↦ ⟨by rw [coeff_X]; split_ifs <;> assumption,
      by rw [coeff_one]; split_ifs <;> assumption⟩)
    (fun n ↦ ⟨by rw [coeff_X]; split_ifs <;> first | exact one_mem _ | exact zero_mem _,
      by rw [coeff_one]; split_ifs <;> first | exact one_mem _ | exact zero_mem _⟩)
    X_ne_zero one_ne_zero (by rw [eval_X, eval_one, div_one]; exact htm') b hb hgb w
    (by rw [ClosedStabiliserIntersection.mapJ_eval_X D _ hj1, ClosedStabiliserIntersection.mapJ_eval_one D _ hj1, div_one]; exact hwN)
  rw [eval_X, eval_one, div_one] at key
  have ht0 : t ≠ 0 := fun h ↦ htk (h ▸ h0O)
  have htL : t ∈ LevelCompositumField l D m b := (le_sup_left : D.Omm m ≤ D.Omm m ⊔ rootsField D.Om l b) htm
  have hlev := hKo.2.2.2.2.1 m b m' b hb hm le_rfl t htL ht0 g hgb
  rw [Nat.div_self hN.1, pow_one] at hlev
  have hq : (g w / w) ^ N = 1 := by rw [div_pow, ← map_pow, hwN, hgy, div_self hy0]
  have hk := ClosedStabiliserIntersection.rootQ_kSet D hl hpl b hb hN.1 _ hq
  rw [← hlev, key, ← ConstantAutomorphismPowers.autK_pow hA hk, div_pow, ← map_pow, hw]

end RootsMovedStatement

theorem outerAutomorphismOffClosedSubgroup_of (hT : RootsOfUnityAgreementExtends) (hI : GeometricElementsMoveRoots) : OuterAutomorphismOffClosedSubgroup := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk y hy hF hP
  have hp : p.Prime := Fact.out
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP D.Om p := HE.charP_of_evaluation (p := p) hp hR.1 hR.2.2.1
  have h0k : (0 : HE.Cl K) ∈ HE.kSet (K := K) p :=
    ⟨1, le_rfl, zero_pow (pow_ne_zero _ hp.ne_zero)⟩
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ h0k)
  have h0O : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, zero_pow (pow_ne_zero _ hp.ne_zero)⟩
  have ht0 : t ≠ 0 := fun h ↦ htk (h ▸ h0O)
  have htL : ∀ b, t ∈ HE.LevelCompositumField l D m b := fun b ↦
    (le_sup_left : D.Omm m ≤ D.Omm m ⊔ HE.rootsField D.Om l b) htm
  obtain ⟨r, hr0, hr⟩ := ConstantAutomorphismPowers.roots_seq l hl.pos y
  have hrc : ∀ c, r c ^ (l ^ c) = y := fun c ↦ by
    have := ConstantAutomorphismPowers.roots_seq_pow r hr 0 c
    rwa [Nat.zero_add, hr0] at this
  have hrn : ∀ c, r c ≠ 0 := fun c h ↦ hy0 (by rw [← hrc c, h, zero_pow (pow_pos hl.pos c).ne'])
  have hwex : ∀ b, 1 ≤ b → ∃ w : HE.Cl K, w ^ ((HE.Qb l D b - 1) / l ^ b) = r b := by
    intro b hb
    have hN := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hR.2.1 b hb
    exact IsAlgClosed.exists_pow_nat_eq _ (Nat.div_pos (Nat.le_of_dvd hN.1 hN.2) (pow_pos hl.pos b))
  choose! w hw using hwex
  let S : HE.GK K → Prop := fun g ↦ IsGeometricOfLevel p l D m g
  let α : ℕ → HE.GK K → HE.Cl K := fun b g ↦ g (r b) / r b
  let β : ℕ → HE.GK K → HE.Cl K := fun b g ↦ ch m b t g ^ ((HE.Qb l D b - 1) / l ^ b)
  have hαpow : ∀ b g, S g → α b g ^ (l ^ b) = 1 := by
    intro b g hg
    show (g (r b) / r b) ^ (l ^ b) = 1
    rw [div_pow, ← map_pow, hrc, hF m le_rfl g hg, div_self hy0]
  have hα1 : ∀ b, α b 1 = 1 := fun b ↦ by
    show (1 : HE.GK K) (r b) / r b = 1
    rw [AlgEquiv.one_apply, div_self (hrn b)]
  have hαm : ∀ b g h, S g → S h → α b (g * h) = α b g * α b h := by
    intro b g h hg hh
    have hk : h (r b) / r b ∈ HE.kSet (K := K) p :=
      ConstantAutomorphismPowers.unity_kSet hp hl hpl b (hαpow b h hh)
    show (g * h) (r b) / r b = g (r b) / r b * (h (r b) / r b)
    calc (g * h) (r b) / r b = g (h (r b) / r b * r b) / r b := by
          rw [AlgEquiv.mul_apply, div_mul_cancel₀ _ (hrn b)]
      _ = h (r b) / r b * g (r b) / r b := by rw [map_mul, hg.1.2 _ hk]
      _ = g (r b) / r b * (h (r b) / r b) := by ring
  have hβm : ∀ b, 1 ≤ b → ∀ g h, S g → S h → β b (g * h) = β b g * β b h := by
    intro b hb g h hg hh
    have hc := (hKo.2.1 m b hb t (htL b) ht0).1 g (ConstantAutomorphismPowers.mem_GLa_of_isGeometricOfLevel D hl hpl hg b hb) h
      (ConstantAutomorphismPowers.mem_GLa_of_isGeometricOfLevel D hl hpl hh b hb)
    show ch m b t (g * h) ^ _ = ch m b t g ^ _ * ch m b t h ^ _
    rw [hc, mul_pow]
  have hβ1 : ∀ b, 1 ≤ b → β b 1 = 1 := by
    intro b hb
    have hF1 := hKo.2.1 m b hb t (htL b) ht0
    have hN := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hR.2.1 b hb
    have hc := hF1.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    have hq := hF1.2.2.1 1 (Subgroup.one_mem _)
    rw [mul_one] at hc
    have hne : ch m b t 1 ≠ 0 := by
      intro h0; rw [h0, zero_pow hN.1.ne'] at hq; exact zero_ne_one hq
    have h1 : ch m b t 1 = 1 := (mul_left_cancel₀ hne (by rw [mul_one]; exact hc)).symm
    show ch m b t 1 ^ _ = 1
    rw [h1, one_pow]
  have hker : ∀ b, 1 ≤ b → ∀ h, S h → α b h = 1 → β b h = 1 := by
    intro b hb h hh he
    obtain ⟨si, si', hA, hE⟩ := hP m le_rfl h hh
    have := RootsMovedStatement.factE hl hpl D hR hKo htm htk hF le_rfl hh hA hE hb hy0 (hw b hb) (hrc b)
    have he' : h (r b) / r b = 1 := he
    show ch m b t h ^ _ = 1
    rw [← this, he', hA.2.2.2.1]
  set Z := (⨅ c, MulAction.stabilizer (HE.GK K) (r c) : Subgroup (HE.GK K)) with hZ
  have hmoveZ : ∀ m' g, IsGeometricOfLevel p l D m' g →
      (∃ (c : ℕ) (w0 : HE.Cl K), w0 ^ (l ^ c) = y ∧ g w0 ≠ w0) → g ∉ Z := by
    rintro m' g hg ⟨c, w0, hw0, hgw⟩ hgZ
    apply hgw
    have hfix := (ClosedStabiliserIntersection.mem_iInf r g).mp hgZ c
    have hζ : (w0 / r c) ^ (l ^ c) = 1 := by rw [div_pow, hw0, hrc, div_self hy0]
    have hζk := ConstantAutomorphismPowers.unity_kSet hp hl hpl c hζ
    calc g w0 = g (w0 / r c * r c) := by rw [div_mul_cancel₀ _ (hrn c)]
      _ = w0 / r c * r c := by rw [map_mul, hg.1.2 _ hζk, hfix]
      _ = w0 := div_mul_cancel₀ _ (hrn c)
  have hnotZ : ∀ g, g ∉ Z → ∃ c, α c g ≠ 1 := by
    intro g hg
    by_contra h
    push Not at h
    apply hg
    rw [ClosedStabiliserIntersection.mem_iInf]
    intro c
    exact (div_eq_one_iff_eq (hrn c)).mp (h c)
  have hαrel : ∀ g c0 B, c0 ≤ B → α B g ^ (l ^ (B - c0)) = α c0 g := by
    intro g c0 B hc
    show (g (r B) / r B) ^ _ = g (r c0) / r c0
    have := ConstantAutomorphismPowers.roots_seq_pow r hr c0 (B - c0)
    rw [Nat.add_sub_cancel' hc] at this
    rw [div_pow, ← map_pow, this]
  obtain ⟨g1, -, hg1D, hg1m⟩ :=
    hI p l hl hpl ka K hK D hR m y hy hF m le_rfl Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨c1, hc1⟩ := hnotZ g1 (hmoveZ m g1 hg1D hg1m)
  obtain ⟨si0, si0', hA0, hE0⟩ := hP m le_rfl g1 hg1D
  refine ⟨si0, si0', hA0, fun m' hm ↦ ⟨Z, ClosedStabiliserIntersection.iInf_closed r, ?_, fun g hgD hgZ ↦ ?_⟩⟩
  · rintro ⟨U, hUo, h1U, hUZ⟩
    obtain ⟨g, hgU, hgD, hgm⟩ := hI p l hl hpl ka K hK D hR m y hy hF m' hm U hUo h1U
    exact hmoveZ m' g hgD hgm (hUZ g hgU hgD)
  · obtain ⟨si, si', hA, hE⟩ := hP m' hm g hgD
    obtain ⟨c0, hc0⟩ := hnotZ g hgZ
    have hgS : S g := ConstantAutomorphismPowers.dom_mono D hR.2.1.2.2.2.2.2.2.1 hm hgD
    have hroot : ∀ (z : HE.Cl K) (c : ℕ), z ^ (l ^ c) = 1 → si z = si0 z := by
      intro z c hz
      have hB : 1 ≤ c + c0 + c1 + 1 := by omega
      exact ConstantAutomorphismPowers.agree hp hl hpl S (α (c + c0 + c1 + 1)) (β (c + c0 + c1 + 1))
        (hα1 _) (hβ1 _ hB) (hαm _) (hβm _ hB)
        (fun g h hg hh ↦ ConstantAutomorphismPowers.dom_mul D hl hpl hg hh)
        (fun g hg ↦ ConstantAutomorphismPowers.dom_inv D hl hpl hg)
        (fun g n hg ↦ ConstantAutomorphismPowers.dom_pow D hl hpl hg n) (hker _ hB) hgS hg1D hA hA0
        (RootsMovedStatement.factE hl hpl D hR hKo htm htk hF hm hgD hA hE hB hy0 (hw _ hB) (hrc _))
        (RootsMovedStatement.factE hl hpl D hR hKo htm htk hF le_rfl hg1D hA0 hE0 hB hy0 (hw _ hB) (hrc _))
        (c + c0 + c1 + 1) c0 c1 c (by omega) (hαpow _ g hgS) (hαpow _ g1 hg1D)
        (by rw [hαrel g c0 _ (by omega)]; exact hc0)
        (by rw [hαrel g1 c1 _ (by omega)]; exact hc1) z hz
    refine ⟨si, si', hA, hroot, ?_⟩
    intro P Q hcK hcO hP0 hQ0 hmem b hb hgb w' hw'
    rw [hE P Q hcK hcO hP0 hQ0 hmem b hb hgb w' hw']
    by_cases hw0 : w' = 0
    · rw [hw0, div_zero, ConstantAutomorphismAgreement.autK_zero hA, ConstantAutomorphismAgreement.autK_zero hA0]
    · apply hT p l hl hpl ka K hK D hR si si' si0 si0' hA hA0 hroot b
      have hgy := hF m' hm g hgD
      have hfP := ClosedStabiliserIntersection.mapJ_fix D (si' ∘ io) P g y
        (fun n ↦ hA.2.1 (hKo.1.2.1 (hcK n).1)) hgD.1.2 hgy
      have hfQ := ClosedStabiliserIntersection.mapJ_fix D (si' ∘ io) Q g y
        (fun n ↦ hA.2.1 (hKo.1.2.1 (hcK n).2)) hgD.1.2 hgy
      have hne : w' ^ (HE.Qb l D b - 1) ≠ 0 := pow_ne_zero _ hw0
      rw [hw'] at hne
      rw [div_pow, ← map_pow, hw', map_div₀, hfP, hfQ]
      exact div_self hne

end G
end PadicSections
