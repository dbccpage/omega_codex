import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.IdentityAtOne

noncomputable section

namespace PadicSections
namespace G

theorem coefficient_map_ratio_fixed {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    (D : HE.Datum K) {io : D.Om → HE.Cl K} (hio : HE.IsEquivariantConstantEmbedding p D io) {si si' : HE.Cl K → HE.Cl K}
    (hA : HE.IsInverseConstantAutPair (K := K) p si si') {y : HE.Cl K} (hy : y ∉ HE.kSet (K := K) p)
    (P Q : Polynomial D.Om) (hk : ∀ n, P.coeff n ∈ HE.algebraicConstants p D ∧ Q.coeff n ∈ HE.algebraicConstants p D)
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (HE.mapCoefficients₂ D (si' ∘ io) P).eval y / (HE.mapCoefficients₂ D (si' ∘ io) Q).eval y ≠ 0 ∧
    ∀ g : HE.GK K, (∀ x ∈ HE.kSet (K := K) p, g x = x) → g y = y →
      g ((HE.mapCoefficients₂ D (si' ∘ io) P).eval y / (HE.mapCoefficients₂ D (si' ∘ io) Q).eval y) =
        (HE.mapCoefficients₂ D (si' ∘ io) P).eval y / (HE.mapCoefficients₂ D (si' ∘ io) Q).eval y := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have kP := coefficient_map_coeff_mem_constants hp0 D hio hA P (fun n => (hk n).1)
  have kQ := coefficient_map_coeff_mem_constants hp0 D hio hA Q (fun n => (hk n).2)
  refine ⟨div_ne_zero (eval_ne_zero_of_notMem_kSet hy _ kP (coefficient_map_ne_zero hp0 D hio hA P (fun n => (hk n).1) hP))
    (eval_ne_zero_of_notMem_kSet hy _ kQ (coefficient_map_ne_zero hp0 D hio hA Q (fun n => (hk n).2) hQ)), ?_⟩
  intro g hg hgy
  rw [map_div₀, galois_apply_eval_of_kSet g hg _ kP, galois_apply_eval_of_kSet g hg _ kQ, hgy]

theorem geometricSubgroup_inv {K : Type} [Field K] {p : ℕ} {g : HE.GK K}
    (hg : ∀ x ∈ HE.kSet (K := K) p, g x = x) : ∀ x ∈ HE.kSet (K := K) p, g⁻¹ x = x := by
  intro x hx
  calc g⁻¹ x = g⁻¹ (g x) := by rw [hg x hx]
    _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem inv_mem_kSet₃ {K : Type} [Field K] {p : ℕ} {z : HE.Cl K}
    (hz : z ∈ HE.kSet (K := K) p) : z⁻¹ ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, h]⟩

end G
end PadicSections

namespace PadicSections
namespace G

theorem geometric_identity_subgroup : GeometricIdentitySubgroup := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 m' hm'
    si si' hA
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hDom := fun g hg b hb => geometric_element_in_all_levels p l hl hpl K D m' g hg b hb
  have setup : ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ HE.algebraicConstants p D ∧ Q.coeff n ∈ HE.algebraicConstants p D) →
      P ≠ 0 → Q ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' → ∀ b, 1 ≤ b →
      HE.IsFiniteOrderGaloisCharacter p l D io m' b (P.eval t / Q.eval t) (ch m' b (P.eval t / Q.eval t)) ∧
      1 ≤ HE.Qb l D b - 1 := by
    intro P Q hk hP0 hQ0 hh b hb
    have hne : P.eval t / Q.eval t ≠ 0 :=
      div_ne_zero (eval_ne_zero_of_notMem_algebraicConstants D hR.1 hR.2.2.1 htk P (fun n => (hk n).1) hP0)
        (eval_ne_zero_of_notMem_algebraicConstants D hR.1 hR.2.2.1 htk Q (fun n => (hk n).2) hQ0)
    have hbe : P.eval t / Q.eval t ∈ HE.LevelCompositumField l D m' b := by
      show _ ∈ D.Omm m' ⊔ _
      exact (le_sup_left : D.Omm m' ≤ _) hh
    have hq := two_le_Qb_of_identity_at_one D io ch hKo t y hy m hP m' hm' b hb
    exact ⟨hKo.2.1 m' b hb _ hbe hne, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro P Q hk hm hP0 hQ0 hh b hb _ w hw
    obtain ⟨hf, hq⟩ := setup P Q hk hP0 hQ0 hh b hb
    obtain ⟨hc0, -⟩ := coefficient_map_ratio_fixed D hKo.1 hA hy P Q hk hP0 hQ0
    obtain ⟨hw0, -, -⟩ := galois_div_root_mem_kSet (1 : HE.GK K) (AlgEquiv.one_apply _) hc0 hq hw
    rw [character_apply_one hf, AlgEquiv.one_apply, div_self hw0, hA0.2.2.2.1]
  · intro g h hg hh' Eg Eh P Q hk hm hP0 hQ0 hhm b hb hgh w hw
    obtain ⟨hf, hq⟩ := setup P Q hk hP0 hQ0 hhm b hb
    obtain ⟨hc0, hcg⟩ := coefficient_map_ratio_fixed D hKo.1 hA hy P Q hk hP0 hQ0
    have hgb := hDom g hg b hb
    have hhb := hDom h hh' b hb
    have zg := galois_div_root_mem_kSet g (hcg g hg.1.2 (hF m' hm' g hg)) hc0 hq hw
    have zh := galois_div_root_mem_kSet h (hcg h hh'.1.2 (hF m' hm' h hh')) hc0 hq hw
    have e1 := Eg P Q hk hm hP0 hQ0 hhm b hb hgb w hw
    have e2 := Eh P Q hk hm hP0 hQ0 hhm b hb hhb w hw
    have egh : (g * h) w / w = (h w / w) * (g w / w) := by
      rw [AlgEquiv.mul_apply]
      conv_lhs => rw [zh.2.2, map_mul, hg.1.2 _ zh.2.1]
      rw [mul_div_assoc]
    rw [hf.1 g hgb h hhb, e1, e2, egh, (hA0.2.2.2.2 _ zh.2.1 _ zg.2.1).2, mul_comm]
  · intro g hg Eg P Q hk hm hP0 hQ0 hhm b hb hgi w hw
    obtain ⟨hf, hq⟩ := setup P Q hk hP0 hQ0 hhm b hb
    obtain ⟨hc0, hcg⟩ := coefficient_map_ratio_fixed D hKo.1 hA hy P Q hk hP0 hQ0
    have hgb := hDom g hg b hb
    have zg := galois_div_root_mem_kSet g (hcg g hg.1.2 (hF m' hm' g hg)) hc0 hq hw
    have e1 := Eg P Q hk hm hP0 hQ0 hhm b hb hgb w hw
    set z := g w / w with hz
    have hz0 : z ≠ 0 := by
      rw [hz]
      exact div_ne_zero (by
        intro h0
        exact zg.1 (by simpa using congrArg g.symm h0)) zg.1
    have hinvw : g⁻¹ w / w = z⁻¹ := by
      have e : w = z * g⁻¹ w := by
        calc w = g⁻¹ (g w) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
          _ = g⁻¹ (z * w) := by rw [← zg.2.2]
          _ = z * g⁻¹ w := by rw [map_mul, geometricSubgroup_inv hg.1.2 z zg.2.1]
      rw [div_eq_iff zg.1]
      calc g⁻¹ w = z⁻¹ * (z * g⁻¹ w) := by rw [inv_mul_cancel_left₀ hz0]
        _ = z⁻¹ * w := by rw [← e]
    have hch : ch m' b (P.eval t / Q.eval t) g⁻¹ * ch m' b (P.eval t / Q.eval t) g = 1 := by
      rw [← hf.1 g⁻¹ hgi g hgb, inv_mul_cancel, character_apply_one hf]
    have hsz : si0 z⁻¹ * si0 z = 1 := by
      rw [← (hA0.2.2.2.2 _ (inv_mem_kSet₃ zg.2.1) _ zg.2.1).2, inv_mul_cancel₀ hz0, hA0.2.2.2.1]
    have hsz0 : si0 z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsz; exact zero_ne_one hsz
    rw [hinvw]
    rw [e1] at hch
    calc ch m' b (P.eval t / Q.eval t) g⁻¹
        = ch m' b (P.eval t / Q.eval t) g⁻¹ * si0 z * (si0 z)⁻¹ := by field_simp
      _ = si0 z⁻¹ * si0 z * (si0 z)⁻¹ := by rw [hch, hsz]
      _ = si0 z⁻¹ := by field_simp

end G
end PadicSections
