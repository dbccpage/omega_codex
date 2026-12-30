import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.RootOfUnityRatio

noncomputable section

namespace PadicSections
namespace G

theorem character_apply_one {K : Type} [Field K] {p l : ℕ} {D : HE.Datum K} {io : D.Om → HE.Cl K}
    {m b : ℕ} {be : D.Om} {f : HE.GK K → HE.Cl K} (hf : HE.IsFiniteOrderGaloisCharacter p l D io m b be f) : f 1 = 1 := by
  obtain ⟨N, hN, hN1⟩ := hf.2.1
  exact hN1 1 N.one_mem

theorem coeff_one_mem_algebraicConstants {K : Type} [Field K] {p : ℕ} (hp : p ≠ 0) (D : HE.Datum K) (m' : ℕ) :
    ∀ n, (1 : Polynomial D.Om).coeff n ∈ HE.algebraicConstants p D ∧ (1 : Polynomial D.Om).coeff n ∈ D.Omm m' := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · exact ⟨⟨1, le_rfl, by simp⟩, (D.Omm m').one_mem⟩
  · exact ⟨⟨1, le_rfl, by simp [hp]⟩, (D.Omm m').zero_mem⟩

theorem two_le_Qb_of_identity_at_one {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    (D : HE.Datum K) (io : D.Om → HE.Cl K) (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K)
    (hKo : HE.EmbeddingWithCharacters p l D io ch) (t : D.Om) (y : HE.Cl K) (hy : y ∉ HE.kSet (K := K) p) (m : ℕ)
    (hP : PointwiseKummerIdentity p l D io ch t y m) (m' : ℕ) (hm' : m ≤ m') (b : ℕ) (hb : 1 ≤ b) :
    2 ≤ HE.Qb l D b := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hd1 : IsGeometricOfLevel p l D m' 1 :=
    ⟨⟨Subgroup.mem_top _, fun _ _ => rfl⟩, 1, le_rfl, (HE.GLa l D m' 1).one_mem⟩
  obtain ⟨si, si', hA, hE⟩ := hP m' hm' 1 hd1
  by_contra hlt
  have hq : HE.Qb l D b - 1 = 0 := by omega
  have h1 : (1 : Polynomial D.Om).eval t / (1 : Polynomial D.Om).eval t = 1 := by simp
  have hc := coeff_one_mem_algebraicConstants hp0 D m'
  have hne := eval_ne_zero_of_notMem_kSet hy _ (coefficient_map_coeff_mem_constants hp0 D hKo.1 hA 1 (fun n => (hc n).1))
    (coefficient_map_ne_zero hp0 D hKo.1 hA 1 (fun n => (hc n).1) one_ne_zero)
  have e := hE 1 1 (fun n => ⟨(hc n).1, (hc n).1⟩) (fun n => ⟨(hc n).2, (hc n).2⟩) one_ne_zero
    one_ne_zero (by rw [h1]; exact (D.Omm m').one_mem) b hb (HE.GLa l D m' b).one_mem 0
    (by rw [hq, pow_zero, div_self hne])
  rw [h1] at e
  have hbe : (1 : D.Om) ∈ HE.LevelCompositumField l D m' b := (HE.LevelCompositumField l D m' b).one_mem
  have hch := character_apply_one (hKo.2.1 m' b hb 1 hbe one_ne_zero)
  rw [hch, div_zero, autK_map_zero hp0 hA] at e
  exact one_ne_zero e

end G
end PadicSections
