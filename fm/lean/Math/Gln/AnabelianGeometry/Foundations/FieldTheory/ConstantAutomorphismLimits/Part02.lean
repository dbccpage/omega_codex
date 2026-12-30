import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Statements

noncomputable section

namespace PadicSections
namespace G

theorem mapJ_one {K : Type} [Field K] (D : HE.Datum K) (j : D.Om → HE.Cl K) :
    HE.mapCoefficients₂ D j 1 = Polynomial.C (j 1) := by
  unfold HE.mapCoefficients₂
  rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero]
  simp

theorem field_size_ge_two : FieldSizeGeTwo := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 hO hN
    b hb
  by_contra hlt
  have hq : HE.Qb l D b - 1 = 0 := by omega
  obtain ⟨s, s', hs, -, U, -, h1, hE⟩ := hN m le_rfl
  have hd : IsGeometricOfLevel p l D m (1 : HE.GK K) :=
    ⟨⟨Subgroup.mem_top _, fun x _ => rfl⟩, b, hb, Subgroup.one_mem _⟩
  have h1k : (1 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, by simp⟩
  have h0k : (0 : HE.Cl K) ∈ HE.kSet (K := K) p :=
    ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩
  have hs1 : s' 1 = 1 := by
    have := (hs.2.2.1 1 h1k).2
    rwa [hs.2.2.2.1] at this
  have hio : io 1 = 1 := hKo.1.2.2.1
  have hrhs : (HE.mapCoefficients₂ D (s' ∘ io) 1).eval y / (HE.mapCoefficients₂ D (s' ∘ io) 1).eval y = 1 := by
    rw [mapJ_one]; simp [hio, hs1]
  have hcf : ∀ n, (1 : Polynomial D.Om).coeff n ∈ HE.algebraicConstants p D ∧
      (1 : Polynomial D.Om).coeff n ∈ HE.algebraicConstants p D := by
    intro n
    rw [Polynomial.coeff_one]
    split_ifs
    · exact ⟨⟨1, le_rfl, by simp⟩, ⟨1, le_rfl, by simp⟩⟩
    · exact ⟨⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩,
        ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩⟩
  have hcm : ∀ n, (1 : Polynomial D.Om).coeff n ∈ D.Omm m ∧
      (1 : Polynomial D.Om).coeff n ∈ D.Omm m := by
    intro n
    rw [Polynomial.coeff_one]
    split_ifs
    · exact ⟨one_mem _, one_mem _⟩
    · exact ⟨zero_mem _, zero_mem _⟩
  have hh : (1 : Polynomial D.Om).eval t / (1 : Polynomial D.Om).eval t ∈ D.Omm m := by
    simp [one_mem]
  have E := hE 1 h1 hd 1 1 hcf hcm one_ne_zero one_ne_zero hh b hb (Subgroup.one_mem _)
  have e0 := E 0 (by rw [hq, pow_zero, hrhs])
  have e1 := E 1 (by rw [hq, pow_zero, hrhs])
  have hz : si0 0 = 0 := by
    have := (hA0.2.2.2.2 0 h0k 0 h0k).1
    rw [add_zero] at this
    exact (add_eq_left.mp this.symm)
  simp only [AlgEquiv.one_apply, div_zero, div_self one_ne_zero] at e0 e1
  rw [hz] at e0
  rw [hA0.2.2.2.1] at e1
  exact zero_ne_one (e0.symm.trans e1)

end G
end PadicSections
