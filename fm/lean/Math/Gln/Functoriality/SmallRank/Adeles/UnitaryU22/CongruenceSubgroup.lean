import Gln.Functoriality.SmallRank.Adeles.UnitaryU22.AdelicLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComponentGroupsLattices
section
open NumberField Matrix
noncomputable section
namespace MiddleDegreeVanishing
open AdelicLatticeRationalPoints in
theorem componentGroupArithmetic_holds : ComponentGroupArithmetic := by
  intro F _ _ _ c i x _ hn hr
  have hn0 : 0 < i.n := by omega
  refine ⟨?_, fg_core c x, span_core c x, hn, ?_, i.n, hn0, ?_⟩
  · rintro γ ⟨hγ, k, hk, e⟩
    exact uni_core hγ hk e
  · rintro γ ⟨-, k, hk, e⟩ v hv
    obtain ⟨y, hy, e'⟩ := lev_core hr hn0 hk e (mem_span.1 hv)
    exact ⟨y, mem_span.2 hy, e'⟩
  · intro γ hu h
    obtain ⟨h1, k, hk, e⟩ := cong_core hr hn0 hu fun y hy => by
      obtain ⟨y', hy', e'⟩ := h y (Submodule.subset_span hy)
      exact ⟨y', mem_span.1 hy', e'⟩
    exact ⟨h1, k, hk, e⟩
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace CongruenceSubgroupLevel
open AdelicSimilitudeCharacter LevelSubgroupConjugation
variable {c : UnitarySimilitudeSetting F}
def levelWithoutTorsion (i : MiddleDegreeVanishing.SG.Lev c.D) : MiddleDegreeVanishing.SG.Lev c.D :=
  ⟨i.n, i.t, 0, i.m, Fin.elim0, i.hn, i.ht, i.hm, fun s => s.elim0⟩
def fullLevelWithoutTorsion (i : MiddleDegreeVanishing.SG.Lev c.D) : MiddleDegreeVanishing.SG.Lev c.D :=
  ⟨i.n * i.m, i.t, 0, i.m, Fin.elim0, i.hn.trans (Nat.le_mul_of_pos_right _ i.hm), i.ht, i.hm, fun s => s.elim0⟩
theorem levelGroup_le_levelWithoutTorsion (i : MiddleDegreeVanishing.SG.Lev c.D) : i.K ≤ (levelWithoutTorsion i).K := fun _ h => ⟨h.1, h.2.1, fun s => s.elim0⟩
theorem nsmul_cancel {V : Type*} [AddCommGroup V] [Module ℚ V] {m : ℕ} (hm : 0 < m) {a b : V} (h : m • a = m • b) :
    a = b := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ m] at h
  exact smul_right_injective _ hm' h
theorem fullLevelWithoutTorsion_le_levelGroup (i : MiddleDegreeVanishing.SG.Lev c.D) (hn : 0 < i.n) : (fullLevelWithoutTorsion i).K ≤ i.K := by
  intro δ h
  have hp : 0 < (fullLevelWithoutTorsion i).n := Nat.mul_pos hn i.hm
  have h' := (mem_levelGroup_iff_stabilises_and_congruent (fullLevelWithoutTorsion i) rfl hp δ).1 h
  refine ⟨h.1, fun j => ?_, fun s => ?_⟩
  · have hw : i.m • (((i.n * i.m : ℕ) : ℚ)⁻¹ • c.D.e j) = (i.n : ℚ)⁻¹ • c.D.e j := by
      have h0 : (i.m : ℚ) ≠ 0 := by exact_mod_cast i.hm.ne'
      have h1 : (i.n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      congr 1
      push_cast
      field_simp
    rw [← hw, smul_comm, ← smul_sub]
    exact nsmul_mem (h.2.1 j) _
  · obtain ⟨z, hz, e⟩ := h'.2 _ (i.hx s)
    have : δ • i.x s - i.x s = i.n • z := by
      refine nsmul_cancel i.hm ?_
      rw [smul_sub, smul_comm i.m δ, e]
      show (i.n * i.m) • z = _
      rw [mul_comm, mul_smul]
    rw [this]
    exact nsmul_mem hz _
end CongruenceSubgroupLevel
open AdelicLatticeRationalPoints CongruenceSubgroupLevel in
theorem componentGroup_arithmetic_of_level : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (x : GUa F),
    UnitaryLift.Unr F → 10 ≤ i.n → UniformisedCompactification.Arith (arithmeticComponentGroup c i x) (componentLattice c x) i.n := by
  intro F _ _ _ c i x _ hn
  have hn0 : 0 < i.n := by omega
  refine ⟨?_, fg_core c x, span_core c x, hn, ?_, i.n * i.m, Nat.mul_pos hn0 i.hm, ?_⟩
  · rintro γ ⟨hγ, k, hk, e⟩
    exact uni_core hγ hk e
  · rintro γ ⟨-, k, hk, e⟩ v hv
    obtain ⟨y, hy, e'⟩ := lev_core (i := levelWithoutTorsion i) rfl hn0
      (show k ∈ AdelicSimilitudeCharacter.kLevel c (levelWithoutTorsion i) from Subgroup.map_mono (levelGroup_le_levelWithoutTorsion i) hk) e (mem_span.1 hv)
    exact ⟨y, mem_span.2 hy, e'⟩
  · intro γ hu h
    obtain ⟨h1, k, hk, e⟩ := cong_core (i := fullLevelWithoutTorsion i) rfl (Nat.mul_pos hn0 i.hm) hu fun y hy => by
      obtain ⟨y', hy', e'⟩ := h y (Submodule.subset_span hy)
      exact ⟨y', mem_span.1 hy', e'⟩
    exact ⟨h1, k, Subgroup.map_mono (fullLevelWithoutTorsion_le_levelGroup i hn0) hk, e⟩
end MiddleDegreeVanishing
end
end
