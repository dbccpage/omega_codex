import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace FixedPointsNsmul

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem galoisFixed_nsmul₄ {L : IntermediateField K Ω} {T : ThetaVarietyData K Ω} {A : T.M} (h : T.IsFixedOverSubfield L A) (n : ℕ) :
    T.IsFixedOverSubfield L (n • A) := by
  intro σ hσ
  have e := map_nsmul (DistribMulAction.toAddMonoidHom T.M σ) n A
  simp only [DistribMulAction.toAddMonoidHom_apply] at e
  rw [e, h σ hσ]

theorem galoisFixed_add₄ {L : IntermediateField K Ω} {T : ThetaVarietyData K Ω} {A B : T.M} (hA : T.IsFixedOverSubfield L A)
    (hB : T.IsFixedOverSubfield L B) : T.IsFixedOverSubfield L (A + B) := by
  intro σ hσ
  rw [smul_add, hA σ hσ, hB σ hσ]

theorem mem_of_pow_mem {p : ℕ} (hp : p.Prime) [CharP Ω p] {L : IntermediateField K Ω}
    (hL : IsAlgClosed L) {z : Ω} (hz : z ^ p ∈ L) : z ∈ L := by
  haveI := Fact.mk hp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨z ^ p, hz⟩ : L) hp.pos
  have e : ((r : Ω)) ^ p = z ^ p := by
    have := congrArg (fun t : L => (t : Ω)) hr
    simpa using this
  have : (r : Ω) = z := frobenius_inj Ω p (by simpa [frobenius_def] using e)
  rw [← this]; exact r.2

theorem thetaMultiplier_mem_base_of_galoisFixed₂ {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC0 : C0) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {y : T.M} (hy : y ∈ T.Λ) (hfy : T.IsFixedOverSubfield (k0 K k Ω) y) :
    T.cx y ∈ k0 K k Ω := by
  obtain ⟨hcl, -⟩ := hC0 p K k Ω hp hU
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hN : ∀ n ∈ ({1, ((p + 1 : ℕ) : ℤ)} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · intro hd
      have := Int.natCast_dvd_natCast.1 (by simpa using hd : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ))
      exact hp.not_dvd_one this
    · intro hd
      have h1 := Int.natCast_dvd_natCast.1 hd
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).1 h1)
  obtain ⟨A, hA, hnz⟩ := hT.o11 {0} {1, ((p + 1 : ℕ) : ℤ)} hN
  have h1 : T.ϑ A ≠ 0 := by
    have := hnz 0 (by simp) 1 (by simp)
    rwa [zero_add, one_zsmul] at this
  have h2 : T.ϑ ((p + 1) • A) ≠ 0 := by
    have := hnz 0 (by simp) ((p + 1 : ℕ) : ℤ) (by simp)
    rwa [zero_add, natCast_zsmul] at this
  have hB := galoisFixed_nsmul₄ hA (p + 1)
  have m1 := (hT.o6a _ hcl A hA).1
  have m2 := (hT.o6a _ hcl _ hB).1
  have m3 := (hT.o6a _ hcl _ (galoisFixed_add₄ hA hfy)).1
  have m4 := (hT.o6a _ hcl _ (galoisFixed_add₄ hB hfy)).1
  have e1 : T.ϑ (A + y) = T.c ⟨y, hy⟩ * T.χv ⟨y, hy⟩ A * T.ϑ A := hT.o1 A ⟨y, hy⟩
  have e2 : T.ϑ ((p + 1) • A + y) = T.c ⟨y, hy⟩ * T.χv ⟨y, hy⟩ ((p + 1) • A) * T.ϑ ((p + 1) • A) :=
    hT.o1 _ ⟨y, hy⟩
  have hχp : T.χv ⟨y, hy⟩ ((p + 1) • A) = T.χv ⟨y, hy⟩ A ^ (p + 1) := by
    simp [ThetaVarietyData.χv, map_nsmul, toMul_nsmul]
  have hc0 : (T.c ⟨y, hy⟩ : Ω) ≠ 0 := Units.ne_zero _
  have hχ0 : T.χv ⟨y, hy⟩ A ≠ 0 := by simp [ThetaVarietyData.χv]
  have u1 : (T.c ⟨y, hy⟩ : Ω) * T.χv ⟨y, hy⟩ A ∈ k0 K k Ω := by
    have : (T.c ⟨y, hy⟩ : Ω) * T.χv ⟨y, hy⟩ A = T.ϑ (A + y) / T.ϑ A := by
      rw [e1]; field_simp
    rw [this]; exact div_mem m3 m1
  have u2 : (T.c ⟨y, hy⟩ : Ω) * T.χv ⟨y, hy⟩ A ^ (p + 1) ∈ k0 K k Ω := by
    have : (T.c ⟨y, hy⟩ : Ω) * T.χv ⟨y, hy⟩ A ^ (p + 1) = T.ϑ ((p + 1) • A + y) / T.ϑ ((p + 1) • A) := by
      rw [e2, hχp]; field_simp
    rw [this]; exact div_mem m4 m2
  have u3 : T.χv ⟨y, hy⟩ A ^ p ∈ k0 K k Ω := by
    have : T.χv ⟨y, hy⟩ A ^ p = ((T.c ⟨y, hy⟩ : Ω) * T.χv ⟨y, hy⟩ A ^ (p + 1)) /
        ((T.c ⟨y, hy⟩ : Ω) * T.χv ⟨y, hy⟩ A) := by
      field_simp; ring
    rw [this]; exact div_mem u2 u1
  have u4 := mem_of_pow_mem hp hcl.1 u3
  have hc : T.cx y = (T.c ⟨y, hy⟩ : Ω) := by simp [ThetaVarietyData.cx, hy]
  have : (T.c ⟨y, hy⟩ : Ω) = ((T.c ⟨y, hy⟩ : Ω) * T.χv ⟨y, hy⟩ A) / T.χv ⟨y, hy⟩ A := by
    field_simp
  rw [hc, this]; exact div_mem u1 u4

end FixedPointsNsmul

end PadicSections.G.ZarhinThetaJacobians
