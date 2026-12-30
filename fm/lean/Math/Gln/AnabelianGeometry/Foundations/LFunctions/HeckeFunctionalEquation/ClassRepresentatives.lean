import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.EffectiveDivisorCount

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_eq_zero_of_mem_prin_of_isDivOf (hdeg0 : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D → D.deg = 0)
    {D : B.HDiv ka K} (hD : D ∈ B.Prin ka K) : D.deg = 0 := by
  obtain ⟨a, ha, h⟩ := hD; exact hdeg0 a D ha h

def divisorClassRep (D : B.HDiv ka K) : B.HDiv ka K :=
  (QuotientAddGroup.mk D : B.HDiv ka K ⧸ B.Prin ka K).out

theorem divisorClassRep_sub_mem_prin (D : B.HDiv ka K) : divisorClassRep D - D ∈ B.Prin ka K := by
  have h : (QuotientAddGroup.mk (divisorClassRep D) : B.HDiv ka K ⧸ B.Prin ka K) = QuotientAddGroup.mk D :=
    Quotient.out_eq' _
  rw [QuotientAddGroup.eq] at h
  have : divisorClassRep D - D = -(-divisorClassRep D + D) := by abel
  rw [this]; exact neg_mem h

theorem divisorClassRep_eq_of_sub_mem_prin {D D' : B.HDiv ka K} (h : D - D' ∈ B.Prin ka K) : divisorClassRep D = divisorClassRep D' := by
  unfold divisorClassRep
  congr 1
  rw [QuotientAddGroup.eq]
  have : -D + D' = -(D - D') := by abel
  rw [this]; exact neg_mem h

theorem exists_isDivisorClassReps
    (hdeg0 : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D → D.deg = 0)
    (hcl : ∀ n : ℤ, ∃ S : Finset (B.HDiv ka K), ∀ D : B.HDiv ka K, D.deg = n →
      ∃ D' ∈ S, D - D' ∈ B.Prin ka K) (n : ℤ) : ∃ S : Finset (B.HDiv ka K), isDivisorClassReps n S := by
  obtain ⟨S0, hS0⟩ := hcl n
  refine ⟨(S0.filter fun D => D.deg = n).image divisorClassRep, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨D', hD', rfl⟩ := Finset.mem_image.1 hD
    have h1 := deg_eq_zero_of_mem_prin_of_isDivOf hdeg0 (divisorClassRep_sub_mem_prin D')
    rw [divisor_sub_deg] at h1
    rw [(Finset.mem_filter.1 hD').2] at h1; omega
  · intro E hE
    obtain ⟨D', hD', hP⟩ := hS0 E hE
    have hdeg : D'.deg = n := by
      have h1 := deg_eq_zero_of_mem_prin_of_isDivOf hdeg0 hP
      rw [divisor_sub_deg, hE] at h1; omega
    refine ⟨divisorClassRep D', Finset.mem_image.2 ⟨D', Finset.mem_filter.2 ⟨hD', hdeg⟩, rfl⟩, ?_⟩
    have : E - divisorClassRep D' = (E - D') - (divisorClassRep D' - D') := by abel
    rw [this]; exact sub_mem hP (divisorClassRep_sub_mem_prin D')
  · intro D hD D' hD' hP
    obtain ⟨D1, -, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨D2, -, rfl⟩ := Finset.mem_image.1 hD'
    apply divisorClassRep_eq_of_sub_mem_prin
    have : D1 - D2 = (divisorClassRep D1 - divisorClassRep D2) - (divisorClassRep D1 - D1) + (divisorClassRep D2 - D2) := by abel
    rw [this]
    exact add_mem (sub_mem hP (divisorClassRep_sub_mem_prin D1)) (divisorClassRep_sub_mem_prin D2)

theorem isDivisorClassReps_image_sub {n : ℤ} {S : Finset (B.HDiv ka K)} (hS : isDivisorClassReps n S) (A : B.HDiv ka K) :
    isDivisorClassReps (A.deg - n) (S.image fun D => A - D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨D', hD', rfl⟩ := Finset.mem_image.1 hD
    rw [divisor_sub_deg, hS.1 _ hD']
  · intro E hE
    obtain ⟨D, hD, hP⟩ := hS.2.1 (A - E) (by rw [divisor_sub_deg, hE]; ring)
    refine ⟨A - D, Finset.mem_image.2 ⟨D, hD, rfl⟩, ?_⟩
    have : E - (A - D) = -(A - E - D) := by abel
    rw [this]; exact neg_mem hP
  · intro D hD D' hD' hP
    obtain ⟨D1, hD1, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨D2, hD2, rfl⟩ := Finset.mem_image.1 hD'
    have : D1 - D2 ∈ B.Prin ka K := by
      have h2 : D1 - D2 = -((A - D1) - (A - D2)) := by abel
      rw [h2]; exact neg_mem hP
    rw [hS.2.2 D1 hD1 D2 hD2 this]

end FunctionFieldLFunctionRoots
end G
end PadicSections
