import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.PullbackDegrees

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB PadicSections.H.YFixQuotB3
  PadicSections.H.YFixQuotB4

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]
  (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)
  (hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0) (l : ℕ) (hl : 2 ≤ l)
  (hdiv : ∀ m : ℕ, ∀ x : PicardZero K F', ∃ y : PicardZero K F', (l ^ m) • y = x)

def PullbackDivZero : DegreeZeroDivisors K F' →+ DegreeZeroDivisors K FY :=
  ((pb hint hU' hD).comp (DegreeZeroDivisors K F').subtype).codRestrict (DegreeZeroDivisors K FY) fun D => by
    rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
    exact deg_pullback_eq_zero hint hU' hD hDP l hl hdiv D.1 D.2

def PullbackPicZero : PicardZero K F' →+ PicardZero K FY :=
  QuotientAddGroup.map _ _ (PullbackDivZero hint hU' hD hDP l hl hdiv) fun D hD0 => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact divisorPullback_mem_principal hint hU' hD hD0

def PullbackPicZeroTorsion (N : ℕ) : Pic0Tors K F' N →+ Pic0Tors K FY N :=
  ((PullbackPicZero hint hU' hD hDP l hl hdiv).comp (Pic0Tors K F' N).subtype).codRestrict
    (Pic0Tors K FY N) fun x => by
      have hx : N • (x : PicardZero K F') = 0 := x.2
      change N • PullbackPicZero hint hU' hD hDP l hl hdiv x = 0
      rw [← map_nsmul, hx, map_zero]

theorem pullbackPicZeroTorsion_mk (N : ℕ) (E : HDiv K F') (hE : E ∈ DegreeZeroDivisors K F')
    (hy : (QuotientAddGroup.mk (⟨E, hE⟩ : DegreeZeroDivisors K F') : PicardZero K F') ∈ Pic0Tors K F' N) :
    ((PullbackPicZeroTorsion hint hU' hD hDP l hl hdiv N ⟨_, hy⟩ : Pic0Tors K FY N) : PicardZero K FY) =
      QuotientAddGroup.mk (PullbackDivZero hint hU' hD hDP l hl hdiv ⟨E, hE⟩) := rfl

variable (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D)
  (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (hσh : σ.σ ^ h = 1)
  (hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f)
  (hD1 : ∀ V : HPlace K FY, V.deg = 1) (hD1' : ∀ P : HPlace K F', P.deg = 1)

include hD1 in
theorem iterate_push_torsion_sub_mem_principal (N : ℕ)
    (htriv : ∀ E ∈ DegreeZeroDivisors K FY, N • E ∈ Prin K FY → HDiv.push σ E - E ∈ Prin K FY)
    (D : HDiv K FY) (hD0 : D ∈ DegreeZeroDivisors K FY) (hN : N • D ∈ Prin K FY) (i : ℕ) :
    (⇑(HDiv.push σ))^[i] D ∈ DegreeZeroDivisors K FY ∧ N • (⇑(HDiv.push σ))^[i] D ∈ Prin K FY ∧
      (⇑(HDiv.push σ))^[i] D - D ∈ Prin K FY := by
  induction i with
  | zero => exact ⟨hD0, hN, by simp⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · rw [DegreeZeroDivisors, AddMonoidHom.mem_ker] at h1 ⊢
      change HDiv.deg (HDiv.push σ _) = 0
      rw [PadicSections.K.HyperellipticPrincipalDivisors.deg_push hD1]
      exact h1
    · rw [← map_nsmul]
      exact push_mem_Prin σ h2
    · have e : HDiv.push σ ((⇑(HDiv.push σ))^[i] D) - D =
          (HDiv.push σ ((⇑(HDiv.push σ))^[i] D) - (⇑(HDiv.push σ))^[i] D) +
            ((⇑(HDiv.push σ))^[i] D - D) := by abel
      rw [e]
      exact (Prin K FY).add_mem (htriv _ h1 h2) h3

include hD1 in
theorem Nd_sub_nsmul_mem_prin (N : ℕ)
    (htriv : ∀ E ∈ DegreeZeroDivisors K FY, N • E ∈ Prin K FY → HDiv.push σ E - E ∈ Prin K FY)
    (D : HDiv K FY) (hD0 : D ∈ DegreeZeroDivisors K FY) (hN : N • D ∈ Prin K FY) :
    DivisorNorm₂ σ h D - h • D ∈ Prin K FY := by
  have e : DivisorNorm₂ σ h D - h • D = ∑ i ∈ Finset.range h, ((⇑(HDiv.push σ))^[i] D - D) := by
    rw [divisorNorm_eq_sum_iterate_push, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
  rw [e]
  exact AddSubgroup.sum_mem _ fun i _ =>
    (iterate_push_torsion_sub_mem_principal σ hD1 N htriv D hD0 hN i).2.2

end G
end PadicSections

end
