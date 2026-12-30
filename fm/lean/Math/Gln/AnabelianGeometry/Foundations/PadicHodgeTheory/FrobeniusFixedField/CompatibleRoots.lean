import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.KernelGenerator
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace LtL_P4_S
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P2_K
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

def compatibleRoots₂ (l : ℕ) [Fact l.Prime] (z : ℂ_[l]) : ℕ → ℂ_[l]
  | 0 => z
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (compatibleRoots₂ l z n) (Fact.out : l.Prime).pos)

theorem compatibleRoots_succ_pow₂ (z : ℂ_[l]) (n : ℕ) : compatibleRoots₂ l z (n + 1) ^ l = compatibleRoots₂ l z n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (compatibleRoots₂ l z n) (Fact.out : l.Prime).pos)

theorem flat_ex (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (z : ℂ_[l]) (hz : ‖z‖ ≤ 1) : ∃ a : O, sh (a : B) = z := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  obtain ⟨a, ha, -⟩ := hT.sys (compatibleRoots₂ l z) (compatibleRoots_succ_pow₂ z)
  have h0 : sh a = z := ha 0 a (by simp)
  exact ⟨⟨a, (hT.mem a).2 (by rw [h0]; exact hz)⟩, h0⟩

def fl (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (z : ℂ_[l]) : O :=
  if h : ‖z‖ ≤ 1 then Classical.choose (flat_ex D z h) else 0

theorem sh_fl (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (z : ℂ_[l]) (hz : ‖z‖ ≤ 1) : sh (fl D z : B) = z := by
  rw [fl, dif_pos hz]; exact Classical.choose_spec (flat_ex D z hz)

theorem norm_sharp_sub_sharp_sub_sharp_sub_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (om : WittVector l O →+* R) (hom : IsWittLiftOfTeichmuller D te om) (a b : O) :
    ‖sh (a : B) - sh (b : B) - sh ((a : B) - b)‖ ≤ ‖(l : ℂ_[l])‖ := by
  obtain ⟨w, hw⟩ := exists_witt_eq_teichmuller_add_mul_prime D (WittVector.teichmuller l a - WittVector.teichmuller l b)
  have hc : (WittVector.teichmuller l a - WittVector.teichmuller l b).coeff 0 = a - b := by
    rw [← cc0, map_sub, cc0, cc0, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  rw [hc] at hw
  have e := congrArg (fun z => θ (om z)) hw
  simp only [map_sub, map_add, map_mul, map_natCast, theta_wittLift_teichmuller D te θ hB om hom] at e
  have e2 : sh (a : B) - sh (b : B) - sh ((a : B) - b) = θ (om w) * (l : ℂ_[l]) := by
    rw [e]; push_cast; ring
  rw [e2, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_theta_wittLift_le_one D te θ hB om hom w)

theorem l_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : ‖(l : ℂ_[l])‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  have h := (D.uf.1.2.2.2 (l : ℂ_[l]) (by simp)).1 (norm_prime_padicComplex_lt_one₇ l)
  exact h

theorem norm_le_uniformiser_of_norm_sharp_pr_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a : D.A) (h : ‖sh (D.pr a : B)‖ ≤ ‖(ϖ : ℂ_[l])‖) :
    ‖(a : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  have := (D.idl a 1).2 (by rw [pow_one]; exact Ideal.subset_span h)
  simpa using this

theorem norm_teichmuller_sub_le_of_norm_sharp_sub_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (a b : O)
    (h : ‖sh ((a : B) - b)‖ ≤ ‖(ϖ : ℂ_[l])‖) : ‖((te a : D.A) : R) - te b‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  have := norm_le_uniformiser_of_norm_sharp_pr_le D (te a - te b) (by rw [map_sub, (hB.1 a).1, (hB.1 b).1]; simpa using h)
  simpa using this

theorem norm_teichmuller_sub_le_of_sharp_eq (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (a b : O)
    (h : sh (a : B) = sh (b : B)) : ‖((te a : D.A) : R) - te b‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  obtain ⟨om, hom⟩ := wittLiftExists_holds l B O sh k ϖ q R D te θ hB
  refine norm_teichmuller_sub_le_of_norm_sharp_sub_le D te θ hB a b ?_
  have h2 := norm_sharp_sub_sharp_sub_sharp_sub_le D te θ hB om hom a b
  rw [h, sub_self, zero_sub, norm_neg] at h2
  exact h2.trans (l_le D)

theorem norm_teichmuller_sub_sub_le_of_sharp_add (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (a b c : O)
    (h : sh (a : B) = sh (b : B) + sh (c : B)) :
    ‖((te a : D.A) : R) - te b - te c‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  obtain ⟨om, hom⟩ := wittLiftExists_holds l B O sh k ϖ q R D te θ hB
  have := norm_le_uniformiser_of_norm_sharp_pr_le D (te a - te b - te c) (by
    rw [map_sub, map_sub, (hB.1 a).1, (hB.1 b).1, (hB.1 c).1]
    refine le_trans ?_ (l_le D)
    have h1 := norm_sharp_sub_sharp_sub_sharp_sub_le D te θ hB om hom (a - b) c
    have h2 := norm_sharp_sub_sharp_sub_sharp_sub_le D te θ hB om hom a b
    push_cast at h1 ⊢
    have e : sh ((a : B) - b - c) = -(sh ((a : B) - b) - sh (c : B) - sh ((a : B) - b - c)) +
        (-(sh (a : B) - sh (b : B) - sh ((a : B) - b))) + (sh (a : B) - sh (b : B) - sh (c : B)) := by ring
    rw [e, show sh (a : B) - sh (b : B) - sh (c : B) = 0 by rw [h]; ring, add_zero]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]; exact h1
    · rw [norm_neg]; exact h2)
  simpa using this
end LtL_P4_S
end PadicSections.G.LocalCurveModels
