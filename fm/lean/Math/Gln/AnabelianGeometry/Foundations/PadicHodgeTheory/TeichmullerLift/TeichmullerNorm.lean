import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Injectivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3dC
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (om : WittVector l O →+* R) (ho : IsWittLiftOfTeichmuller D te om)
include ho

theorem norm_teichmuller_pr_le (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (a : D.A) (m : ℕ) (ha : ‖(a : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m) :
    ‖((te (D.pr a) : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
  set J : Ideal D.A := Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} with hJ
  have h0 := teichmuller_zero_of_wittLift D te om ho
  let K : ℕ → Ideal O := fun n =>
    { carrier := {d | te d ∈ J ^ n}
      zero_mem' := by
        show te 0 ∈ J ^ n
        rw [h0]; exact (J ^ n).zero_mem
      add_mem' := by
        intro d d' hd hd'
        show te (d + d') ∈ J ^ n
        obtain ⟨c, hc | hc⟩ := ValuationRing.cond d d'
        · rw [← hc, show d + d * c = d * (1 + c) by ring, map_mul]
          exact Ideal.mul_mem_right _ _ hd
        · rw [← hc, show d' * c + d' = d' * (c + 1) by ring, map_mul]
          exact Ideal.mul_mem_right _ _ hd'
      smul_mem' := by
        intro c d hd
        show te (c * d) ∈ J ^ n
        rw [map_mul]; exact Ideal.mul_mem_left _ _ hd }
  have hker : ∀ b : D.A, D.pr b = 0 → b ∈ J := by
    intro b hb
    obtain ⟨c, hc, hbc⟩ := (D.str.2.1 b).1 hb
    have hn : ‖(b : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ 1 := by
      rw [hbc, (D.nr c).1 ϖ, pow_one]
      have := norm_coe_integral_le_one D ⟨c, hc⟩
      exact mul_le_of_le_one_right (norm_nonneg _) this
    simpa using (D.idl b 1).1 hn
  have hJ1 : ∀ s ∈ J.map D.pr, te s ∈ J := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective D.pr D.str.1).1 hs
    have : te (D.pr j) - j ∈ J := hker _ (by rw [map_sub, (hB.1 _).1, sub_self])
    simpa using J.add_mem this hj
  have hpow : ∀ n, (J.map D.pr) ^ n ≤ K n := by
    intro n
    induction n with
    | zero => intro d _; show te d ∈ J ^ 0; simp
    | succ n ih =>
      rw [pow_succ]
      refine Ideal.mul_le.2 fun r hr s hs => ?_
      show te (r * s) ∈ J ^ (n + 1)
      rw [map_mul, pow_succ]
      exact Ideal.mul_mem_mul (ih hr) (hJ1 s hs)
  have ha' : a ∈ J ^ m := (D.idl a m).1 ha
  have h2 : D.pr a ∈ (J.map D.pr) ^ m := by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha'
  exact (D.idl _ m).2 (hpow m h2)
end P3dC
end PadicSections.G.LocalCurveModels
