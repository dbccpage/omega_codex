import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.PowerCongruence
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem iterate_root_pow_eq_self {B : Type} [Field B] {l : ℕ} (g : B → B) (hg : ∀ y, g y ^ l = y) (m : ℕ) (y : B) :
    (g^[m] y) ^ (l ^ m) = y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, pow_succ, pow_mul, ih, hg]

theorem iterate_root_add_pow {B : Type} [Field B] {l : ℕ} (g : B → B) (hg : ∀ y, g y ^ l = y) (n m : ℕ) (y : B) :
    (g^[n + m] y) ^ (l ^ m) = g^[n] y := by
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_root_pow_eq_self g hg]

theorem ringHom_iterate_map_sub {B : Type} [Field B] (g : B →+* B) (n : ℕ) (x y : B) :
    (⇑g)^[n] (x - y) = (⇑g)^[n] x - (⇑g)^[n] y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_sub, ih]

section P1Cc
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem exists_limit_of_cauchy_sh (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (β : ℕ → O)
    (hc : ∀ N : ℕ, ∃ K, ∀ i ≥ K, ∀ j ≥ K, ‖sh ((β i - β j : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N) :
    ∃ b : O, ∀ N : ℕ, ∃ K, ∀ i ≥ K, ‖sh ((β i - b : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have hl : l.Prime := Fact.out
  have hch := tilt_charP D
  have hfr : Function.Bijective (frobenius B l) := by
    have e : (frobenius B l : B → B) = fun a => a ^ l := funext fun a => by simp [frobenius_def]
    rw [e]; exact hT.perf
  let E := RingEquiv.ofBijective (frobenius B l) hfr
  let g : B →+* B := (E.symm : B →+* B)
  have hg1 : ∀ y, g y ^ l = y := by
    intro y
    have h := E.apply_symm_apply y
    rw [RingEquiv.ofBijective_apply, frobenius_def] at h
    exact h
  have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  have hlw := norm_prime_le_norm_uniformizer D
  have hnrm : ∀ n (x : B), ‖sh ((⇑g)^[n] x)‖ ^ (l ^ n) = ‖sh x‖ := by
    intro n x; rw [← norm_pow, ← map_pow, iterate_root_pow_eq_self g hg1]
  have hnO : ∀ n (x : B), x ∈ O → (⇑g)^[n] x ∈ O := by
    intro n x hx
    rw [hT.mem]
    have h := (hT.mem x).1 hx
    rw [← hnrm n] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hl.ne_zero)).1 h
  have hcs : ∀ n, CauchySeq (fun i => sh ((⇑g)^[n] (β i : B))) := by
    intro n
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hw1
    obtain ⟨K, hK⟩ := hc (l ^ (n + m))
    refine ⟨K, fun i hi => ?_⟩
    rw [dist_eq_norm]
    let x : O := ⟨(⇑g)^[n + m] (β i), hnO _ _ (β i).2⟩
    let y : O := ⟨(⇑g)^[n + m] (β K), hnO _ _ (β K).2⟩
    have hxy : ‖sh ((x - y : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
      have e : ((x - y : O) : B) = (⇑g)^[n + m] ((β i - β K : O) : B) := by
        show (⇑g)^[n + m] (β i : B) - (⇑g)^[n + m] (β K : B) = (⇑g)^[n + m] ((β i : B) - (β K : B))
        rw [ringHom_iterate_map_sub]
      rw [e]
      have h1 := hK i hi K le_rfl
      rw [← hnrm (n + m)] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hw0.le (pow_ne_zero _ hl.ne_zero)).1 h1
    have h2 := norm_sharp_sub_sharp_le_of_norm_sharp_sub_le D te θ hB x y hxy
    have h3 := norm_pow_prime_pow_sub_le (β := sh (y : B)) ((hT.mem _).1 y.2) hw0.le hw1.le hlw h2 m
    rw [← map_pow, ← map_pow] at h3
    have ex : ((x : B)) ^ (l ^ m) = (⇑g)^[n] (β i) := iterate_root_add_pow g hg1 n m _
    have ey : ((y : B)) ^ (l ^ m) = (⇑g)^[n] (β K) := iterate_root_add_pow g hg1 n m _
    rw [ex, ey] at h3
    calc _ ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1) := h3
      _ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := pow_le_pow_of_le_one hw0.le hw1.le (by omega)
      _ < ε := hm
  choose ξ hξ using fun n => cauchySeq_tendsto_of_complete (hcs n)
  have hcomp : ∀ n, ξ (n + 1) ^ l = ξ n := by
    intro n
    have h1 := (hξ (n + 1)).pow l
    have e : (fun i => sh ((⇑g)^[n + 1] (β i : B)) ^ l) = fun i => sh ((⇑g)^[n] (β i : B)) := by
      funext i
      rw [← map_pow]
      congr 1
      have := iterate_root_add_pow g hg1 n 1 (β i : B)
      rwa [pow_one] at this
    rw [e] at h1
    exact tendsto_nhds_unique h1 (hξ n)
  obtain ⟨a, ha, -⟩ := hT.sys ξ hcomp
  have hξ0 : ‖ξ 0‖ ≤ 1 := by
    refine le_of_tendsto (hξ 0).norm (Eventually.of_forall fun i => ?_)
    exact (hT.mem _).1 (hnO 0 _ (β i).2)
  have ha0 : sh a = ξ 0 := ha 0 a (by simp)
  have haO : a ∈ O := (hT.mem a).2 (by rw [ha0]; exact hξ0)
  refine ⟨⟨a, haO⟩, fun N => ?_⟩
  have hsa : sh ((⇑g)^[N] a) = ξ N := ha N _ (iterate_root_pow_eq_self g hg1 N a)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (hξ N) _ hw0
  refine ⟨K, fun i hi => ?_⟩
  let x : O := ⟨(⇑g)^[N] (β i), hnO _ _ (β i).2⟩
  let y : O := ⟨(⇑g)^[N] a, hnO N a haO⟩
  have h1 : ‖sh ((x - y : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
    refine (norm_sharp_sub_le_max D te θ hB x y).trans (max_le ?_ le_rfl)
    have h2 := hK i hi
    rw [dist_eq_norm] at h2
    show ‖sh ((⇑g)^[N] (β i : B)) - sh ((⇑g)^[N] a)‖ ≤ _
    rw [hsa]
    exact h2.le
  have e : ((x - y : O) : B) = (⇑g)^[N] ((β i : B) - a) := (ringHom_iterate_map_sub g N _ _).symm
  show ‖sh ((β i : B) - a)‖ ≤ _
  rw [← hnrm N, ← e]
  calc ‖sh ((x - y : O) : B)‖ ^ (l ^ N) ≤ ‖(ϖ : ℂ_[l])‖ ^ (l ^ N) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ ≤ ‖(ϖ : ℂ_[l])‖ ^ N := pow_le_pow_of_le_one hw0.le hw1.le (Nat.lt_pow_self hl.one_lt).le
end P1Cc
end PadicSections.G.LocalCurveModels
