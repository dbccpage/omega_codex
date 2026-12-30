import Gln.AutomorphicForms.GeneralLinear.TraceMeans.Statement

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceMeansLimitLaw
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

variable {k : Type} [Field k] [NumberField k]

def Bd (S : Finset (Pl k)) (φ : Pl k → ℂ) : Prop := ∃ C : ℝ, ∀ v ∉ S, ‖φ v‖ ≤ C

theorem mean_congr (S : Finset (Pl k)) {φ ψ : Pl k → ℂ} (h : ∀ v ∉ S, φ v = ψ v) : mean S φ = mean S ψ := by
  funext σ
  unfold mean
  congr 1
  apply tsum_congr
  intro v
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv, h v hv]

theorem summable_log_weighted_off_finset (q2 : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) {φ : Pl k → ℂ} (hb : Bd S φ) {σ : ℝ}
    (hs : Summable fun v : Pl k => Real.log (q v) * q v ^ (-σ)) :
    Summable fun v => if v ∈ S then (0 : ℂ) else φ v * (Real.log (q v) * q v ^ (-σ) : ℝ) := by
  obtain ⟨C, hC⟩ := hb
  refine Summable.of_norm_bounded (g := fun v => |C| * (Real.log (q v) * q v ^ (-σ))) (hs.mul_left |C|) ?_
  intro v
  have h0 : 0 ≤ Real.log (q v) * q v ^ (-σ) :=
    mul_nonneg (Real.log_nonneg (by linarith [q2 v])) (Real.rpow_nonneg (by linarith [q2 v]) _)
  by_cases hv : v ∈ S
  · simp only [if_pos hv, norm_zero]
    exact mul_nonneg (abs_nonneg _) h0
  · simp only [if_neg hv]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right ((hC v hv).trans (le_abs_self _)) h0

theorem mean_add (q2 : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) {φ ψ : Pl k → ℂ} (hφ : Bd S φ) (hψ : Bd S ψ) {σ : ℝ}
    (hs : Summable fun v : Pl k => Real.log (q v) * q v ^ (-σ)) :
    mean S (fun v => φ v + ψ v) σ = mean S φ σ + mean S ψ σ := by
  unfold mean
  rw [← mul_add, ← (summable_log_weighted_off_finset q2 S hφ hs).tsum_add (summable_log_weighted_off_finset q2 S hψ hs)]
  congr 1
  apply tsum_congr
  intro v
  by_cases hv : v ∈ S <;> simp [hv, add_mul]

theorem norm_multiset_sum_le_card (s : Multiset ℂ) : (∀ z ∈ s, ‖z‖ = 1) → ‖s.sum‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons z s ih =>
    intro h
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have h2 := h z (Multiset.mem_cons_self z s)
    push_cast
    linarith [norm_add_le z s.sum]

theorem bd_tr (api : satakeSystemTheory.CuspClosureRules k) (S : Finset (Pl k)) (c : Sys k) (hc : satakeSystemTheory.Cusp S c) (h1 : ∀ v ∉ S, ∀ z ∈ c v, ‖z‖ = 1) :
    ∃ n : ℕ, ∀ v ∉ S, ‖(c v).sum‖ ≤ n := by
  obtain ⟨n, -, hn⟩ := api.card S c hc
  exact ⟨n, fun v hv => by rw [← hn v hv]; exact norm_multiset_sum_le_card _ (h1 v hv)⟩

theorem bounded_and_tendsto_mean_multiset_sum (q2 : ∀ v : Pl k, 2 ≤ q v) (hm : St_mean) (api : satakeSystemTheory.CuspClosureRules k) (S : Finset (Pl k)) (m : Multiset (Sys k)) :
    (∀ c ∈ m, satakeSystemTheory.Cusp S c ∧ ∀ v ∉ S, ∀ z ∈ c v, ‖z‖ = 1) →
    Bd S (fun v => (m.map fun c => (c v).sum).sum) ∧
      ∃ n : ℕ, Tendsto (mean S fun v => (m.map fun c => (c v).sum).sum) (𝓝[>] 1) (𝓝 (n : ℂ)) := by
  induction m using Multiset.induction_on with
  | empty =>
    intro _
    refine ⟨⟨0, by simp⟩, 0, ?_⟩
    have : (mean S fun v => ((0 : Multiset (Sys k)).map fun c => (c v).sum).sum) = fun _ => 0 := by
      funext σ; simp [mean]
    rw [this]; simp
  | cons c m ih =>
    intro h
    obtain ⟨hB, n, hn⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨hc, h1⟩ := h c (Multiset.mem_cons_self c m)
    obtain ⟨N, hN⟩ := bd_tr api S c hc h1
    have hBc : Bd S fun v => (c v).sum := ⟨N, hN⟩
    obtain ⟨C, hC⟩ := hB
    refine ⟨⟨N + C, fun v hv => ?_⟩, (if EqOff S c SatakeSystemBackground.one then 1 else 0) + n, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add (hN v hv) (hC v hv))
    · have t := (hm k S).2 c SatakeSystemBackground.one hc (api.one S) (fun v hv z hz => by
        rcases Multiset.mem_add.1 hz with hz | hz
        · exact h1 v hv z hz
        · simp only [SatakeSystemBackground.one, Multiset.mem_singleton] at hz
          simp [hz])
      have e1 : (mean S fun v => (c v).sum * conj (SatakeSystemBackground.one v).sum) = mean S fun v => (c v).sum := by
        congr 1; funext v; simp [SatakeSystemBackground.one]
      rw [e1] at t
      have t2 := t.add hn
      have e2 : ((if EqOff S c SatakeSystemBackground.one then (1 : ℂ) else 0) + (n : ℂ)) = (((if EqOff S c SatakeSystemBackground.one then 1 else 0) + n : ℕ) : ℂ) := by
        split_ifs <;> simp
      rw [e2] at t2
      refine t2.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with σ hσ
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (mean_add q2 S hBc ⟨C, hC⟩ ((hm k S).1 σ hσ)).symm

theorem prod_map_flatMap {ι β : Type} (l : List ι) (F : ι → List β) (g : β → ℂ) :
    ((l.flatMap F).map g).prod = (l.map fun i => ((F i).map g).prod).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.flatMap_cons, ih]

def wd {r : ℕ} (a : Fin r → Sys k) (e e' : Fin r → ℕ) : List (Sys k) :=
  (List.finRange r).flatMap fun i => List.replicate (e i) (a i) ++ List.replicate (e' i) (SatakeSystemBackground.cj (a i))

theorem wd_prod {r : ℕ} (a : Fin r → Sys k) (e e' : Fin r → ℕ) (v : Pl k) :
    ((wd a e e').map fun c => (c v).sum).prod = ∏ i, (a i v).sum ^ e i * conj (a i v).sum ^ e' i := by
  rw [wd, prod_map_flatMap, Fin.prod_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [SatakeSystemBackground.cj, map_multiset_sum]
