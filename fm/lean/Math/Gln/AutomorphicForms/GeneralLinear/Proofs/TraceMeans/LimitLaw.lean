import Gln.AutomorphicForms.GeneralLinear.Proofs.TraceMeans.TraceMonomials

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceMeansLimitLaw
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

variable {k : Type} [Field k] [NumberField k]

def xx {r : ℕ} (S : Finset (Pl k)) (a : Fin r → Sys k) (v : Pl k) : Fin r → ℂ :=
  if v ∈ S then 0 else fun i => (a i v).sum
def ww (S : Finset (Pl k)) (σ : ℝ) (v : Pl k) : ℝ :=
  if v ∈ S then 0 else (σ - 1) * (Real.log (q v) * q v ^ (-σ))

theorem tr {r : ℕ} (S : Finset (Pl k)) (a : Fin r → Sys k) (ψ : (Fin r → ℂ) → ℂ) (σ : ℝ) :
    ∑' v, ψ (xx S a v) * (ww S σ v : ℂ) = mean S (fun v => ψ fun i => (a i v).sum) σ := by
  unfold mean
  rw [← tsum_mul_left]
  apply tsum_congr
  intro v
  by_cases hv : v ∈ S
  · simp [ww, hv]
  · simp only [xx, ww, if_neg hv]
    push_cast
    ring

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → SatakeSystems.ProductsAndWeakLiftsTransfer → St_mean → St_word → WeightedSumsLimitCriterion → St_law := by
  intro hq ok inp hm hw hsw k _ _ S hP r f a ha
  have q2 := (hq k).1
  have api := ok.api k
  have hc : ∀ i, satakeSystemTheory.Cusp S (a i) := fun i => ⟨f i, (ha i).1⟩
  have mom : ∀ e e' : Fin r → ℕ, ∃ m : ℕ,
      Tendsto (mean S fun v => ∏ i, (a i v).sum ^ e i * conj (a i v).sum ^ e' i) (𝓝[>] 1) (𝓝 (m : ℂ)) := by
    intro e e'
    obtain ⟨m, h1, h2⟩ := hw k S (wd a e e') ((inp k).1 S hP) (by
      intro c hcm
      simp only [wd, List.mem_flatMap, List.mem_append, List.mem_replicate] at hcm
      obtain ⟨i, -, h | h⟩ := hcm
      · rw [h.2]; exact ⟨hc i, (ha i).2⟩
      · rw [h.2]
        refine ⟨api.cj S _ (hc i), fun v hv z hz => ?_⟩
        simp only [SatakeSystemBackground.cj, Multiset.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rw [RCLike.norm_conj]; exact (ha i).2 v hv y hy)
    obtain ⟨-, n, hn⟩ := bounded_and_tendsto_mean_multiset_sum q2 hm api S m h1
    refine ⟨n, ?_⟩
    rw [mean_congr S (ψ := fun v => (m.map fun c => (c v).sum).sum) fun v hv => by rw [← wd_prod, h2 v hv]]
    exact hn
  refine ⟨?_, mom⟩
  intro φ hφ
  choose N hN using fun i => bd_tr api S (a i) (hc i) (ha i).2
  obtain ⟨c, hcl⟩ := hsw (Pl k) ℝ (𝓝[>] 1) r (xx S a) (ww S) (∑ i, (N i : ℝ)) (by
      intro v
      have h0 : (0 : ℝ) ≤ ∑ i, (N i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      by_cases hv : v ∈ S
      · simp [xx, hv, h0]
      · rw [pi_norm_le_iff_of_nonneg h0]
        intro i
        simp only [xx, if_neg hv]
        exact (hN i v hv).trans (Finset.single_le_sum (f := fun i => (N i : ℝ)) (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i)))
    (by
      filter_upwards [eventually_mem_nhdsWithin] with σ hσ
      have hσ' : (1 : ℝ) < σ := hσ
      refine ⟨fun v => ?_, ?_⟩
      · unfold ww
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by linarith) (mul_nonneg (Real.log_nonneg (by linarith [q2 v])) (Real.rpow_nonneg (by linarith [q2 v]) _))
      · refine Summable.of_norm_bounded (((hm k S).1 σ hσ).mul_left (σ - 1)) fun v => ?_
        have h0 : 0 ≤ (σ - 1) * (Real.log (q v) * q v ^ (-σ)) :=
          mul_nonneg (by linarith) (mul_nonneg (Real.log_nonneg (by linarith [q2 v])) (Real.rpow_nonneg (by linarith [q2 v]) _))
        unfold ww
        split_ifs
        · simpa using h0
        · rw [Real.norm_of_nonneg h0])
    (by
      intro e e'
      obtain ⟨m, hm'⟩ := mom e e'
      exact ⟨m, hm'.congr fun σ => (tr S a (fun y => ∏ i, y i ^ e i * conj (y i) ^ e' i) σ).symm⟩)
    φ hφ
  exact ⟨c, hcl.congr fun σ => tr S a φ σ⟩
