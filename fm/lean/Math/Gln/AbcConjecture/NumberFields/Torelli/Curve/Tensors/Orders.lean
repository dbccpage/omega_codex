import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.Derivatives

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

theorem basic_ord_deriv {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) {m : ℤ} (hm : meromorphicOrderAt f c = m)
    (h0 : m ≠ 0) : meromorphicOrderAt (deriv f) c = (m - 1 : ℤ) := by
  obtain ⟨g, hg, hgc, e⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hm
  have hg' := hg.deriv
  set k : ℂ → ℂ := fun u => (m : ℂ) * g u + (u - c) * deriv g u with hk
  have hka : AnalyticAt ℂ k c := (analyticAt_const.mul hg).add ((analyticAt_id.sub analyticAt_const).mul hg')
  have hkc : k c ≠ 0 := by simp [hk, hgc, h0]
  refine (meromorphicOrderAt_eq_int_iff hf.deriv).2 ⟨k, hka, hkc, ?_⟩
  rw [eventually_nhdsWithin_iff]
  have e2 : ∀ᶠ u in 𝓝 c, u ≠ c → f =ᶠ[𝓝 u] fun z => (z - c) ^ m • g z := by
    rw [eventually_nhdsWithin_iff] at e
    filter_upwards [e.eventually_nhds] with u hu hne
    filter_upwards [hu, isOpen_ne.mem_nhds hne] with w hw hw' using hw hw'
  filter_upwards [e2, hg.eventually_analyticAt] with u hu hga hne
  have hne' : u - c ≠ 0 := sub_ne_zero.2 hne
  rw [(hu hne).deriv_eq]
  have hd1 : HasDerivAt (fun z => (z - c) ^ m) ((m : ℂ) * (u - c) ^ (m - 1)) u :=
    (hasDerivAt_zpow m (u - c) (Or.inl hne')).comp_sub_const u c
  have hd : HasDerivAt (fun z => (z - c) ^ m * g z) ((m : ℂ) * (u - c) ^ (m - 1) * g u + (u - c) ^ m * deriv g u) u :=
    hd1.mul hga.differentiableAt.hasDerivAt
  simp only [smul_eq_mul]
  rw [hd.deriv, hk]
  have : (u - c) ^ m = (u - c) ^ (m - 1) * (u - c) := by
    rw [← zpow_add_one₀ hne']; ring_nf
  rw [this]; ring

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem ord_congr (e : a =ᶠ[𝓝[≠] P] b) : S.ord p a P = S.ord p b P := meromorphicOrderAt_congr (chartCoeff_congr_punctured e)

theorem ord_mul (h : S.IsMeromorphicTensorAt p a P) (h' : S.IsMeromorphicTensorAt p' b P) :
    S.ord (p + p') (fun Q => a Q * b Q) P = S.ord p a P + S.ord p' b P := by
  unfold ord
  rw [meromorphicOrderAt_congr (chartCoeff_mul_type_zero.filter_mono nhdsWithin_le_nhds)]
  exact meromorphicOrderAt_mul h h'

theorem ord_inv : S.ord (-p) (fun Q => (a Q)⁻¹) P = -S.ord p a P := by
  unfold ord; rw [chartCoeff_inv_type_zero]; exact meromorphicOrderAt_inv

theorem ord_const_mul {r : ℂ} (hr : r ≠ 0) : S.ord p (fun Q => r * a Q) P = S.ord p a P := by
  unfold ord; rw [chartCoeff_const_mul₂]
  have : (fun u => r * S.rd p 0 a P u) = r • S.rd p 0 a P := by funext u; simp
  rw [this, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hr]

theorem min_le_ord_add (h : S.IsMeromorphicTensorAt p a P) (h' : S.IsMeromorphicTensorAt p b P) :
    min (S.ord p a P) (S.ord p b P) ≤ S.ord p (fun Q => a Q + b Q) P := by
  unfold ord; rw [chartCoeff_add]; exact meromorphicOrderAt_add h h'

theorem chartCoeff_eq_zero_iff {u : ℂ} (hu : u ∈ (chartAt ℂ P).target) : S.rd p q a P u = 0 ↔ a (S.loc P u) = 0 := by
  have hj := (param_loc P).jac_ne hu
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (zpow_ne_zero _ hj)
    · exact absurd h1 (zpow_ne_zero _ ((map_ne_zero _).2 hj))
  · intro h; simp [rd, pull, h]

theorem ord_eq_top_iff : S.ord p a P = ⊤ ↔ a =ᶠ[𝓝[≠] P] 0 := by
  unfold ord; rw [meromorphicOrderAt_eq_top_iff]
  show _ ↔ ∀ᶠ Q in 𝓝[≠] P, a Q = 0
  rw [← map_loc_nhdsNE P, eventually_map]
  refine eventually_congr ?_
  filter_upwards [(basic_tgt P).filter_mono nhdsWithin_le_nhds] with u hu using chartCoeff_eq_zero_iff hu

theorem ord_del (h : S.IsMeromorphicTensorAt 0 a P) {m : ℤ} (hm : S.ord 0 a P = m) (h0 : m ≠ 0) :
    S.ord 1 (S.del 0 a) P = (m - 1 : ℤ) := by
  unfold ord
  rw [meromorphicOrderAt_congr h.chartCoeff_del_eventuallyEq_deriv]
  exact basic_ord_deriv h hm h0

theorem HolAt.ord_nonneg (h : S.HolAt p a P) : 0 ≤ S.ord p a P := AnalyticAt.meromorphicOrderAt_nonneg h

theorem HolAt.ord_pos_iff (h : S.HolAt p a P) : 0 < S.ord p a P ↔ a P = 0 := by
  have h' : AnalyticAt ℂ (S.rd p 0 a P) (S.pt P) := h
  unfold ord
  rw [AnalyticAt.meromorphicOrderAt_eq h', ← chartCoeff_center p 0 a P]
  constructor
  · intro hp; by_contra hne; rw [h'.analyticOrderAt_eq_zero.2 hne] at hp; simp at hp
  · intro h0
    have hne : analyticOrderAt (S.rd p 0 a P) (S.pt P) ≠ 0 := fun e => (h'.analyticOrderAt_eq_zero.1 e) h0
    generalize analyticOrderAt (S.rd p 0 a P) (S.pt P) = k at hne ⊢
    induction k using ENat.recTopCoe with
    | top => simp
    | coe k => simp at hne ⊢; omega

end Surf
end AbcNumberFields.Torelli
