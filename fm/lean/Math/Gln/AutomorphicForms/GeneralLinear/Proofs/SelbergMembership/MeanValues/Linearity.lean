import Gln.AutomorphicForms.GeneralLinear.Proofs.TraceMeans.TraceMonomials
import Gln.AutomorphicForms.GeneralLinear.Proofs.TraceMeans.TraceBounds

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_pol
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

variable {k : Type} [Field k] [NumberField k]

def Good (S : Finset (Pl k)) (c : SatakeSystemBackground.Sys k) : Prop := satakeSystemTheory.Cusp S c ∧ ∀ v ∉ S, ∀ z ∈ c v, ‖z‖ = 1
def nf (S : Finset (Pl k)) (c : SatakeSystemBackground.Sys k) : SatakeSystemBackground.Sys k := fun v => if v ∈ S then 0 else c v
def tr (c : SatakeSystemBackground.Sys k) : Pl k → ℂ := fun v => (c v).sum
def GG (S : Finset (Pl k)) : Set (SatakeSystemBackground.Sys k) := {c | Good S c ∧ ∀ v ∈ S, c v = 0}
def AA (S : Finset (Pl k)) : Submodule ℤ (Pl k → ℂ) := Submodule.span ℤ (tr '' GG S)

theorem nf_mem {S : Finset (Pl k)} {c : SatakeSystemBackground.Sys k} (h : Good S c) : nf S c ∈ GG S := by
  obtain ⟨⟨f, hf⟩, h1⟩ := h
  refine ⟨⟨⟨f, fun v hv => ?_⟩, fun v hv => ?_⟩, fun v hv => ?_⟩
  · simp only [nf, if_neg hv]; exact hf v hv
  · simp only [nf, if_neg hv]; exact h1 v hv
  · simp only [nf, if_pos hv]

theorem multiset_sum_trace_mem_of_good {S : Finset (Pl k)} (m : Multiset (SatakeSystemBackground.Sys k)) : (∀ c ∈ m, Good S c) →
    (fun v => if v ∈ S then (0 : ℂ) else (m.map fun c => (c v).sum).sum) ∈ AA S := by
  induction m using Multiset.induction_on with
  | empty =>
    intro _
    have : (fun v => if v ∈ S then (0 : ℂ) else ((0 : Multiset (SatakeSystemBackground.Sys k)).map fun c => (c v).sum).sum) = 0 := by
      funext v; simp
    rw [this]; exact zero_mem _
  | cons c m ih =>
    intro h
    have h1 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have h2 : tr (nf S c) ∈ AA S := Submodule.subset_span ⟨_, nf_mem (h c (Multiset.mem_cons_self c m)), rfl⟩
    have e : (fun v => if v ∈ S then (0 : ℂ) else ((c ::ₘ m).map fun c => (c v).sum).sum)
        = tr (nf S c) + fun v => if v ∈ S then (0 : ℂ) else (m.map fun c => (c v).sum).sum := by
      funext v
      by_cases hv : v ∈ S <;> simp [tr, nf, hv]
    rw [e]; exact add_mem h2 h1

theorem mul_mem (hw : St_word) {S : Finset (Pl k)} (hP : ProdOff satakeSystemTheory S) {c : SatakeSystemBackground.Sys k} (hc : Good S c) {x : Pl k → ℂ}
    (hx : x ∈ AA S) : x * tr c ∈ AA S := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d, hd, rfl⟩ := hy
    obtain ⟨m, h1, h2⟩ := hw k S [d, c] hP (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hd.1
      · exact hc)
    have e : tr d * tr c = fun v => if v ∈ S then (0 : ℂ) else (m.map fun c => (c v).sum).sum := by
      funext v
      by_cases hv : v ∈ S
      · simp [tr, hv, hd.2 v hv]
      · rw [if_neg hv, ← h2 v hv]; simp [tr]
    rw [e]; exact multiset_sum_trace_mem_of_good m h1
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul n y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n hy

theorem good_conj₂ (api : satakeSystemTheory.CuspClosureRules k) {S : Finset (Pl k)} {c : SatakeSystemBackground.Sys k} (hc : Good S c) : Good S (SatakeSystemBackground.cj c) := by
  refine ⟨api.cj S _ hc.1, fun v hv z hz => ?_⟩
  simp only [SatakeSystemBackground.cj, Multiset.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [RCLike.norm_conj]; exact hc.2 v hv y hy

theorem pol_mem (hw : St_word) (api : satakeSystemTheory.CuspClosureRules k) {S : Finset (Pl k)} (hP : ProdOff satakeSystemTheory S) {r : ℕ} (a : Fin r → SatakeSystemBackground.Sys k)
    (ha : ∀ i, Good S (a i)) (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) :
    (fun v => if v ∈ S then (0 : ℂ) else MvPolynomial.aeval (Sum.elim (fun i => (a i v).sum) fun i => conj (a i v).sum) P) ∈ AA S := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h1 : tr (nf S SatakeSystemBackground.one) ∈ AA S := Submodule.subset_span ⟨_, nf_mem ⟨api.one S, fun v hv z hz => by
      simp only [SatakeSystemBackground.one, Multiset.mem_singleton] at hz
      simp [hz]⟩, rfl⟩
    have h2 := Submodule.smul_mem _ n h1
    convert h2 using 1
    funext v
    by_cases hv : v ∈ S <;> simp [tr, nf, hv, SatakeSystemBackground.one]
  | add p q hp hq =>
    convert add_mem hp hq using 1
    funext v
    by_cases hv : v ∈ S <;> simp [hv]
  | mul_X p n hp =>
    rcases n with i | i
    · convert mul_mem hw hP (ha i) hp using 1
      funext v
      by_cases hv : v ∈ S <;> simp [hv, tr]
    · convert mul_mem hw hP (good_conj₂ api (ha i)) hp using 1
      funext v
      by_cases hv : v ∈ S <;> simp [hv, tr, SatakeSystemBackground.cj, map_multiset_sum]

theorem mean_sum (q2 : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) {ι : Type} [Fintype ι] (φ : ι → Pl k → ℂ) (n : ι → ℂ)
    (hφ : ∀ i, TraceMeansLimitLaw.Bd S (φ i)) {σ : ℝ} (hs : Summable fun v : Pl k => Real.log (q v) * q v ^ (-σ)) :
    mean S (fun v => ∑ i, n i * φ i v) σ = ∑ i, n i * mean S (φ i) σ := by
  unfold mean
  have h := Summable.tsum_finsetSum (s := Finset.univ) fun i _ => (TraceMeansLimitLaw.summable_log_weighted_off_finset q2 S (hφ i) hs).mul_left (n i)
  simp only [tsum_mul_left] at h
  have e : ∀ i, n i * (((σ - 1 : ℝ) : ℂ) * ∑' v, if v ∈ S then (0 : ℂ) else φ i v * (Real.log (q v) * q v ^ (-σ) : ℝ))
      = ((σ - 1 : ℝ) : ℂ) * (n i * ∑' v, if v ∈ S then (0 : ℂ) else φ i v * (Real.log (q v) * q v ^ (-σ) : ℝ)) := fun i => by ring
  simp only [e]
  rw [← Finset.mul_sum, ← h]
  congr 1
  apply tsum_congr
  intro v
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [if_neg hv, Finset.sum_mul, mul_assoc]

end GeneralLinearForms.Proofs₂.SelbergMembership_pol
