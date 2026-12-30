import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic
set_option autoImplicit false
open Filter Topology ComplexConjugate
namespace ArtinGaloisProofs.MeromorphicConjFunctionalEquation

theorem eventually_codiscrete_comp_homeomorph₂ (h : ℂ ≃ₜ ℂ) {P : ℂ → Prop} (hP : ∀ᶠ z in codiscrete ℂ, P z) :
    ∀ᶠ x in codiscrete ℂ, P (h x) := by
  rw [Filter.Eventually, mem_codiscrete] at hP ⊢
  intro x
  have h1 := hP (h x)
  rw [disjoint_principal_right, compl_compl] at h1 ⊢
  have ht : Tendsto h (𝓝[≠] x) (𝓝[≠] (h x)) := (h.map_punctured_nhds_eq x).le
  exact ht h1

theorem mero_conj {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) :
    MeromorphicOn (fun z => conj (f (conj z))) Set.univ := by
  intro z _
  obtain ⟨n, hn⟩ := hf (conj z) trivial
  refine ⟨n, ?_⟩
  have e : (fun w => (w - z) ^ n • conj (f (conj w))) =
      conj ∘ (fun w => (w - conj z) ^ n • f w) ∘ conj := by
    funext w; simp [smul_eq_mul, map_pow, map_sub]
  rw [e]
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hn ⊢
  have ht : Tendsto (fun y : ℂ => conj y) (𝓝 z) (𝓝 (conj z)) := Complex.continuous_conj.tendsto z
  filter_upwards [ht.eventually hn] with y hy
  exact differentiableAt_conj_conj_iff.2 hy

theorem mero_eq_right {f g : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (hg : MeromorphicOn g Set.univ)
    (x₀ : ℝ) (h : ∀ s : ℂ, x₀ < s.re → f s = g s) : ∀ᶠ s in codiscrete ℂ, f s = g s := by
  have hd : MeromorphicOn (f - g) Set.univ := hf.sub hg
  have hall : ∀ u : (Set.univ : Set ℂ), meromorphicOrderAt (f - g) u = ⊤ := by
    by_contra hc
    push Not at hc
    have := (hd.exists_meromorphicOrderAt_ne_top_iff_forall isConnected_univ).1 hc
    apply this ⟨((x₀ + 1 : ℝ) : ℂ), trivial⟩
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {s : ℂ | x₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {s : ℂ | x₀ < s.re} ∈ 𝓝 ((x₀ + 1 : ℝ) : ℂ) := hopen.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hmem] with s hs
    simp [h s hs]
  rw [Filter.Eventually, mem_codiscrete]
  intro x
  rw [disjoint_principal_right, compl_compl]
  have := meromorphicOrderAt_eq_top_iff.1 (hall ⟨x, trivial⟩)
  filter_upwards [this] with s hs
  simpa [sub_eq_zero] using hs

theorem mero_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s₀ : ℂ) (h0 : f s₀ ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, f s ≠ 0 := by
  have hm : MeromorphicOn f Set.univ := fun x _ => (hf.analyticAt x).meromorphicAt
  have h1 : meromorphicOrderAt f s₀ ≠ ⊤ := by
    intro htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have t1 : Tendsto f (𝓝[≠] s₀) (𝓝 (f s₀)) :=
      (hf.continuous.tendsto s₀).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto f (𝓝[≠] s₀) (𝓝 0) := tendsto_const_nhds.congr' (htop.mono fun z hz => hz.symm)
    exact h0 (tendsto_nhds_unique t1 t2)
  have hall := (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hm isConnected_univ).1
    ⟨⟨s₀, trivial⟩, h1⟩
  have := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hm (fun u _ => hall ⟨u, trivial⟩)
  simpa [codiscrete] using this

end ArtinGaloisProofs.MeromorphicConjFunctionalEquation
