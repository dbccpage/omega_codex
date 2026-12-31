import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FunctionalEquation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.ArchimedeanFactor
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.feC

lemma meromorphic_eventually_zero_codiscrete {D : ℂ → ℂ} (hD : MeromorphicOn D Set.univ) {V : Set ℂ} (hV : IsOpen V)
    (hne : V.Nonempty) (h0 : ∀ u ∈ V, D u = 0) : ∀ᶠ u in codiscrete ℂ, D u = 0 := by
  obtain ⟨x, hx⟩ := hne
  have hx0 : meromorphicOrderAt D x = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hV.mem_nhds hx) fun u hu => h0 u hu)
  have hall : ∀ y, meromorphicOrderAt D y = ⊤ := by
    intro y
    by_contra hy
    exact hD.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ y)
      (Set.mem_univ x) hy hx0
  show {u | D u = 0} ∈ codiscrete ℂ
  rw [mem_codiscrete]
  intro y
  rw [Filter.disjoint_principal_right, compl_compl]
  exact meromorphicOrderAt_eq_top_iff.1 (hall y)

lemma mero_Gamma (x : ℂ) : MeromorphicAt Gamma x := by
  have h : MeromorphicAt (fun s : ℂ => ((Gamma s)⁻¹)⁻¹) x :=
    ((differentiable_one_div_Gamma.analyticAt x).meromorphicAt).inv
  simpa using h

lemma meromorphicAt_gammaProduct (μ : Multiset ℂ) (x : ℂ) : MeromorphicAt (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ) x := by
  induction μ using Multiset.induction_on with
  | empty =>
    have : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct 0 = fun _ => (1 : ℂ) := by funext u; simp [ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct]
    rw [this]; exact MeromorphicAt.const 1 x
  | cons m μ ih =>
    have : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct (m ::ₘ μ) = fun u => (2 * (2 * Real.pi : ℂ) ^ (-(1 / 2 + u + m)) *
        Gamma (1 / 2 + u + m)) * ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u := by
      funext u; simp [ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct, Multiset.map_cons, Multiset.prod_cons]
    rw [this]
    have h2 : Differentiable ℂ fun u : ℂ => (2 * Real.pi : ℂ) ^ (-(1 / 2 + u + m)) := by
      apply Differentiable.const_cpow (by fun_prop)
      left; exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hg : MeromorphicAt (fun u : ℂ => Gamma (1 / 2 + u + m)) x := by
      have := (mero_Gamma (1 / 2 + x + m)).comp_analyticAt (g := fun u : ℂ => 1 / 2 + u + m) (x := x)
        (by fun_prop)
      exact this
    exact (((MeromorphicAt.const 2 x).mul ((h2.analyticAt x).meromorphicAt)).mul hg).mul ih

lemma mero_E {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, qq i ≠ 0) (x : ℂ) :
    MeromorphicAt (fun u : ℂ => ∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) x := by
  have : (fun u : ℂ => ∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) = ∏ i, fun u : ℂ => (1 - α i * (qq i : ℂ) ^ (-u))⁻¹ := by
    funext u; simp [Finset.prod_apply]
  rw [this]
  apply MeromorphicAt.prod
  intro i _
  have hd : Differentiable ℂ fun u : ℂ => 1 - α i * (qq i : ℂ) ^ (-u) := by
    apply Differentiable.sub (by fun_prop)
    apply Differentiable.const_mul
    apply Differentiable.const_cpow (by fun_prop)
    left; exact_mod_cast hq i
  exact ((hd.analyticAt x).meromorphicAt).inv

end ArtinGaloisProofs.feC
