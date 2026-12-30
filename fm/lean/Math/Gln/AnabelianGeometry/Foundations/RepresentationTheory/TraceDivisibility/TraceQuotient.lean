import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.CoefficientExtraction
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
open KOfA KOfC
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {dg : (n : ℕ+) → G →* Multiplicative (ZMod n)} {χ : (PadicAlgCl p)ˣ → G →* (PadicAlgCl p)ˣ}

theorem quo (hdiv : SymmetricFunctionAlgebra.Div) (h2 : K2) (hχ : IsChi dg χ) {H : Set G} (hH : ∀ g ∈ H, HasProfiniteDegree dg g 0) (Z : Subring (PadicAlgCl p))
    {κ ι : Type} [Fintype κ] [Nonempty κ] [Fintype ι] (y : κ → (PadicAlgCl p)ˣ) (b : κ → Z) (hb : ∀ k, IsUnit (b k))
    (hy : ∀ k k', IsOfFinOrder (y k / y k') → k = k') (u : ι → (PadicAlgCl p)ˣ) (a : ι → Z)
    (ny : ∀ k, ‖(y k).1‖ = 1) (nu : ∀ i, ‖(u i).1‖ = 1) {N : ℕ} (τ : Fin N → MatrixRepresentation₂ (PadicAlgCl p) G) (c : ι → Fin N)
    (hτ : ∀ q, (τ q).HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H) ∧ (τ q).Irr)
    (hne : ∀ a b (v : (PadicAlgCl p)ˣ), ‖v.1‖ = 1 → (∀ g, (τ a).tr g = χ v g * (τ b).tr g) → a = b)
    (d : ℕ+) (hS : Function.Surjective (dg d))
    (h : ∀ (g : G) (s : ℕ), dg d g = Multiplicative.ofAdd (s : ZMod d) → ∃ m, ∀ j,
      ∑ i, (a i).1 * (u i).1 ^ (s + d * j) * (τ (c i)).tr g = (∑ k, (b k).1 * (y k).1 ^ (s + d * j)) * ev m j) :
    ∃ (M : ℕ) (σ : Fin M → MatrixRepresentation₂ (PadicAlgCl p) G) (e : Fin M → Z), (∀ l, (σ l).HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H)) ∧ ∀ g n, HasProfiniteDegree dg g n →
      ∑ i, (a i).1 * (u i).1 ^ n * (τ (c i)).tr g = (∑ k, (b k).1 * (y k).1 ^ n) * ∑ l, (e l).1 * (σ l).tr g := by
  obtain ⟨cc, c1, c2⟩ := h2 _ G d (dg d) N (fun q => (τ q).1) (fun q => (τ q).2) hS (fun q => (hτ q).2) fun i j ψ hψ => by
    let v := ψ.toHomUnits (Multiplicative.ofAdd 1)
    have hv : ∀ n : ℕ, v ^ n = ψ.toHomUnits (Multiplicative.ofAdd (n : ZMod d)) := fun n => by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
    have hd : v ^ (d : ℕ) = 1 := by rw [hv]; simp
    have nv : ‖v.1‖ = 1 := by
      have := congrArg (fun x : (PadicAlgCl p)ˣ => ‖x.1‖) hd
      simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) d.ne_zero).mp this
    refine hne i j v nv fun g => ?_
    have e : dg d g = Multiplicative.ofAdd (((dg d g).toAdd.val : ℕ) : ZMod d) := by simp
    rw [hχ.tor v nv g d _ hd e, hv, ← e]
    exact hψ g
  let a' : Fin N → ι → Z := fun q i => if c i = q then a i else 0
  have sp : ∀ g n, ∑ i, (a i).1 * (u i).1 ^ n * (τ (c i)).tr g = ∑ q, (∑ i, (a' q i).1 * (u i).1 ^ n) * (τ q).tr g := fun g n => by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [a', apply_ite Subtype.val]
  simp only [sp] at h ⊢
  choose μ _ v e v1 v2 using fun q => KOfF.exists_powerSum_quotient hdiv Z y b hb hy u (a' q) ny nu (cc q) d d.pos (c1 q) fun s hs =>
    extract _ (fun q => (τ q).tr) (fun q j => ∑ i, (a' q i).1 * (u i).1 ^ (s + d * j)) _ (fun g => h g s) q
      fun t ht => (c2 s).2 t ht q hs
  let ε := (Fintype.equivFin (Σ q, μ q)).symm
  refine ⟨_, fun t => (τ (ε t).1).tw (χ (v _ (ε t).2)), fun t => e _ (ε t).2,
    fun t => MatrixRepresentation₂.tw_in (hτ _).1 (memH hχ hH _ (v1 _ _)), fun g n hg => ?_⟩
  rw [ε.sum_comp fun t => (e _ t.2).1 * ((τ t.1).tw (χ (v _ t.2))).tr g, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [MatrixRepresentation₂.tw_tr, ← mul_assoc, ← Finset.sum_mul, hχ.deg _ (v1 _ _) g n hg, Units.val_pow_eq_pow_val]
  by_cases hc : cc q ∣ n
  · rw [v2 q n hc]
  · have : (τ q).tr g = 0 := (c2 n).1 q g (hg d) hc
    simp [this]
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
