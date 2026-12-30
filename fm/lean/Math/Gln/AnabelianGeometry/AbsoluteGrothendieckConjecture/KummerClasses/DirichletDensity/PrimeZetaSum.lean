import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DirichletDensity.Basic
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂
open NumberField IsDedekindDomain
noncomputable section

theorem th_sum_fib {α : Type*} (u : Finset α) (f : α → ℕ) (h : α → ℝ) (g : ℕ → ℝ)
    (T : Set ℕ) (d : ℕ) (hT : ∀ a ∈ u, f a ∈ T) (hhg : ∀ a ∈ u, h a ≤ g (f a))
    (hg : ∀ n, 0 ≤ g n) (hgs : Summable g)
    (exists_place_above₆ : ∀ n, (u.filter (fun a => f a = n)).card ≤ d) :
    ∑ a ∈ u, h a ≤ (d : ℝ) * ∑' n : T, g n := by
  classical
  calc ∑ a ∈ u, h a ≤ ∑ a ∈ u, g (f a) := Finset.sum_le_sum hhg
    _ = ∑ n ∈ u.image f, (u.filter (fun a => f a = n)).card • g n := Finset.sum_comp g f
    _ ≤ ∑ n ∈ u.image f, (d : ℝ) * T.indicator g n := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
        rw [Set.indicator_of_mem (hT a ha), nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast exists_place_above₆ (f a)) (hg _)
    _ = (d : ℝ) * ∑ n ∈ u.image f, T.indicator g n := (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) * ∑' n, T.indicator g n :=
        mul_le_mul_of_nonneg_left ((hgs.indicator T).sum_le_tsum _
          (fun n _ => Set.indicator_nonneg (fun n _ => hg n) n)) (Nat.cast_nonneg _)
    _ = (d : ℝ) * ∑' n : T, g n := by rw [tsum_subtype]

variable {K : Type} [Field K] [NumberField K]

theorem th_split {s : ℝ} (hsum : Summable fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) (P : Set (HeightOneSpectrum (𝓞 K))) :
    NumberField.Set.primeIdealZetaSum P s + NumberField.Set.primeIdealZetaSum Pᶜ s =
      NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s := by
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    NumberField.Set.primeIdealZetaSum_def,
    tsum_univ fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)]
  exact (hsum.subtype P).tsum_add_tsum_compl (hsum.subtype Pᶜ)
