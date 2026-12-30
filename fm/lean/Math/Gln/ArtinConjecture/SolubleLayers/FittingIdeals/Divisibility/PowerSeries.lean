import Mathlib
namespace ArtinSoluble.R.Divides
open MvPowerSeries TensorProduct
variable {R σ : Type} [CommRing R]

theorem C_dvd_iff {θ : R} {Z : MvPowerSeries σ R} : C θ ∣ Z ↔ ∀ n, θ ∣ coeff n Z := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨W, rfl⟩ n; simp
  · choose W hW using h
    exact ⟨(W : MvPowerSeries σ R), MvPowerSeries.ext fun n => (hW n).trans (coeff_C_mul n W θ).symm⟩

theorem mem_map_C [IsNoetherianRing R] {q : Ideal R} {t : MvPowerSeries σ R}
    (h2 : ∀ n, coeff n t ∈ q) : t ∈ q.map (C (σ := σ)) := by
  obtain ⟨k, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian q)
  choose a ha using fun n => (Submodule.mem_span_range_iff_exists_fun R).1 (h2 n)
  obtain ⟨b, hb⟩ : ∃ b : Fin k → MvPowerSeries σ R, ∀ i n, coeff n (b i) = a n i :=
    ⟨fun i n => a n i, fun _ _ => rfl⟩
  have : t = ∑ i, b i * C (g i) := by ext n; rw [← ha]; simp [hb]
  rw [this]
  exact sum_mem fun i _ => Ideal.mul_mem_left _ _
    (Ideal.mem_map_of_mem _ (Submodule.subset_span ⟨i, rfl⟩))

theorem coeff_mem_of_support [DecidableEq σ] {N : Type} [AddCommGroup N] [Module R N]
    [Module.Finite R N] (c : (σ →₀ ℕ) → N) (hc : Submodule.span R (Set.range c) = ⊤)
    {q : PrimeSpectrum R} (hs : q ∈ Module.support R N) {t : MvPowerSeries σ R}
    (ht : ∀ n : σ →₀ ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 t • c x.2 = 0) (n) : coeff n t ∈ q.asIdeal := by
  have := (Module.mem_support_iff_nontrivial_residueField_tensorProduct _).1 hs
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : Module.Dual q.1.ResidueField (q.1.ResidueField ⊗[R] N))
  obtain ⟨φ, hφ⟩ : ∃ φ : N →ₗ[R] q.1.ResidueField, φ ≠ 0 :=
    ⟨(LinearMap.liftBaseChangeEquiv q.1.ResidueField).symm ψ, by simpa using hψ⟩
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries σ q.1.ResidueField, ∀ n, coeff n W = φ (c n) :=
    ⟨fun n => φ (c n), fun _ => rfl⟩
  have hW0 : W ≠ 0 := fun h0 => hφ (LinearMap.ext_on_range hc fun n => by simp [← hW, h0])
  have h1 : MvPowerSeries.map (algebraMap R q.1.ResidueField) t * W = 0 := by
    ext n
    simpa [coeff_mul, hW, Algebra.smul_def] using congrArg φ (ht n)
  simpa using congrArg (coeff n) ((mul_eq_zero.1 h1).resolve_right hW0)

theorem C_dvd_of_forall [IsNoetherianRing R] {θ : R} {Z : MvPowerSeries σ R}
    (h : ∀ (q : Ideal R) (z : R), q.IsPrime → (∀ a, a ∈ q ↔ θ ∣ a * z) →
      ∃ t ∉ q.map (C (σ := σ)), C θ ∣ t * Z) : C θ ∣ Z := by
  classical
  rw [C_dvd_iff]
  by_contra! ⟨n₀, hn₀⟩
  let N : Submodule R (R ⧸ Ideal.span {θ}) :=
    Submodule.span R (Set.range fun n => Ideal.Quotient.mk _ (coeff n Z))
  let c : (σ →₀ ℕ) → N := fun n => ⟨Ideal.Quotient.mk _ (coeff n Z), Submodule.subset_span ⟨n, rfl⟩⟩
  have hc : Submodule.span R (Set.range c) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff _ _).2 rfl
  obtain ⟨q, hq, -⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (c n₀)
    fun h0 => hn₀ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrArg Subtype.val h0))
  obtain ⟨hp, w, hw⟩ := isAssociatedPrime_iff.1 hq
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective w.1
  obtain ⟨t, ht, hd⟩ := h q z hp fun a => by
    rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_dvd,
      Subtype.ext_iff, Submodule.coe_smul, ← hz]; rfl
  have hs : (⟨q, hp⟩ : PrimeSpectrum R) ∈ Module.support R N :=
    Module.mem_support_iff'.2 ⟨w, fun r hr h0 => hr (by simpa [hw] using h0)⟩
  refine ht (mem_map_C (coeff_mem_of_support c hc hs fun n => ?_))
  have := (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (C_dvd_iff.1 hd n)
  rw [coeff_mul, map_sum] at this
  exact Subtype.ext ((Submodule.coe_sum _ _ _).trans this)

end ArtinSoluble.R.Divides
