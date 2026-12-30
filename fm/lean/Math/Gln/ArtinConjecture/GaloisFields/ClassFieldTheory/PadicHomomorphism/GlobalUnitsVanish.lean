import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.LinearFunctional
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField PhiModuleTheory.PadicCompletionRank
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

lemma lg_one_eq_zero (w : TT p K) : lg p (1 : FinitePlaceCompletion w.1) = 0 := by
  obtain ⟨L, hL, -, -⟩ := exists_continuous_padicLog_hom (F := FinitePlaceCompletion w.1) p (p0w w) (p1w w)
  have := hL 1
  rw [map_one, toAdd_one] at this
  exact this.symm

lemma lg_pow_of_mem_UW (w : TT p K) {u : (FinitePlaceCompletion w.1)ˣ} (hu : u ∈ LocalUnitsNearOne w) (n : ℕ) :
    lg p (((u ^ n : (FinitePlaceCompletion w.1)ˣ)) : FinitePlaceCompletion w.1) = n * lg p (u : FinitePlaceCompletion w.1) := by
  obtain ⟨L, hL, -, -⟩ := exists_continuous_padicLog_hom (F := FinitePlaceCompletion w.1) p (p0w w) (p1w w)
  have := congrArg Multiplicative.toAdd (L.map_pow ⟨u, hu⟩ n)
  rw [toAdd_pow, hL, hL, nsmul_eq_mul] at this
  exact this

lemma mem_OU_of_mem_UW (w : TT p K) {u : (FinitePlaceCompletion w.1)ˣ} (hu : u ∈ LocalUnitsNearOne w) : u ∈ CompletionUnits w.1 := by
  have n1 : ‖(u : FinitePlaceCompletion w.1)‖ = 1 := by
    simpa using ClassFieldsTheory.LA.norm_of_sub (x := (u : FinitePlaceCompletion w.1)) (y := 1) (by simpa using (mem_unitsNearOne_iff p).1 hu |>.trans (p1w w))
  exact mem_completionUnits_iff_valued.2 (le_antisymm (Valued.toNormedField.norm_le_one_iff.1 n1.le) (Valued.toNormedField.one_le_norm_iff.1 n1.ge))

lemma val_inv_K (x : (𝓞 K)ˣ) : (((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (((x : (𝓞 K)ˣ) : 𝓞 K) : K)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  have := congrArg (algebraMap (𝓞 K) K) x.mul_inv
  rwa [map_mul, map_one] at this

lemma ne_zero_K (x : (𝓞 K)ˣ) : (((x : (𝓞 K)ˣ) : 𝓞 K) : K) ≠ 0 := fun h => by
  have := congrArg (algebraMap (𝓞 K) K) x.mul_inv
  rw [map_mul, map_one] at this
  have h' : (algebraMap (𝓞 K) K) (x : 𝓞 K) = 0 := h
  rw [h', zero_mul] at this
  exact zero_ne_one this

theorem kill_units {σ τ : K ≃+* K} {c c' : G} (hc : Acts c σ) (hc' : Acts c' τ) (h4 : ArtinGalois.AutomorphyLiftingGlobalData.Four σ τ)
    {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) {m : ℕ} (u : Fin m → (𝓞 K)ˣ)
    (hu : ∀ x : (𝓞 K)ˣ, σ ((x : 𝓞 K) : K) * ((x : 𝓞 K) : K) = 1 → τ ((x : 𝓞 K) : K) = ((x : 𝓞 K) : K) →
      ∃ (N : ℕ) (e : Fin m → ℤ), 0 < N ∧ x ^ N = ∏ i, u i ^ e i)
    (φ : CompletionsAboveP p K →ₗ[F0 p] F0 p) (h1 : ∀ y, φ (CompletionsTransport hc y) = -φ y) (h2 : ∀ y, φ (CompletionsTransport hc' y) = φ y)
    (h3 : ∀ y, φ (CompletionsTransport (hc.mul hc') y) = -φ y) (h0 : ∀ i, φ (LvU hM (u i)).toAdd = 0) (x : (𝓞 K)ˣ) :
    φ (LvU hM x).toAdd = 0 := by
  let y : (𝓞 K)ˣ := x * su τ x * (su σ x)⁻¹ * (su (τ.trans σ) x)⁻¹
  have hy : (((y : (𝓞 K)ˣ) : 𝓞 K) : K) = ((x : 𝓞 K) : K) * τ ((x : 𝓞 K) : K) * (σ ((x : 𝓞 K) : K))⁻¹ *
      (σ (τ ((x : 𝓞 K) : K)))⁻¹ := by
    have e : ∀ z : (𝓞 K)ˣ, (((z : 𝓞 K) : K)) = ((Units.map (algebraMap (𝓞 K) K).toMonoidHom z : Kˣ) : K) :=
      fun z => rfl
    rw [e y]
    simp only [y, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [← e, ← e, ← e, ← e, coe_unitsMap_ringEquiv, coe_unitsMap_ringEquiv, coe_unitsMap_ringEquiv, RingEquiv.trans_apply]
  have a0 := ne_zero_K x
  have a1 : σ ((x : 𝓞 K) : K) ≠ 0 := (map_ne_zero σ).2 a0
  have a2 : τ ((x : 𝓞 K) : K) ≠ 0 := (map_ne_zero τ).2 a0
  have a3 : σ (τ ((x : 𝓞 K) : K)) ≠ 0 := (map_ne_zero σ).2 a2
  obtain ⟨N, e, N0, hN⟩ := hu y (by
      rw [hy]
      simp only [map_mul, map_inv₀, h4.s2]
      field_simp)
    (by
      rw [hy]
      simp only [map_mul, map_inv₀, h4.t2, ← h4.cm]
      ring)
  let Ψ : (𝓞 K)ˣ →* Multiplicative (F0 p) := (AddMonoidHom.toMultiplicative φ.toAddMonoidHom).comp (LvU hM)
  have hΨ : ∀ z, (Ψ z).toAdd = φ (LvU hM z).toAdd := fun z => rfl
  have k1 : Ψ y ^ N = 1 := by
    rw [← map_pow, hN, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_zpow]
    have : Ψ (u i) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [hΨ, h0, toAdd_one]
    rw [this, one_zpow]
  have k2 : φ (LvU hM y).toAdd = 0 := by
    have := congrArg Multiplicative.toAdd k1
    rw [toAdd_pow, hΨ, toAdd_one, nsmul_eq_mul, mul_eq_zero] at this
    refine this.resolve_left ?_
    have : ((N : ℚ_[p]) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
    intro hn
    apply this
    have := congrArg (padicCompletionEquiv p).symm hn
    simpa using this
  have k3 : φ (LvU hM y).toAdd = 4 * φ (LvU hM x).toAdd := by
    simp only [y, map_mul, map_inv, toAdd_mul, toAdd_inv, map_add, map_neg]
    rw [← SS_LvU_eq_LvU_su hc', ← SS_LvU_eq_LvU_su hc, ← SS_LvU_eq_LvU_su (hc.mul hc'), h1, h2, h3]
    ring
  rw [k2] at k3
  exact ((mul_eq_zero.1 k3.symm).resolve_left four_ne)

end ArtinGaloisProofs.PadicHomomorphismExistence
