import Mathlib
namespace ArtinSoluble.L.Multivectors.Germ.ArtinReesTrace
open Function
variable {S Λ U M N A : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [Field U] [IsAlgClosed U] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

theorem rees [IsNoetherianRing S] [Module.Finite S N] (f : M →ₗ[S] N) (inj : Injective f) (I : Ideal S) :
    ∃ c : ℕ, ∀ k x, f x ∈ I ^ (k + c) • (⊤ : Submodule S N) → x ∈ I ^ k • (⊤ : Submodule S M) :=
  (I.exists_pow_inf_eq_pow_smul (.map f ⊤)).imp fun c h k x m => by
    have := ((h _ (c.le_add_left k)).trans_le (smul_mono_right _ inf_le_right)) (Submodule.mem_inf.2 ⟨m, x, trivial, rfl⟩)
    rw [Nat.add_sub_cancel, ← Submodule.map_smul''] at this
    exact inj.mem_set_image.1 this

theorem lift [IsDomain S] [IsDomain Λ] [Algebra.IsIntegral S Λ] [Algebra S U] [FaithfulSMul S Λ] [FaithfulSMul S U] : Nonempty (Λ →ₐ[S] U) := ⟨IsAlgClosed.lift⟩

theorem extend [Algebra.IsIntegral S Λ] (inj : Injective (algebraMap S Λ)) (y : S →+* U) : ∃ x : Λ →+* U, ∀ s, x (algebraMap S Λ s) = y s := by
  have := RingHom.ker_isPrime y
  obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker y) (⊥ : Ideal Λ) (by simp [Ideal.comap_bot_of_injective _ inj])
  have : Q.LiesOver (RingHom.ker y) := ⟨e.symm⟩
  let _ := y.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (S ⧸ RingHom.ker y) U).2 y.kerLift_injective
  have f : Λ ⧸ Q →ₐ[S ⧸ RingHom.ker y] U := lift.some
  exact ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun s => f.commutes (Ideal.Quotient.mk _ s)⟩

section
variable [IsDomain S] [IsNoetherianRing S] [IsDomain Λ] [Module.Finite S Λ]

variable (S Λ U) in
theorem exists_trace [CharZero S] [FaithfulSMul S Λ] : ∃ (τ : Λ →ₗ[S] S) (d : S) (ι : Type) (_ : Fintype ι), τ 1 ≠ 0 ∧ ∀ y : S →+* U, ∃ x : ι → Λ →+* U,
    (∀ i s, x i (algebraMap S Λ s) = y s) ∧ ∀ a, y (τ a) = y d * ∑ i, x i a := by
  obtain ⟨K, _, _, _, L, _, _, _, _, _, ⟨j⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra S K) (_ : IsFractionRing S K) (L : Type) (_ : Field L) (_ : Algebra S L) (_ : Algebra K L)
      (_ : IsScalarTower S K L) (_ : FiniteDimensional K L), Nonempty (Λ →ₐ[S] L) :=
    letI := FractionRing.liftAlgebra S (FractionRing Λ)
    ⟨FractionRing S, inferInstance, inferInstance, inferInstance, FractionRing Λ, inferInstance, inferInstance, this, inferInstance, inferInstance, ⟨IsScalarTower.toAlgHom ..⟩⟩
  have := IsFractionRing.charZero_of_isFractionRing S (K := K)
  have := Module.finitePresentation_of_finite S Λ
  obtain ⟨τ, d, e⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule (nonZeroDivisors S) (Algebra.linearMap S K) ((Algebra.trace K L).restrictScalars S ∘ₗ j.toLinearMap)
  replace e (a) : algebraMap S K (τ a) = algebraMap S K d * Algebra.trace K L (j a) := (LinearMap.congr_fun e a).trans (Algebra.smul_def d.1 _)
  refine ⟨τ, d, L →ₐ[K] AlgebraicClosure K, inferInstance, fun z => ?_, fun y => ?_⟩
  · have := e 1
    rw [z, map_one, ← (algebraMap K L).map_one, Algebra.trace_algebraMap] at this
    simp [Module.finrank_pos.ne'] at this
  obtain ⟨x, hx⟩ := extend (Λ := integralClosure S (AlgebraicClosure K)) (fun a b h => IsFractionRing.injective S K ((algebraMap K (AlgebraicClosure K)).injective (congrArg Subtype.val h))) y
  refine ⟨fun σ => x.comp (((σ.restrictScalars S).comp j).codRestrict (integralClosure S _) fun a => (IsIntegral.of_finite S a).map _).toRingHom,
    fun σ s => (congrArg x (AlgHom.commutes _ s)).trans (hx s), fun a => ?_⟩
  simp only [← hx, RingHom.comp_apply, ← map_sum x, ← x.map_mul]
  refine congrArg x (Subtype.ext ((congrArg (algebraMap K (AlgebraicClosure K)) (e a)).trans ?_))
  rw [map_mul, trace_eq_sum_embeddings]; push_cast; rfl

theorem exists_test (τ : Λ →ₗ[S] S) (h : τ 1 ≠ 0) (I : Ideal S) :
    ∃ (n c : ℕ) (b : Fin n → Λ), ∀ k a, (∀ j, τ (a * b j) ∈ I ^ (k + c)) → a ∈ (I ^ k).map (algebraMap S Λ) := by
  obtain ⟨n, b, sp⟩ := Module.Finite.exists_fin (R := S) (M := Λ)
  obtain ⟨c, H⟩ := rees (LinearMap.pi fun j => τ ∘ₗ .mulRight S (b j)) ((injective_iff_map_eq_zero _).2 fun a z => by_contra fun ne => by
    obtain ⟨s, s0, x, e⟩ := (IsIntegral.of_finite S a).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
    have : τ (a * x) = 0 := LinearMap.congr_fun (LinearMap.ext_on_range (f := τ ∘ₗ .mulLeft S a) (g := 0) sp (congrFun z)) x
    simp [← e, Algebra.algebraMap_eq_smul_one, s0, h] at this) I
  refine ⟨n, c, b, fun k a m => ?_⟩
  have := H k a (by rw [pi_eq_sum_univ' (LinearMap.pi _ a)]; exact sum_mem fun j _ => Submodule.smul_mem_smul (m j) trivial)
  rwa [Ideal.smul_top_eq_map] at this
end

open MvPowerSeries in
theorem exists_jet {r : ℕ} (I : Ideal (MvPowerSeries (Fin r) S)) (h : ∀ i, X i ∈ I.radical) :
    ∃ s : Finset (Fin r →₀ ℕ), ∀ f : MvPowerSeries (Fin r) S, (∀ m ∈ s, f.coeff m = 0) → f ∈ I := by
  classical
  choose n h using h
  refine ⟨.Iic (Finsupp.equivFunOnFinite.symm n), fun f z => ?_⟩
  have : ∀ m, ∃ g : Fin r → S, ∑ i, g i = f.coeff m ∧ ∀ i, m i < n i → g i = 0 := fun m => by
    by_cases! l : ∀ i, m i ≤ n i
    · exact ⟨0, by simp [z m (Finset.mem_Iic.2 l)]⟩
    obtain ⟨i, l⟩ := l
    exact ⟨Pi.single i (f.coeff m), by simp, fun j k => Pi.single_eq_of_ne (by rintro rfl; omega) _⟩
  obtain ⟨g, e, k⟩ : ∃ g : Fin r → MvPowerSeries (Fin r) S, (∀ m, ∑ i, (g i).coeff m = f.coeff m) ∧ ∀ m i, m i < n i → (g i).coeff m = 0 := by
    choose g e k using this; exact ⟨swap g, e, k⟩
  rw [show f = ∑ i, g i from MvPowerSeries.ext fun m => by rw [map_sum, e]]
  exact sum_mem fun i _ => I.mem_of_dvd (X_pow_dvd_iff.2 (k · i)) (h i)

omit [IsAlgClosed U] in
theorem exists_comb [IsPrincipalIdealRing S] [AddCommGroup A] [Module U A] {J : Type} [Fintype J] {i : S →+* U} (inj : Injective i) (φ : J → M →ₗ[S] S) (f : M →ₛₗ[i] A)
    (h : ∀ x, (∀ j, φ j x = 0) → f x = 0) : ∃ α : J → A, ∀ x, f x = ∑ j, i (φ j x) • α j := by
  classical
  let _ := Module.compHom A i
  have baer : Module.Baer S A := fun I g => by
    obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
    refine ⟨.toSpanSingleton S A ((i a)⁻¹ • g ⟨a, Submodule.mem_span_singleton_self a⟩), fun x m => ?_⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 m
    refine (map_smul ..).trans (.trans (congrArg _ ?_) (g.map_smul b ⟨a, Submodule.mem_span_singleton_self a⟩).symm)
    obtain rfl | n := eq_or_ne a 0
    exacts [(map_zero _).trans g.map_zero.symm, smul_inv_smul₀ ((map_ne_zero_iff i inj).2 n) _]
  obtain ⟨g, e⟩ := baer.extension_property ((LinearMap.ker (.pi φ)).liftQ (.pi φ) le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker (.pi φ)).liftQ ⟨f.toAddHom, f.map_smulₛₗ⟩ fun x m => h x (congrFun m))
  exact ⟨_, fun x => (LinearMap.congr_fun e (Submodule.Quotient.mk x)).symm.trans (g.pi_apply_eq_sum_univ (φ · x))⟩

end ArtinSoluble.L.Multivectors.Germ.ArtinReesTrace
