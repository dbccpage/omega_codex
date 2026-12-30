import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts

theorem exists_embedding {S V : Type} [CommRing S] [IsDomain S] [AddCommGroup V] [Module S V] [Module.Finite S V]
    (htf : ∀ (s : S) (v : V), s ≠ 0 → s • v = 0 → v = 0) :
    ∃ (n : ℕ) (f : V →ₗ[S] (Fin n → S)), Function.Injective f := by
  classical
  let K := FractionRing S
  let W := LocalizedModule (nonZeroDivisors S) V
  let ι : V →ₗ[S] W := LocalizedModule.mkLinearMap (nonZeroDivisors S) V
  haveI : Module.Finite K W := Module.Finite.of_isLocalizedModule (nonZeroDivisors S) ι
  let n := Module.finrank K W
  let b : Module.Basis (Fin n) K W := Module.finBasis K W
  obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := S) (M := V)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors S)
    (Finset.image (fun p : V × Fin n => b.coord p.2 (ι p.1)) (g ×ˢ Finset.univ))
  have hint : ∀ v : V, ∀ i, IsLocalization.IsInteger S ((d : S) • b.coord i (ι v)) := by
    intro v i
    have hv : v ∈ Submodule.span S (g : Set V) := hg ▸ trivial
    induction hv using Submodule.span_induction with
    | mem v hv => exact hd _ (Finset.mem_image.2 ⟨(v, i), Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩)
    | zero => simpa using IsLocalization.isInteger_zero
    | add x y _ _ h1 h2 => simpa [smul_add] using IsLocalization.isInteger_add h1 h2
    | smul s x _ h =>
      have : (d : S) • b.coord i (ι (s • x)) = s • ((d : S) • b.coord i (ι x)) := by
        rw [map_smul, ← IsScalarTower.algebraMap_smul K s (ι x), map_smul, smul_comm, algebraMap_smul]
      rw [this]
      exact IsLocalization.isInteger_smul h
  let φ : V →ₗ[S] (Fin n → K) := LinearMap.pi fun i =>
    (d : S) • ((b.coord i).restrictScalars S ∘ₗ ι)
  let j : (Fin n → S) →ₗ[S] (Fin n → K) := LinearMap.pi fun i => (Algebra.linearMap S K) ∘ₗ LinearMap.proj i
  have hj : Function.Injective j := by
    intro x y h
    funext i
    exact IsFractionRing.injective S K (congrFun h i)
  have hrange : ∀ v, φ v ∈ LinearMap.range j := by
    intro v
    choose c hc using fun i => hint v i
    exact ⟨c, funext fun i => by simpa [j, φ] using hc i⟩
  refine ⟨n, (LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ φ.codRestrict (LinearMap.range j) hrange, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : φ v = 0 := by
    have := congrArg (fun x => ((LinearEquiv.ofInjective j hj) x : Fin n → K)) hv
    simpa using this
  have hc : ∀ i, b.coord i (ι v) = 0 := by
    intro i
    have h1 : (d : S) • b.coord i (ι v) = 0 := by simpa [φ] using congrFun h0 i
    rw [← algebraMap_smul K (d : S), smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective S K)).2 (nonZeroDivisors.ne_zero d.2))
  have hι : ι v = 0 := b.forall_coord_eq_zero_iff.1 hc
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors S) ι).1 hι
  exact htf u v (nonZeroDivisors.ne_zero u.2) hu

theorem tensor_eq_zero {S R V : Type} [CommRing S] [CommRing R] [IsDomain R] [Algebra S R] [Module.Flat S R]
    [AddCommGroup V] [Module S V] {n : ℕ} (f : V →ₗ[S] (Fin n → S)) (hf : Function.Injective f)
    (r : R) (a : TensorProduct S R V) (hr : r ≠ 0) (h : r • a = 0) : a = 0 := by
  classical
  let Φ : TensorProduct S R V →ₗ[R] TensorProduct S R (Fin n → S) :=
    TensorProduct.AlgebraTensorModule.lTensor R R f
  have hΦ : Function.Injective Φ := Module.Flat.lTensor_preserves_injective_linearMap f hf
  let Ψ := (TensorProduct.piScalarRight S R R (Fin n)).toLinearMap ∘ₗ Φ
  have hΨ : Function.Injective Ψ := by
    rw [LinearMap.coe_comp]; exact (TensorProduct.piScalarRight S R R (Fin n)).injective.comp hΦ
  have h1 : r • Ψ a = 0 := by rw [← map_smul, h, map_zero]
  have h2 : Ψ a = 0 := funext fun i => by
    have := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hr
  exact hΨ (h2.trans (map_zero Ψ).symm)

end ArtinGaloisProofs.AdicCompletionFacts
