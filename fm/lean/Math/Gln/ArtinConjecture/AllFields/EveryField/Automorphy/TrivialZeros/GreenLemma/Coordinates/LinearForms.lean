import Mathlib
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
open scoped TensorProduct Classical
variable {Λ κ L T Q R I ι : Type} [CommRing Λ] [IsDomain Λ] [Field κ] [Algebra Λ κ] [Field L] [Algebra Λ L] [CommRing T] [CommRing Q] [CommRing R] [Algebra κ R] [Algebra Λ R]
  [IsScalarTower Λ κ R] [Module.Finite κ R] [Fintype ι]

theorem exists_coord (inj : Function.Injective (algebraMap Λ L)) {l : Filter I} (j : Λ → T) (v : I → T →+* L) (vj : ∀ χ a, v χ (j a) = algebraMap Λ L a) [l.NeBot]
    (gen : ∀ a ≠ 0, ∀ᶠ χ in l, v χ a ≠ 0) (q : T →+* Q) (un : ∀ a ≠ 0, IsUnit (q a)) (S : AddSubmonoid Q) {𝓖 : Set (I → κ ⊗[Λ] L)}
    (h𝓖 : ∀ F ∈ 𝓖, ∃ a a', a' ≠ 0 ∧ (∀ x, ∀ y ≠ 0, ∃ t ∈ S, t * q (j y * a') = q (j x * a)) ∧ ∀ᶠ χ in l, F χ = 1 ⊗ₜ (v χ a * Ring.inverse (v χ a')))
    {F : I → R ⊗[κ] (κ ⊗[Λ] L)} (mem : ∀ f : R →ₗ[κ] κ, (fun χ => TensorProduct.lid _ _ (f.rTensor _ (F χ))) ∈ Submodule.span κ 𝓖) {b : ι → R} (li : LinearIndependent Λ b)
    {s : T} {r : ι → T} (e : ∀ᶠ χ in l, F χ * 1 ⊗ₜ (1 ⊗ₜ v χ s) = ∑ i, b i ⊗ₜ (1 ⊗ₜ v χ (r i))) (i) : ∃ t ∈ S, t * q s = q (r i) := by
  let K := FractionRing Λ
  obtain ⟨k, -⟩ : ∃ _ : K →ₐ[Λ] L, True := ⟨IsFractionRing.liftAlgHom (g := Algebra.ofId Λ L) inj, trivial⟩
  obtain ⟨f, hf⟩ : ∃ f : R →ₗ[Λ] K, ∀ n, f (b n) = if n = i then 1 else 0 := by
    have : Module.Baer Λ K := fun J g => by
      by_cases! z : ∀ a : J, a = 0
      · exact ⟨0, fun x m => by simp [z ⟨x, m⟩]⟩
      obtain ⟨a, n⟩ := z
      refine ⟨.toSpanSingleton Λ K (g a / algebraMap Λ K a), fun x m => ?_⟩
      rw [LinearMap.toSpanSingleton_apply, ← smul_div_assoc, div_eq_iff (by simpa), mul_comm, ← Algebra.smul_def, ← map_smul, ← map_smul]
      exact congrArg g (Subtype.ext (mul_comm _ _))
    exact (this.extension_property (Finsupp.linearCombination Λ b) li (Finsupp.linearCombination Λ fun n => if n = i then (1 : K) else 0)).imp fun f h n => by
      simpa using LinearMap.congr_fun h (.single n 1)
  obtain ⟨E, hE⟩ : ∃ E : (κ →ₗ[Λ] K) → κ ⊗[Λ] L →+ L, ∀ μ c x, E μ (c ⊗ₜ x) = k (μ c) * x :=
    ⟨fun μ => (TensorProduct.lift (LinearMap.mul Λ L ∘ₗ k.toLinearMap ∘ₗ μ)).toAddMonoidHom, fun _ _ _ => rfl⟩
  let P : AddSubmonoid (I → L) :=
    { carrier := {g | ∃ a a', IsUnit (q a') ∧ (∃ t ∈ S, t * q a' = q a) ∧ ∀ᶠ χ in l, g χ * v χ a' = v χ a}
      zero_mem' := ⟨0, 1, by simp, ⟨0, zero_mem _, by simp⟩, by simp⟩
      add_mem' := fun ⟨a, a', u, ⟨t, m, x⟩, y⟩ ⟨c, c', u', ⟨t', m', x'⟩, y'⟩ => ⟨a * c' + c * a', a' * c', map_mul q _ _ ▸ u.mul u',
        ⟨_, add_mem m m', by simp only [map_add, map_mul, ← x, ← x']; ring⟩, (y.and y').mono fun χ z => by simp only [map_add, map_mul, Pi.add_apply, ← z.1, ← z.2]; ring⟩ }
  have key (g) (m : g ∈ Submodule.span κ 𝓖) (μ) : (fun χ => E μ (g χ)) ∈ P := by
    induction m using Submodule.span_induction generalizing μ with
    | mem g m =>
      obtain ⟨a, a', n, t, z⟩ := h𝓖 g m
      obtain ⟨x, y, y0, d⟩ := IsFractionRing.div_surjective Λ (μ 1)
      have y1 := (map_ne_zero_iff _ inj).2 (nonZeroDivisors.ne_zero y0)
      obtain ⟨χ₀⟩ := l.nonempty_of_neBot
      refine ⟨_, _, ?_, t x y (nonZeroDivisors.ne_zero y0), (z.and (gen a' n)).mono fun χ ⟨z, n⟩ => ?_⟩
      · rw [map_mul]; exact (un _ fun z => y1 (by rw [← vj χ₀, z, map_zero])).mul (un _ n)
      · simp only [z, hE, ← d, map_div₀, k.commutes, map_mul, vj, Ring.inverse_eq_inv]; field_simp
    | zero => simp only [Pi.zero_apply, map_zero]; exact P.zero_mem
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add]; exact P.add_mem (a μ) (b μ)
    | smul c g _ a =>
      have (w : κ ⊗[Λ] L) : E μ (c • w) = E (μ ∘ₗ .mulLeft Λ c) w := w.inductionOn (by simp [TensorProduct.smul_tmul', hE]) (by simp +contextual)
      simp only [Pi.smul_apply, this]; exact a _
  let β := Module.finBasis κ R
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : R ⊗[κ] (κ ⊗[Λ] L) →+ L, ∀ w, Φ w = ∑ n, E (f ∘ₗ (LinearMap.toSpanSingleton κ R (β n)).restrictScalars Λ) (TensorProduct.lid _ _ ((β.coord n).rTensor _ w)) := by
    refine ⟨.mk' (fun w => ∑ n, E (f ∘ₗ (LinearMap.toSpanSingleton κ R (β n)).restrictScalars Λ) (TensorProduct.lid _ _ ((β.coord n).rTensor _ w))) ?_, fun _ => rfl⟩
    simp [Finset.sum_add_distrib]
  have val (a c x) : Φ (a ⊗ₜ (c ⊗ₜ x)) = k (f (c • a)) * x := by
    conv_rhs => rw [← β.sum_repr a]
    simp [-Module.Basis.sum_repr, hΦ, TensorProduct.smul_tmul', hE, Finset.smul_sum, Finset.sum_mul, smul_smul, mul_comm c]
  have mul (w : R ⊗[κ] (κ ⊗[Λ] L)) (x) : Φ (w * 1 ⊗ₜ (1 ⊗ₜ x)) = Φ w * x := w.inductionOn
    (fun a y => y.inductionOn (by simp [val, mul_assoc]) fun _ _ a b => by simp only [TensorProduct.tmul_add, add_mul, map_add, a, b])
    fun _ _ a b => by simp only [add_mul, map_add, a, b]
  obtain ⟨a, a', u, ⟨t, m, x⟩, y⟩ : (fun χ => Φ (F χ)) ∈ P := by simp only [hΦ]; rw [← Finset.sum_fn]; exact sum_mem fun n _ => key _ (mem _) _
  have : a * s = r i * a' := not_not.1 fun n => by
    obtain ⟨χ, n, y, e⟩ := ((gen _ (sub_ne_zero.2 n)).and (y.and e)).exists
    have : Φ (F χ) * v χ s = v χ (r i) := by rw [← mul, e]; simp [val, hf]
    exact n (by rw [map_sub, map_mul, map_mul, ← y, ← this]; ring)
  exact ⟨t, m, u.mul_left_inj.1 (by rw [mul_right_comm, x, ← map_mul, this, map_mul])⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
