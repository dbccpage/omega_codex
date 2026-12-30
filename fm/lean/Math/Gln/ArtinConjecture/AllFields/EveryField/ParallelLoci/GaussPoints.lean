import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.CompleteExtension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.CA MC IsLocalRing TensorProduct
variable {O Λ C : Type} [CommRing O] [IsCNL O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing Λ] [IsCNL Λ] [Algebra O Λ] [Module.Finite O Λ]
  [Module.Free O Λ] [IsLocalHom (algebraMap O Λ)] [NormedField C] [IsUltrametricDist C] [Algebra O C]

theorem exists_gauss (ι : 𝕆 O →ₐ[O] C) (le : ∀ a, ‖ι a‖ ≤ 1) (f : Λ →ₐ[O] C) {q : O} (ne : q ≠ 0) (mq : q ∈ maximalIdeal O) (lt : ‖algebraMap O C q‖ < 1) :
    ∃ g : 𝕆 Λ →+* C, L.IsPoint g ∧ ∀ a : Λ, g (algebraMap _ _ a) = f a := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, maximalIdeal Λ ^ N ≤ .span {algebraMap O Λ q} := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨l, pr⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := O) P
      ((pr.comap _).isMaximal ((Submodule.ne_bot_iff _).2 ⟨q, l (Ideal.mem_span_singleton_self _), ne⟩)))).ge
  let _ := ((algebraMap Λ (𝕆 Λ)).comp (algebraMap O Λ)).toAlgebra
  let Φ : 𝕆 O ⊗[O] Λ →ₐ[O] 𝕆 Λ := Algebra.TensorProduct.productMap
    ⟨𝕆.map (algebraMap O Λ), fun r => show 𝕆.map _ _ = algebraMap Λ _ _ by rw [← 𝕆.of_C, 𝕆.map_of, PowerSeries.map_C, 𝕆.of_C]⟩ ⟨algebraMap Λ _, fun _ => rfl⟩
  have b := Module.finBasis O Λ
  have rep (t : 𝕆 O ⊗[O] Λ) : ∃ x : _ → 𝕆 O, ∑ i, x i ⊗ₜ b i = t :=
    (eq_repr_basis_right b t).elim fun x e => ⟨x, by rwa [Finsupp.sum_fintype _ _ (by simp)] at e⟩
  have co (x : _ → 𝕆 O) k : (Φ (∑ i, x i ⊗ₜ b i)).coeff k = ∑ i, (x i).coeff k • b i := by
    rw [map_sum]
    refine (map_sum ((𝕆.isLinear_coeff k).mk' _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    change (𝕆.map _ _ * algebraMap Λ (𝕆 Λ) _).coeff k = _
    rw [mul_comm, ← Algebra.smul_def, (𝕆.isLinear_coeff k).map_smul, 𝕆.coeff_map, smul_eq_mul, mul_comm, Algebra.smul_def]
  let e := AlgEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero _).2 fun t z => by
    obtain ⟨x, rfl⟩ := rep t
    have this i : x i = 0 := 𝕆.ext fun k => (Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => (x i).coeff k)
      (by rw [← co, z, (𝕆.isLinear_coeff k).map_zero]) i).trans (𝕆.isLinear_coeff k).map_zero.symm
    simp [this], fun y => by
    have this i : ∃ x : 𝕆 O, ∀ k, x.coeff k = b.repr (y.coeff k) i := 𝕆.exists_iff.2 fun n => (𝕆.exists_iff.1 ⟨y, fun _ => rfl⟩ (N * n)).mono fun k m => by
      have := Ideal.pow_right_mono hN n (pow_mul (maximalIdeal Λ) N n ▸ m)
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
      obtain ⟨c, h⟩ := this
      rw [h, ← map_pow, ← Algebra.smul_def, map_smul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow mq n)
    choose x h using this
    exact ⟨_, 𝕆.ext fun k => (co x k).trans (by simp [h])⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : 𝕆 Λ →+* C, ∀ t, g (Φ t) = Algebra.TensorProduct.productMap ι f t :=
    ⟨((Algebra.TensorProduct.productMap ι f).comp e.symm.toAlgHom).toRingHom, fun t => congrArg (Algebra.TensorProduct.productMap ι f) (e.symm_apply_apply t)⟩
  have on_ (a : Λ) : g (algebraMap _ _ a) = f a := by simpa [Φ] using hg (1 ⊗ₜ a)
  refine ⟨g, isPoint_of (M := ∑ i, ‖f (b i)‖) (N := N) (q := algebraMap Λ _ (algebraMap O Λ q)) (fun y => ?_) ?_ (by rwa [on_, f.commutes]), on_⟩
  · obtain ⟨t, rfl : Φ t = y⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := rep t
    rw [hg, map_sum]; exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (le (x i)))
  · rw [𝕆.maximalIdeal_eq, ← Ideal.map_pow, ← Set.image_singleton, ← Ideal.map_span]; exact Ideal.map_mono hN

end ArtinAllFields.EF.ParallelLoci
