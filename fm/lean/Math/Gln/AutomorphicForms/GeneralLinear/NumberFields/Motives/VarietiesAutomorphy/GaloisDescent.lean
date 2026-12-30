import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionSmoothness

open MvPolynomial GaussianCohomology.Weil GaussianVarieties

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
section
variable {σ k F : Type} [Field k] [Field F] [Algebra k F] (l : F →ₗ[k] k)

def onCoeff (g : MvPolynomial σ F) : MvPolynomial σ k := ∑ m ∈ g.support, monomial m (l (g.coeff m))

theorem coeff_onCoeff (g : MvPolynomial σ F) (m) : (onCoeff l g).coeff m = l (g.coeff m) := by
  classical
  by_cases h : g.coeff m = 0 <;> simp [onCoeff, h]

theorem onCoeff_mul (u : MvPolynomial σ F) (f) : onCoeff l (u * map (algebraMap k F) f) = onCoeff l u * f := by
  classical
  ext m
  simp only [coeff_onCoeff, coeff_mul, map_sum, coeff_map]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem onCoeff_mem {E : Set (MvPolynomial σ k)} {g} (h : g ∈ Ideal.span (map (algebraMap k F) '' E)) : onCoeff l g ∈ Ideal.span E := by
  suffices ∀ u, onCoeff l (u * g) ∈ Ideal.span E by simpa using this 1
  induction h using Submodule.span_induction with
  | mem g m => obtain ⟨f, m, rfl⟩ := m; exact fun u => onCoeff_mul l u f ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span m)
  | zero => simp [onCoeff]
  | add f g _ _ a b => exact fun u => by convert add_mem (a u) (b u) using 1; ext; simp [coeff_onCoeff, mul_add]
  | smul f g _ a => exact fun u => by simpa only [smul_eq_mul, mul_assoc] using a (u * f)

theorem mem_of_onCoeff {I : Ideal (MvPolynomial σ F)} {g} (h : ∀ l : F →ₗ[k] k, map (algebraMap k F) (onCoeff l g) ∈ I) : g ∈ I := by
  classical
  let b := Module.Basis.ofVectorSpace k F
  convert sum_mem fun i (_ : i ∈ g.support.biUnion fun m => (b.repr (g.coeff m)).support) => I.mul_mem_left (C (b i)) (h (b.coord i))
  ext m
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_onCoeff]
  by_cases z : m ∈ g.support
  · conv_lhs => rw [← b.linearCombination_repr (g.coeff m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun m => (b.repr (g.coeff m)).support) z) _ (by simp)]
    exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, mul_comm]; rfl
  · simp [notMem_support_iff.1 z]

theorem mem_of_map_mem {E : Set (MvPolynomial σ k)} {g} (h : map (algebraMap k F) g ∈ Ideal.span (map (algebraMap k F) '' E)) : g ∈ Ideal.span E := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap k F).injective)
  convert onCoeff_mem l h
  ext m
  rw [coeff_onCoeff, coeff_map]
  exact (LinearMap.congr_fun hl _).symm

end

theorem exists_sum_aut (l : Qbar →ₗ[ℚ] ℚ) (s : Finset Qbar) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → Qbar) (τ : ι → Qbar ≃+* Qbar), ∀ x ∈ s, algebraMap ℚ Qbar (l x) = ∑ i, a i * τ i x := by
  have : IsGalois ℚ Qbar := {}
  let E := FiniteGaloisIntermediateField.adjoin ℚ (s : Set Qbar)
  obtain ⟨a, ha⟩ := ((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).surjective (l ∘ₗ E.val.toLinearMap)
  refine ⟨Gal(E/ℚ), inferInstance, fun τ => τ a, fun τ => (τ.liftNormal Qbar).toRingEquiv, fun x m => ?_⟩
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ _ m⟩
  have : Algebra.trace ℚ E (a * y) = l x := LinearMap.congr_fun ha y
  rw [← this, IsScalarTower.algebraMap_apply ℚ E Qbar, trace_eq_sum_automorphisms, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_mul]
  exact congrArg _ (τ.liftNormal_commutes Qbar y).symm

theorem s_desc : St_desc := fun n c T s st => by
  let S := {f : MvPolynomial (Fin n) ℚ | (∃ n, f.IsHomogeneous n) ∧ map (algebraMap ℚ Qbar) f ∈ Ideal.span T}
  have eq : Ideal.span (map (algebraMap ℚ Qbar) '' S) = Ideal.span T := by
    refine le_antisymm (Ideal.span_le.2 (Set.forall_mem_image.2 fun _ m => m.2)) (Ideal.span_le.2 fun g m => mem_of_onCoeff (k := ℚ) fun l => Ideal.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · exact (s.1 g m).imp fun _ h d z => h fun e => z (by rw [coeff_onCoeff, e, map_zero])
    obtain ⟨ι, _, a, τ, h⟩ := exists_sum_aut l g.coeffs
    convert sum_mem fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (C (a i)) (Ideal.subset_span (st (τ i) g m))
    ext d
    simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_onCoeff]
    by_cases z : g.coeff d = 0
    · simp [z]
    · exact h _ (coeff_mem_coeffs d z)
  have sm : SmoothEquations (map (algebraMap ℚ Qbar) '' S) c := Count.smooth_of_near s (Set.forall_mem_image.2 fun f m => m.1.imp fun _ h => h.map _)
    fun x _ => ⟨fun f m => ⟨1, by simpa [eq] using Ideal.subset_span m⟩, fun f m => ⟨1, by simpa [← eq] using Ideal.subset_span m⟩⟩
  refine ⟨S, ⟨fun _ m => m.1, fun x x0 hx => ?_⟩, eq⟩
  have A (f : MvPolynomial (Fin n) ℚ) : aeval x (map (algebraMap ℚ Qbar) f) = aeval x f := aeval_map_algebraMap Qbar x f
  have : IsAlgClosure Qbar Qbar := ⟨inferInstance, inferInstance⟩
  obtain ⟨a, m, l, u⟩ := W.Res.jacobian (L := Qbar) sm x0 (Set.forall_mem_image.2 fun f m => (A f).trans (hx f m))
  choose f m e using m
  obtain rfl : map (algebraMap ℚ Qbar) ∘ f = a := funext e
  refine ⟨f, m, by simpa only [Function.comp, pderiv_map, A] using l, fun g k => ?_⟩
  obtain ⟨v, v0, hv⟩ := u _ (Ideal.subset_span ⟨g, k, rfl⟩)
  rw [Set.range_comp] at hv
  obtain ⟨l, hl⟩ := not_forall.1 (mt (mem_of_onCoeff (k := ℚ) (I := RingHom.ker (aeval x))) v0)
  exact ⟨onCoeff l v, fun z => hl ((A _).trans z), onCoeff_mul l v g ▸ onCoeff_mem l hv⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
