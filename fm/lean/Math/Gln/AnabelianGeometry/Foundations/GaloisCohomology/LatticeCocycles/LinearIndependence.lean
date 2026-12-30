import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

theorem trace_eq_of_semilinear_basis_intertwine {O F M V ι : Type} [CommRing O] [Field F] [AddCommGroup M] [Module O M]
    [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq ι] (j : O →+* F) (b : Module.Basis ι O M)
    (c : Module.Basis ι F V) (φ : M → V) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hsm : ∀ (o : O) x, φ (o • x) = j o • φ x) (hc : ∀ i, c i = φ (b i))
    (T : V →ₗ[F] V) (TR : M →ₗ[O] M) (hT : ∀ x, T (φ x) = φ (TR x)) :
    LinearMap.trace F V T = j (LinearMap.trace O M TR) := by
  rw [LinearMap.trace_eq_matrix_trace F c, LinearMap.trace_eq_matrix_trace O b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let φa : M →+ V := AddMonoidHom.mk' φ hadd
  have hs : φ (TR (b i)) = ∑ k, j (b.repr (TR (b i)) k) • c k := by
    conv_lhs => rw [← b.sum_repr (TR (b i))]
    change φa (∑ k, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change φ _ = _
    rw [hsm, hc]
  rw [hc i, hT, hs, map_sum]
  simp only [map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

theorem coeff_eq_zero_of_linearIndependent_extension {K F Z ι : Type} [Field K] [Field F] [Fintype ι] (e : K →+* F)
    (v : ι → Z → K) (hv : LinearIndependent K v) (g : ι → F)
    (h : ∀ z, ∑ i, g i * e (v i z) = 0) : ∀ i, g i = 0 := by
  classical
  let _ : Algebra K F := e.toAlgebra
  let ev : Z → (ι → K) := fun z i => v i z
  have hsp : Submodule.span K (Set.range ev) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hz : ∑ i, f (Pi.single i 1) • v i = 0 := by
      funext z
      have hm : ev z ∈ Submodule.span K (Set.range ev) := Submodule.subset_span ⟨z, rfl⟩
      have h0 : f (ev z) = 0 := hle hm
      have hx : ev z = ∑ i, ev z i • (Pi.single i (1 : K) : ι → K) := by
        funext k; simp [Pi.single_apply]
      rw [hx, map_sum] at h0
      simpa [mul_comm] using h0
    have hc := Fintype.linearIndependent_iff.mp hv _ hz
    apply hf0
    refine (Pi.basisFun K ι).ext fun i => ?_
    simpa using hc i
  let Lf : (ι → K) →ₗ[K] F :=
    { toFun := fun x => ∑ i, g i * e (x i)
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        change _ = e r * _; ring }
  have hker : Submodule.span K (Set.range ev) ≤ LinearMap.ker Lf := by
    rw [Submodule.span_le]; rintro _ ⟨z, rfl⟩; exact h z
  intro i
  have hm : (Pi.single i 1 : ι → K) ∈ LinearMap.ker Lf := hker (hsp ▸ Submodule.mem_top)
  have : Lf (Pi.single i 1) = g i := by
    change ∑ k, g k * e ((Pi.single i (1 : K) : ι → K) k) = g i
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
    simp
  rw [← this]; exact hm

theorem coeff_eq_zero_of_sum_map_eq_zero_domain {O F Z ι : Type} [CommRing O] [IsDomain O] [Field F] [Fintype ι]
    (j : O →+* F) (hj : Function.Injective j) (v : ι → Z → O)
    (hv : ∀ a : ι → O, (∀ z, ∑ i, a i * v i z = 0) → ∀ i, a i = 0) (g : ι → F)
    (h : ∀ z, ∑ i, g i * j (v i z) = 0) : ∀ i, g i = 0 := by
  classical
  let K := FractionRing O
  let e : K →+* F := IsFractionRing.lift hj
  let v' : ι → Z → K := fun i z => algebraMap O K (v i z)
  have hli : LinearIndependent K v' := by
    refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) a
    choose a' ha' using hb
    have h0 : ∀ z, ∑ i, a' i * v i z = 0 := by
      intro z
      apply IsFractionRing.injective O K
      have hz := congrFun ha z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz
      rw [map_sum, map_zero]
      simp only [map_mul, ha', v']
      have : ∑ i, ((b : O) • a i) * algebraMap O K (v i z) = (algebraMap O K b) * ∑ i, a i * algebraMap O K (v i z) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def]; ring
      rw [this, hz, mul_zero]
    intro i
    have hbi : (b : O) • a i = 0 := by rw [← ha' i, hv a' h0 i, map_zero]
    rw [Algebra.smul_def] at hbi
    exact (mul_eq_zero.mp hbi).resolve_left
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
  refine coeff_eq_zero_of_linearIndependent_extension e v' hli g fun z => ?_
  simpa [e, v', IsFractionRing.lift_algebraMap] using h z

end AffineCurveCorrespondences
end G
end PadicSections
