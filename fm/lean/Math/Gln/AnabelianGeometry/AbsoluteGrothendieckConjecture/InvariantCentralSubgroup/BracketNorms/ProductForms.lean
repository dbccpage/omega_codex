import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime] {A : Type} [Ring A] [Algebra (ZMod l) A]

def operatorComposite (D : ℕ → (A →ₗ[ZMod l] A)) : ℕ → ℕ → (A →ₗ[ZMod l] A)
  | _, 0 => LinearMap.id
  | a, n + 1 => (operatorComposite D (a + 1) n).comp (D a)

theorem operatorComposite_succ_apply (D : ℕ → (A →ₗ[ZMod l] A)) (a n : ℕ) (x : A) :
    operatorComposite l D a (n + 1) x = operatorComposite l D (a + 1) n (D a x) := rfl

theorem operatorComposite_pow_mul (D : ℕ → (A →ₗ[ZMod l] A)) (X : A) (c : ℕ → ZMod l)
    (hX : ∀ (i : ℕ) (t : A), D i (X * t) = c i • t) (k : ℕ) : ∀ (a n : ℕ) (t : A),
    operatorComposite l D a (n + k) (X ^ k * t) = (∏ i ∈ Finset.range k, c (a + i)) • operatorComposite l D (a + k) n t := by
  induction k with
  | zero => intro a n t; simp
  | succ k ih =>
    intro a n t
    rw [← add_assoc, operatorComposite_succ_apply, pow_succ', mul_assoc, hX, map_smul, ih, Finset.prod_range_succ',
      smul_smul, mul_comm, add_zero]
    simp only [add_assoc, add_comm 1]

theorem iterate_bracket_sub_pow_mul_mem_span (X Y : A) (j : ℕ) : (br X)^[j] Y - X ^ j * Y ∈
    Submodule.span (ZMod l) {z : A | ∃ i k : ℕ, i + k + 1 = j ∧ z = X ^ i * (Y * X ^ (k + 1))} := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Submodule.span (ZMod l)
        {z : A | ∃ i k : ℕ, i + k + 1 = j ∧ z = X ^ i * (Y * X ^ (k + 1))} ≤
        (Submodule.span (ZMod l) {z : A | ∃ i k : ℕ, i + k + 1 = j + 1 ∧
          z = X ^ i * (Y * X ^ (k + 1))}).comap
          (LinearMap.mulLeft (ZMod l) X - LinearMap.mulRight (ZMod l) X) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, k, hik, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨i + 1, k, by omega, ?_⟩)
        (Submodule.subset_span ⟨i, k + 1, by omega, ?_⟩)
      · rw [LinearMap.mulLeft_apply, pow_succ' X i, mul_assoc]
      · rw [LinearMap.mulRight_apply, pow_succ X (k + 1), mul_assoc, mul_assoc]
    have h2 : X ^ j * (Y * X ^ (0 + 1)) ∈ Submodule.span (ZMod l)
        {z : A | ∃ i k : ℕ, i + k + 1 = j + 1 ∧ z = X ^ i * (Y * X ^ (k + 1))} :=
      Submodule.subset_span ⟨j, 0, rfl, rfl⟩
    have h3 := sub_mem (Submodule.mem_comap.1 (h1 ih)) h2
    convert h3 using 1
    rw [Function.iterate_succ_apply', LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, br, zero_add, pow_one, pow_succ' X j]
    noncomm_ring

theorem operatorComposite_iterate_bracket (D : ℕ → (A →ₗ[ZMod l] A)) (X Y : A) (c c' : ℕ → ZMod l)
    (hX : ∀ (i : ℕ) (t : A), D i (X * t) = c i • t)
    (hY : ∀ (i : ℕ) (t : A), D i (Y * t) = c' i • t) (j : ℕ) (h0 : c j = 0) :
    operatorComposite l D 0 (j + 1) ((br X)^[j] Y) = ((∏ i ∈ Finset.range j, c i) * c' j) • (1 : A) := by
  have h1 : Submodule.span (ZMod l)
      {z : A | ∃ i k : ℕ, i + k + 1 = j ∧ z = X ^ i * (Y * X ^ (k + 1))} ≤
      LinearMap.ker (operatorComposite l D 0 (j + 1)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, k, hik, rfl⟩
    have e : j + 1 = (0 + (k + 1) + 1) + i := by omega
    rw [SetLike.mem_coe, LinearMap.mem_ker, e, operatorComposite_pow_mul l D X c hX, operatorComposite_succ_apply, hY, map_smul,
      ← mul_one (X ^ (k + 1)), operatorComposite_pow_mul l D X c hX, Finset.prod_range_succ,
      show 0 + i + 1 + k = j by omega, h0, mul_zero, zero_smul, smul_zero, smul_zero]
  have h2 := LinearMap.mem_ker.1 (h1 (iterate_bracket_sub_pow_mul_mem_span l X Y j))
  rw [map_sub, sub_eq_zero] at h2
  rw [h2, show j + 1 = (0 + 1) + j by omega, operatorComposite_pow_mul l D X c hX, operatorComposite_succ_apply, ← mul_one Y, hY,
    map_smul, smul_smul]
  simp [operatorComposite]

theorem exists_form_iterate_bracket_eq_prod (hPar : SecondAuxiliaryStatement l) (Y : Type) (wt : Y → ℕ) (hw : ∀ y : Y, 1 ≤ wt y) (d j : ℕ)
    (φ : ℕ → (T l Y →ₗ[ZMod l] ZMod l)) :
    ∃ Ψ : T l Y →ₗ[ZMod l] ZMod l, ∀ u ∈ HomogeneousSubmodule₂ l wt d, ∀ v ∈ HomogeneousSubmodule₂ l wt d, φ j u = 0 →
      Ψ ((br u)^[j] v) = (∏ i ∈ Finset.range j, φ i u) * φ j v := by
  choose D hD1 hD2 using fun i : ℕ => hPar Y wt hw d (φ i)
  have hD : ∀ u ∈ HomogeneousSubmodule₂ l wt d, ∀ (i : ℕ) (t : T l Y), D i (u * t) = φ i u • t := by
    intro u hu i t
    rw [(hD2 i 0 u hu).2 t, hD1 i u hu, Algebra.smul_def]
  refine ⟨(FreeAlgebra.algebraMapInv (R := ZMod l) (X := Y)).toLinearMap.comp
    (operatorComposite l D 0 (j + 1)), fun u hu v hv h0 => ?_⟩
  rw [LinearMap.comp_apply, operatorComposite_iterate_bracket l D u v (fun i => φ i u) (fun i => φ i v) (hD u hu) (hD v hv)
    j h0, map_smul]
  simp

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
