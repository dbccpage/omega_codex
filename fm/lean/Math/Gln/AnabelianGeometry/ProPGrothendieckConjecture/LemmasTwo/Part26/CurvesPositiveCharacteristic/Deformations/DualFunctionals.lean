import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.ComponentAtMovingPoint

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open TensorProduct

theorem pow_char_pow_finrank_eq_zero_of_frobenius_stable {k S : Type} [Field k] [CommRing S] [Algebra k S] [Module.Finite k S] (p : ℕ) [Fact p.Prime] [CharP S p] :
    ∀ (n : ℕ) (V : Submodule k S), Module.finrank k V ≤ n → (∀ v ∈ V, v ^ p ∈ V) → (∃ N, ∀ v ∈ V, v ^ p ^ N = 0) →
      ∀ v ∈ V, v ^ p ^ n = 0 := by
  intro n
  induction n with
  | zero =>
    intro V h0 _ _ v hv
    have hb : V = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    subst hb
    have : v = 0 := by simpa using hv
    simp [this]
  | succ n ih =>
    rintro V hn hp ⟨N, hN⟩ v hv
    have hle : Submodule.span k ((fun v => v ^ p) '' (V : Set S)) ≤ V :=
      Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact hp w hw)
    by_cases he : Submodule.span k ((fun v => v ^ p) '' (V : Set S)) = V
    · have key : ∀ M, (∀ v ∈ V, v ^ p ^ M = 0) → ∀ v ∈ V, v = 0 := by
        intro M
        induction M with
        | zero => intro h v hv; simpa using h v hv
        | succ M ihM =>
          intro h
          apply ihM
          intro v hv
          rw [← he] at hv
          induction hv using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨w, hw, rfl⟩ := hy
            have := h w hw
            rw [pow_succ', pow_mul] at this
            exact this
          | zero => exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
          | add a b _ _ ha hb => rw [add_pow_char_pow, ha, hb, add_zero]
          | smul c a _ ha => rw [smul_pow, ha, smul_zero]
      rw [key N hN v hv]
      exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle he)
      have h' := ih (Submodule.span k ((fun v => v ^ p) '' (V : Set S))) (by omega) (fun w hw => Submodule.subset_span ⟨w, hle hw, rfl⟩)
        ⟨N, fun v hv => hN v (hle hv)⟩ (v ^ p) (Submodule.subset_span ⟨v, hv, rfl⟩)
      rw [pow_succ', pow_mul]
      exact h'

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {S : Type} [CommRing S] [Algebra k S]

theorem cf_tmul_eq_smul (φ : F →ₗ[k] k) (s : S) (a : F) : cf S φ (s ⊗ₜ[k] a) = φ a • s := by
  simp [cf]

theorem cf_map_zero (φ : F →ₗ[k] k) : cf S φ 0 = 0 := by simp [cf]

theorem cf_map_add (φ : F →ₗ[k] k) (x y : S ⊗[k] F) : cf S φ (x + y) = cf S φ x + cf S φ y := by
  simp [cf]

theorem cf_map_neg (φ : F →ₗ[k] k) (x : S ⊗[k] F) : cf S φ (-x) = -cf S φ x := by
  simp [cf]

theorem cf_map_sum {I : Type} (φ : F →ₗ[k] k) (t : Finset I) (x : I → S ⊗[k] F) :
    cf S φ (∑ i ∈ t, x i) = ∑ i ∈ t, cf S φ (x i) := by
  simp [cf]

theorem cf_map_smul (φ : F →ₗ[k] k) (a : S) (y : S ⊗[k] F) : cf S φ (a • y) = a * cf S φ y := by
  induction y using TensorProduct.induction_on with
  | zero => simp [cf_map_zero]
  | tmul s b => rw [TensorProduct.smul_tmul', cf_tmul_eq_smul, cf_tmul_eq_smul, smul_eq_mul, mul_smul_comm]
  | add x y hx hy => rw [smul_add, cf_map_add, cf_map_add, hx, hy, mul_add]

theorem exists_eq_sum_tmul_basis_coeff_mem_ideal {n : ℕ} (U : Submodule k F) (w : Module.Basis (Fin n) k U) (I : Ideal S) (x : S ⊗[k] F)
    (hx : x ∈ I • U.baseChange S) : ∃ s : Fin n → S, (∀ j, s j ∈ I) ∧ x = ∑ j, s j ⊗ₜ[k] (w j : F) := by
  have hadd : ∀ x y : S ⊗[k] F, (∃ s : Fin n → S, (∀ j, s j ∈ I) ∧ x = ∑ j, s j ⊗ₜ[k] (w j : F)) →
      (∃ s : Fin n → S, (∀ j, s j ∈ I) ∧ y = ∑ j, s j ⊗ₜ[k] (w j : F)) →
      ∃ s : Fin n → S, (∀ j, s j ∈ I) ∧ x + y = ∑ j, s j ⊗ₜ[k] (w j : F) := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
    exact ⟨s + s', fun j => I.add_mem (hs j) (hs' j), by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
  refine Submodule.smul_induction_on hx ?_ hadd
  intro r hr y hy
  rw [Submodule.baseChange_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨fun j => w.repr ⟨v, hv⟩ j • r, fun j => ?_, ?_⟩
    · show w.repr ⟨v, hv⟩ j • r ∈ I
      rw [Algebra.smul_def]; exact I.mul_mem_left _ hr
    · have e : v = ∑ j, w.repr ⟨v, hv⟩ j • (w j : F) := by
        have := congrArg U.subtype (w.sum_repr ⟨v, hv⟩)
        rw [map_sum] at this
        simp only [map_smul, Submodule.subtype_apply] at this
        exact this.symm
      show r • ((1 : S) ⊗ₜ[k] v) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact (congrArg (fun z => r ⊗ₜ[k] z) e).trans (by
        rw [TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun j _ => (TensorProduct.smul_tmul _ _ _).symm)
  | zero => exact ⟨0, fun j => I.zero_mem, by simp⟩
  | add a b _ _ ha hb => rw [smul_add]; exact hadd _ _ ha hb
  | smul a y _ ih =>
    obtain ⟨s, hs, e⟩ := ih
    refine ⟨fun j => a * s j, fun j => I.mul_mem_left _ (hs j), ?_⟩
    rw [smul_comm, e, Finset.smul_sum]
    simp [TensorProduct.smul_tmul']

theorem exists_dual_functionals_of_linearIndependent {n : ℕ} (v : Fin n → F) (hv : LinearIndependent k v) :
    ∃ ψ : Fin n → F →ₗ[k] k, ∀ i j, ψ i (v j) = if j = i then 1 else 0 := by
  choose ψ hψ using fun i => LinearMap.exists_extend ((Module.Basis.span hv).coord i)
  refine ⟨ψ, fun i j => ?_⟩
  have h1 := LinearMap.congr_fun (hψ i) (Module.Basis.span hv j)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply, Module.Basis.repr_self] at h1
  rw [Module.Basis.span_apply] at h1
  exact h1.trans Finsupp.single_apply
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
