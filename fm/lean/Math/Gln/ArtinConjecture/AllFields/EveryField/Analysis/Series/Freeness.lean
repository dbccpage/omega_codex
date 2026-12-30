import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open scoped Polynomial TensorProduct
namespace ArtinAllFields.EF.An.RatioSeries
variable {A M M' ι : Type} [CommRing A] [AddCommGroup M] [AddCommGroup M']

theorem sum_smul_eq [Module A[X] M] (t : Finset ι) (Q : ι → A[X]) (b : ι → M) (n : ℕ) (h : (t.sup fun j => (Q j).natDegree) ≤ n) :
    ∑ j ∈ t, Q j • b j = ∑ i ∈ .range (n + 1), (.X ^ i : A[X]) • ∑ j ∈ t, Polynomial.C ((Q j).coeff i) • b j := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [← Finset.sum_smul, Polynomial.X_pow_mul_C, Polynomial.C_mul_X_pow_eq_monomial]
  rw [← (Q j).as_sum_range' _ (Nat.lt_succ_of_le (Finset.sup_le_iff.1 h j hj))]

theorem fg_lift [IsNoetherianRing A] [Module A M] [Module A M'] (L : M →ₗ[A] M') (W Z : Submodule A M') (fg : W.FG) (h : ∀ f, ∃ w ∈ W, L f - w ∈ Z) :
    ∃ P : Submodule A M, P.FG ∧ ∀ f, ∃ f' ∈ P, L f - L f' ∈ Z := by
  have : (LinearMap.range (Z.mkQ ∘ₗ L)).FG := (fg.map Z.mkQ).of_le <| by
    rintro _ ⟨f, rfl⟩
    exact (h f).imp fun w h => ⟨h.1, ((Submodule.Quotient.eq Z).2 h.2).symm⟩
  obtain ⟨n, v, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 this
  choose b hb using fun i => e.le (Submodule.subset_span (Set.mem_range_self i))
  obtain rfl : (Z.mkQ ∘ₗ L) ∘ b = v := funext hb
  rw [Set.range_comp, ← Submodule.map_span] at e
  exact ⟨_, Submodule.fg_span (Set.finite_range b), fun f => (e.ge ⟨f, rfl⟩).imp fun _ h => ⟨h.1, (Submodule.Quotient.eq Z).1 h.2.symm⟩⟩

section
variable [Module A M] [Module A M'] {a : A}

structure BijMod (a : A) (φ : M' →ₗ[A] M) : Prop where
  onto : ∀ m, ∃ x m', φ x + a • m' = m
  inj : ∀ x m, φ x = a • m → ∃ x', x = a • x'

theorem BijMod.pow {φ : M' →ₗ[A] M} (h : BijMod a φ) (reg : IsSMulRegular M a) (n : ℕ) : BijMod (a ^ n) φ := by
  induction n with
  | zero => exact ⟨fun m => ⟨0, m, by simp⟩, by simp⟩
  | succ n ih =>
    refine ⟨fun m => ?_, fun x m e => ?_⟩
    · obtain ⟨x, m, rfl⟩ := h.onto m
      obtain ⟨y, m, rfl⟩ := ih.onto m
      exact ⟨x + a • y, m, by rw [map_add, map_smul]; module⟩
    · rw [pow_succ', mul_smul] at e
      obtain ⟨x, rfl⟩ := h.inj _ _ e
      obtain ⟨x, rfl⟩ := ih.inj x m (reg ((φ.map_smul _ _).symm.trans e))
      exact ⟨x, by module⟩

theorem BijMod.basis {b : ι → M} (h : BijMod a (Finsupp.linearCombination A b)) (R : Type) [CommRing R] [Algebra A R] (z : algebraMap A R a = 0) :
    ∃ B : Module.Basis ι R (R ⊗[A] M), ∀ i, B i = 1 ⊗ₜ b i := by
  let π := (Finsupp.linearCombination A b).coprod (a • LinearMap.id)
  let ρ : (ι →₀ A) →ₗ[A] ι →₀ R := Finsupp.mapRange.linearMap (Algebra.linearMap A R)
  have s : Function.Surjective π := fun m => Prod.exists.2 (h.onto m)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : M →ₗ[A] ι →₀ R, ∀ x, ψ (π x) = ρ x.1 := by
    refine ⟨(LinearMap.ker π).liftQ (ρ ∘ₗ .fst ..) (fun x hx => ?_) ∘ₗ (π.quotKerEquivOfSurjective s).symm.toLinearMap, fun x => ?_⟩
    · obtain ⟨y, e⟩ := h.inj x.1 (-x.2) (by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hx)
      change ρ x.1 = 0
      rw [e, map_smul, ← algebraMap_smul R, z, zero_smul]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show (π.quotKerEquivOfSurjective s).symm (π x) = Submodule.Quotient.mk x from (LinearEquiv.symm_apply_eq _).2 rfl]; rfl
  have hb (i) : ψ (b i) = .single i 1 := by simpa [π, ρ] using hψ (.single i 1, 0)
  refine ⟨.mk (v := fun i => 1 ⊗ₜ b i) (.of_comp (ψ.liftBaseChange R) ?_) ?_, fun i => Module.Basis.mk_apply ..⟩
  · simpa [Function.comp_def, hb] using Finsupp.linearIndependent_single_one R ι
  · rintro x -
    induction x with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | tmul r m =>
      obtain ⟨x, m, rfl⟩ := h.onto m
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, ← algebraMap_smul R a, z, zero_smul, add_zero, Finsupp.linearCombination_apply,
        Finsupp.sum, TensorProduct.tmul_sum]
      refine sum_mem fun i _ => ?_
      rw [← TensorProduct.smul_tmul, TensorProduct.tmul_eq_smul_one_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable (M) in
theorem exists_lift (mx : (Ideal.span {a}).IsMaximal) : ∃ (ι : Type) (b : ι → M), (∀ m, ∃ (t : Finset ι) (c : ι → A) (m' : M), ∑ i ∈ t, c i • b i + a • m' = m) ∧
    ∀ (t : Finset ι) (c : ι → A) (m : M), ∑ i ∈ t, c i • b i = a • m → ∀ i ∈ t, a ∣ c i := by
  let := Ideal.Quotient.field (Ideal.span {a})
  obtain ⟨ι, B⟩ := (Module.Free.of_divisionRing (A ⧸ Ideal.span {a}) (M ⧸ (Ideal.span {a} • ⊤ : Submodule A M))).exists_basis
  choose b hb using fun i => Submodule.mkQ_surjective _ (B i)
  have mem (m : M) : m ∈ (Ideal.span {a} • ⊤ : Submodule A M) ↔ ∃ m', a • m' = m := by
    simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  have e (t : Finset ι) (c : ι → A) : (Ideal.span {a} • ⊤ : Submodule A M).mkQ (∑ i ∈ t, c i • b i) = ∑ i ∈ t, Ideal.Quotient.mk (.span {a}) (c i) • B i := by
    simp only [map_sum, ← hb]; rfl
  refine ⟨ι, b, fun m => ?_, fun t c m h i hi => ?_⟩
  · obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (B.mem_span (Submodule.mkQ _ m))
    choose c hc using fun i => Ideal.Quotient.mk_surjective (x i)
    have := e x.support c
    simp only [hc] at this
    obtain ⟨m', h⟩ := (mem _).1 ((Submodule.Quotient.eq _).1 (this.trans hx).symm)
    exact ⟨x.support, c, m', by rw [h, add_sub_cancel]⟩
  · exact Ideal.mem_span_singleton.1 <| Ideal.Quotient.eq_zero_iff_mem.1 <| linearIndependent_iff'.1 B.linearIndependent t _
      ((e t c).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ((mem _).2 ⟨m, h.symm⟩))) i hi
end

open Polynomial in
theorem exists_bijMod [Module A[X] M] {a : A} (mx : (Ideal.span {a}).IsMaximal) (P : Set M) (P0 : 0 ∈ P) (Pa : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (Ps : ∀ c : A, ∀ x ∈ P, C c • x ∈ P) (onto : ∀ m : M, ∃ x ∈ Submodule.span A[X] P, ∃ m', m - x = C a • m')
    (inj : ∀ (t : Finset ℕ) (G : ℕ → M) (m : M), (∀ i, G i ∈ P) → ∑ i ∈ t, (X ^ i : A[X]) • G i = C a • m → ∀ i ∈ t, ∃ g ∈ P, G i = C a • g) :
    ∃ (ι : Type) (b : ι → M), BijMod (C a) (Finsupp.linearCombination A[X] b) := by
  let : Module A M := .compHom M (C : A →+* A[X])
  have sm (c : A) (m : M) : c • m = C c • m := rfl
  obtain ⟨P, rfl⟩ : ∃ P' : Submodule A M, (P' : Set M) = P := ⟨⟨⟨⟨P, fun h k => Pa _ h _ k⟩, P0⟩, fun c _ h => Ps c _ h⟩, rfl⟩
  obtain ⟨ι, b, b1, b2⟩ := exists_lift P mx
  refine ⟨ι, fun i => b i, fun m => ?_, fun x m e => ?_⟩
  · obtain ⟨x, hx, m', e⟩ := onto m
    have : x ∈ LinearMap.range ((Finsupp.linearCombination A[X] fun i => (b i : M)).coprod (C a • LinearMap.id)) := by
      refine Submodule.span_le.2 (fun y hy => ?_) hx
      obtain ⟨t, c, m, e⟩ := b1 ⟨y, hy⟩
      exact ⟨(∑ i ∈ t, .single i (C (c i)), m), by simpa [sm] using congrArg Subtype.val e⟩
    obtain ⟨y, rfl⟩ := this
    exact ⟨y.1, y.2 + m', by rw [smul_add, ← e, ← add_assoc]; exact add_sub_cancel _ _⟩
  · have (j : ι) (hj : j ∈ x.support) : C a ∣ x j := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      obtain ⟨g, hg, e⟩ := inj _ _ m (fun i => P.sum_mem fun j _ => Ps _ _ (b j).2)
        ((sum_smul_eq x.support x (fun i => (b i : M)) _ (Nat.le_add_left _ i)).symm.trans e) i (Finset.mem_range.2 (by omega))
      exact b2 x.support (fun j => (x j).coeff i) ⟨g, hg⟩ (Subtype.ext (by simpa [sm] using e)) j hj
    choose! y hy using this
    refine ⟨∑ j ∈ x.support, .single j (y j), x.sum_single.symm.trans ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [Finsupp.smul_single, smul_eq_mul, hy j hj]
end ArtinAllFields.EF.An.RatioSeries
