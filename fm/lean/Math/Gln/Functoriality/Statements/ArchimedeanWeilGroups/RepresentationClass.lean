import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
open NumberField Matrix Complex Representation
open scoped Quaternion Classical TensorProduct DirectSum
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.WeilRepClassProperties
open ArchimedeanLanglandsParameter (W tw)

theorem ne0 {x : ℍˣ} {z : ℂ} (h : x.val = z) : z ≠ 0 := by
  rintro rfl
  exact x.ne_zero (by rw [h]; simp)

theorem norm_ne {z : ℂ} (h : z ≠ 0) : (‖z‖ : ℂ) ≠ 0 := by
  simpa using h

theorem complexChar_add_add (l l' : ℤ) (u u' : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ArchimedeanLanglandsParameter.complexQuasiCharacter (l + l') (u + u') z = ArchimedeanLanglandsParameter.complexQuasiCharacter l u z * ArchimedeanLanglandsParameter.complexQuasiCharacter l' u' z := by
  have h1 : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (norm_ne hz)
  unfold ArchimedeanLanglandsParameter.complexQuasiCharacter
  rw [zpow_add₀ h1, mul_add, Complex.cpow_add _ _ (norm_ne hz)]
  ring

theorem complexChar_add_real (l : ℤ) (u : ℂ) (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ArchimedeanLanglandsParameter.complexQuasiCharacter l (u + s) z = ((‖z‖ ^ (2 * s) : ℝ) : ℂ) * ArchimedeanLanglandsParameter.complexQuasiCharacter l u z := by
  unfold ArchimedeanLanglandsParameter.complexQuasiCharacter
  rw [mul_add, Complex.cpow_add _ _ (norm_ne hz), Complex.ofReal_cpow (norm_nonneg _)]
  push_cast
  ring

theorem norm_of {x : ℍˣ} {z : ℂ} (h : x.val = z) : ‖x.val‖ = ‖z‖ := by
  rw [h]; exact WeilGroupStructure.norm_complexUnitToQuat (Units.mk0 z (ne0 h))

section gen
variable {Γ : Subgroup ℍˣ} {V V' : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']

theorem fin_of {ρ : Representation ℂ Γ V} (h : Diag ρ) : Module.Finite ℂ V := by
  obtain ⟨ι, _, b, -⟩ := h
  exact Module.Finite.of_basis b

theorem trace_tensor (h : Module.Finite ℂ V) (h' : Module.Finite ℂ V') (f : V →ₗ[ℂ] V) (g : V' →ₗ[ℂ] V') :
    LinearMap.trace ℂ (V ⊗[ℂ] V') (TensorProduct.map f g) = LinearMap.trace ℂ V f * LinearMap.trace ℂ V' g := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup V' := Module.addCommMonoidToAddCommGroup ℂ
  exact LinearMap.trace_tensorProduct' f g

theorem trace_eqv (h : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] V') (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V' (e.conj f) = LinearMap.trace ℂ V f := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup V' := Module.addCommMonoidToAddCommGroup ℂ
  exact LinearMap.trace_conj' f e

theorem trace_one' (h : Module.Finite ℂ V) : LinearMap.trace ℂ V 1 = (Module.finrank ℂ V : ℂ) := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  exact LinearMap.trace_one ℂ V

theorem cls_tprod {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ V'} {c c' : ℍˣ → ℂ}
    (h : Cls ρ c) (h' : Cls ρ' c') : Cls (ρ.tprod ρ') (c * c') := by
  have f1 := fin_of h.1
  have f2 := fin_of h'.1
  obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
  obtain ⟨⟨κ, _, b', l', u', hb'⟩, hc'⟩ := h'
  refine ⟨⟨ι × κ, inferInstance, b.tensorProduct b', fun p => l p.1 + l' p.2, fun p => u p.1 + u' p.2, ?_⟩, ?_⟩
  · rintro x z ⟨a, a'⟩ hx
    rw [Module.Basis.tensorProduct_apply, Representation.tprod_apply, TensorProduct.map_tmul, hb x z _ hx, hb' x z _ hx,
      complexChar_add_add _ _ _ _ (ne0 hx), TensorProduct.smul_tmul_smul]
  · intro x
    rw [Representation.tprod_apply, trace_tensor f1 f2, hc, hc']
    rfl

theorem cls_equiv {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ V'} {c : ℍˣ → ℂ}
    (h : Cls ρ c) (e : ρ.Equiv ρ') : Cls ρ' c := by
  have f1 := fin_of h.1
  obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
  have he : ∀ x v, e.toLinearEquiv (ρ x v) = ρ' x (e.toLinearEquiv v) := fun x v =>
    IntertwiningMap.isIntertwining ρ ρ' e.toIntertwiningMap x v
  refine ⟨⟨ι, inferInstance, b.map e.toLinearEquiv, l, u, ?_⟩, ?_⟩
  · intro x z a hx
    rw [Module.Basis.map_apply, ← he, hb x z a hx, map_smul]
  · intro x
    have : ρ' x = e.toLinearEquiv.conj (ρ x) := by
      ext1 v
      rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.apply_symm_apply]
    rw [this, trace_eqv f1, hc]

theorem cls_tw {ρ : Representation ℂ Γ V} {c : ℍˣ → ℂ} (h : Cls ρ c) (s : ℝ) :
    Cls (tw s ρ) fun x => ((‖x.val‖ ^ (2 * s) : ℝ) : ℂ) * c x := by
  obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
  refine ⟨⟨ι, inferInstance, b, l, fun a => u a + s, ?_⟩, ?_⟩
  · intro x z a hx
    show (((‖x.1.val‖ ^ (2 * s) : ℝ) : ℂ) • ρ x) (b a) = _
    rw [LinearMap.smul_apply, hb x z a hx, complexChar_add_real _ _ _ (ne0 hx), norm_of hx, smul_smul]
  · intro x
    show LinearMap.trace ℂ V (((‖x.1.val‖ ^ (2 * s) : ℝ) : ℂ) • ρ x) = _
    rw [map_smul, hc, smul_eq_mul]

end gen

section sum
variable {Γ : Subgroup ℍˣ} {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]

def dsB {κ : ι → Type} (b : ∀ i, Module.Basis (κ i) ℂ (V i)) : Module.Basis (Σ i, κ i) ℂ (⨁ i, V i) := DFinsupp.basis b

theorem directSumBasis_repr {κ : ι → Type} (b : ∀ i, Module.Basis (κ i) ℂ (V i)) (w : ⨁ i, V i) (i : ι) (a : κ i) :
    (dsB b).repr w ⟨i, a⟩ = (b i).repr (w i) a := rfl

theorem directSumBasis_apply {κ : ι → Type} (b : ∀ i, Module.Basis (κ i) ℂ (V i)) (i : ι) (a : κ i) :
    dsB b ⟨i, a⟩ = DirectSum.lof ℂ ι V i (b i a) := by
  rw [Module.Basis.apply_eq_iff]
  ext ⟨j, a'⟩
  rw [directSumBasis_repr]
  by_cases e : j = i
  · subst e
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, Module.Basis.repr_self]
    by_cases e' : a = a'
    · subst e'; simp
    · rw [Finsupp.single_eq_of_ne (by simpa using fun h => e' h.symm), Finsupp.single_eq_of_ne (by simpa using fun h => e' h.symm)]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ e, map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
    exact fun h => e (congrArg Sigma.fst h)

theorem cls_sum (ρ : ∀ i, Representation ℂ Γ (V i)) (c : ι → ℍˣ → ℂ) (h : ∀ i, Cls (ρ i) (c i)) :
    Cls (directSum ρ) (∑ i, c i) := by
  choose κ fk b l u hb using fun i => (h i).1
  have hc := fun i => (h i).2
  refine ⟨⟨Σ i, κ i, inferInstance, dsB b, fun p => l p.1 p.2, fun p => u p.1 p.2, ?_⟩, ?_⟩
  · rintro x z ⟨i, a⟩ hx
    rw [directSumBasis_apply, Representation.directSum_apply, DirectSum.lmap_lof, hb i x z a hx, map_smul]
  · intro x
    rw [LinearMap.trace_eq_matrix_trace ℂ (dsB b), Matrix.trace, Finset.sum_apply]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc i x, LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [directSumBasis_repr, directSumBasis_apply, Representation.directSum_apply, DirectSum.lmap_lof]
    simp

end sum
end ArchimedeanWeilGroup.WeilRepClassProperties
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.WeilRepClassProperties

theorem w4a : W4a := by
  intro F _ τ V _ _ ρ c h
  have f1 := fin_of h.1
  refine ⟨fun c' hc => ⟨h.1, fun x => by rw [h.2, hc _ x.2]⟩, ?_, cls_tw h, ?_, ?_⟩
  · have := h.2 1
    rw [map_one, trace_one' f1] at this
    simpa using this.symm
  · intro K _ t hle
    obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
    exact ⟨⟨ι, inferInstance, b, l, u, fun x z a hx => hb (Subgroup.inclusion hle x) z a hx⟩,
      fun x => hc (Subgroup.inclusion hle x)⟩
  · intro V' _ _ ρ'
    exact ⟨fun ⟨e⟩ => cls_equiv h e, fun c' h' => cls_tprod h h'⟩

theorem w4s : W4s := by
  intro F _ τ ι _ V _ _ ρ c h
  exact cls_sum ρ c h

end ArchimedeanWeilGroup
end
