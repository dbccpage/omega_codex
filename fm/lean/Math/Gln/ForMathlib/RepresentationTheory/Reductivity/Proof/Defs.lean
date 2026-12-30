import Gln.ForMathlib.RepresentationTheory.Reductivity.Defs

open Module

noncomputable section

namespace Science.ChevalleyTensorSemisimple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k G V T : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
  {π : Representation k G V} {ρ : Representation k G T}

theorem hasCoeffsIn_self (π : Representation k G V) : HasCoeffsIn π (coeffAlgebra π) := fun ξ v =>
  Algebra.subset_adjoin ⟨ξ, v, Or.inl rfl⟩

theorem hasCoeffsIn_dual_self [FiniteDimensional k V] (π : Representation k G V) :
    HasCoeffsIn π.dual (coeffAlgebra π) := fun η ξ => by
  obtain ⟨v, rfl⟩ := (evalEquiv k V).surjective η
  exact Algebra.subset_adjoin ⟨ξ, v, Or.inr rfl⟩

def coefficient {A : Subalgebra k (G → k)} (h : HasCoeffsIn ρ A) : T →ₗ[k] Dual k T →ₗ[k] A :=
  LinearMap.mk₂ k (fun t ξ => ⟨fun g => ξ (ρ g t), h ξ t⟩) (fun _ _ _ => Subtype.ext (funext fun g => by simp))
    (fun _ _ _ => Subtype.ext (funext fun g => by simp)) (fun _ _ _ => Subtype.ext (funext fun g => by simp))
    (fun _ _ _ => Subtype.ext (funext fun g => by simp))

@[simp] theorem coefficient_apply {A : Subalgebra k (G → k)} (h : HasCoeffsIn ρ A) (t : T) (ξ : Dual k T) (g : G) :
    (coefficient h t ξ).1 g = ξ (ρ g t) := rfl

theorem coeffAlgebra_induction [FiniteDimensional k V] {p : coeffAlgebra π → Prop}
    (h1 : ∀ v ξ, p (coefficient (hasCoeffsIn_self π) v ξ)) (h2 : ∀ v ξ, p (coefficient (hasCoeffsIn_dual_self π) v ξ))
    (h3 : ∀ c, p (algebraMap k _ c)) (h4 : ∀ a b, p a → p b → p (a + b)) (h5 : ∀ a b, p a → p b → p (a * b))
    (a : coeffAlgebra π) : p a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ξ, v, rfl | rfl⟩ := hf
    · exact h1 v ξ
    · exact h2 ξ (Dual.eval k V v)
  | algebraMap c => exact h3 c
  | add a b ha hb p q => exact h4 _ _ p q
  | mul a b ha hb p q => exact h5 _ _ p q

theorem finiteType_coeffAlgebra [FiniteDimensional k V] : Algebra.FiniteType k (coeffAlgebra π) := by
  let M : Submodule k (coeffAlgebra π) := LinearMap.range (TensorProduct.lift (coefficient (hasCoeffsIn_self π))) ⊔
    LinearMap.range (TensorProduct.lift (coefficient (hasCoeffsIn_dual_self π)))
  obtain ⟨s, hs⟩ : M.FG := (Submodule.fg_iff_finiteDimensional M).2 inferInstance
  have hM : ∀ a ∈ M, a ∈ Algebra.adjoin k (s : Set (coeffAlgebra π)) := fun a ha =>
    Algebra.span_le_adjoin k _ (hs ▸ ha)
  refine ⟨s, eq_top_iff.2 fun a _ => ?_⟩
  induction a using coeffAlgebra_induction with
  | h1 v ξ => exact hM _ (Submodule.mem_sup_left ⟨v ⊗ₜ ξ, rfl⟩)
  | h2 v ξ => exact hM _ (Submodule.mem_sup_right ⟨v ⊗ₜ ξ, rfl⟩)
  | h3 c => exact algebraMap_mem _ c
  | h4 a b p q => exact add_mem (p trivial) (q trivial)
  | h5 a b p q => exact mul_mem (p trivial) (q trivial)

theorem translate_mem (a b : G) {f : G → k} (hf : f ∈ coeffAlgebra π) : (fun g => f (a * g * b)) ∈ coeffAlgebra π := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ξ, v, rfl | rfl⟩ := hf
    · exact Algebra.subset_adjoin ⟨ξ ∘ₗ π a, π b v, Or.inl (by ext; simp)⟩
    · exact Algebra.subset_adjoin ⟨ξ ∘ₗ π b⁻¹, π a⁻¹ v, Or.inr (by ext; simp)⟩
  | algebraMap c => exact algebraMap_mem _ c
  | add a b ha hb p q => exact add_mem p q
  | mul a b ha hb p q => exact mul_mem p q

def translate (π : Representation k G V) (a b : G) : coeffAlgebra π →ₐ[k] coeffAlgebra π where
  toFun f := ⟨fun g => f.1 (a * g * b), translate_mem a b f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem translate_apply (a b : G) (f : coeffAlgebra π) (g : G) : (translate π a b f).1 g = f.1 (a * g * b) := rfl

private theorem translate_translate (a b c d : G) (f : coeffAlgebra π) :
    translate π a b (translate π c d f) = translate π (c * a) (b * d) f :=
  Subtype.ext (funext fun g => by simp [mul_assoc])

private theorem translate_one (f : coeffAlgebra π) : translate π 1 1 f = f := Subtype.ext (funext fun g => by simp)

private theorem translate_coefficient (h : HasCoeffsIn ρ (coeffAlgebra π)) (a b : G) (t : T) (ξ : Dual k T) :
    translate π a b (coefficient h t ξ) = coefficient h (ρ b t) (ξ ∘ₗ ρ a) := Subtype.ext (funext fun g => by simp)

def evalAt (π : Representation k G V) (g : G) :
    coeffAlgebra π →ₐ[k] k := (Pi.evalAlgHom k (fun _ => k) g).comp (coeffAlgebra π).val

@[simp] theorem evalAt_apply (g : G) (f : coeffAlgebra π) : evalAt π g f = f.1 g := rfl

def invariantDerivations (π : Representation k G V) :
    LieSubalgebra k (Derivation k (coeffAlgebra π) (coeffAlgebra π)) where
  carrier := {D | ∀ h f, D (translate π h 1 f) = translate π h 1 (D f)}
  add_mem' p q h f := by rw [Derivation.add_apply, Derivation.add_apply, p, q, map_add]
  zero_mem' h f := by simp
  smul_mem' c D p h f := by rw [Derivation.smul_apply, Derivation.smul_apply, p, map_smul]
  lie_mem' p q h f := by rw [Derivation.commutator_apply, Derivation.commutator_apply, p, q, p, q, map_sub]

variable [FiniteDimensional k T]

def differential (h : HasCoeffsIn ρ (coeffAlgebra π)) (D : invariantDerivations π) : End k T :=
  (evalEquiv k T).symm.toLinearMap ∘ₗ (coefficient h).compr₂ ((evalAt π 1).toLinearMap ∘ₗ D.1.toLinearMap)

theorem apply_differential (h : HasCoeffsIn ρ (coeffAlgebra π)) (D : invariantDerivations π) (t : T) (ξ : Dual k T) :
    ξ (differential h D t) = (D.1 (coefficient h t ξ)).1 1 := by
  simp [differential]

theorem apply_coefficient (h : HasCoeffsIn ρ (coeffAlgebra π)) (D : invariantDerivations π) (t : T) (ξ : Dual k T) :
    D.1 (coefficient h t ξ) = coefficient h (differential h D t) ξ := by
  refine Subtype.ext (funext fun g => ?_)
  have := apply_differential h D t (ξ ∘ₗ ρ g)
  have e := translate_coefficient h g 1 t ξ
  rw [map_one, End.one_apply] at e
  rw [← e, D.2] at this
  simpa using this.symm

omit [FiniteDimensional k T] in
theorem eq_of_coefficient (h : HasCoeffsIn ρ (coeffAlgebra π)) {s t : T}
    (e : ∀ ξ, coefficient h s ξ = coefficient h t ξ) : s = t := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff k]
  intro ξ
  simpa [sub_eq_zero] using congr(($(e ξ)).1 1)

def differentialHom (h : HasCoeffsIn ρ (coeffAlgebra π)) : invariantDerivations π →ₗ⁅k⁆ End k T where
  toFun := differential h
  map_add' D E := LinearMap.ext fun t => eq_of_coefficient h fun ξ => by simp [← apply_coefficient]
  map_smul' c D := LinearMap.ext fun t => eq_of_coefficient h fun ξ => by simp [← apply_coefficient]
  map_lie' {D E} := LinearMap.ext fun t => eq_of_coefficient h fun ξ => by
    simp [← apply_coefficient, Ring.lie_def, Derivation.commutator_apply]

@[simp] theorem differentialHom_apply (h : HasCoeffsIn ρ (coeffAlgebra π)) (D : invariantDerivations π) :
    differentialHom h D = differential h D := rfl

theorem differential_mem (h : HasCoeffsIn ρ (coeffAlgebra π)) (W : Submodule k T) (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W)
    (D : invariantDerivations π)
    (w : T) (hw : w ∈ W) : differential h D w ∈ W := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ξ hξ
  have : coefficient h w ξ = 0 := Subtype.ext (funext fun g => (Submodule.mem_dualAnnihilator ξ).1 hξ _ (hW g w hw))
  rw [apply_differential, this, map_zero]; rfl

def conj (g : G) (D : invariantDerivations π) : invariantDerivations π :=
  ⟨Derivation.mk' ((translate π 1 g⁻¹).toLinearMap ∘ₗ D.1.toLinearMap ∘ₗ (translate π 1 g).toLinearMap) fun a b => by
    simp [translate_translate, translate_one], fun h f => by
    change translate π 1 g⁻¹ (D.1 (translate π 1 g (translate π h 1 f))) =
      translate π h 1 (translate π 1 g⁻¹ (D.1 (translate π 1 g f)))
    have : translate π 1 g (translate π h 1 f) = translate π h 1 (translate π 1 g f) := by simp [translate_translate]
    rw [this, D.2]; simp [translate_translate]⟩

theorem differential_conj (h : HasCoeffsIn ρ (coeffAlgebra π)) (g : G) (D : invariantDerivations π) (t : T) :
    differential h D (ρ g t) = ρ g (differential h (conj g D) t) := by
  have : differential h (conj g D) t = ρ g⁻¹ (differential h D (ρ g t)) := eq_of_coefficient h fun ξ => by
    rw [← apply_coefficient]
    change translate π 1 g⁻¹ (D.1 (translate π 1 g (coefficient h t ξ))) = _
    rw [translate_coefficient, apply_coefficient, translate_coefficient]
    congr 1
    ext; simp
  rw [this]; simp

private theorem point_mem (h : HasCoeffsIn ρ (coeffAlgebra π)) (δ : coeffAlgebra π →ₗ[k] k) (x : G) (t : T)
    (ξ : Dual k T) :
    (fun g => δ (translate π (g * x) 1 (coefficient h t ξ))) ∈ coeffAlgebra π := by
  convert h ξ (ρ x ((evalEquiv k T).symm (δ ∘ₗ coefficient h t))) using 2 with g
  have := apply_evalEquiv_symm_apply k T (ξ ∘ₗ ρ (g * x)) (δ ∘ₗ coefficient h t)
  rw [translate_coefficient, map_one, End.one_apply, ← End.mul_apply, ← map_mul]
  exact this.symm

theorem exists_invariantDerivation [FiniteDimensional k V] (x : G) (δ : coeffAlgebra π →ₗ[k] k)
    (hδ : ∀ a b, δ (a * b) = evalAt π x a * δ b + evalAt π x b * δ a) :
    ∃ D : invariantDerivations π, ∀ f, (D.1 f).1 x = δ f := by
  have one : δ 1 = 0 := by simpa using hδ 1 1
  have mem (a : coeffAlgebra π) : (fun g => δ (translate π (g * x⁻¹) 1 a)) ∈ coeffAlgebra π := by
    induction a using coeffAlgebra_induction with
    | h1 v ξ => exact point_mem _ δ _ v ξ
    | h2 v ξ => exact point_mem _ δ _ v ξ
    | h3 c =>
      convert zero_mem (coeffAlgebra π) using 1
      ext g
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, one, smul_zero]; rfl
    | h4 a b p q =>
      convert add_mem p q using 1
      ext g; simp
    | h5 a b p q =>
      convert add_mem (mul_mem a.2 q) (mul_mem b.2 p) using 1
      ext g; simp [hδ]
  refine ⟨⟨Derivation.mk' ⟨⟨fun a => ⟨_, mem a⟩, fun a b => Subtype.ext (funext fun g => by simp)⟩,
    fun c a => Subtype.ext (funext fun g => by simp)⟩ fun a b => Subtype.ext (funext fun g => by simp [hδ]),
    fun h f => Subtype.ext (funext fun g => ?_)⟩, fun f => ?_⟩
  · change δ (translate π (g * x⁻¹) 1 (translate π h 1 f)) = δ (translate π (h * g * 1 * x⁻¹) 1 f)
    simp [translate_translate, mul_assoc]
  · change δ (translate π (x * x⁻¹) 1 f) = _
    simp [translate_one]

theorem invariantDerivation_eq_zero [FiniteDimensional k V] (D : invariantDerivations π)
    (h1 : differential (hasCoeffsIn_self π) D = 0)
    (h2 : differential (hasCoeffsIn_dual_self π) D = 0) : D = 0 := by
  refine Subtype.ext (Derivation.ext fun a => ?_)
  change D.1 a = 0
  induction a using coeffAlgebra_induction with
  | h1 v ξ => simp [apply_coefficient, h1]
  | h2 v ξ => simp [apply_coefficient, h2]
  | h3 c => simp
  | h4 a b p q => simp [p, q]
  | h5 a b p q => simp [p, q]

theorem finiteDimensional_invariantDerivations [FiniteDimensional k V] : FiniteDimensional k (invariantDerivations π) :=
  Module.Finite.of_injective ((differentialHom (hasCoeffsIn_self π)).toLinearMap.prod
    (differentialHom (hasCoeffsIn_dual_self π)).toLinearMap) ((injective_iff_map_eq_zero _).2 fun D h =>
      invariantDerivation_eq_zero D (congrArg Prod.fst h) (congrArg Prod.snd h))

end Science.ChevalleyTensorSemisimple
