import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped TensorProduct

theorem exists_common_field {V A B κ : Type} [CommRing V] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Field κ]
    [Algebra V A] [Algebra V B] [Algebra V κ] [Module.Flat V A] [Module.Flat V B] (φ : A →ₐ[V] κ) (φ' : B →ₐ[V] κ) :
    ∃ (Ω : Type) (_ : Field Ω) (i : A →+* Ω) (i' : B →+* Ω), Function.Injective i ∧ Function.Injective i' ∧
      (∀ a : V, i (algebraMap V A a) = i' (algebraMap V B a)) ∧ (∀ x y, i x = i' y → φ x = φ' y) ∧
      ∀ x y, i x * i' y = 1 → φ x * φ' y = 1 := by
  let ψ : A ⊗[V] B →ₐ[V] κ := Algebra.TensorProduct.productMap φ φ'
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (A ⊗[V] B))) (J := RingHom.ker ψ) bot_le
  have : p.IsPrime := hp.1.1
  have hd := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp
  let Ω := FractionRing ((A ⊗[V] B) ⧸ p)
  let q : A ⊗[V] B →+* Ω := (algebraMap ((A ⊗[V] B) ⧸ p) Ω).comp (Ideal.Quotient.mk p)
  have hq (z) (hz : q z = 0) : z ∈ p :=
    Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _ (IsFractionRing.injective _ Ω)).1 hz)
  have hq' (z z') (hz : q z = q z') : ψ z = ψ z' := by
    have := hle (hq (z - z') (by rw [map_sub, hz, sub_self]))
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  refine ⟨Ω, inferInstance, q.comp (Algebra.TensorProduct.includeLeftRingHom),
    q.comp (Algebra.TensorProduct.includeRight (R := V) (A := A) (B := B) : B →+* A ⊗[V] B), ?_, ?_, ?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => ?_
    refine Set.disjoint_left.1 hd (hq _ hx) (mem_nonZeroDivisors_iff_left.2 fun z hz => ?_)
    have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := B) (LinearMap.mulLeft V x)
      (fun a b hab => mul_left_cancel₀ h0 hab)
    have e : ∀ z : A ⊗[V] B, LinearMap.rTensor B (LinearMap.mulLeft V x) z = (x ⊗ₜ 1) * z := fun z => by
      induction z with
      | tmul a b => simp
      | add a b ha hb => rw [map_add, ha, hb, mul_add]
    exact hi (by rw [e, map_zero]; exact hz)
  · refine (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => ?_
    refine Set.disjoint_left.1 hd (hq _ hx) (mem_nonZeroDivisors_iff_left.2 fun z hz => ?_)
    have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := A) (LinearMap.mulLeft V x)
      (fun a b hab => mul_left_cancel₀ h0 hab)
    have e : ∀ z : A ⊗[V] B, LinearMap.lTensor A (LinearMap.mulLeft V x) z = (1 ⊗ₜ x) * z := fun z => by
      induction z with
      | tmul a b => simp
      | add a b ha hb => rw [map_add, ha, hb, mul_add]
    exact hi (by rw [e, map_zero]; exact hz)
  · intro a
    refine congrArg q ?_
    change algebraMap V A a ⊗ₜ 1 = (1 : A) ⊗ₜ algebraMap V B a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · intro x y h
    simpa [ψ] using hq' (x ⊗ₜ 1) (1 ⊗ₜ y) h
  · intro x y h
    have := hq' ((x ⊗ₜ 1) * (1 ⊗ₜ y)) 1 (by rw [map_mul, map_one]; exact h)
    simpa [ψ] using this

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem inv_not_isUnit {w : ValuationSubring E} {x : E} (hx : x ∉ w) (h : x⁻¹ ∈ w) : ¬ IsUnit (⟨x⁻¹, h⟩ : w) := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h1 : x⁻¹ * (y : E) = 1 := congrArg Subtype.val hy
  have : x = y := by simpa using (eq_inv_of_mul_eq_one_right h1).symm
  exact hx (this ▸ y.2)

def incl (v : ValuationSubring F) (w : ValuationSubring E) (h : ∀ a ∈ v, algebraMap F E a ∈ w) : v →+* w :=
  ((algebraMap F E).comp v.subtype).codRestrict w fun a => h a a.2

theorem incl_flat (v : ValuationSubring F) (w : ValuationSubring E) (h : ∀ a ∈ v, algebraMap F E a ∈ w) :
    letI := (incl v w h).toAlgebra
    Module.Flat v w := by
  letI := (incl v w h).toAlgebra
  have : FaithfulSMul v w := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab =>
    Subtype.ext ((algebraMap F E).injective (congrArg Subtype.val hab))
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

theorem incl_isLocalHom (v : ValuationSubring F) (w : ValuationSubring E) (h : ∀ a, algebraMap F E a ∈ w ↔ a ∈ v) :
    IsLocalHom (incl v w fun a => (h a).2) := ⟨fun a ha => by
  obtain ⟨y, hy⟩ := ha.exists_right_inv
  have h1 : algebraMap F E a * (y : E) = 1 := congrArg Subtype.val hy
  have h0 : (a : F) ≠ 0 := fun h0 => by simp [h0] at h1
  have h2 : (a : F)⁻¹ ∈ v := (h _).1 (by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right h1]; exact y.2)
  exact IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ h0))⟩

theorem exists_conj_residue [Normal F E] {w w' : ValuationSubring E} (h : ∀ a : F, algebraMap F E a ∈ w ↔ algebraMap F E a ∈ w')
    {κ : Type} [Field κ] (φ : w →+* κ) (φ' : w' →+* κ) [IsLocalHom φ] [IsLocalHom φ']
    (hφ : ∀ (a : F) (ha : algebraMap F E a ∈ w), φ ⟨_, ha⟩ = φ' ⟨_, (h a).1 ha⟩) :
    ∃ (g : E ≃ₐ[F] E) (hg : ∀ x, g x ∈ w' ↔ x ∈ w), ∀ x : w, φ' ⟨g x, (hg x).2 x.2⟩ = φ x := by
  let v := w.comap (algebraMap F E)
  letI := (incl v w fun _ ha => ha).toAlgebra
  letI := (incl v w' fun a ha => (h a).1 ha).toAlgebra
  letI : Algebra v κ := (φ.comp (incl v w fun _ ha => ha)).toAlgebra
  have := incl_flat v w fun _ ha => ha
  have := incl_flat v w' fun a ha => (h a).1 ha
  obtain ⟨Ω, _, i, i', hi, hi', h1, h2, h3⟩ := exists_common_field (V := v) (κ := κ) { φ with commutes' := fun _ => rfl }
    { φ' with commutes' := fun a => (hφ a a.2).symm }
  let j : E →+* Ω := IsFractionRing.lift hi
  let j' : E →+* Ω := IsFractionRing.lift hi'
  have hj (x : w) : j x = i x := IsFractionRing.lift_algebraMap hi x
  have hj' (x : w') : j' x = i' x := IsFractionRing.lift_algebraMap hi' x
  have hv (a : F) (ha : a ∈ v) : j (algebraMap F E a) = j' (algebraMap F E a) :=
    (hj ⟨_, ha⟩).trans ((h1 ⟨a, ha⟩).trans (hj' ⟨_, (h a).1 ha⟩).symm)
  have hF (a : F) : j (algebraMap F E a) = j' (algebraMap F E a) := by
    rcases v.mem_or_inv_mem a with ha | ha
    · exact hv a ha
    · simpa using hv _ ha
  letI : Algebra E Ω := j'.toAlgebra
  letI : Algebra F Ω := (j'.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E Ω := .of_algebraMap_eq fun _ => rfl
  let J : E →ₐ[F] Ω := { j with commutes' := hF }
  let g : E ≃ₐ[F] E := J.restrictNormal' E
  have hg (x : E) : j' (g x) = j x := J.restrictNormal_commutes E x
  have hg' (x : E) : g x ∈ w' ↔ x ∈ w := by
    constructor
    · intro hx
      by_contra hx'
      have hi := (w.mem_or_inv_mem x).resolve_left hx'
      have h0 : x ≠ 0 := fun h0 => hx' (h0 ▸ w.zero_mem)
      have := h3 ⟨_, hi⟩ ⟨_, hx⟩ (by rw [← hj, ← hj', hg, ← map_mul, inv_mul_cancel₀ h0, map_one])
      exact inv_not_isUnit hx' hi ((isUnit_map_iff φ _).1 (IsUnit.of_mul_eq_one _ this))
    · intro hx
      by_contra hx'
      have hi := (w'.mem_or_inv_mem _).resolve_left hx'
      have h0 : g x ≠ 0 := fun h0 => hx' (h0 ▸ w'.zero_mem)
      have := h3 ⟨_, hx⟩ ⟨_, hi⟩ (by rw [← hj, ← hj', ← hg, ← map_mul, mul_inv_cancel₀ h0, map_one])
      exact inv_not_isUnit hx' hi ((isUnit_map_iff φ' _).1 (IsUnit.of_mul_eq_one_right _ this))
  exact ⟨g, hg', fun x => (h2 x ⟨g x, (hg' x).2 x.2⟩ (by rw [← hj, ← hj', hg])).symm⟩

theorem exists_conj [Normal F E] {w w' : ValuationSubring E} (h : ∀ a : F, algebraMap F E a ∈ w ↔ algebraMap F E a ∈ w') :
    ∃ g : E ≃ₐ[F] E, ∀ x, g x ∈ w' ↔ x ∈ w := by
  let v := w.comap (algebraMap F E)
  have := incl_isLocalHom v w fun _ => Iff.rfl
  have := incl_isLocalHom v w' fun a => (h a).symm
  letI := (IsLocalRing.ResidueField.map (incl v w fun _ ha => ha)).toAlgebra
  letI := (IsLocalRing.ResidueField.map (incl v w' fun a ha => (h a).1 ha)).toAlgebra
  let T := IsLocalRing.ResidueField w ⊗[IsLocalRing.ResidueField v] IsLocalRing.ResidueField w'
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI := Ideal.Quotient.field m
  let a : IsLocalRing.ResidueField w →+* T ⧸ m := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let b : IsLocalRing.ResidueField w' →+* T ⧸ m := (Ideal.Quotient.mk m).comp
    (Algebra.TensorProduct.includeRight (R := IsLocalRing.ResidueField v) (A := IsLocalRing.ResidueField w)
      (B := IsLocalRing.ResidueField w') : _ →+* T)
  obtain ⟨g, hg, -⟩ := exists_conj_residue h (a.comp (IsLocalRing.residue w)) (b.comp (IsLocalRing.residue w')) fun x hx => by
    refine congrArg (Ideal.Quotient.mk m) ?_
    change algebraMap (IsLocalRing.ResidueField v) _ (IsLocalRing.residue v ⟨x, hx⟩) ⊗ₜ 1 =
      (1 : IsLocalRing.ResidueField w) ⊗ₜ algebraMap (IsLocalRing.ResidueField v) _ (IsLocalRing.residue v ⟨x, hx⟩)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  exact ⟨g, hg⟩

end SectionsAndComplements.FunctionField₂
