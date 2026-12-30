import Gln.ForMathlib.Derivation.Unramified
import Gln.ForMathlib.Field.Point.Specialization
import Gln.ForMathlib.LinearAlgebra.BaseChange.Basic

open Module IntermediateField

namespace Derivation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem _root_.Algebra.FormallySmooth.of_charZero (A L : Type*) [CommRing A] [IsDomain A]
    [CharZero A] [Field L] [Algebra A L] [FaithfulSMul A L] : Algebra.FormallySmooth A L := by
  let := FractionRing.liftAlgebra A L
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (FractionRing A) L
  have algebraic := hs.isAlgebraic_field
  have smooth : Algebra.FormallySmooth (FractionRing A) L :=
    .of_algebraicIndependent_of_isSeparable hs.1
  exact .comp A (FractionRing A) L

open MvPolynomial in
theorem _root_.AlgebraicIndependent.exists_derivation_apply_eq_of_isSeparable {ι : Type*}
    {z : ι → L} (hz : AlgebraicIndependent K z) [Algebra.IsSeparable (adjoin K (Set.range z)) L]
    (v : ι → L) : ∃ D : Derivation K L L, ∀ i, D (z i) = v i := by
  let A := MvPolynomial ι K
  let : Algebra A L := (aeval z).toRingHom.toAlgebra
  have tower : IsScalarTower K A L := .of_algHom (aeval z)
  have faithful : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hz
  let := FractionRing.liftAlgebra A L
  have separable : Algebra.IsSeparable (FractionRing A) L :=
    .of_equiv_equiv hz.aevalEquivField.symm.toRingEquiv (.refl L) (RingHom.ext hz.lift_reprField)
  have etale_field : Algebra.FormallyEtale (FractionRing A) L := .of_isSeparable _ _
  have etale : Algebra.FormallyEtale A L := .comp A (FractionRing A) L
  obtain ⟨D, hD⟩ := Algebra.FormallySmooth.exists_derivation_extension L (mkDerivation K v)
  exact ⟨D, fun i => by simpa [RingHom.algebraMap_toAlgebra] using hD (X i)⟩

open MvPolynomial in
theorem exists_apply_eq_of_algebraicIndependent {R ι : Type*} [CommRing R] [CharZero R]
    [Algebra R L] {t : ι → L} (ht : AlgebraicIndependent R t) (v : ι → L) :
    ∃ D : Derivation R L L, ∀ i, D (t i) = v i := by
  let A := MvPolynomial ι R
  let : Algebra A L := (aeval t).toRingHom.toAlgebra
  have tower : IsScalarTower R A L := .of_algHom (aeval t)
  have faithful : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr ht
  have domain : IsDomain R := ht.algebraMap_injective.isDomain _
  obtain ⟨D, hD⟩ :=
    (Algebra.FormallySmooth.of_charZero A L).exists_derivation_extension L (mkDerivation R v)
  exact ⟨D, fun i ↦ by simpa [RingHom.algebraMap_toAlgebra, A] using hD (X i)⟩

section CharZero

variable [CharZero K]

theorem exists_extension_of_faithfulSMul {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra A L] [IsScalarTower K A L] [FaithfulSMul A L] (D : Derivation K A L) :
    ∃ D' : Derivation K L L, ∀ a, D' (algebraMap A L a) = D a := by
  have charZero : CharZero A := Algebra.charZero_of_charZero K A
  have smooth := Algebra.FormallySmooth.of_charZero A L
  exact smooth.exists_derivation_extension L D

theorem exists_extension_algHom {F : Type*} [Field F] [Algebra K F] (f : F →ₐ[K] L)
    (D : Derivation K F F) : ∃ D' : Derivation K L L, ∀ a, D' (f a) = f (D a) := by
  algebraize [f.toRingHom]
  exact ((Algebra.linearMap F L).compDer D).exists_extension_of_faithfulSMul

end CharZero

section Extends

variable {R F L : Type*} [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra R L] [Algebra F L]

def Extends (D' : Derivation R L L) (D : Derivation R F F) : Prop :=
  ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

variable [CharZero F] [IsScalarTower R F L] (D : Derivation R F F)

theorem exists_extends {ι : Type*} {t : ι → L} (ht : AlgebraicIndependent F t) (v : ι → L) :
    ∃ D' : Derivation R L L, D'.Extends D ∧ ∀ i, D' (t i) = v i := by
  obtain ⟨D₀, extension⟩ := (Algebra.FormallySmooth.of_charZero F L).exists_derivation_extension L
    ((Algebra.linearMap F L).compDer D)
  obtain ⟨ε, value⟩ := exists_apply_eq_of_algebraicIndependent ht fun i ↦ v i - D₀ (t i)
  exact ⟨D₀ + ε.restrictScalars R, fun a ↦ by simpa using extension a, by simp [value]⟩

theorem exists_extends_apply_eq {s : L} (hs : Transcendental F s) (b : L) :
    ∃ D' : Derivation R L L, D'.Extends D ∧ D' s = b := by
  simpa using D.exists_extends (t := fun _ : Unit ↦ s) (algebraicIndependent_unique_type_iff.2 hs)
    fun _ ↦ b

end Extends

section Uniqueness

variable {V : Type*} [AddCommGroup V] [Module L V] [Module K V] {s : Set L} {a : L}

theorem apply_mem_of_mem_intermediateField_adjoin (D : Derivation K L V)
    (N : Submodule (adjoin K s) V) (hs : ∀ a ∈ s, D a ∈ N) (ha : a ∈ adjoin K s) : D a ∈ N := by
  induction ha using adjoin_induction with
  | mem a ha => exact hs a ha
  | algebraMap c => simp
  | add a b _ _ hDa hDb => simpa using add_mem hDa hDb
  | inv a ha hDa =>
    rw [D.leibniz_inv]
    exact N.smul_mem (-⟨a, ha⟩⁻¹ ^ 2) hDa
  | mul a b ha hb hDa hDb =>
    rw [D.leibniz]
    exact add_mem (N.smul_mem ⟨a, ha⟩ hDb) (N.smul_mem ⟨b, hb⟩ hDa)

theorem apply_mem_intermediateField_adjoin (D : Derivation K L L)
    (hs : ∀ a ∈ s, D a ∈ adjoin K s) (ha : a ∈ adjoin K s) : D a ∈ adjoin K s := by
  simpa using D.apply_mem_of_mem_intermediateField_adjoin 1 (by simpa using hs) ha

theorem apply_eq_zero_of_mem_adjoin (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : a ∈ adjoin K s) : D a = 0 :=
  D.apply_mem_of_mem_intermediateField_adjoin ⊥ hs ha

theorem apply_eq_zero_of_isSeparable (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : IsSeparable (adjoin K s) a) : D a = 0 := by
  have kills (c : adjoin K s) : D c = 0 := D.apply_eq_zero_of_mem_adjoin hs c.2
  let p := minpoly (adjoin K s) a
  have chain : D (p.aeval a) = p.derivative.aeval a • D a :=
    (D.extendScalars (adjoin K s) kills).map_aeval p a
  simpa [p, ha.aeval_derivative_ne_zero (minpoly.aeval _ a)] using chain.symm

end Uniqueness

section CharZero

variable [CharZero K] {s : Set L} {a : L}

theorem apply_eq_zero_of_isAlgebraic (D : Derivation K L L) (hs : ∀ a ∈ s, D a = 0)
    (ha : IsAlgebraic (adjoin K s) a) : D a = 0 :=
  D.apply_eq_zero_of_isSeparable hs (minpoly.irreducible ha.isIntegral).separable

theorem ext_of_isAlgebraic {M : Type*} [AddCommGroup M] [Module L M] [Module K M]
    [IsScalarTower K L M] (s : Set L) [Algebra.IsAlgebraic (adjoin K s) L]
    {D D' : Derivation K L M} (eqOn : ∀ a ∈ s, D a = D' a) : D = D' :=
  ext fun a ↦ sub_eq_zero.1 <| (D - D').apply_eq_zero_of_isSeparable
    (fun b hb ↦ sub_eq_zero.2 (eqOn b hb)) (Algebra.IsSeparable.isSeparable _ a)

theorem isAlgebraic_of_forall_apply_eq_zero (ha : ∀ D : Derivation K L L, D a = 0) :
    IsAlgebraic K a := by
  by_contra transcendental
  obtain ⟨D, -, hD⟩ := (0 : Derivation K K K).exists_extends_apply_eq transcendental 1
  simp [ha D] at hD

theorem isAlgebraic_adjoin_iff :
    IsAlgebraic (adjoin K s) a ↔ ∀ D : Derivation K L L, (∀ x ∈ s, D x = 0) → D a = 0 := by
  refine ⟨fun ha D hs ↦ D.apply_eq_zero_of_isAlgebraic hs ha, fun detect ↦ ?_⟩
  refine isAlgebraic_of_forall_apply_eq_zero fun D ↦ detect (D.restrictScalars K) fun x hx ↦ ?_
  exact D.map_algebraMap ⟨x, subset_adjoin K s hx⟩

theorem isAlgebraic_adjoin_of_forall_eq_zero
    (detect : ∀ D : Derivation K L L, (∀ x ∈ s, D x = 0) → D = 0) :
    Algebra.IsAlgebraic (Algebra.adjoin K s) L :=
  isAlgebraic_adjoin_iff_top.1 ⟨fun _ ↦ isAlgebraic_adjoin_iff.2 fun D hD ↦ by simp [detect D hD]⟩

end CharZero

open Filter in
theorem exists_apply_eq_eventual_value {α : Type*} (𝓕 : Filter α) [𝓕.NeBot]
    (d : α → Derivation K L L) :
    ∃ D : Derivation K L L, ∀ a c, (∀ᶠ i in 𝓕, d i a = c) → D a = c := by
  obtain ⟨φ, one⟩ : ∃ φ : Module.Dual L (𝓕.Germ L), φ 1 = 1 :=
    Module.Projective.exists_dual_eq_one L one_ne_zero
  let germ : (α → L) →ₗ[L] 𝓕.Germ L := ⟨⟨(↑), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let D : Derivation K L (α → L) :=
    .mk' (.pi fun i ↦ d i) fun a b ↦ funext fun i ↦ (d i).leibniz a b
  refine ⟨(φ ∘ₗ germ).compDer D, fun a c eq ↦ ?_⟩
  calc φ (d · a :) = φ (c • 1) := congrArg φ (Germ.coe_eq.2 (eq.mono (by simp)))
    _ = c := by simp [one]

end Derivation

theorem Submodule.le_of_forall_derivation {K L ι : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] [IsIntegrallyClosedIn K L] [Finite ι] {V W : Submodule L (ι → L)}
    (stable : ∀ D : Derivation K L L, ∀ v ∈ V, D ∘ v ∈ V)
    (hW : ∀ c, algebraMap K L ∘ c ∈ V → algebraMap K L ∘ c ∈ W) : V ≤ W :=
  le_of_stable_of_forall_algebraMap_comp_mem (fun D : Derivation K L L ↦ (D : L →+ L)) (fun c hc ↦
    IsIntegrallyClosedIn.isIntegral_iff.1
    (Derivation.isAlgebraic_of_forall_apply_eq_zero (by simpa using hc)).isIntegral) stable hW

section Constants

variable {R K A Ω : Type*} [CommRing R] [Field K] [Field A] [Field Ω] [Algebra R Ω] [Algebra K A]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower K A Ω]

theorem LinearIndependent.of_forall_derivation_extends {S α ι : Type*} [CommRing S] [Algebra S A]
    (δ : α → Derivation S A A)
    (constants : ∀ c, (∀ a, δ a c = 0) → c ∈ Set.range (algebraMap K A)) {u : ι → Ω}
    (extend : ∀ a, ∃ Δ : Derivation R Ω Ω,
      (∀ c, Δ (algebraMap A Ω c) = algebraMap A Ω (δ a c)) ∧ ∀ i, Δ (u i) = 0)
    (hu : LinearIndependent K u) : LinearIndependent A u := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  let V := (Fintype.linearCombination A fun i : s ↦ u i).ker
  have mem_iff (v : s → A) : v ∈ V ↔ ∑ i, v i • u i = 0 := Iff.rfl
  have stable (a) (v) (hv : v ∈ V) : δ a ∘ v ∈ V := by
    obtain ⟨Δ, extension, kills⟩ := extend a
    calc ∑ i, δ a (v i) • u i
      _ = Δ (∑ i, v i • u i) := by simp [Algebra.smul_def, extension, kills, mul_comm]
      _ = 0 := by rw [(mem_iff v).1 hv, map_zero]
  have le_bot : V ≤ ⊥ := V.le_of_stable_of_forall_algebraMap_comp_mem (fun a ↦ (δ a : A →+ A))
    (by simpa using constants) stable
    fun (v : s → K) hv ↦ by
      have relation : ∑ i, v i • u i = 0 := by simpa [mem_iff] using hv
      simp [funext_iff, Fintype.linearIndependent_iff.1
        (hu.comp _ Subtype.val_injective) v relation]
  exact Fintype.linearIndependent_iff.2 fun b hb ↦ congrFun (le_bot ((mem_iff b).2 hb))

theorem IntermediateField.linearDisjoint_of_forall_derivation_extends [CharZero K]
    [IsIntegrallyClosedIn K A] {W : IntermediateField K Ω}
    (extend : ∀ δ : Derivation K A A, ∃ Δ : Derivation R Ω Ω,
      (∀ a, Δ (algebraMap A Ω a) = algebraMap A Ω (δ a)) ∧ ∀ w ∈ W, Δ w = 0) :
    W.LinearDisjoint A :=
  let e := Module.Basis.ofVectorSpace K W
  .of_basis_left e <|
    .of_forall_derivation_extends id (fun _ hc ↦ IsIntegrallyClosedIn.isIntegral_iff.1
      (Derivation.isAlgebraic_of_forall_apply_eq_zero hc).isIntegral)
    (fun δ ↦ (extend δ).imp fun _ ↦ .imp_right fun kills i ↦ kills _ (e i).2)
    (e.linearIndependent.map' W.val.toLinearMap (Submodule.ker_subtype W.toSubmodule))

end Constants

theorem Derivation.algEquiv_apply_comm {R L S : Type*} [CommRing R] [Field L] [Algebra R L]
    [SetLike S L] [SubfieldClass S L] {F : S} (δ : Derivation R L L) (stable : ∀ b ∈ F, δ b ∈ F)
    (τ : L ≃ₐ[F] L) {a : L} (ha : IsSeparable F a) : τ (δ a) = δ (τ a) := by
  let : Differential L := ⟨δ.restrictScalars ℤ⟩
  let : Differential F := ⟨(δ.restrictScalars ℤ).restrictSubalgebra F stable⟩
  have : DifferentialAlgebra F L := ⟨fun _ ↦ rfl⟩
  exact Differential.algEquiv_deriv τ a ha

section Transversal

open Algebra KaehlerDifferential TensorProduct

variable (R : Type*) {A Ω : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [Field Ω]
  [Algebra R A] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra A Ω] [IsScalarTower R A Ω]

theorem Derivation.exists_apply_eq_one_of_notMem_ker_sq
    (surjective : Function.Surjective (algebraMap A Ω)) {ξ : A}
    (mem : ξ ∈ RingHom.ker (algebraMap A Ω))
    (notMem : ξ ∉ RingHom.ker (algebraMap A Ω) ^ 2) : ∃ D : Derivation R A Ω, D ξ = 1 := by
  have smooth := FormallySmooth.of_charZero R Ω
  let P : Extension R Ω := ⟨A, _, Function.surjInv_eq surjective⟩
  have injective : Function.Injective P.cotangentComplex :=
    P.subsingleton_h1Cotangent.1 (Extension.H1Cotangent.map_defaultHom_surjective P).subsingleton
  have class_ne : Extension.Cotangent.mk (P := P) ⟨ξ, mem⟩ ≠ 0 :=
    mt (Extension.Cotangent.mk_eq_zero_iff _).1 notMem
  have differential_ne : (1 : Ω) ⊗ₜ[A] D R A ξ ≠ 0 := (map_ne_zero_iff _ injective).2 class_ne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one Ω differential_ne
  exact ⟨(φ.restrictScalars A ∘ₗ TensorProduct.mk A Ω _ 1).compDer (D R A), hφ⟩

end Transversal
