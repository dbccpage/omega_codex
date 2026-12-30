import Gln.AnabelianGeometry.TeichmullerForms.Moduli.GaloisCurve
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.GeneralReduction
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.RegularFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Rigidity Filter TensorProduct
open Transfer (Point)
open scoped IntermediateField Polynomial Pointwise

variable {L F F₀ : Type} [Field L] [Algebra Qbar L] [Field F] [Algebra L F] [Field F₀] [Algebra Qbar F₀] {w : Point L}

section normal
variable {T : Type} [CommRing T] [Algebra T F] [IsFractionRing T F] [IsIntegrallyClosed T] (ρ : T →+* F₀)
open Polynomial

omit [Algebra Qbar F₀] in
theorem exists_mul_eq_of_aeval_eq_zero {f : F} {p : T[X]} (hp : p.map ρ ≠ 0) (hf : aeval f p = 0) :
    ∃ a s, f * algebraMap T F s = algebraMap T F a ∧ (ρ s ≠ 0 ∨ ρ a ≠ 0) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with | _ n ih
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul p f hf)
  rw [Algebra.smul_def, mul_comm] at ha
  by_cases! h : ρ p.leadingCoeff ≠ 0 ∨ ρ a ≠ 0
  · exact ⟨a, _, ha.symm, h⟩
  have hpos := natDegree_pos_of_aeval_root (by rintro rfl; simp at hp) hf fun _ =>
    (IsFractionRing.to_map_eq_zero_iff).1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e := p.eraseLead_add_monomial_natDegree_leadingCoeff
  refine ih _ (p := p.eraseLead + monomial m a) (Nat.lt_succ_of_le (natDegree_add_le_of_degree_le
    (p.eraseLead_natDegree_le.trans (by omega)) (natDegree_monomial_le _))) ?_ ?_ rfl
  · rw [← e] at hp
    simpa only [Polynomial.map_add, map_monomial, h.1, h.2, map_zero] using hp
  · rw [← e] at hf
    simp only [map_add, aeval_monomial, hn, ha] at hf ⊢
    linear_combination hf

omit [IsFractionRing T F] [IsIntegrallyClosed T] in
theorem exists_primitive_polynomial
    (hc : ∀ a ∈ w.ring, ∃ y, algebraMap T F y = algebraMap L F a ∧ ρ y = algebraMap Qbar F₀ (w a)) {x : T}
    (hx : Transcendental Qbar (ρ x)) (hF : FiniteDimensional L⟮algebraMap T F x⟯ F) (f : F) :
    ∃ p : T[X], p.map ρ ≠ 0 ∧ aeval f p = 0 := by
  choose! y hy hy' using hc
  obtain ⟨S, c, hS, i, hi, h0⟩ := not_linearIndependent_iff.1 <|
    mt (linearIndependent_adjoin_of_pow_mul (k := L) (x := algebraMap T F x) (e := fun n : ℕ => f ^ n))
      (Module.Finite.not_linearIndependent_of_infinite _)
  obtain ⟨j, hj, h0, hm⟩ := exists_forall_div_mem w.ring hi h0
  refine ⟨∑ i ∈ S, monomial i.2 (y (c i / c j) * x ^ i.1), fun h => ?_, ?_⟩
  · have hli := linearIndependent_smul (linearIndependent_pow_of_transcendental hx) (basisMonomials F₀).linearIndependent
    simp only [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one] at hli
    refine absurd (linearIndependent_iff'.1 hli S (fun i => w (c i / c j)) ?_ j hj) (by simp [h0])
    rw [← h, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_monomial, map_monomial, map_mul ρ, hy' _ (hm i hi), map_pow ρ, Algebra.smul_def]
  · rw [← smul_zero (c j)⁻¹, ← hS, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [aeval_monomial, map_mul, hy _ (hm i hi), Algebra.smul_def, map_div₀, map_inv₀, map_pow]
    ring

theorem exists_constantReduction
    (hc : ∀ a ∈ w.ring, ∃ y, algebraMap T F y = algebraMap L F a ∧ ρ y = algebraMap Qbar F₀ (w a)) {x : T}
    (hx : Transcendental Qbar (ρ x)) (hF : FiniteDimensional L⟮algebraMap T F x⟯ F) :
    ∃ r : ConstantReduction w F F₀, ∀ f f₀, r.Maps f f₀ ↔
      ∃ a s, ρ s ≠ 0 ∧ f * algebraMap T F s = algebraMap T F a ∧ f₀ * ρ s = ρ a := by
  let Γ : Subring (F × F₀) :=
    { carrier := {f | ∃ a s, ρ s ≠ 0 ∧ f.1 * algebraMap T F s = algebraMap T F a ∧ f.2 * ρ s = ρ a}
      zero_mem' := ⟨0, 1, by simp⟩
      one_mem' := ⟨1, 1, by simp⟩
      neg_mem' := fun ⟨a, s, h⟩ => ⟨-a, s, by simpa using h⟩
      add_mem' := fun ⟨a, s, h⟩ ⟨b, t, h'⟩ => ⟨a * t + b * s, s * t, by
        simp only [map_mul, map_add, Prod.fst_add, Prod.snd_add]; grind⟩
      mul_mem' := fun ⟨a, s, h⟩ ⟨b, t, h'⟩ => ⟨a * b, s * t, by
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul]; grind⟩ }
  choose! y hy hy' using id hc
  refine ⟨⟨Γ, fun f₀ ⟨a, s, hs, e, e'⟩ => ?_, fun f => ?_, fun a ha => ⟨y a, 1, by simp [hy a ha, hy' a ha]⟩⟩,
    fun _ _ => .rfl⟩
  · obtain rfl : a = 0 := by simpa using e.symm
    simpa [hs] using e'
  obtain ⟨p, hp, hf⟩ := exists_primitive_polynomial ρ hc hx hF f
  obtain ⟨a, s, e, h⟩ := exists_mul_eq_of_aeval_eq_zero ρ hp hf
  obtain hs | hs := ne_or_eq (ρ s) 0
  · exact .inl ⟨ρ a / ρ s, a, s, hs, e, div_mul_cancel₀ _ hs⟩
  obtain rfl | hf := eq_or_ne f 0
  · exact .inl ⟨0, Γ.zero_mem⟩
  · exact .inr ⟨s, a, h.neg_resolve_left hs, by simp [← e, hf], by simp [hs]⟩

end normal

variable {A B : Type} [CommRing A] [Algebra Qbar A] [CommRing B] [Algebra A B]

structure IsFibre (t : A →ₐ[Qbar] Qbar) (j : B →+* F₀) : Prop where
  const : ∀ a, j (algebraMap A B a) = algebraMap Qbar F₀ (t a)
  ker : RingHom.ker j = (RingHom.ker t).map (algebraMap A B)
  exists_div : ∀ y, ∃ a b, y = j a / j b

variable {t : A →ₐ[Qbar] Qbar} {j : B →+* F₀} {x : B}

theorem IsFibre.apply_eq_zero (hj : IsFibre t j) (τ : B →+* Qbar) (hτ : ∀ a, τ (algebraMap A B a) = t a) {b : B}
    (hb : j b = 0) : τ b = 0 :=
  (hj.ker.trans_le (Ideal.map_le_iff_le_comap.2 fun a ha => (hτ a).trans ha) : _ ≤ RingHom.ker τ) hb

theorem IsFibre.exists_smul_eq [Algebra.FiniteType A B] [IsFunctionField Qbar F₀] (hj : IsFibre t j)
    (hx : Transcendental Qbar (j x)) (ω : Ω[B⁄A]) : ∃ s, j s ≠ 0 ∧ ∃ c : B, c • KaehlerDifferential.D A B x = s • ω := by
  let N := B ∙ KaehlerDifferential.D A B x
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum B, ∀ b, b ∈ p.asIdeal ↔ j b = 0 := ⟨⟨_, RingHom.ker_isPrime j⟩, fun _ => .rfl⟩
  suffices p ∉ Module.support B (Ω[B⁄A] ⧸ N) by
    obtain ⟨s, hs, h⟩ := Module.notMem_support_iff'.1 this (N.mkQ ω)
    exact ⟨s, mt (hp s).2 hs, Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero N).1 h)⟩
  have key {M : Type} [AddCommGroup M] [Module B M] (φ : Ω[B⁄A] →ₗ[B] M) (h0 : φ (KaehlerDifferential.D A B x) = 0)
      (hM : ∀ (b : B) (m : M), b • m = 0 ↔ j b = 0 ∨ m = 0) : φ = 0 := by
    let := Module.compHom M (algebraMap A B)
    have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ => rfl
    refine Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun b => ?_)
    set δ := φ.compDer (KaehlerDifferential.D A B)
    obtain ⟨s, hs, e⟩ := exists_smul_derivation_eq_zero δ j ((algebraMap A B).comp (algebraMap Qbar A))
      (by simp [hj.const]) (fun _ => δ.map_algebraMap _) (fun b hb => by
        refine Submodule.span_induction (p := fun b _ => δ b = 0) ?_ δ.map_zero ?_ ?_ (hj.ker.le hb)
        · rintro _ ⟨a, -, rfl⟩; exact δ.map_algebraMap a
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro a b h hb; simp [hb, (hM b _).2 (.inl (hj.ker.ge h))]) hx h0 b
    exact ((hM _ _).1 e).resolve_left hs
  have := key (TensorProduct.mk B p.asIdeal.ResidueField _ 1 ∘ₗ N.mkQ)
    (by simp [(Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self _)]) fun b m => by
      rw [← algebraMap_smul p.asIdeal.ResidueField, smul_eq_zero, Ideal.algebraMap_residueField_eq_zero, hp]
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun m => ?_
  induction m with
  | add a b ha hb => rw [ha, hb, add_zero]
  | tmul a m =>
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    exact (tmul_eq_smul_one_tmul _ _).trans (smul_eq_zero_of_right a (LinearMap.congr_fun this m))

variable [Algebra A L] [IsScalarTower Qbar A L]

namespace IsCentre
variable (hw : IsCentre w (IsScalarTower.toAlgHom Qbar A L) t) (hj : IsFibre t j)

def integers : Subalgebra A L := ⟨w.ring.toSubring.toSubsemiring, fun a => (hw a).1⟩

instance instValuationRingSubtypeMemSubalgebraIntegers : ValuationRing hw.integers := inferInstanceAs (ValuationRing w.ring)

def toGeneric : hw.integers ⊗[A] B →+* L ⊗[A] B := (Algebra.TensorProduct.map hw.integers.val (.id A B)).toRingHom

@[simp] theorem toGeneric_tmul (a : hw.integers) (b : B) : hw.toGeneric (a ⊗ₜ b) = a.1 ⊗ₜ b := rfl

def toSpecial : hw.integers ⊗[A] B →+* F₀ :=
  letI := (j.comp (algebraMap A B)).toAlgebra
  (Algebra.TensorProduct.productMap (R := A) (A := hw.integers)
    ⟨(algebraMap Qbar F₀).comp (w.eval _ le_rfl).toRingHom, fun a =>
      (congrArg (algebraMap Qbar F₀) (hw a).2).trans (hj.const a).symm⟩ ⟨j, fun _ => rfl⟩).toRingHom

@[simp] theorem toSpecial_tmul (a : hw.integers) (b : B) : hw.toSpecial hj (a ⊗ₜ b) = w a • j b :=
  (Algebra.smul_def _ _).symm

theorem toGeneric_injective [Module.Flat A B] : Function.Injective (hw.toGeneric (B := B)) :=
  Module.Flat.rTensor_preserves_injective_linearMap hw.integers.val.toLinearMap Subtype.val_injective

end IsCentre

theorem eventually_exists_toGeneric (z : L ⊗[A] B) :
    ∀ᶠ w in general L, ∀ t (hw : IsCentre w (IsScalarTower.toAlgHom Qbar A L) t), z ∈ hw.toGeneric.range := by
  induction z with
  | add a b ha hb => exact (ha.and hb).mono fun w h t hw => add_mem (h.1 t hw) (h.2 t hw)
  | tmul a b => exact (eventually_mem a).mono fun w h t hw => ⟨⟨a, h⟩ ⊗ₜ b, rfl⟩

variable [Algebra.Smooth A B]

theorem eventually_toSpecial_ne_zero [Algebra.FiniteType Qbar A] [IsAlgClosed L] {z : L ⊗[A] B} (hz : z ≠ 0) :
    ∀ᶠ w in general L, ∀ {t} (hw : IsCentre w (IsScalarTower.toAlgHom Qbar A L) t) {F₀ : Type} [Field F₀]
      [Algebra Qbar F₀] {j : B →+* F₀} (hj : IsFibre t j), ∃ y, hw.toGeneric y = z ∧ hw.toSpecial hj y ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_apply_ne_zero L hz
  let χ' : B →ₐ[A] L := (χ.restrictScalars A).comp Algebra.TensorProduct.includeRight
  let := ((algebraMap A B).comp (algebraMap Qbar A)).toAlgebra
  have : IsScalarTower Qbar A B := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType Qbar B := .trans (S := A) inferInstance inferInstance
  filter_upwards [eventually_exists_toGeneric z, eventually_value_ne_zero hχ,
    eventually_isCentre (χ'.restrictScalars Qbar)] with w hy h0 ⟨τ, hτ⟩ t hw F₀ _ _ j hj
  have (y : hw.integers ⊗[A] B) : ∃ b, hw.toSpecial hj y = j b ∧ χ (hw.toGeneric y) ∈ w.ring ∧ w (χ (hw.toGeneric y)) = τ b := by
    induction y with
    | add _ _ ha hb =>
      obtain ⟨a, a₁, a₂, a₃⟩ := ha
      obtain ⟨b, b₁, b₂, b₃⟩ := hb
      exact ⟨a + b, by simp [a₁, b₁, add_mem a₂ b₂, w.value_add a₂ b₂, a₃, b₃]⟩
    | tmul a b =>
      refine ⟨w a • b, by simp [Algebra.smul_def, IsScalarTower.algebraMap_apply Qbar A B, hj.const], ?_⟩
      rw [hw.toGeneric_tmul, tmul_eq_smul_one_tmul, map_smul, map_smul, ← (hτ b).2]
      exact ⟨w.ring.mul_mem _ _ a.2 (hτ b).1, w.value_mul a.2 (hτ b).1⟩
  obtain ⟨y, rfl⟩ := hy t hw
  obtain ⟨b, e, -, e'⟩ := this y
  exact ⟨y, rfl, fun h => h0 (e'.trans (hj.apply_eq_zero τ
    (fun a => (hτ _).2.symm.trans ((congrArg w (χ'.commutes a)).trans (hw a).2)) (e ▸ h)))⟩

section fractions
variable [Algebra (L ⊗[A] B) F] [IsFractionRing (L ⊗[A] B) F] [IsScalarTower L (L ⊗[A] B) F]

omit [Algebra Qbar L] [Algebra Qbar A] [IsScalarTower Qbar A L] [Algebra.Smooth A B] [IsFractionRing (L ⊗[A] B) F] in
theorem algebraMap_tmul (a : L) (b : B) : algebraMap (L ⊗[A] B) F (a ⊗ₜ b) = a • algebraMap (L ⊗[A] B) F (1 ⊗ₜ b) := by
  rw [tmul_eq_smul_one_tmul]; exact map_smul (IsScalarTower.toAlgHom L (L ⊗[A] B) F) _ _

variable [IsFunctionField Qbar F₀] (hw : IsCentre w (IsScalarTower.toAlgHom Qbar A L) t) (hj : IsFibre t j)
  (hx : Transcendental Qbar (j x))
include hw hj hx

variable (F) in
theorem IsCentre.finiteDimensional : FiniteDimensional L⟮algebraMap (L ⊗[A] B) F (1 ⊗ₜ x)⟯ F := by
  have : Algebra.EssFiniteType (L ⊗[A] B) F := .of_isLocalization _ (nonZeroDivisors _)
  have : Algebra.EssFiniteType L F := .comp L (L ⊗[A] B) F
  suffices ∀ (E : Type) [Field E] [Algebra L E] [Algebra E F] [IsScalarTower L E F] (y : E),
      algebraMap E F y = algebraMap (L ⊗[A] B) F (1 ⊗ₜ x) → FiniteDimensional E F from
    this _ (IntermediateField.AdjoinSimple.gen L _) rfl
  intro E _ _ _ _ y hy
  have : Algebra.EssFiniteType E F := .of_comp L E F
  suffices Subsingleton Ω[F⁄E] from
    have : Algebra.FormallyUnramified E F := ⟨this⟩; Algebra.FormallyUnramified.finite_of_free E F
  have hB (b : B) : KaehlerDifferential.D E F (algebraMap (L ⊗[A] B) F (1 ⊗ₜ b)) = 0 := by
    let := ((algebraMap (L ⊗[A] B) F).comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
    let := ((algebraMap L E).comp (algebraMap A L)).toAlgebra
    let := ((algebraMap L F).comp (algebraMap A L)).toAlgebra
    have : IsScalarTower A E F := .of_algebraMap_eq fun _ => IsScalarTower.algebraMap_apply L E F _
    have : IsScalarTower A B F := .of_algebraMap_eq fun a => (IsScalarTower.algebraMap_apply L (L ⊗[A] B) F _).trans
      (congrArg (algebraMap (L ⊗[A] B) F) (Algebra.TensorProduct.includeRight.commutes a).symm)
    obtain ⟨s, hs, c, e⟩ := hj.exists_smul_eq hx (KaehlerDifferential.D A B b)
    replace e := congrArg (KaehlerDifferential.map A E B F) e.symm
    simp only [map_smul, KaehlerDifferential.map_D] at e
    rw [show algebraMap B F x = _ from hy.symm, Derivation.map_algebraMap, smul_zero, ← algebraMap_smul F] at e
    refine (smul_eq_zero.1 e).resolve_left fun h => hs ?_
    simpa using congrArg (hw.toSpecial hj) ((map_eq_zero_iff _ hw.toGeneric_injective (x := 1 ⊗ₜ s)).1
      ((IsFractionRing.to_map_eq_zero_iff (K := F)).1 h))
  have hR (z) : KaehlerDifferential.D E F (algebraMap (L ⊗[A] B) F z) = 0 := by
    induction z with
    | add a b ha hb => simp [ha, hb]
    | tmul a b => rw [algebraMap_tmul, ← algebraMap_smul E, Derivation.map_smul, hB, smul_zero]
  refine (Submodule.subsingleton_iff F).1 (subsingleton_of_top_eq_bot ?_)
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
  rintro _ ⟨f, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (L ⊗[A] B) f
  simp [Derivation.leibniz_div, hR]

variable (F) in
theorem IsCentre.exists_constantReduction : ∃ r : ConstantReduction w F F₀,
    (∀ y, r.Maps (algebraMap _ F (hw.toGeneric y)) (hw.toSpecial hj y)) ∧
    ∀ (σ : F ≃ₐ[L] F) (σ₀ : F₀ ≃ₐ[Qbar] F₀), (∀ b, r.Maps (σ (algebraMap (L ⊗[A] B) F (1 ⊗ₜ b))) (σ₀ (j b))) →
      ∀ f f₀, r.Maps f f₀ → r.Maps (σ f) (σ₀ f₀) := by
  let φ := (algebraMap (L ⊗[A] B) F).comp hw.toGeneric
  have hφ : Function.Injective φ := (IsFractionRing.injective _ F).comp hw.toGeneric_injective
  have hc (a : hw.integers) : φ (a ⊗ₜ 1) = algebraMap L F a := (IsScalarTower.algebraMap_apply L (L ⊗[A] B) F a).symm
  have := hφ.isDomain
  have := isIntegrallyClosed_of_smooth hw.integers (hw.integers ⊗[A] B)
  have hm (y) : φ y ∈ Subfield.closure φ.range := Subfield.subset_closure ⟨y, rfl⟩
  have hR (z) : algebraMap (L ⊗[A] B) F z ∈ Subfield.closure φ.range := by
    induction z with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a b =>
      rw [algebraMap_tmul, Algebra.smul_def]
      refine mul_mem ?_ (hm (1 ⊗ₜ b))
      obtain h | h := w.ring.mem_or_inv_mem a <;> simpa [hc] using hm (⟨_, h⟩ ⊗ₜ 1)
  let := φ.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (hw.integers ⊗[A] B) F).2 hφ
  have : IsFractionRing (hw.integers ⊗[A] B) F := .of_field _ _ fun f => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (L ⊗[A] B) f
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := Subring.closure_eq φ.range ▸ Subfield.mem_closure_iff.1 (div_mem (hR a) (hR b))
    exact ⟨a, b, e.symm⟩
  obtain ⟨r, hr⟩ := Rules.exists_constantReduction (w := w) (F := F) (hw.toSpecial hj)
    (fun a h => ⟨⟨a, h⟩ ⊗ₜ 1, hc _, by simp [Algebra.smul_def]⟩) (x := 1 ⊗ₜ x) (by simpa using hx)
    (hw.finiteDimensional F hj hx)
  have hT (y) : r.Maps (φ y) (hw.toSpecial hj y) :=
    (hr _ _).2 ⟨y, 1, by simp, by rw [map_one, mul_one]; rfl, by simp⟩
  refine ⟨r, hT, fun σ σ₀ h f f₀ hf => ?_⟩
  have (y : hw.integers ⊗[A] B) : r.Maps (σ (φ y)) (σ₀ (hw.toSpecial hj y)) := by
    induction y with
    | add a b ha hb => simpa only [map_add] using ha.add hb
    | tmul a b => simpa [φ, algebraMap_tmul a.1] using (h b).smul a.2
  obtain ⟨a, s, hs, e, e'⟩ := (hr _ _).1 hf
  rw [eq_div_of_mul_eq ((hT s).ne_zero hs) e, eq_div_of_mul_eq hs e', map_div₀, map_div₀]
  exact (this a).div (this s) (by simpa using hs)

end fractions

theorem exists_galoisCurve [Algebra.FiniteType Qbar A] [IsAlgClosed L] [CharZero L] {g : ℕ} {G : Type} [Group G]
    (act : G →* B ≃ₐ[A] B) {I : Type*} {l : Filter I} [l.NeBot] {w : I → Point L} (hl : Tendsto w l (general L))
    {t : I → A →ₐ[Qbar] Qbar} (hw : ∀ i, IsCentre (w i) (IsScalarTower.toAlgHom Qbar A L) (t i))
    {C₀ : I → GaloisCurve Qbar g G} {j : ∀ i, B →+* (C₀ i).F} (hj : ∀ i, IsFibre (t i) (j i))
    (hG : ∀ i γ b, j i (act γ b) = γ • j i b) (hx : ∀ i, Transcendental Qbar (j i x)) :
    ∃ (C : GaloisCurve L g G) (ι : B → C.F) (r : ∀ i, ConstantReduction (w i) C.F (C₀ i).F), IsGeneral r l ∧
      (∀ i b, (r i).Maps (ι b) (j i b)) ∧ ∀ i (γ : G) f f₀, (r i).Maps f f₀ → (r i).Maps (γ • f) (γ • f₀) := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have hne {z : L ⊗[A] B} (hz : z ≠ 0) := (hl.eventually (eventually_toSpecial_ne_zero hz)).mono
    fun i h => h (hw i) (hj i)
  have := ((hw i₀).toSpecial (hj i₀)).domain_nontrivial
  have := ((hw i₀).toGeneric_injective (B := B)).nontrivial
  have : NoZeroDivisors (L ⊗[A] B) := ⟨fun {a b} e => by
    by_contra! h
    obtain ⟨i, ⟨a, rfl, ha⟩, b, rfl, hb⟩ := ((hne h.1).and (hne h.2)).exists
    rw [← map_mul, map_eq_zero_iff _ (hw i).toGeneric_injective] at e
    exact mul_ne_zero ha hb (by rw [← map_mul, e, map_zero])⟩
  have := NoZeroDivisors.to_isDomain (L ⊗[A] B)
  obtain ⟨F, _, _, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (_ : Algebra (L ⊗[A] B) F),
      IsFractionRing (L ⊗[A] B) F ∧ IsScalarTower L (L ⊗[A] B) F :=
    ⟨FractionRing (L ⊗[A] B), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  choose r hr hσ using fun i => (hw i).exists_constantReduction F (hj i) (hx i)
  have hι (i b) : (r i).Maps (algebraMap (L ⊗[A] B) F (1 ⊗ₜ b)) (j i b) := by simpa using hr i (1 ⊗ₜ b)
  have : IsFunctionField L F := ⟨_, (hι i₀ x).transcendental (hx i₀), (hw i₀).finiteDimensional F (hj i₀) (hx i₀)⟩
  have h : IsGeneral r l := by
    refine ⟨fun f => ?_, fun i f₀ => ?_, _, .of_forall fun i => (hι i x).eq.symm ▸ hx i⟩
    · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (L ⊗[A] B) f
      filter_upwards [hl.eventually (eventually_exists_toGeneric a), hne (nonZeroDivisors.ne_zero hb)]
      rintro i ha ⟨b, rfl, h0⟩
      obtain ⟨a, rfl⟩ := ha _ (hw i)
      exact ((hr i a).div (hr i b) h0).mem
    · obtain ⟨a, b, rfl⟩ := (hj i).exists_div f₀
      by_cases hb : j i b = 0
      · exact ⟨0, by simpa [hb] using (r i).maps_zero⟩
      · exact ⟨_, (hι i a).div (hι i b) hb⟩
  let ρ : G →* F ≃ₐ[L] F := (IsFractionRing.fieldEquivOfAlgEquivHom L F).comp <|
    .mk' (fun γ => Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := L)) (act γ)) fun a b => by
      rw [map_mul]; exact Algebra.TensorProduct.congr_trans .refl .refl (act b) (act a)
  let := MulSemiringAction.compHom F ρ
  have : SMulCommClass G L F := ⟨fun γ => map_smul (ρ γ)⟩
  have hρ (i) (γ : G) : ∀ f f₀, (r i).Maps f f₀ → (r i).Maps (γ • f) (γ • f₀) :=
    hσ i (ρ γ) (MulSemiringAction.toAlgEquiv _ _ γ) fun b => by simpa [ρ, hG] using hι i (act γ b)
  refine ⟨⟨F, fun v γ hγ => ?_, ?_⟩, _, r, h, hι, hρ⟩
  · obtain ⟨i, v₀, h₀⟩ := (h.exists_smul_eq hρ (v := v) (γ := γ) (Place.ext ((v.ring_smul γ).trans hγ))).exists
    exact (C₀ i).free v₀ γ (by rw [← Place.ring_smul, h₀])
  · have h₀ := (C₀ i₀).genus_eq
    rwa [h.genus_eq (g := genus Qbar (C₀ i₀).F) fun i => by have := (C₀ i).genus_eq; omega]

end MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
