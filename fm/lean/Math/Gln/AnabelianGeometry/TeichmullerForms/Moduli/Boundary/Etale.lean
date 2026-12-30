import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Stalks
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
open Transfer Filter

variable {F K A B R : Type} [Field F] [Algebra Qbar F] [Field K] [Algebra Qbar K] [CommRing A] [CommRing B]
  [CommRing R]

open TensorProduct in
theorem isRadical_map [IsNoetherianRing A] {φ : A →+* R} (hφ : φ.Etale) {I : Ideal A} (hI : I.IsRadical) :
    (I.map φ).IsRadical := by
  classical
  algebraize [φ]
  have := (I.finite_minimalPrimes_of_isNoetherianRing A).fintype
  have (q : I.minimalPrimes) : q.1.IsPrime := q.2.1.1
  let ι : A ⧸ I →ₗ[A] ∀ q : I.minimalPrimes, q.1.ResidueField :=
    I.liftQ (Algebra.linearMap A _) fun a ha => funext fun q => Ideal.algebraMap_residueField_eq_zero.2 (q.2.1.2 ha)
  have hι : Function.Injective ι := by
    refine LinearMap.ker_eq_bot.1 (I.ker_liftQ_eq_bot _ _ fun a ha => hI ?_)
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 fun q hq =>
      have := hq.1.1
      Ideal.algebraMap_residueField_eq_zero.1 (congrFun ha ⟨q, hq⟩)
  have key (x : R) : x ∈ I.map (algebraMap A R) ↔ ∀ q : I.minimalPrimes, x ⊗ₜ[A] (1 : q.1.ResidueField) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,
      ← map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).injective,
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      ← map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap (M := R) ι hι),
      ← (piRight A A R _).map_eq_zero_iff, LinearMap.lTensor_tmul, show ι 1 = 1 from map_one (algebraMap A _)]
    simp [funext_iff]
  rintro x ⟨n, hn⟩
  refine (key x).2 fun q => ?_
  have := Algebra.FormallyUnramified.isReduced_of_field q.1.ResidueField (q.1.ResidueField ⊗[A] R)
  have := isReduced_of_injective _ (Algebra.TensorProduct.comm A R q.1.ResidueField).injective
  exact IsNilpotent.eq_zero ⟨n, by simpa using (key _).1 hn q⟩

variable [Algebra Qbar A] [Algebra Qbar B] [Algebra Qbar R] {X : IntermediateField Qbar F} {t : Set F} {f : F}
  {z : Point F} {ι : A →ₐ[Qbar] F} {η : R →ₐ[Qbar] F} {d : ℕ}

theorem mem_radical [Algebra.FiniteType Qbar R] {I : Ideal R} {a : R}
    (h : ∀ u : R →ₐ[Qbar] Qbar, I ≤ RingHom.ker u → u a = 0) : a ∈ I.radical := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := Qbar)
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.2 fun J ⟨hI, _⟩ => ?_
  let := Ideal.Quotient.field J
  have := finite_of_finite_type_of_isJacobsonRing Qbar (R ⧸ J)
  simpa [SetLike.le_def, Ideal.Quotient.eq_zero_iff_mem] using
    h ((IsAlgClosed.lift : R ⧸ J →ₐ[Qbar] Qbar).comp (Ideal.Quotient.mkₐ Qbar J)) fun x hx => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 (hI hx)]

def IsEtaleOver (η : R →ₐ[Qbar] F) (ι : A →ₐ[Qbar] F) : Prop :=
  ∃ φ : A →ₐ[Qbar] R, φ.toRingHom.Etale ∧ η.comp φ = ι

namespace IsEtaleOver
variable (h : IsEtaleOver η ι)
include h

theorem trans {κ : B →ₐ[Qbar] F} (h' : IsEtaleOver ι κ) : IsEtaleOver η κ := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨ψ, hψ, rfl⟩ := h'
  exact ⟨φ.comp ψ, RingHom.Etale.stableUnderComposition _ _ hψ hφ, rfl⟩

theorem forall_imp (Q : F → Prop) (hQ : ∀ r, Q (η r)) (a : A) : Q (ι a) := by
  obtain ⟨φ, -, rfl⟩ := h
  exact hQ _

variable (hz : ∀ r, η r ∈ z.ring)
include hz

theorem mem_stalk_iff (ht : IsLinearSystem ⊤ t) : (∀ r, η r ∈ z.stalk ⊤ t) ↔ ∀ a, ι a ∈ z.stalk ⊤ t := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨fun h _ => h _, mem_stalk_of_etale ht hφ hz⟩

theorem derivation_mem_iff (D : Derivation Qbar F F) : (∀ r, D (η r) ∈ z.ring) ↔ ∀ a, D (ι a) ∈ z.ring := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨fun h _ => h _, fun h r => ?_⟩
  let := φ.toRingHom.toAlgebra
  let := η.toRingHom.toAlgebra
  let := (η.comp φ).toRingHom.toAlgebra
  have : IsScalarTower A R F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale A R := hφ
  let O : Submodule R F := ⟨z.ring.toAddSubmonoid, fun r _ h => z.ring.mul_mem _ _ (hz r) h⟩
  have leibniz a b : O.mkQ (D (η (a * b))) = a • O.mkQ (D (η b)) + b • O.mkQ (D (η a)) := by
    rw [map_mul, D.leibniz]
    rfl
  let E : Derivation A R (F ⧸ O) := .mk' ⟨⟨fun r => O.mkQ (D (η r)), by simp⟩, fun a r => by
    refine (leibniz (φ a) r).trans ?_
    rw [show O.mkQ (D (η (φ a))) = 0 from (Submodule.Quotient.mk_eq_zero O).2 (h a), smul_zero, add_zero]
    rfl⟩ leibniz
  have : E r = 0 := by
    rw [← E.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D A R r) 0, map_zero]
  exact (Submodule.Quotient.mk_eq_zero O).1 this

omit hz in
theorem apply_eq_iff (ht : IsLinearSystem ⊤ t) (hη : ∀ r, η r ∈ z.stalk ⊤ t) {τ τ' : F →ₐ[Qbar] F}
    (hτ : Point.SameCentre ⊤ t z (z.comap τ)) (hτ' : Point.SameCentre ⊤ t z (z.comap τ')) :
    (∀ r, τ (η r) = τ' (η r)) ↔ ∀ a, τ (ι a) = τ' (ι a) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨fun h _ => h _, eq_of_etale (η := τ.comp η) (η' := τ'.comp η) (z := z) hφ
    (fun r => (Point.sameCentre_iff_stalk_subset ht).1 hτ (hη r))
    (fun r => (Point.sameCentre_iff_stalk_subset ht).1 hτ' (hη r)) fun r => ?_⟩
  simpa using (hτ.value_eq ht (hη r)).symm.trans (hτ'.value_eq ht (hη r))

end IsEtaleOver

theorem forall_aeval_mem {x : Fin d → F} (S : Subalgebra Qbar F) :
    (∀ P : MvPolynomial _ Qbar, MvPolynomial.aeval x P ∈ S) ↔ ∀ i, x i ∈ S :=
  ⟨fun h i => by simpa using h (.X i), fun h _ =>
    Algebra.adjoin_le (Set.range_subset_iff.2 h) ((Algebra.adjoin_range_eq_range_aeval Qbar x).ge ⟨_, rfl⟩)⟩

theorem forall_derivation_aeval_mem {x : Fin d → F} (hx : ∀ i, x i ∈ z.ring) (D : Derivation Qbar F F) :
    (∀ P : MvPolynomial _ Qbar, D (MvPolynomial.aeval x P) ∈ z.ring) ↔ ∀ i, D (x i) ∈ z.ring := by
  refine ⟨fun h i => by simpa using h (.X i), fun h P => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using add_mem (mul_mem (z.aeval_mem hx P) (h i)) (mul_mem (hx i) hP)

theorem valuation_jacobian_le (C C' : Coordinates F d) {y : Fin d → F} (h : ∀ i k, C'.D i (y k) ∈ z.ring) :
    z.ring.valuation (C.jacobian y) ≤ z.ring.valuation (C.jacobian C'.x) := by
  rw [C.jacobian_eq_mul C', map_mul]
  refine mul_le_of_le_one_right' ((z.ring.valuation_le_one_iff _).2 ?_)
  rw [Coordinates.jacobian, Matrix.det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)

theorem map_D {C : Coordinates F d} {C' : Coordinates K d} {j : F →ₐ[Qbar] K} (h : ∀ i, j (C.x i) = C'.x i)
    (i : Fin d) (f : F) : j (C.D i f) = C'.D i (j f) := by
  algebraize [j.toRingHom]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro l
  let E : Derivation Qbar F F := l.compDer ((Algebra.linearMap F K).compDer (C.D i) - (C'.D i).compAlgebraMap F)
  have hE f : E f = l (j (C.D i f) - C'.D i (j f)) := rfl
  rw [← hE, C.derivation_apply E]
  simp [hE, h, Coordinates.D_x]

theorem map_jacobian {C : Coordinates F d} {C' : Coordinates K d} {j : F →ₐ[Qbar] K} (h : ∀ i, j (C.x i) = C'.x i)
    (y : Fin d → F) : j (C.jacobian y) = C'.jacobian (j ∘ y) :=
  (j.map_det _).trans (congrArg _ (Matrix.ext fun i _ => map_D h i _))

theorem isGalois_of_isAlgebraic [IsAlgClosed F] (h : Algebra.IsAlgebraic X F) : IsGalois X F :=
  have : CharZero X := charZero_of_injective_algebraMap (algebraMap Qbar X).injective
  have : IsAlgClosure X F := ⟨‹_›, h⟩
  inferInstance

theorem isLinearSystem_coordinates {x : Fin d → F} (hx : AlgebraicIndependent Qbar x) (h : ∀ i, x i ∈ X) :
    IsLinearSystem X (insert 1 (Set.range x)) :=
  ⟨Set.toFinite _, by simp, by simpa using hx.ne_zero, Set.insert_subset X.one_mem (Set.range_subset_iff.2 h)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_substitution [IsAlgClosed F] [IsAlgClosed K] {x : Fin d → F} {y : Fin d → K} {w : Point K}
    (hx : IsTranscendenceBasis Qbar x) (hy : AlgebraicIndependent Qbar y) (hz : ∀ i, x i ∈ z.ring)
    (hw : ∀ i, y i ∈ w.ring) (h : ∀ i, z (x i) = w (y i)) :
    ∃ τ : F →ₐ[Qbar] K, (∀ i, τ (x i) = y i) ∧ Point.SameCentre ⊤ (insert 1 (Set.range x)) z (w.comap τ) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : F →ₐ[Qbar] K, ∀ i, τ (x i) = y i := by
    have := hx.isAlgebraic_field
    obtain ⟨τ, hτ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := F)
      ((IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.1 hy)).comp hx.1.aevalEquivField.symm.toAlgHom)
    refine ⟨τ, fun i => ?_⟩
    simpa [AlgHom.domRestrict] using congr($hτ (hx.1.aevalEquivField (algebraMap (MvPolynomial _ Qbar) _ (.X i))))
  have := isGalois_of_isAlgebraic hx.isAlgebraic_field
  have mem i := IntermediateField.subset_adjoin Qbar _ (Set.mem_range_self (f := x) i)
  refine (exists_sameCentre_comap τ (isLinearSystem_coordinates hx.1 mem) ?_).imp fun τ' =>
    And.imp_left fun h i => (h _ (mem i)).trans (hτ i)
  refine ⟨1, ⟨by simp, by simpa⟩, ⟨by simp, by simpa [hτ]⟩, fun f hf => ?_⟩
  obtain ⟨hf, hi⟩ := mem_chart.1 hf
  rw [show (· / 1) '' insert 1 (Set.range x) = insert 1 (Set.range x) by simp, Algebra.adjoin_insert_one] at hi
  have := IsIntegrallyClosed.of_equiv hx.1.aevalEquiv.toRingEquiv
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_bot (R := Algebra.adjoin Qbar (Set.range x))
    (A := IntermediateField.adjoin Qbar (Set.range x)) (B := F) (x := ⟨f, hf⟩) Subtype.val_injective hi)
  obtain ⟨P, rfl⟩ := hx.1.aevalEquiv.surjective a
  obtain rfl : MvPolynomial.aeval x P = f := congrArg Subtype.val ha
  rw [z.value_aeval hz, Point.value_aeval _ (by simpa [hτ])]
  simp [h, hτ]

end MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
