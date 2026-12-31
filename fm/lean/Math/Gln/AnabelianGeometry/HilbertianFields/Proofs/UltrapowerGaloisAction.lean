import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.UltrapowerGaloisAction
open Polynomial IntermediateField Filter

theorem aevalAeval_algHom_apply {E A B : Type} [Field E] [CommRing A] [CommRing B] [Algebra E A] [Algebra E B] (ψ : A →ₐ[E] B) (x y : A)
    (h : E[X][X]) : aevalAeval (ψ x) (ψ y) h = ψ (aevalAeval x y h) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [aeval_algHom_apply]

theorem aevalAeval_eq_eval_aeval {E A : Type} [Field E] [CommRing A] [Algebra E A] (x y : A)
    (h : E[X][X]) : aevalAeval x y h = eval₂ (aeval x : E[X] →ₐ[E] A).toRingHom y h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp

variable {I : Type} (U : Ultrafilter I)

theorem aevalAeval_ultrapower {E : Type} [Field E] (t x : I → E) (h : E[X][X]) :
    aevalAeval (ultrapowerMk₂ U t) (ultrapowerMk₂ U x) h = ultrapowerMk₂ U fun i => h.evalEval (t i) (x i) := by
  have h1 := aevalAeval_algHom_apply (Ideal.Quotient.mkₐ E (ultrafilterNullIdeal₈ U E)) t x h
  have h2 : aevalAeval t x h = fun i => h.evalEval (t i) (x i) := by
    funext i
    have := aevalAeval_algHom_apply (Pi.evalAlgHom E (fun _ => E) i) t x h
    rw [coe_aevalAeval_eq_evalEval] at this
    exact this.symm
  rw [h2] at h1
  exact h1

theorem aeval_ultrapower {E : Type} [Field E] (t : I → E) (g : E[X]) :
    aeval (ultrapowerMk₂ U t) g = ultrapowerMk₂ U fun i => g.eval (t i) := by
  have := aevalAeval_ultrapower U t t (C g)
  simpa [evalEval_C] using this

theorem ultrapower_eq_zero_iff {E : Type} [Field E] (x : I → E) : ultrapowerMk₂ U x = 0 ↔ ∀ᶠ i in U, x i = 0 := by
  rw [← map_zero (ultrapowerMk₂ U), ultrapower_eq_iff]; rfl

variable {K E : Type} [Field K] [Field E] [Algebra K E]

noncomputable def ultrapowerGaloisHom (a : I → Gal(E/K)) : FieldUltrapower₂ U E →+* FieldUltrapower₂ U E :=
  Ideal.Quotient.lift (ultrafilterNullIdeal₈ U E) ((ultrapowerMk₂ U).comp (Pi.ringHom fun i => (a i : E →+* E).comp (Pi.evalRingHom (fun _ => E) i)))
    fun z hz => (ultrapower_eq_zero_iff U _).2 (Eventually.mono hz fun i hi => by
      change a i (z i) = 0
      rw [hi, map_zero])

theorem ultrapowerGaloisHom_apply (a : I → Gal(E/K)) (z : I → E) : ultrapowerGaloisHom U a (ultrapowerMk₂ U z) = ultrapowerMk₂ U fun i => a i (z i) := rfl

theorem exists_algEquiv_ultrapower_termwise (F : IntermediateField K (FieldUltrapower₂ U E))
    (hF : ∀ z ∈ F, ∃ w : I → K, z = ultrapowerMk₂ U fun i => algebraMap K E (w i)) (a : I → Gal(E/K)) :
    ∃ τ : Gal(FieldUltrapower₂ U E/F), ∀ z : I → E, τ (ultrapowerMk₂ U z) = ultrapowerMk₂ U fun i => a i (z i) := by
  have hb : Function.Bijective (ultrapowerGaloisHom U a) := ⟨(ultrapowerGaloisHom U a).injective, fun z => by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨ultrapowerMk₂ U fun i => (a i).symm (w i), by rw [ultrapowerGaloisHom_apply]; simp⟩⟩
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective _ hb) fun x => ?_, fun z => rfl⟩
  obtain ⟨w, hw⟩ := hF x x.2
  change ultrapowerGaloisHom U a x = x
  rw [hw, ultrapowerGaloisHom_apply]
  simp

def termwiseGaloisSubgroup (F : IntermediateField K (FieldUltrapower₂ U E)) : Subgroup Gal(FieldUltrapower₂ U E/F) where
  carrier := {τ | ∃ a : I → Gal(E/K), ∀ z : I → E, τ (ultrapowerMk₂ U z) = ultrapowerMk₂ U fun i => a i (z i)}
  mul_mem' := fun {σ τ} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun z => by rw [AlgEquiv.mul_apply, hb, ha]; rfl⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := fun {τ} ⟨a, ha⟩ => ⟨a⁻¹, fun z => by
    apply τ.injective
    rw [ha, ← AlgEquiv.mul_apply, mul_inv_cancel]
    simp [AlgEquiv.aut_inv]⟩

theorem fixed [IsGalois K E] (F : IntermediateField K (FieldUltrapower₂ U E))
    (hF : ∀ z ∈ F, ∃ w : I → K, z = ultrapowerMk₂ U fun i => algebraMap K E (w i)) (z : FieldUltrapower₂ U E) (hz : ∀ τ ∈ termwiseGaloisSubgroup U F, τ z = z) :
    ∃ w : I → K, z = ultrapowerMk₂ U fun i => algebraMap K E (w i) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h1 : ∀ i, ∃ (a : Gal(E/K)) (w : K), a (y i) = y i → y i = algebraMap K E w := fun i => by
    by_cases h : ∀ a : Gal(E/K), a (y i) = y i
    · obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (y i)).2 h
      exact ⟨1, w, fun _ => hw.symm⟩
    · obtain ⟨a, ha⟩ := not_forall.1 h
      exact ⟨a, 0, fun h' => absurd h' ha⟩
  choose a w hw using h1
  obtain ⟨τ, hτ⟩ := exists_algEquiv_ultrapower_termwise U F hF a
  have := hz τ ⟨a, hτ⟩
  rw [hτ, ultrapower_eq_iff] at this
  exact ⟨w, (ultrapower_eq_iff U _ _).2 (this.mono hw)⟩

theorem isSeparable_root_of_transcendental (hS : GenericallySeparableIffSeparable) {Ω : Type} [Field Ω] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω] [Algebra.IsSeparable K E]
    (F : IntermediateField K Ω) (t x : Ω) (h : E[X][X]) (ht : IsSeparable F t) (tr : Transcendental E t) (hs : IsGenericallySeparable h)
    (hx : aevalAeval t x h = 0) : IsSeparable F x := by
  have hE : ∀ e : E, algebraMap E Ω e ∈ separableClosure F Ω := fun e =>
    mem_separableClosure_iff.2 (IsSeparable.tower_top F
      ((Algebra.IsSeparable.isSeparable K e).map (IsScalarTower.toAlgHom K E Ω) (algebraMap E Ω).injective))
  have hr : ∀ g : E[X], (aeval t : E[X] →ₐ[E] Ω).toRingHom g ∈ separableClosure F Ω := fun g => by
    change aeval t g ∈ _
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hE _) (pow_mem (mem_separableClosure_iff.2 ht) _)
  let ψ : E[X] →+* separableClosure F Ω := (aeval t : E[X] →ₐ[E] Ω).toRingHom.codRestrict _ hr
  have hψ : Function.Injective ψ := fun p q e => transcendental_iff_injective.1 tr (congrArg Subtype.val e)
  have h1 := (hS _ _ ψ h hψ).1 hs
  have h2 : aeval x (h.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, ← hx, aevalAeval_eq_eval_aeval]
    rfl
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable F (E := separableClosure F Ω) (h1.of_dvd (minpoly.dvd _ _ h2))

end HilbertianFields.HilbertianProofs.UltrapowerGaloisAction
