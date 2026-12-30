import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Chart
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open FiniteCoverTheory.Statement (GaloisGroup)
open FiniteCoverTheory.Join (Identifies continuous_aut eventually_fixes)
open GaussianFoundations.Motives (Qbar GalQ InInertia)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
namespace Res

theorem identifies {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* K) (φ : Qbar ≃+* AlgebraicClosure K) (ext : ∀ x : k, φ x = algebraMap K _ (e x)) :
    ∃ g, Identifies e g ∧ ∀ σ x, φ ((g σ).1 x) = σ (φ x) := by
  let g : GaloisGroup K ≃* k.fixingSubgroup := {
    toFun σ := ⟨.ofRingEquiv (f := φ.trans (σ.toRingEquiv.trans φ.symm)) (by simp), fun x => φ.symm_apply_eq.2 (by simp [ext])⟩
    invFun σ := .ofRingEquiv (f := φ.symm.trans (σ.1.toRingEquiv.trans φ)) (e.surjective.forall.2 fun x => by simpa [← ext] using σ.2 x)
    left_inv σ := by ext; simp
    right_inv σ := by ext; simp
    map_mul' σ τ := by ext; simp }
  refine ⟨⟨g, continuous_induced_rng.2 (continuous_aut ((Subgroup.subtype _).comp g.toMonoidHom) fun x => ?_),
    continuous_aut g.symm.toMonoidHom fun x => ?_⟩, fun v σ n => ?_, fun σ x => φ.apply_symm_apply _⟩
  · exact (eventually_fixes (φ x)).mono fun σ h => φ.symm_apply_eq.2 h
  · exact ((continuous_subtype_val.tendsto 1).eventually (eventually_fixes (φ.symm x))).mono fun σ h => φ.eq_symm_apply.1 h
  let ψ := RingOfIntegers.mapRingEquiv φ
  have smul x : ψ ((g σ).1 • x) = σ • ψ x := RingOfIntegers.ext (φ.apply_symm_apply _)
  have map y : ψ (algebraMap (𝓞 k) _ y) = algebraMap _ _ (RingOfIntegers.mapRingEquiv e y) := RingOfIntegers.ext (ext y)
  change _ ↔ ∃ 𝔓 : Ideal (𝓞 Qbar), _ ∧ _ ∧ ∀ x, (g σ).1 • x - x ^ n ∈ 𝔓
  rw [(show Function.Surjective (Ideal.comap ψ) from fun I => ⟨_, Ideal.comap_map_of_bijective ψ ψ.bijective⟩).exists]
  refine exists_congr fun 𝔓 => and_congr ⟨fun _ => inferInstance, fun _ => ?_⟩ (and_congr ?_ (ψ.surjective.forall.trans (by simp [smul])))
  · rw [← Ideal.map_comap_of_surjective ψ ψ.surjective 𝔓]; infer_instance
  · simp only [Ideal.liesOver_iff, SetLike.ext_iff, Ideal.mem_comap, map]
    exact (RingOfIntegers.mapRingEquiv e).surjective.forall

theorem chart (φ : Qbar ≃+* AlgebraicClosure K) : ∃ C : Chart K, (∀ x : C.k, φ x = algebraMap K _ (C.e x)) ∧ ∀ σ x, φ ((C.g σ).1 x) = σ (φ x) := by
  let f : K →ₐ[ℚ] Qbar := (φ.symm.toRingHom.comp (algebraMap K _)).toRatAlgHom
  let e : K ≃+* f.fieldRange := (AlgEquiv.ofInjectiveField f).toRingEquiv
  have : NumberField f.fieldRange := .of_ringEquiv K _ e
  have ext : ∀ x : f.fieldRange, φ x = algebraMap K _ (e.symm x) := e.surjective.forall.2 fun x => by
    rw [e.symm_apply_apply]; exact φ.apply_symm_apply _
  obtain ⟨g, ok, h⟩ := identifies e.symm φ ext
  exact ⟨⟨_, _, g, ok⟩, ext, h⟩

variable (K) in
theorem closure : Nonempty (Qbar ≃+* AlgebraicClosure K) := by
  obtain ⟨k, _, ⟨e⟩⟩ := FiniteCoverTheory.Join.exists_subfield K
  have : IsAlgClosure k Qbar := ⟨inferInstance, inferInstance⟩
  exact ⟨IsAlgClosure.equivOfEquiv Qbar (AlgebraicClosure K) e⟩

variable {E : Type} [Field E] [NumberField E]
theorem isOpen (C : Chart K) : IsOpen (C.H : Set GalQ) := IntermediateField.fixingSubgroup_isOpen C.k

theorem finiteIndex {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) : H.FiniteIndex :=
  have := Subgroup.quotient_finite_of_isOpen H o
  Subgroup.finiteIndex_of_finite_quotient

theorem pair [Algebra K E] (ψ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure E) : ∃ (C : Chart K) (D : Chart E), D.H ≤ C.H ∧
    ∀ σ τ, (∀ x, ψ (σ x) = τ (ψ x)) ↔ (C.g σ).1 = (D.g τ).1 := by
  obtain ⟨φ⟩ := closure K
  obtain ⟨C, -, hC⟩ := chart φ
  obtain ⟨D, -, hD⟩ := chart (φ.trans ψ.toRingEquiv)
  have key σ τ : (∀ x, ψ (σ x) = τ (ψ x)) ↔ (C.g σ).1 = (D.g τ).1 := by
    rw [φ.surjective.forall, AlgEquiv.ext_iff]
    refine forall_congr' fun x => ?_
    rw [← hC, ← (φ.trans ψ.toRingEquiv).injective.eq_iff, hD]; rfl
  refine ⟨C, D, fun x m => ?_, key⟩
  obtain ⟨τ, e⟩ := D.g.surjective ⟨x, m⟩
  have e' := (key (ψ.trans ((τ.restrictScalars K).trans ψ.symm)) τ).1 fun x => ψ.apply_symm_apply _
  rw [e] at e'
  exact (show _ = x from e') ▸ (C.g _).2

theorem exists_eq {C : Chart K} {D : Chart E} (le : D.H ≤ C.H) (τ) : ∃ σ, (C.g σ).1 = (D.g τ).1 :=
  (C.g.surjective ⟨_, le (D.g τ).2⟩).imp fun _ e => congrArg Subtype.val e

theorem chart_character_eq_unit_mul {C : Chart K} {D : Chart E} (le : D.H ≤ C.H) (j : PadicAlgCl ℓ ≃+* ℂ) {n : ℕ} {r : LAdicRep K ℓ n} {s : LAdicRep E ℓ n}
    (h : ∀ σ τ, (C.g σ).1 = (D.g τ).1 → s τ = r σ) : D.ch j s = unit D.H * C.ch j r := funext fun x => by
  by_cases m : x ∈ D.k.fixingSubgroup
  · lift x to D.k.fixingSubgroup using m
    obtain ⟨τ, rfl⟩ := D.g.surjective x
    obtain ⟨σ, e⟩ := exists_eq le τ
    rw [Pi.mul_apply, unit_of_mem (D.g τ).2, one_mul, (Charts.val D j s τ).1, ← e, (Charts.val C j r σ).1, h σ τ e]
  · rw [Pi.mul_apply, unit_apply, ite_eq_right m, zero_mul, Chart.ch, (isChar_char _).eq_zero m]

end Res
end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
