import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs

noncomputable section
namespace ProPGrothendieck
open IntermediateField

theorem exists_ringHom_factor_of_mem_range {A B Ω : Type} [Field A] [Field B] [Field Ω] (e : A →+* Ω) (g : B →+* Ω) (h : ∀ z, g z ∈ Set.range e) :
    ∃ w : B →+* A, ∀ z, e (w z) = g z := by
  choose w hw using h
  refine ⟨{ toFun := w, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hw⟩
  · apply e.injective; simp [hw]
  · intro x y; apply e.injective; simp [hw]
  · apply e.injective; simp [hw]
  · intro x y; apply e.injective; simp [hw]

theorem isAlgebraic_subfield_of_trdeg_eq_one {K A B Ω : Type} [Field K] [Field A] [Field B] [Field Ω] [Algebra K A] [Algebra K B] [Algebra B Ω]
    [Algebra.IsAlgebraic B Ω] (hA : Algebra.trdeg K A = 1) (hB : Algebra.trdeg K B = 1) (f : A →ₐ[K] B) (S : Subfield Ω)
    (hS : ∀ z, algebraMap B Ω (f z) ∈ S) : Algebra.IsAlgebraic S Ω := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have h1 := trdeg_add_eq K A (A := B)
  rw [hA, hB] at h1
  have h2 : Algebra.trdeg A B = 0 := by
    have : (1 : Cardinal) + Algebra.trdeg A B = 1 + 0 := by simpa using h1
    rw [add_comm, add_comm 1 0] at this
    exact (Cardinal.add_one_inj).1 this
  haveI : Algebra.IsAlgebraic A B := trdeg_eq_zero_iff.1 h2
  letI : Algebra A Ω := ((algebraMap B Ω).comp f.toRingHom).toAlgebra
  haveI : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic A Ω := Algebra.IsAlgebraic.trans A B Ω
  letI : Algebra A S := (((algebraMap B Ω).comp f.toRingHom).codRestrict S hS).toAlgebra
  haveI : IsScalarTower A S Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := A) S

theorem exists_ringEquiv_comp_eq_of_isAlgebraic_fieldRange {N Ω : Type} [Field N] [Field Ω] [IsAlgClosed Ω] (a b : N →+* Ω) (ha : Algebra.IsAlgebraic a.fieldRange Ω)
    (hb : Algebra.IsAlgebraic b.fieldRange Ω) : ∃ θ : Ω ≃+* Ω, ∀ z, θ (a z) = b z := by
  haveI : IsAlgClosure a.fieldRange Ω := ⟨inferInstance, ha⟩
  haveI : IsAlgClosure b.fieldRange Ω := ⟨inferInstance, hb⟩
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (a.rangeRestrictFieldEquiv.symm.trans b.rangeRestrictFieldEquiv), fun z => ?_⟩
  have := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (a.rangeRestrictFieldEquiv.symm.trans b.rangeRestrictFieldEquiv)
    (a.rangeRestrictFieldEquiv z)
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at this
  exact this

section
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E] {M : IntermediateField K Ω}

theorem hm_mem (s : Ω ≃ₐ[M] Ω) : s ∈ Ge M ↔ ∀ x, IsAlgebraic K x → s x = x := mem_fixingSubgroup_iff _

theorem isAlgebraic_algEquiv_apply₂ (s : Ω ≃ₐ[M] Ω) {x : Ω} (hx : IsAlgebraic K x) : IsAlgebraic K (s x) :=
  hx.algHom (s.restrictScalars K).toAlgHom

theorem normal_geometricGroup : (Ge M).Normal := ⟨fun n hn g => (hm_mem _).2 fun x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (hm_mem n).1 hn _ (isAlgebraic_algEquiv_apply₂ g⁻¹ hx), ← AlgEquiv.mul_apply]; simp⟩

theorem exists_mulAut_conj_map_geometricGroup (φ : (Ω ≃ₐ[M] Ω) →* E) (s : Ω ≃ₐ[M] Ω) :
    ∃ κ : MulAut ((Ge M).map φ), ∀ d, (κ d : E) = φ s * d * (φ s)⁻¹ := by
  have h : ∀ (s : Ω ≃ₐ[M] Ω) (d : E), d ∈ (Ge M).map φ → φ s * d * (φ s)⁻¹ ∈ (Ge M).map φ := by
    rintro s _ ⟨x, hx, rfl⟩
    exact ⟨s * x * s⁻¹, normal_geometricGroup.conj_mem x hx s, by simp⟩
  refine ⟨{ toFun := fun d => ⟨_, h s d d.2⟩, invFun := fun d => ⟨_, h s⁻¹ d d.2⟩, left_inv := fun d => ?_
            right_inv := fun d => ?_, map_mul' := fun d d' => ?_ }, fun _ => rfl⟩
  · ext; simp [mul_assoc]
  · ext; simp [mul_assoc]
  · ext; simp [mul_assoc]

variable [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [TopologicalSpace E]

structure hmR (ψ : (Ω ≃ₐ[M] Ω) →* E) (F : Subgroup E) (T : BranchedGaloisCover (algebraicClosure K Ω) F)
    (e : T.KK →ₐ[algebraicClosure K Ω] Ω) : Prop where
  rng : ∀ x, x ∈ Set.range e ↔ ∀ s ∈ Ge M, ψ s = 1 → s x = x
  act : ∀ s ∈ Ge M, ∀ d : F, ψ s = d → ∀ z, e (T.af d z) = s (e z)
  sur : ∀ d : F, ∃ s ∈ Ge M, ψ s = d

variable {ψ : (Ω ≃ₐ[M] Ω) →* E} {F : Subgroup E} {T : BranchedGaloisCover (algebraicClosure K Ω) F} {e : T.KK →ₐ[algebraicClosure K Ω] Ω}

theorem hmR.keep (R : hmR ψ F T e) (s : Ω ≃ₐ[M] Ω) (z : T.KK) : s (e z) ∈ Set.range e := by
  refine (R.rng _).2 fun u hu h1 => ?_
  have := (R.rng (e z)).1 ⟨z, rfl⟩ (s⁻¹ * u * s⁻¹⁻¹) (normal_geometricGroup.conj_mem u hu s⁻¹) (by simp [h1])
  conv_rhs => rw [← this]
  simp [AlgEquiv.mul_apply]

theorem hmR.tau (R : hmR ψ F T e) (s : Ω ≃ₐ[M] Ω) : ∃ τ : RingAut T.KK, ∀ z, e (τ z) = s (e z) := by
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range e.toRingHom ((s : Ω →+* Ω).comp e.toRingHom) (R.keep s)
  refine ⟨RingEquiv.ofBijective w ⟨w.injective, fun y => ?_⟩, hw⟩
  obtain ⟨z, hz⟩ := R.keep s⁻¹ y
  refine ⟨z, e.toRingHom.injective ((hw z).trans ?_)⟩
  change s (e z) = e y
  rw [hz, ← AlgEquiv.mul_apply]; simp

theorem hmR.conj (R : hmR ψ F T e) {s : Ω ≃ₐ[M] Ω} {τ : RingAut T.KK} (hτ : ∀ z, e (τ z) = s (e z)) (d d' : F)
    (hd : (d' : E) = ψ s * d * (ψ s)⁻¹) (z : T.KK) : τ (T.af d z) = T.af d' (τ z) := by
  obtain ⟨x, hx, hxd⟩ := R.sur d
  apply e.toRingHom.injective
  change e _ = e _
  rw [hτ, R.act x hx d hxd, R.act (s * x * s⁻¹) (normal_geometricGroup.conj_mem x hx s) d' (by simp [hd, hxd]), hτ]
  simp [AlgEquiv.mul_apply]

omit [TopologicalSpace E] in
theorem tower_aut_algebraMap_const_eq {G : Type} [Group G] [TopologicalSpace G] {T : BranchedGaloisCover (algebraicClosure K Ω) G} {e : T.KK →ₐ[algebraicClosure K Ω] Ω}
    {s : Ω ≃ₐ[M] Ω} {τ : RingAut T.KK} (hτ : ∀ z, e (τ z) = s (e z)) (c c' : algebraicClosure K Ω)
    (h : s (c : Ω) = c') : τ (algebraMap _ T.KK c) = algebraMap _ T.KK c' := by
  apply e.toRingHom.injective
  change e _ = e _
  rw [hτ, e.commutes, e.commutes]; exact h

theorem hmR.base (R : hmR ψ F T e) (z : M) : (z : Ω) ∈ Set.range e := (R.rng _).2 fun s _ _ => s.commutes z
end
end ProPGrothendieck
