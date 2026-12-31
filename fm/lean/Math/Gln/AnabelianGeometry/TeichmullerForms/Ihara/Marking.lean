import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Ihara
import Gln.AnabelianGeometry.TeichmullerForms.Ihara.Corollaries

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
open Function Markings Curves

theorem conj_mem_of_isClosed {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] {S : Set P} (hS : IsClosed S) {a : P} (h : ∀ x ∈ S, a⁻¹ * x * a ∈ S) {x : P}
    (hx : x ∈ S) : a * x * a⁻¹ ∈ S := by
  have closed : IsClosed {b : P | b⁻¹ * x * b ∈ S} := hS.preimage (by fun_prop)
  have powers (n : ℕ) : (a ^ n)⁻¹ * x * a ^ n ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [pow_succ, mul_assoc] using h _ ih
  simpa using closed.mem_of_mapClusterPt (mapClusterPt_self_zpow_atTop_pow a (-1)) (.of_forall powers)

variable [RiemannLine]

theorem exists_conj_actsBy {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (j : k →+* ℂ)
    {π : AnabelianReciprocityLaw.GaloisGroup (RatFunc k) →ₜ* Tripod} (onto : Surjective π)
    (unramified : inertiaOff _ {none, some 0, some 1} ≤ π.ker) :
    ∃ a : Out Tripod, ∀ (σ : k ≃+* k) τ φ, ActsOnTripod τ φ → (∀ x, j (σ x) = τ (j x)) →
      ActsBy π σ (a * outer φ * a⁻¹) := by
  obtain ⟨ν, hν, marking, -⟩ := Line.exists_isStandardMarking
  obtain ⟨J, hJ⟩ := exists_semilinear (AlgebraicClosure (RatFunc k)) Functions j
  obtain ⟨A, hA⟩ : ∃ A : Aut Tripod, ∀ γ, A (ν γ) = π.comp hJ.restrict γ := by
    obtain ⟨f, hf⟩ := exists_factor _ (map_continuous ((hatAut Line.rotate).hom.comp ν)) marking.surjective
      (π.comp hJ.restrict).1 (π.comp hJ.restrict).continuous fun γ hγ =>
      unramified (hJ.restrict_mem_inertiaOff (by simp [Fin.exists_fin_succ, withInfinity]) (marking.ker.le hγ))
    have hs : Surjective f := (onto.comp hJ.restrict_surjective).forall.2 fun γ => ⟨_, hf γ⟩
    exact ⟨.ofBijective f ⟨Completion.injective_of_surjective f hs, hs⟩ * hatAut Line.rotate, hf⟩
  refine ⟨outer A, ?_⟩
  rintro σ τ φ ⟨ν', e, hν', he, hφ⟩ hσ
  obtain ⟨d, hd⟩ := Line.isStandardMarking_conj hν hν'
  obtain ⟨e₀, he₀, same⟩ := exists_restriction hJ (e' := e) he hσ π
  simpa using ((same (A * (inn d)⁻¹ * φ * inn d * A⁻¹)).1 fun γ γ' h => by
    simp only [← hA, Aut.mul_apply, Aut.inv_apply_self]
    rw [innerAut_apply, ← hd, hφ γ γ' h, hd]
    exact congrArg A (Aut.inv_apply_self (inn d) _)).actsBy he₀

def SurjectiveForSomeMarking : Prop :=
  ∃ π : AnabelianReciprocityLaw.GaloisGroup (RatFunc (AlgebraicClosure ℚ)) →ₜ* Tripod, Surjective π ∧
    inertiaOff _ {none, some 0, some 1} ≤ π.ker ∧
    ∀ t ∈ grothendieckTeichmuller, ∃ σ : AnabelianReciprocityLaw.GaloisGroup ℚ, ActsBy π σ.toRingEquiv t

theorem SurjectiveForSomeMarking.iharaValue (h : SurjectiveForSomeMarking) (H : LGroupTheorem)
    (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ) :
    ∀ t ∈ grothendieckTeichmuller, ∃ σ, IharaValue θ σ t := by
  obtain ⟨π, onto, unramified, h⟩ := h
  obtain ⟨ι, hι⟩ := ((H.galois ℚ).2 0 3 θ (by omega)).ihara
  obtain ⟨j, hj⟩ : ∃ j : AlgebraicClosure ℚ →+* ℂ, ∀ z, j (θ z) = z :=
    let e := RingEquiv.ofBijective θ ⟨θ.injective, surjective_embedding θ⟩
    ⟨(algebraMap _ ℂ).comp e.symm.toRingHom, fun z => congrArg Subtype.val (e.symm_apply_apply z)⟩
  obtain ⟨a, ha⟩ := exists_conj_actsBy j onto unramified
  have key : ∀ t ∈ grothendieckTeichmuller, a⁻¹ * t * a ∈ Set.range ι := fun t ht => by
    obtain ⟨σ, hσ⟩ := h t ht
    obtain ⟨τ, φ, hφ, value, hτ⟩ := ((hι σ).2 _).2 rfl
    obtain ⟨e, he⟩ := exists_semilinear_equiv (AlgebraicClosure (RatFunc (AlgebraicClosure ℚ))) σ.toRingEquiv
    obtain ⟨α, rfl, hα⟩ := hσ e he
    obtain ⟨β, eq, hβ⟩ := ha σ.toRingEquiv τ φ hφ ((surjective_embedding θ).forall.2 fun z => by
      rw [hj]
      exact (congrArg j (hτ z ⟨τ z, (map_mem_algebraicClosure_iff (τ : ℂ →+* ℂ).toRatAlgHom).2 z.2⟩ rfl)).trans
        (hj _)) e he
    exact ⟨σ, by simp [hα.unique hβ he onto, eq, value, mul_assoc]⟩
  intro t ht
  obtain ⟨σ, hσ⟩ := conj_mem_of_isClosed (isCompact_range (map_continuous ι)).isClosed
    (Set.forall_mem_range.2 fun σ => key _ (hι σ).1) (key t ht)
  exact ⟨σ, ((hι σ).2 t).2 (by simp [hσ, mul_assoc])⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
