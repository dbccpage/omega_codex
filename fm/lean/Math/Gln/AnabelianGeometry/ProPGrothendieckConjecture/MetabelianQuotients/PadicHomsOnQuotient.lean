import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
theorem trdeg_eq_one_of_finite_ratFunc (k M : Type) [Field k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
    [IsScalarTower k (RatFunc k) M] : Algebra.trdeg k M = 1 := by
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))
  rw [← trdeg_add_eq k (RatFunc k), ← trdeg_add_eq k (Polynomial k) (A := RatFunc k), Polynomial.trdeg_of_isDomain,
    trdeg_eq_zero (R := Polynomial k), trdeg_eq_zero (R := RatFunc k), add_zero, add_zero]

theorem exists_algebraicClosure_equiv_extending {k M M' : Type} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] (h : Algebra.trdeg k M = 1)
    (h' : Algebra.trdeg k M' = 1) (f : M' →ₐ[k] M) : ∃ (Θ : AlgebraicClosure M' ≃+* AlgebraicClosure M) (t : GaM M → GaM M'),
    (∀ z, Θ (algebraMap M' _ z) = algebraMap M _ (f z)) ∧ ∀ γ z, Θ (t γ z) = γ (Θ z) := by
  let b : M' →+* AlgebraicClosure M := (algebraMap M _).comp f.toRingHom
  have : IsAlgClosure b.fieldRange (AlgebraicClosure M) := ⟨inferInstance, isAlgebraic_subfield_of_trdeg_eq_one h' h f _ fun z => ⟨z, rfl⟩⟩
  let Θ := IsAlgClosure.equivOfEquiv (AlgebraicClosure M') (AlgebraicClosure M) b.rangeRestrictFieldEquiv
  have hΘ : ∀ z, Θ (algebraMap M' _ z) = algebraMap M _ (f z) :=
    IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure M') (AlgebraicClosure M) b.rangeRestrictFieldEquiv
  refine ⟨Θ, fun γ => AlgEquiv.ofRingEquiv (f := (Θ.trans γ.toRingEquiv).trans Θ.symm) fun m => ?_, hΘ, fun γ z => Θ.apply_symm_apply _⟩
  show Θ.symm (γ (Θ _)) = _
  rw [hΘ, γ.commutes, ← hΘ, Θ.symm_apply_apply]

theorem exists_galois_of_embeddings_agree {M Ω : Type} [Field M] [Field Ω] (E E' : AlgebraicClosure M →+* Ω)
    (h : ∀ m, E' (algebraMap M _ m) = E (algebraMap M _ m)) : ∃ δ : GaM M, ∀ z, E (δ z) = E' z := by
  let _ : Algebra (AlgebraicClosure M) Ω := E.toAlgebra
  let _ : Algebra M Ω := (E.comp (algebraMap M _)).toAlgebra
  have : IsScalarTower M (AlgebraicClosure M) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : AlgebraicClosure M →ₐ[M] Ω := ⟨E', h⟩
  exact ⟨φ.restrictNormal' (AlgebraicClosure M), fun z => φ.restrictNormal_commutes (AlgebraicClosure M) z⟩

section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] {T T' : BranchedGaloisCover k G}
theorem exists_algebraicClosure_hom_extending (R : TowerInAlgebraicClosure₂ T) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : T.KK →+* Ω) :
    ∃ E : AlgebraicClosure R.M →+* Ω, ∀ z, E (R.ι z) = e z := by
  let _ : Algebra T.KK (AlgebraicClosure R.M) := R.ι.toAlgebra
  let _ : Algebra T.KK Ω := e.toAlgebra
  have := isAlgebraic_algebraicClosure_over_towerField R
  let φ : AlgebraicClosure R.M →ₐ[T.KK] Ω := IsAlgClosed.lift
  exact ⟨φ, φ.commutes⟩

theorem pi_eq_of_compatible_embedding (R : TowerInAlgebraicClosure₂ T) {Ω : Type} [Field Ω] (E : AlgebraicClosure R.M →+* Ω) (γ : Ω → Ω) (d : G) (δ : GaM R.M)
    (h : ∀ z, γ (E (R.ι z)) = E (R.ι (T.af d z))) (h' : ∀ z, E (δ z) = γ (E z)) : R.π δ = d :=
  T.inj (RingEquiv.ext fun z => R.ι.injective (E.injective (by rw [R.eqv, h', h])))

theorem exists_algHom_fixedField_extending (R : TowerInAlgebraicClosure₂ T) (R' : TowerInAlgebraicClosure₂ T') (f0 : R'.M →ₐ[k] R.M) :
    ∃ f : fx k T'.af ⊤ →ₐ[k] T.KK, ∀ m (z : fx k T'.af ⊤), (z : T'.KK) = R'.j m → f z = R.j (f0 m) := by
  let u : R'.M ≃ₐ[k] fx k T'.af ⊤ := (AlgEquiv.ofInjectiveField R'.j).trans (equivOfEq R'.rng)
  refine ⟨R.j.comp (f0.comp u.symm.toAlgHom), fun m z hz => ?_⟩
  have : z = u m := Subtype.ext hz
  subst this
  simp

theorem exists_conj_of_common_overfield_aut (R : TowerInAlgebraicClosure₂ T) (R' : TowerInAlgebraicClosure₂ T') (f0 : R'.M →ₐ[k] R.M) (Θ : AlgebraicClosure R'.M ≃+* AlgebraicClosure R.M)
    (t : GaM R.M → GaM R'.M) (hΘ : ∀ z, Θ (algebraMap R'.M _ z) = algebraMap R.M _ (f0 z)) (ht : ∀ γ z, Θ (t γ z) = γ (Θ z))
    {Ω : Type} [Field Ω] (e : T.KK →+* Ω) (e' : T'.KK →+* Ω) (γ : RingAut Ω) (he : ∀ m, e' (R'.j m) = e (R.j (f0 m))) (d d' : G)
    (hd : ∀ z, γ (e z) = e (T.af d z)) (hd' : ∀ z, γ (e' z) = e' (T'.af d' z)) :
    ∃ δ u, R.π δ = d ∧ u * d' = R'.π (t δ) * u := by
  let a := algebraMap Ω (AlgebraicClosure Ω)
  let Γ := IsAlgClosure.equivOfEquiv (AlgebraicClosure Ω) (AlgebraicClosure Ω) γ
  have hΓ : ∀ z, Γ (a z) = a (γ z) := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure Ω) (AlgebraicClosure Ω) γ
  obtain ⟨E, hE⟩ := exists_algebraicClosure_hom_extending R (a.comp e)
  obtain ⟨E', hE'⟩ := exists_algebraicClosure_hom_extending R' (a.comp e')
  simp only [RingHom.comp_apply] at hE hE'
  obtain ⟨δ, hδ⟩ := exists_galois_of_embeddings_agree E (Γ.toRingHom.comp E) fun m => by
    show Γ (E _) = _
    rw [← R.ovr, hE, hΓ, hd, (R.fix _).1 ⟨m, rfl⟩]
  obtain ⟨η, hη⟩ := exists_galois_of_embeddings_agree (E.comp Θ.toRingHom) E' fun m => by
    show _ = E (Θ _)
    rw [hΘ, ← R.ovr, ← R'.ovr, hE, hE', he]
  replace hδ : ∀ z, E (δ z) = Γ (E z) := hδ
  replace hη : ∀ z, E (Θ (η z)) = E' z := hη
  refine ⟨δ, R'.π η, pi_eq_of_compatible_embedding R E Γ d δ (fun z => by rw [hE, hE, hΓ, hd]) hδ, ?_⟩
  rw [← pi_eq_of_compatible_embedding R' E' Γ d' (η⁻¹ * t δ * η) (fun z => by rw [hE', hE', hΓ, hd']) fun z => by
    rw [← hη, ← hη, ← hδ, ← ht, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]; simp [mul_assoc]]
  simp [mul_assoc]
end

theorem span_eq_regular_forms_of_full_rank {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] {m : ℕ} (g : Fin m → M) (h : ∀ j, g j ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv k M))
    (hr : FunctionFieldAdelesRiemannRoch.gen k M ≤ Module.finrank k (Submodule.span k (Set.range g))) :
    (Submodule.span k (Set.range g) : Set M) = FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv k M) := by
  have := FunctionFieldAdelesRiemannRoch.finiteDimensional_WS (0 : FunctionFieldAdelesRiemannRoch.Dv k M)
  have e : Submodule.span k (Set.range g) = FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k M) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.range_subset_iff.2 h)) hr
  rw [e]
  exact Set.ext fun f => FunctionFieldAdelesRiemannRoch.mem_formSubspaceOfDivisor_iff 0 f

theorem exists_padicHom_factor_quotient (p : ℕ) [Fact p.Prime] {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [Group G]
    [TopologicalSpace G] [T2Space G] (q : F →* G) (hc : Continuous q) (hs : Function.Surjective q) (hk : q.ker ≤ D2 ⊤)
    (l : F → ℤ_[p]) (hl : IsHom p ⊤ l) : ∃ l' : G → ℤ_[p], IsHom p ⊤ l' ∧ ∀ v, l' (q v) = l v := by
  have c : Continuous l := continuousOn_univ.1 hl.1
  let L : F →* Multiplicative ℤ_[p] := .mk' (fun x => .ofAdd (l x)) fun x y => by rw [hl.2 _ trivial _ trivial]; rfl
  have hL : D2 (⊤ : Subgroup F) ≤ L.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x _ y _ =>
    (map_commutatorElement L x y).trans (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))) (show IsClosed {x | l x = 0} from isClosed_eq c continuous_const)
  let L' := q.liftOfSurjective hs ⟨L, hk.trans hL⟩
  have e : ∀ v, (L' (q v)).toAdd = l v := fun v => by
    rw [show L' (q v) = L v from q.liftOfRightInverse_comp_apply _ _ _ _]; rfl
  refine ⟨fun v => (L' v).toAdd, ⟨Continuous.continuousOn ?_, fun x _ y _ => by simp⟩, e⟩
  exact (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 (c.congr fun v => (e v).symm)
end ProPGrothendieck.MetabelianQuotients
