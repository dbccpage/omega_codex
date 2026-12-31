import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.SupportAtOnePlace
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.Statements
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOperatorNonzero
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.ProductLevelLocalAction ArtinGaloisProofs.LocalHeckeFunction
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {hS : S.Finite} {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}
  (eH : TwistedPadicCohomology W0 f cc D.β →+ HcV D U σ D.β) (hsl : ∀ (a : Ql B.p) x, eH (a • x) = B.iC a • eH x)
  (hinj : Function.Injective eH)

theorem end_simple {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] :
    IsSimpleRing (Module.End ℂ V) := by
  have : Nonempty (Fin (Module.finrank ℂ V)) := ⟨⟨0, Module.finrank_pos⟩⟩
  exact IsSimpleRing.of_ringEquiv (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).toRingEquiv.symm inferInstance

include hsl hinj in
theorem nontrivial_fixed_of_ne_zero (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) (hfd : ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w)))
    (w : hS.toFinset) (X : Submodule (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)) (hX : X ≤ EigenspacePreimage eH hsl S A)
    (hex : ∀ a, ∃ Ψ, IsTr eH hsl e w a Ψ)
    (hst : ∀ a Ψ, IsTr eH hsl e w a Ψ → ∀ z : EigenspacePreimage eH hsl S A, (z : TwistedPadicCohomology W0 f cc D.β) ∈ X →
      ((Ψ z : EigenspacePreimage eH hsl S A) : TwistedPadicCohomology W0 f cc D.β) ∈ X)
    (a : Module.End ℂ (Fix (σw w) (Uw w))) (Q : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β))
    (hQ : ∀ z (hz : z ∈ X), eH (Q z) = (phi e w a ⟨eH z, hX hz⟩ : HcV D U σ D.β))
    {z0 : TwistedPadicCohomology W0 f cc D.β} (hz0 : z0 ∈ X) (hne : z0 ≠ 0) :
    Nontrivial (Fix (σw w) (Uw w)) ∧ (a ≠ 0 → ∃ z ∈ X, Q z ≠ 0) := by
  let W : Submodule ℂ (GeneralisedHeckeEigenspace₂ D U σ S A D.β) :=
    { carrier := {y | ∃ z, z ∈ X ∧ eH z = (y : HcV D U σ D.β)}
      add_mem' := by
        rintro y y' ⟨z, hz, h⟩ ⟨z', hz', h'⟩
        exact ⟨z + z', add_mem hz hz', by rw [map_add, h, h']; rfl⟩
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero]; rfl⟩
      smul_mem' := by
        rintro l y ⟨z, hz, h⟩
        refine ⟨B.iC.symm l • z, X.smul_mem _ hz, ?_⟩
        rw [hsl, RingEquiv.apply_symm_apply, h]; rfl }
  have hW : ∀ b, ∀ y ∈ W, phi e w b y ∈ W := by
    rintro b y ⟨z, hz, h⟩
    obtain ⟨Ψ, hΨ⟩ := hex b
    refine ⟨(Ψ ⟨z, hX hz⟩ : EigenspacePreimage eH hsl S A), hst b Ψ hΨ ⟨z, hX hz⟩ hz, ?_⟩
    rw [hΨ]
    exact congrArg (fun t => (phi e w b t : HcV D U σ D.β)) (Subtype.ext h)
  let L : Module.End ℂ (Fix (σw w) (Uw w)) →ₗ[ℂ] Module.End ℂ W :=
    { toFun := fun b => (phi e w b).restrict (hW b)
      map_add' := fun b b' => LinearMap.ext fun y => Subtype.ext (by simp [map_add, LinearMap.restrict_apply])
      map_smul' := fun l b => LinearMap.ext fun y => Subtype.ext (by simp [map_smul, LinearMap.restrict_apply]) }
  let Φ : Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ W := AlgHom.ofLinearMap L
    (LinearMap.ext fun y => Subtype.ext (by simp [L, LinearMap.restrict_apply]))
    (fun b b' => LinearMap.ext fun y => Subtype.ext (by simp [L, map_mul, LinearMap.restrict_apply, Module.End.mul_apply]))
  have hWnt : Nontrivial W := by
    refine ⟨⟨⟨⟨eH z0, hX hz0⟩, z0, hz0, rfl⟩, 0, fun h => hne (hinj ?_)⟩⟩
    have h' := congrArg (fun t : W => ((t : GeneralisedHeckeEigenspace₂ D U σ S A D.β) : HcV D U σ D.β)) h
    rw [map_zero]
    simpa using h'
  have h1 : Nontrivial (Fix (σw w) (Uw w)) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h10 : (1 : Module.End ℂ (Fix (σw w) (Uw w))) = 0 := Subsingleton.elim _ _
    have h2 : (1 : Module.End ℂ W) = 0 := by rw [← map_one Φ, h10, map_zero]
    exact one_ne_zero h2
  refine ⟨h1, fun ha => ?_⟩
  have := hfd w
  have := end_simple (V := Fix (σw w) (Uw w))
  have hΦ : Φ a ≠ 0 := fun h => ha (Φ.toRingHom.injective (by rw [map_zero]; exact h))
  obtain ⟨y, hy⟩ : ∃ y, Φ a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hΦ (LinearMap.ext h)
  obtain ⟨z, hz, hzy⟩ := y.2
  refine ⟨z, hz, fun hQz => hy ?_⟩
  have hy' : (y : GeneralisedHeckeEigenspace₂ D U σ S A D.β) = ⟨eH z, hX hz⟩ := Subtype.ext hzy.symm
  apply Subtype.ext
  apply Subtype.ext
  show (phi e w a (y : GeneralisedHeckeEigenspace₂ D U σ S A D.β) : HcV D U σ D.β) = ((0 : W) : GeneralisedHeckeEigenspace₂ D U σ S A D.β)
  rw [hy', ← hQ z hz, hQz, map_zero]
  rfl

theorem acts_ne {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (hh : RamifiedHeckeFunction D c W0) (hA : IsSupportedAtPlace₂ hh w)
    (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (K : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hK : (K : Set (GL (Fin D.N) (w.adicCompletion D.K))) = Ucg (D := D) w)
    (hact : ActsNontriviallyOnFixed hh w τ) (T : ArtinGalois.CohomologicalHeckeSystems.Fix τ K →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix τ K)
    (hT : ∀ Rs : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ Rs, h0f hh w x ≠ 0) →
        (∀ y, h0f hh w y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ Ucg (D := D) w) →
        ∀ v, (T v : τ.V) = ∑ x ∈ Rs, B.iC ((h0f hh w x : c.O) : Ql B.p) • τ.π x (v : τ.V)) :
    T ≠ 0 := by
  obtain ⟨Rs, hRs1, hRs2⟩ := ArtinGaloisProofs.CosetRepsScalarAction.reps_exists 0 0 hh
  have hlift := isLift hw hh hA
  have hval : ∀ x ∈ Rs, hh.h x = h0f hh w (atW D w x) := fun x hx => by
    rw [hlift x, if_pos (cond_of hA (hRs1 x hx))]
  have hinj : Set.InjOn (atW D w) (Rs : Set (FiniteAdelicGL₁₁ D)) := by
    intro x hx x' hx' he
    have hx'' : x⁻¹ * x' ∈ LocalLevelProductSet D := inv_mul_mem_level_of_local_mem hw (cond_of hA (hRs1 x hx)) (cond_of hA (hRs1 x' hx'))
      (by rw [he, inv_mul_cancel]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup)
    have h1 : x'⁻¹ * x' ∈ LocalLevelProductSet D := by rw [inv_mul_cancel]; exact one_mem (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D)
    exact (hRs2 x' (hRs1 x' hx')).unique ⟨hx, hx''⟩ ⟨hx', h1⟩
  have hR1 : ∀ x ∈ Rs.image (atW D w), h0f hh w x ≠ 0 := by
    intro x hx
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    rw [← hval x0 hx0]; exact hRs1 x0 hx0
  have hR2 : ∀ y, h0f hh w y ≠ 0 → ∃! x, x ∈ Rs.image (atW D w) ∧ x⁻¹ * y ∈ Ucg (D := D) w := by
    intro y hy
    obtain ⟨x0, ⟨hx0, hu⟩, huniq⟩ := hRs2 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) hy
    refine ⟨atW D w x0, ⟨Finset.mem_image_of_mem _ hx0, ?_⟩, ?_⟩
    · have := (hu w).1 hw
      rwa [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
    · rintro x ⟨hx, hxu⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hx
      have : x1⁻¹ * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y ∈ LocalLevelProductSet D :=
        inv_mul_mem_level_of_local_mem hw (cond_of hA (hRs1 x1 hx1)) (loc_cond w y) (by rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self])
      rw [huniq x1 ⟨hx1, this⟩]
  obtain ⟨v, hv, hne⟩ := hact Rs ⟨hRs1, hRs2⟩
  intro hT0
  apply hne
  have hvK : v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix τ K := ((fixEq τ K _ hK).symm ⟨v, hv⟩).2
  have h := hT _ hR1 hR2 ⟨v, hvK⟩
  rw [hT0, Finset.sum_image hinj] at h
  have hsum : ∑ x ∈ Rs, B.iC ((hh.h x : c.O) : Ql B.p) • τ.π (atW D w x) v =
      ∑ x ∈ Rs, B.iC ((h0f hh w (atW D w x) : c.O) : Ql B.p) • τ.π (atW D w x) v :=
    Finset.sum_congr rfl fun x hx => by rw [hval x hx]
  rw [hsum]
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at h
  exact h.symm
end ArtinGaloisProofs.LocalOperatorNonzero
