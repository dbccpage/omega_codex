import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.SupportAtOnePlace
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOperatorNonvanishing
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.ProductLevelLocalAction
open DworkFamily.St (Ql)

theorem eq_zero_of_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : Module.End ℂ V)
    (h : ∀ b : Module.End ℂ V, LinearMap.trace ℂ V (b * a) = 0) : a = 0 := by
  ext v
  by_contra hv
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℂ V, g (a v) ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ (a v)).1 h')
  have e : g.smulRight v * a = (g ∘ₗ a).smulRight v := by
    ext x
    simp
  have := h (g.smulRight v)
  rw [e, LinearMap.trace_smulRight] at this
  exact hg this

section cmp
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {hS : S.Finite} {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}
  (eH : TwistedPadicCohomology W0 f cc D.β →+ HcV D U σ D.β) (hsl : ∀ (a : Ql B.p) x, eH (a • x) = B.iC a • eH x)
  (hinj : Function.Injective eH)

include hsl hinj in
theorem ne_iff (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) (hfd : ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w)))
    (w : hS.toFinset) (X : Submodule (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)) (hX : X ≤ EigenspacePreimage eH hsl S A)
    (hex : ∀ a, ∃ Ψ, IsTr eH hsl e w a Ψ)
    (hst : ∀ a Ψ, IsTr eH hsl e w a Ψ → ∀ z : EigenspacePreimage eH hsl S A, (z : TwistedPadicCohomology W0 f cc D.β) ∈ X →
      ((Ψ z : EigenspacePreimage eH hsl S A) : TwistedPadicCohomology W0 f cc D.β) ∈ X)
    (hpos : 0 < Module.finrank (Ql B.p) X)
    (a : Module.End ℂ (Fix (σw w) (Uw w))) (Q : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β))
    (hQ : ∀ z (hz : z ∈ X), eH (Q z) = (phi e w a ⟨eH z, hX hz⟩ : HcV D U σ D.β)) :
    (∃ z ∈ X, Q z ≠ 0) ↔ a ≠ 0 := by
  constructor
  · rintro ⟨z, hz, hQz⟩ rfl
    apply hQz
    apply hinj
    rw [hQ z hz, map_zero, map_zero]
    rfl
  · intro ha
    by_contra hcon
    push Not at hcon
    have hphi : ∀ z (hz : z ∈ X), phi e w a ⟨eH z, hX hz⟩ = 0 := fun z hz =>
      Subtype.ext (by rw [← hQ z hz, hcon z hz, map_zero]; rfl)
    have := hfd w
    apply ha
    refine eq_zero_of_trace a fun b => ?_
    obtain ⟨d, hd, hs, htr⟩ := trace_selectedPart eH hsl hinj e hfd w X hX hex hst (b * a) 0
      (fun z hz => by
        rw [map_mul, Module.End.mul_apply, hphi z hz, map_zero, LinearMap.zero_apply, map_zero]
        rfl)
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hd
      omega
    have h0 : (0 : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)).restrict hs = 0 := by
      ext
      rfl
    rw [h0, map_zero] at htr
    have h1 := (mul_eq_zero.1 htr.symm).resolve_left (by exact_mod_cast hd0)
    exact (map_eq_zero_iff _ B.iC.symm.injective).1 h1
end cmp

section lift
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem lift_reps {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O}
    {hh : RamifiedHeckeFunction D c W0} (hl : IsLift w h0 hh) :
    ∃ Rs : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ Rs, h0 x ≠ 0) ∧
      ∀ y, h0 y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ Ucg (D := D) w := by
  have hA : IsSupportedAtPlace₂ hh w := fun g hg w' h' hin => by
    rw [hl g] at hg
    split_ifs at hg with hc
    · exact (hc w' h').1 hin
    · exact absurd rfl hg
  obtain rfl : h0 = ArtinGaloisProofs.LocalHeckeFunction.h0f hh w := funext fun y => by
    unfold ArtinGaloisProofs.LocalHeckeFunction.h0f
    rw [hl, if_pos (ArtinGaloisProofs.LocalHeckeFunction.loc_cond w y), ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
  obtain ⟨Rs, hRs1, hRs2⟩ := ArtinGaloisProofs.CosetRepsScalarAction.reps_exists 0 0 hh
  have hval : ∀ x ∈ Rs, hh.h x = ArtinGaloisProofs.LocalHeckeFunction.h0f hh w (atW D w x) := fun x hx => by
    rw [hl x, if_pos (ArtinGaloisProofs.LocalHeckeFunction.cond_of hA (hRs1 x hx))]
  refine ⟨Rs.image (atW D w), fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    rw [← hval x0 hx0]
    exact hRs1 x0 hx0
  · obtain ⟨x0, ⟨hx0, hu⟩, huniq⟩ := hRs2 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) hy
    refine ⟨atW D w x0, ⟨Finset.mem_image_of_mem _ hx0, ?_⟩, ?_⟩
    · have := (hu w).1 hw
      rwa [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
    · rintro x ⟨hx, hxu⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hx
      have : x1⁻¹ * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y ∈ LocalLevelProductSet D :=
        ArtinGaloisProofs.LocalHeckeFunction.inv_mul_mem_level_of_local_mem hw (ArtinGaloisProofs.LocalHeckeFunction.cond_of hA (hRs1 x1 hx1)) (ArtinGaloisProofs.LocalHeckeFunction.loc_cond w y)
          (by rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self])
      rw [huniq x1 ⟨hx1, this⟩]
end lift

theorem fixEq_coe {x : LocalCorrespondence.LF} {m : ℕ} (τ : LocalCorrespondence.Irr x m) (K : Subgroup (GL (Fin m) x.K)) (s : Set (GL (Fin m) x.K))
    (hK : (K : Set (GL (Fin m) x.K)) = s) (u : ArtinGalois.CohomologicalHeckeSystems.Fix τ K) : ((fixEq τ K s hK u : FixedVectorsOfSet τ s) : τ.V) = u := by
  subst hK
  rfl

theorem t_iff {x : LocalCorrespondence.LF} {m : ℕ} (τ : LocalCorrespondence.Irr x m) (K : Subgroup (GL (Fin m) x.K)) (s : Set (GL (Fin m) x.K))
    (hK : (K : Set (GL (Fin m) x.K)) = s) (Tl : ArtinGalois.CohomologicalHeckeSystems.Fix τ K →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix τ K)
    (Tk : Module.End ℂ (FixedVectorsOfSet τ s)) (key : ∀ u, (Tk (fixEq τ K s hK u) : τ.V) = (Tl u : τ.V)) :
    Tl ≠ 0 ↔ Tk ≠ 0 := by
  constructor
  · intro hTl0 hT0
    apply hTl0
    ext u
    rw [← key u, hT0]
    simp
  · intro hT0 hTl0
    apply hT0
    ext v
    have := key ((fixEq τ K s hK).symm v)
    rw [LinearEquiv.apply_symm_apply, hTl0] at this
    simpa using this
end ArtinGaloisProofs.LocalOperatorNonvanishing
