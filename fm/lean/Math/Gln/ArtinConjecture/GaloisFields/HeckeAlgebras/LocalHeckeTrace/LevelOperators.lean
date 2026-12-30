import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.Stability
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearEigenclasses
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelLocalAction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
open DworkFamily.St (Ql)
open ArtinGaloisProofs.DoubleCosetLeftReps (loc localComponent_loc_self localComponent_loc_of_ne)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {hS : S.Finite} {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}
  (eH : TwistedPadicCohomology W0 f cc D.β →+ HcV D U σ D.β) (hsl : ∀ (a : Ql B.p) x, eH (a • x) = B.iC a • eH x)
  (hinj : Function.Injective eH)

def TCl (o : LevelOperatorChoice W0 f cc πU) : Prop :=
  ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
    (ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)),
    IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U σ t ψ →
    ∀ x, CohomologyEndomorphism₂ D U σ ψ D.β (eH x) = eH (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w j)) x)

theorem isLoc_one {w : RamanujanSelberg.Pl D.K} {j : ℕ} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (h : IsLoc D w j ϖ t)
    (w' : RamanujanSelberg.Pl D.K) (hne : w' ≠ w) : comp D t w' = 1 := by
  ext a b
  rw [h a b w', Matrix.one_apply]
  split <;> simp [hne]

include hsl hinj in
theorem selectedPart_le_eigenspacePreimage (o : LevelOperatorChoice W0 f cc πU) (hc : TCl eH o) (hG : ∀ w, w ∉ S → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
    (hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ S → ∀ i, 0 < i → i ≤ D.N → B.iC (f (T D c n w i)) = ev D w.1 i (A w.1)) :
    UnitPartEigenspace o D.β ≤ EigenspacePreimage eH hsl S A := by
  intro z hz
  simp only [UnitPartEigenspace, Submodule.mem_inf, Submodule.mem_iInf] at hz
  show eH z ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β
  refine ArtinGaloisProofs.ProductLevelGenEigenspace.mem_GE fun w hw j ϖ hϖ t ht φ hφ => ?_
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hz.2 ⟨w, hG w hw⟩ j)
  refine ⟨k, ?_⟩
  rw [ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow B.iC.toRingHom eH hsl _ _ (hc ⟨w, hG w hw⟩ j ϖ t φ hϖ ht hφ) _ _
    (hA ⟨w, hG w hw⟩ hw (j.val + 1) (Nat.succ_pos _) j.2).symm k z, hk, map_zero]

include hinj in
theorem t_stable (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) (hL : Lev D U Uw S) (he : IntertwinesLocalHecke e) (w : hS.toFinset)
    (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w.1)
    (o : LevelOperatorChoice W0 f cc πU) (hc : TCl eH o)
    (hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ S → ∀ i, 0 < i → i ≤ D.N → B.iC (f (T D c n w i)) = ev D w.1 i (A w.1))
    (w' : PlaceOutsideLevel D n) (j : Fin D.N) :
    StOp eH hsl e w (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w' j))) ∨ ∀ y : EigenspacePreimage eH hsl S A,
      (y : TwistedPadicCohomology W0 f cc D.β) ∈ (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w' j))).maxGenEigenspace (f (T D c n w' (j.val + 1))) := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex (D := D) w'.1
  obtain ⟨t, ht⟩ := isLoc_ex (D := D) w'.1 (j.val + 1) ϖ
  obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL t
  by_cases hS' : w'.1 ∈ S
  · have hne : (⟨w'.1, hS.mem_toFinset.2 hS'⟩ : hS.toFinset) ≠ w := by
      intro h
      refine w'.2 ?_
      rw [show w'.1 = w.1 from congrArg Subtype.val h]
      exact ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inl hv.1) hw
    refine Or.inl (stOp_of eH hsl e hinj (comm_cohomologyEnd_of_isHecke e hL he hne (isLoc_one ht) hφ) one_ne_zero fun x => ?_)
    rw [one_smul]; exact hc w' j ϖ t φ hϖ ht hφ x
  · refine Or.inr fun y => ?_
    have h : (y : TwistedPadicCohomology W0 f cc D.β) ∈ EigenspacePreimage eH hsl S A := y.2
    change eH y ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β at h
    simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at h
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [show a + d = d + a from Nat.add_comm a d, pow_add, Module.End.mul_apply, hx, map_zero])).1
      (h w'.1 hS' ⟨j.val + 1, Nat.succ_lt_succ j.2⟩ ϖ hϖ t ht φ hφ)
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, hinj ?_⟩
    rw [map_zero]
    have := ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow B.iC.toRingHom eH hsl _ _ (hc w' j ϖ t φ hϖ ht hφ) _ _
      (hA w' hS' (j.val + 1) (Nat.succ_pos _) j.2).symm k y
    rw [← this]
    exact hk

include hinj in
theorem u_stable (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) (hL : Lev D U Uw S) (he : IntertwinesLocalHecke e) (w : hS.toFinset)
    (w' : hS.toFinset) (hne : w' ≠ w) (d : Fin D.N → w'.1.adicCompletion D.K) (hd : ∀ a, d a ≠ 0)
    (T : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)) {l : ℂ} (hl : l ≠ 0)
    (hc : ∀ (t : FiniteAdelicGL₁₁ D) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), (∀ v, v ≠ w'.1 → comp D t v = 1) →
      comp D t w'.1 = Matrix.diagonal d → IsDoubleCosetHeckeOperator₃ D U σ t ψ → ∀ x, CohomologyEndomorphism₂ D U σ ψ D.β (eH x) = l • eH (T x)) :
    StOp eH hsl e w T := by
  obtain ⟨t, h1, h2⟩ := diag_ex (D := D) w'.1 d hd
  obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL t
  exact stOp_of eH hsl e hinj (comm_cohomologyEnd_of_isHecke e hL he hne h1 hφ) hl (hc t φ h1 h2 hφ)

include hinj in
theorem psi_ex (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) (w : hS.toFinset) (V : Subgroup (FiniteAdelicGL₁₁ D)) (ε : FiniteAdelicGL₁₁ D → ℂ)
    (hr : Set.range eH = (RightTranslationEigenspace D U V σ ε D.β : Set (HcV D U σ D.β))) (hok : ∀ u ∈ V, IsCommutingRightTranslation e w u)
    (a : Module.End ℂ (Fix (σw w) (Uw w))) : ∃ Ψ, IsTr eH hsl e w a Ψ := by
  have hex : ∀ z : EigenspacePreimage eH hsl S A, ∃ z' : EigenspacePreimage eH hsl S A,
      eH (z' : TwistedPadicCohomology W0 f cc D.β) = (phi e w a ⟨eH z, z.2⟩ : HcV D U σ D.β) := by
    intro z
    suffices h : (phi e w a ⟨eH z, z.2⟩ : HcV D U σ D.β) ∈ Set.range eH by
      obtain ⟨x, hx⟩ := h
      exact ⟨⟨x, show eH x ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β from hx ▸ (phi e w a ⟨eH z, z.2⟩).2⟩, hx⟩
    have hz : eH z ∈ Set.range eH := ⟨_, rfl⟩
    rw [hr] at hz ⊢
    simp only [RightTranslationEigenspace, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at hz ⊢
    intro u hu ψ hψ
    obtain ⟨ψ0, h0, hc⟩ := hok u hu
    obtain rfl := isRightTranslation_ext hψ h0
    obtain ⟨y, h1, h2⟩ := hc a ⟨eH z, z.2⟩
    have h3 := hz u hu ψ hψ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at h3 ⊢
    have hy : y = ε u • (⟨eH z, z.2⟩ : GeneralisedHeckeEigenspace₂ D U σ S A D.β) := Subtype.ext (h1.symm.trans h3)
    rw [h2, hy, map_smul]
    rfl
  choose g hg using hex
  refine ⟨{ toFun := g, map_add' := fun x y => Subtype.ext (hinj ?_), map_smul' := fun r x => Subtype.ext (hinj ?_) },
    fun z => hg z⟩
  · show eH (g (x + y) : TwistedPadicCohomology W0 f cc D.β) = eH ((g x : TwistedPadicCohomology W0 f cc D.β) + g y)
    rw [map_add, hg, hg, hg,
      show (⟨eH ((x + y : EigenspacePreimage eH hsl S A) : TwistedPadicCohomology W0 f cc D.β), (x + y).2⟩ : GeneralisedHeckeEigenspace₂ D U σ S A D.β) =
        ⟨eH x, x.2⟩ + ⟨eH y, y.2⟩ from Subtype.ext (map_add eH _ _), map_add]
    rfl
  · show eH (g (r • x) : TwistedPadicCohomology W0 f cc D.β) = eH (r • (g x : TwistedPadicCohomology W0 f cc D.β))
    rw [hsl, hg, hg,
      show (⟨eH ((r • x : EigenspacePreimage eH hsl S A) : TwistedPadicCohomology W0 f cc D.β), (r • x).2⟩ : GeneralisedHeckeEigenspace₂ D U σ S A D.β) =
        B.iC r • ⟨eH x, x.2⟩ from Subtype.ext (hsl r _), map_smul]
    rfl

end ArtinGaloisProofs.ProductLevelLocalAction
