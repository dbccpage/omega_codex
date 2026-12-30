import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LinearAlgebra
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LocalEndomorphisms
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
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

theorem diag_ex (w : RamanujanSelberg.Pl D.K) (d : Fin D.N → w.adicCompletion D.K) (hd : ∀ a, d a ≠ 0) :
    ∃ t : FiniteAdelicGL₁₁ D, (∀ w', w' ≠ w → comp D t w' = 1) ∧ comp D t w = Matrix.diagonal d :=
  ⟨loc w D.N ⟨Matrix.diagonal d, Matrix.diagonal fun a => (d a)⁻¹,
      by rw [Matrix.diagonal_mul_diagonal]; simp [hd], by rw [Matrix.diagonal_mul_diagonal]; simp [hd]⟩,
    fun w' h => by rw [ArtinGaloisProofs.GlobalHeckeOperator.comp_eq, localComponent_loc_of_ne h, Units.val_one],
    by rw [ArtinGaloisProofs.GlobalHeckeOperator.comp_eq, localComponent_loc_self]⟩

theorem isLoc_ex (w : RamanujanSelberg.Pl D.K) (j : ℕ) (ϖ : (w.adicCompletion D.K)ˣ) : ∃ t : FiniteAdelicGL₁₁ D, IsLoc D w j ϖ t := by
  obtain ⟨t, h1, h2⟩ := diag_ex (D := D) w (fun a => if a.val < j then (ϖ : w.adicCompletion D.K) else 1)
    fun a => by split_ifs <;> simp
  refine ⟨t, fun a b w' => ?_⟩
  by_cases h : w' = w
  · subst h
    rw [h2]
    by_cases hab : a = b
    · subst hab; simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hab, hab]
  · rw [h1 w' h]
    by_cases hab : a = b
    · subst hab; simp [h]
    · simp [Matrix.one_apply_ne hab, hab]

theorem unif_ex (w : RamanujanSelberg.Pl D.K) : ∃ ϖ : (w.adicCompletion D.K)ˣ, IsUnif (D := D) (ϖ : w.adicCompletion D.K) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer D.K
  have h : IsUnif (D := D) ((π : D.K) : w.adicCompletion D.K) := by
    show Valued.v _ = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  exact ⟨Units.mk0 _ fun h0 => by
    unfold IsUnif at h
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm, h⟩

variable (eH : TwistedPadicCohomology W0 f cc D.β →+ HcV D U σ D.β) (hsl : ∀ (a : Ql B.p) x, eH (a • x) = B.iC a • eH x)
include hsl

def EigenspacePreimage (S : Set (RamanujanSelberg.Pl D.K)) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) : Submodule (Ql B.p) (TwistedPadicCohomology W0 f cc D.β) where
  carrier := {z | eH z ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β}
  add_mem' {a b} ha hb := by
    show eH (a + b) ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β
    rw [map_add]; exact add_mem ha hb
  zero_mem' := by
    show eH 0 ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β
    rw [map_zero]; exact zero_mem _
  smul_mem' a x hx := by
    show eH (a • x) ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β
    rw [hsl]; exact Submodule.smul_mem _ _ hx

variable (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw)

def IsTr (w : hS.toFinset) (a : Module.End ℂ (Fix (σw w) (Uw w))) (Ψ : Module.End (Ql B.p) (EigenspacePreimage eH hsl S A)) : Prop :=
  ∀ z : EigenspacePreimage eH hsl S A, eH (Ψ z : TwistedPadicCohomology W0 f cc D.β) = (phi e w a ⟨eH z, z.2⟩ : HcV D U σ D.β)

def StOp (w : hS.toFinset) (T : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)) : Prop :=
  ∃ hT : ∀ z ∈ EigenspacePreimage eH hsl S A, T z ∈ EigenspacePreimage eH hsl S A, ∀ a Ψ, IsTr eH hsl e w a Ψ →
    ∀ z : EigenspacePreimage eH hsl S A, ((Ψ ⟨T z, hT z z.2⟩ : EigenspacePreimage eH hsl S A) : TwistedPadicCohomology W0 f cc D.β) = T (Ψ z)

theorem stOp_of {w : hS.toFinset} (hinj : Function.Injective eH) {T : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)}
    {E : HcV D U σ D.β →ₗ[ℂ] HcV D U σ D.β} (hc : Comm e w E) {l : ℂ} (hl : l ≠ 0)
    (hE : ∀ x, E (eH x) = l • eH (T x)) : StOp eH hsl e w T := by
  refine ⟨fun z hz => ?_, fun a Ψ hΨ z => hinj ?_⟩
  · obtain ⟨y, h1, -⟩ := hc 1 ⟨eH z, hz⟩
    show eH (T z) ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β
    rw [show eH (T z) = l⁻¹ • E (eH z) by rw [hE, smul_smul, inv_mul_cancel₀ hl, one_smul]]
    rw [show E (eH z) = _ from h1]
    exact Submodule.smul_mem _ _ y.2
  · obtain ⟨y, h1, h2⟩ := hc a ⟨eH z, z.2⟩
    have h1' : eH (T z) = l⁻¹ • (y : HcV D U σ D.β) := by
      rw [← h1]; show _ = l⁻¹ • E (eH z)
      rw [hE, smul_smul, inv_mul_cancel₀ hl, one_smul]
    have h3 : eH (T (Ψ z)) = l⁻¹ • (phi e w a y : HcV D U σ D.β) := by
      rw [← h2, ← hΨ z, hE, smul_smul, inv_mul_cancel₀ hl, one_smul]
    rw [h3, hΨ]
    have : (⟨eH (T z), by
      rw [h1']; exact Submodule.smul_mem _ _ y.2⟩ : GeneralisedHeckeEigenspace₂ D U σ S A D.β) = l⁻¹ • y := Subtype.ext h1'
    rw [show phi e w a _ = phi e w a (l⁻¹ • y) from congrArg _ this, map_smul]
    rfl

theorem stOp_comb {w : hS.toFinset} {T T' : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)} (h : StOp eH hsl e w T)
    (h' : StOp eH hsl e w T') (a b : Ql B.p) : StOp eH hsl e w (a • T - b • T') := by
  obtain ⟨hT, h1⟩ := h
  obtain ⟨hT', h2⟩ := h'
  refine ⟨fun z hz => sub_mem (Submodule.smul_mem _ _ (hT z hz)) (Submodule.smul_mem _ _ (hT' z hz)),
    fun x Ψ hΨ z => ?_⟩
  have hs : (⟨(a • T - b • T') z, sub_mem (Submodule.smul_mem _ _ (hT z z.2)) (Submodule.smul_mem _ _ (hT' z z.2))⟩ :
      EigenspacePreimage eH hsl S A) = a • ⟨T z, hT z z.2⟩ - b • ⟨T' z, hT' z z.2⟩ := rfl
  rw [hs, map_sub, map_smul, map_smul]
  show a • _ - b • _ = a • T _ - b • T' _
  rw [← h1 x Ψ hΨ z, ← h2 x Ψ hΨ z]

theorem stOp_one {w : hS.toFinset} : StOp eH hsl e w (1 : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)) :=
  ⟨fun z hz => hz, fun _ _ _ _ => rfl⟩

theorem selectedPart_stable {w : hS.toFinset} (o : LevelOperatorChoice W0 f cc πU)
    (hU : ∀ w', StOp eH hsl e w (cohomologyEndomorphism D.β (cochainMapOfHom D (o.U w'))))
    (hP : ∀ w' (j : ℕ), j ≤ B.b + 1 → StOp eH hsl e w (cohomologyEndomorphism D.β (cochainMapOfHom D (o.P w' j))))
    (hM : ∀ w' (j : ℕ), j ≤ B.b → StOp eH hsl e w (cohomologyEndomorphism D.β (cochainMapOfHom D (o.M w' j))))
    (hT : ∀ w' (j : Fin D.N), StOp eH hsl e w (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w' j))) ∨ ∀ y : EigenspacePreimage eH hsl S A,
      (y : TwistedPadicCohomology W0 f cc D.β) ∈ (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w' j))).maxGenEigenspace (f (T D c n w' (j.val + 1))))
    {a : Module.End ℂ (Fix (σw w) (Uw w))} {Ψ : Module.End (Ql B.p) (EigenspacePreimage eH hsl S A)} (hΨ : IsTr eH hsl e w a Ψ)
    (z : EigenspacePreimage eH hsl S A) (hz : (z : TwistedPadicCohomology W0 f cc D.β) ∈ UnitPartEigenspace o D.β) : ((Ψ z : EigenspacePreimage eH hsl S A) : TwistedPadicCohomology W0 f cc D.β) ∈ UnitPartEigenspace o D.β := by
  simp only [UnitPartEigenspace, unitPart, nilPart, Submodule.mem_inf, Submodule.mem_iInf] at hz ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hz
  refine ⟨⟨⟨fun w' => ?_, fun w' => ?_⟩, fun w' j => ?_, fun w' j => ?_⟩, fun w' j => ?_⟩
  · obtain ⟨hs, hc⟩ := hU w'
    exact part_stable _ _ hs Ψ (hc a Ψ hΨ) _ z (h1 w')
  · obtain ⟨hs, hc⟩ := hP w' _ le_rfl
    exact part_stable _ _ hs Ψ (hc a Ψ hΨ) _ z (h2 w')
  · obtain ⟨hs, hc⟩ := stOp_comb eH hsl e (hP w' j.val (Nat.lt_succ_iff.1 j.2)) (stOp_one eH hsl e) _ _
    exact part_stable _ _ hs Ψ (hc a Ψ hΨ) _ z (h3 w' j)
  · obtain ⟨hs, hc⟩ := stOp_comb eH hsl e (hM w' j.val (Nat.lt_succ_iff.1 j.2)) (hP w' _ le_rfl) _ _
    exact part_stable _ _ hs Ψ (hc a Ψ hΨ) _ z (h4 w' j)
  · obtain ⟨hs, hc⟩ | h := hT w' j
    · exact maxGen_stable _ _ hs Ψ (hc a Ψ hΨ) _ z (h5 w' j)
    · exact h (Ψ z)

end ArtinGaloisProofs.ProductLevelLocalAction
