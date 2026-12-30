import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.ConjugationAlgebraicForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.AlgebraicForms

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M' : ModAtEveryPrime X} {U1 : Subgroup (padicAbsGaloisGroup p)}

theorem mem_of_action_mem_of_stable_atEveryPrime (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (s : A.G1) (hs : (s : padicAbsGaloisGroup p) ∈ U1) (y : X.F) (hy : A.ρ1 s y ∈ M'.V) : y ∈ M'.V := by
  have hs' : ((s⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U1 := by simpa using U1.inv_mem hs
  have := hU1m s⁻¹ hs' _ hy
  rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at this

theorem exists_open_subgroup_inv_mul_action_mem_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V) (w : X.F) :
    ∃ Uw : Subgroup (padicAbsGaloisGroup p), IsOpen (Uw : Set (padicAbsGaloisGroup p)) ∧ Uw ≤ U1 ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ Uw → w⁻¹ * A.ρ1 u w ∈ M'.V := by
  let Uw : Subgroup (padicAbsGaloisGroup p) :=
    { carrier := {g | g ∈ U1 ∧ ∃ hg : g ∈ A.G1, w⁻¹ * A.ρ1 ⟨g, hg⟩ w ∈ M'.V}
      one_mem' := ⟨U1.one_mem, A.G1.one_mem, by
        have : (⟨1, A.G1.one_mem⟩ : A.G1) = 1 := rfl
        rw [this, map_one, MulAut.one_apply, inv_mul_cancel]; exact M'.V.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
        refine ⟨U1.mul_mem ha hb, A.G1.mul_mem ha1 hb1, ?_⟩
        have : (⟨a * b, A.G1.mul_mem ha1 hb1⟩ : A.G1) = ⟨a, ha1⟩ * ⟨b, hb1⟩ := rfl
        rw [this, map_mul, MulAut.mul_apply]
        have e : A.ρ1 ⟨b, hb1⟩ w = w * (w⁻¹ * A.ρ1 ⟨b, hb1⟩ w) := by group
        rw [e, map_mul]
        have := M'.V.mul_mem ha2 (hU1m ⟨a, ha1⟩ ha _ hb2)
        simpa [mul_assoc] using this
      inv_mem' := by
        rintro a ⟨ha, ha1, ha2⟩
        refine ⟨U1.inv_mem ha, A.G1.inv_mem ha1, ?_⟩
        have hinv : (⟨a⁻¹, A.G1.inv_mem ha1⟩ : A.G1) = (⟨a, ha1⟩ : A.G1)⁻¹ := rfl
        rw [hinv]
        refine mem_of_action_mem_of_stable_atEveryPrime hU1m ⟨a, ha1⟩ ha _ ?_
        rw [map_mul, map_inv, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        have e : A.ρ1 ⟨a, ha1⟩ w = w * (w⁻¹ * A.ρ1 ⟨a, ha1⟩ w) := by group
        rw [e, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact M'.V.inv_mem ha2 }
  refine ⟨Uw, ?_, fun g hg => hg.1, fun u hu => ?_⟩
  · apply Subgroup.isOpen_of_mem_nhds Uw (g := 1)
    let S : Set A.G1 := {s | w⁻¹ * A.ρ1 s w ∈ M'.V}
    have hc : Continuous fun s : A.G1 => w⁻¹ * A.ρ1 s w :=
      continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const))
    have hS : IsOpen S := (M'.ex.1).preimage hc
    have hO : IsOpen ((Subtype.val : A.G1 → padicAbsGaloisGroup p) '' S) := A.G1_open.isOpenMap_subtype_val S hS
    refine Filter.mem_of_superset ((hU1.inter hO).mem_nhds ⟨U1.one_mem, ⟨1, by
      show w⁻¹ * A.ρ1 1 w ∈ M'.V
      rw [map_one, MulAut.one_apply, inv_mul_cancel]; exact M'.V.one_mem, rfl⟩⟩) ?_
    rintro g ⟨hg1, ⟨s, hs, rfl⟩⟩
    exact ⟨hg1, s.2, hs⟩
  · obtain ⟨-, hu1, hu2⟩ := hu
    exact hu2
variable {V : Subgroup X.F} {hsym : ∀ v ∈ V, ∃ y : SymAtEveryPrime M' M', y.Conj v}

theorem isAlgebraicFormOnOpen_formPullback_conj₅_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) (w : V) (c : Fin M'.h → ℂ_[p])
    (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) : isAlgebraicFormOnOpenAtEveryPrime A M' U1 (formPullback (conjLatticeMapAtEveryPrime M' V hsym w) c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨Uw, hUw, hUwl, hUwe⟩ := exists_open_subgroup_inv_mul_action_mem_atEveryPrime hU1 hU1m (w : X.F)
  refine ⟨U ⊓ Uw, hU.inter hUw, inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  have hu1 := (Subgroup.mem_inf.mp hu).1
  have hu2 := (Subgroup.mem_inf.mp hu).2
  have hv' : A.ρ1 u v ∈ M'.V := hU1m u (hUl hu1) v hv
  have hwv : (w : X.F) * v * (w : X.F)⁻¹ ∈ M'.V := (hnorm w w.2 v).mp hv
  rw [formPullback_form, formPullback_form, conjLatticeMap_abelianisation_atEveryPrime w _ hv', conjLatticeMap_abelianisation_atEveryPrime w v hv, ← hUe u hu1 _ hwv]
  congr 1
  have ht := hUwe u hu2
  set t := (w : X.F)⁻¹ * A.ρ1 u w with ht_def
  have e1 : A.ρ1 u ((w : X.F) * v * (w : X.F)⁻¹) = (w : X.F) * (t * A.ρ1 u v * t⁻¹) * (w : X.F)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ht_def]
    group
  have htx : t * A.ρ1 u v * t⁻¹ ∈ M'.V := M'.V.mul_mem (M'.V.mul_mem ht hv') (M'.V.inv_mem ht)
  rw [e1, ← conjLatticeMap_abelianisation_atEveryPrime (hsym := hsym) w _ hv', ← conjLatticeMap_abelianisation_atEveryPrime (hsym := hsym) w _ htx, isHom_apply_conj₂ (isHom_and_surjective_abelianisation_atEveryPrime M').1 ht hv']

theorem actionClosedPredicate_isAlgebraicFormOnOpen₆_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) [(M'.V.subgroupOf V).Normal] :
    actionClosedPredicate (conjQuotientFormActionAtEveryPrime hsym hnorm) (isAlgebraicFormOnOpenAtEveryPrime A M' U1) where
  zero := isAlgebraicFormOnOpen_zero₈_atEveryPrime hU1
  add := isAlgebraicFormOnOpen_add₈_atEveryPrime
  rat := isAlgebraicFormOnOpen_rat_smul₈_atEveryPrime
  act g x hx := by
    induction g using QuotientGroup.induction_on with
    | H v =>
      rw [conjQuotientFormAction_mk_atEveryPrime]
      exact isAlgebraicFormOnOpen_formPullback_conj₅_atEveryPrime hU1 hU1m hnorm v⁻¹ x hx

end

end AbsoluteGrothendieck.W72.Sex
