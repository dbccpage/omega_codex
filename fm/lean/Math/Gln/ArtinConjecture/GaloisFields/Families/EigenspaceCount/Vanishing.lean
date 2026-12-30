import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CuspForms
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CohomologyPart
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.WeightComparison
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.RegularAlgebraicWeight
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.LimitPoint
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

theorem tensor_zero {W : Type} [Fintype W] {V : W → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)] (w : W)
    (h : ∀ x : V w, x = 0) (y : ⨂[ℂ] v, V v) : y = 0 := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x => rw [(PiTensorProduct.tprod ℂ).map_coord_zero w (h _), smul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {χ : Arith D}
  {φ : RamanujanSelberg.G D.K D.N → ℂ}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : LevelOperatorChoice W0 f cc πU)
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}

def chosenSatakeParameter₂ (φ : RamanujanSelberg.G D.K D.N → ℂ) (w : RamanujanSelberg.Pl D.K) : Multiset ℂ := if h : ∃ a, SatAt w φ a then h.choose else 0

theorem chosenSatakeParameter_spec {w : RamanujanSelberg.Pl D.K} (h : ∃ a, SatAt w φ a) : SatAt w φ (chosenSatakeParameter₂ φ w) := by
  rw [chosenSatakeParameter₂, dif_pos h]; exact h.choose_spec

theorem ev_chosenSatakeParameter (hEv : EvF n χ φ f) (w : PlaceOutsideLevel D n) (h : ∃ a, SatAt w.1 φ a) (k : ℕ) (h0 : 0 < k) (hk : k ≤ D.N) :
    ev D w.1 k (chosenSatakeParameter₂ φ w.1) = B.iC (f (T D c n w k)) := by
  rw [hEv.2 w k (chosenSatakeParameter₂ φ w.1) h0 hk (chosenSatakeParameter_spec h), RingEquiv.apply_symm_apply]
  rfl

section
variable (e : ∀ i, TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i) (hinj : ∀ i, Function.Injective (e i))
  (he : ∀ i (a : Ql B.p) x, e i (a • x) = B.iC a • e i x)
  (eT : ∀ i (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e i x) = e i (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) x))
include hinj he eT

theorem finrank_selectedPart_eq_zero {i : ℕ} {S : Set (RamanujanSelberg.Pl D.K)} (hS : ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → w ∈ S)
    (hsat : ∀ w ∉ S, ∃ a, SatAt w φ a) (hEv : EvF n χ φ f) (hGE : GeneralisedHeckeEigenspace₂ D U' σ S (chosenSatakeParameter₂ φ) i = ⊥) :
    Module.finrank (Ql B.p) (UnitPartEigenspace o i) = 0 := by
  have h : UnitPartEigenspace o i = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have := map_GE o (e i) (he i) (eT i) hS (A := chosenSatakeParameter₂ φ)
      (fun w hw k h0 hk => ev_chosenSatakeParameter hEv w (hsat w.1 hw) k h0 hk) hx
    rw [hGE, Submodule.mem_bot] at this
    exact hinj i (this.trans (map_zero _).symm)
  rw [h, finrank_bot]

variable {F : RamanujanSelberg.Form D.K} {hn : F.n = D.N}
  (hF : ArtinGalois.Aut.Sph F.φ) (hh : ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w F.φ a)
  (hwt : ∀ lam, HasWt lam (hn ▸ F.φ) ↔ HasWt lam φ)
  (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ) (hφ : IsAlmostSphericalCuspForm φ) (hEv : EvF n χ φ f)
  (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w})
include hF hh hwt hσ hφ hEv hL

theorem level_union_exceptionalPlaces (E : Set (RamanujanSelberg.Pl D.K)) (hE : E.Finite) :
    ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw ({w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} ∪ {w | ¬ ∃ a, SatAt w φ a} ∪ E) := by
  refine ⟨hL.1, (hL.2.1.union ?_).union hE, fun w hw => hL.2.2.1 w fun h => hw (Or.inl (Or.inl h)), hL.2.2.2⟩
  refine (Filter.eventually_cofinite.1 hφ.2).subset fun w hw h => hw ?_
  obtain ⟨a, ha⟩ := h
  exact ⟨a, φ, ArtinGaloisProofs.FamilyInductionBase.self_mem_space_of_spherical hφ.1 hφ.2, hφ.1.ne, ha⟩

theorem zero_below (hP : ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) (hBr : ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic) (hWt : ArtinGalois.CuspidalCohomologyInputs.RegularAlgebraicModelOfHasWeight) {i : ℕ}
    (hi : i < D.β ∨ ¬ HasWt (basic D) φ) : Module.finrank (Ql B.p) (UnitPartEigenspace o i) = 0 := by
  by_cases hw : HasWt (basic D) φ
  · obtain ⟨F', hn', -, hF', hev, hRA⟩ := hWt D (basic D) F hn hF ((hwt _).2 hw)
    obtain ⟨wt, hwtσ⟩ := hBr D (basic D) σ hσ
    have hL' := level_union_exceptionalPlaces o e hinj he eT hF hh hwt hσ hφ hEv hL _ (Filter.eventually_cofinite.1 hev)
    refine finrank_selectedPart_eq_zero o e hinj he eT (S := ({w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} ∪ {w | ¬ ∃ a, SatAt w φ a} ∪ {x | ¬ ∀ a, RamanujanSelberg.Sat x F.φ a → RamanujanSelberg.Sat x F'.φ a}))
      (fun w h => Or.inl (Or.inl h))
      (fun w h => by_contra fun h' => h (Or.inl (Or.inr h'))) hEv ?_
    by_contra hne
    refine hne ((hP.1 wt σ hwtσ U' Uw _ F' (chosenSatakeParameter₂ φ) hn' hL' hF' hRA (fun w h => ?_) ⟨i, hne⟩).1 i
      (hi.resolve_right (not_not.2 hw)))
    exact by_contra fun h' => h (Or.inr fun h'' => h' (h'' _ (hh w _ (chosenSatakeParameter_spec (by_contra fun g => h (Or.inl (Or.inr g)))))))
  · have hL' := level_union_exceptionalPlaces o e hinj he eT hF hh hwt hσ hφ hEv hL ∅ Set.finite_empty
    refine finrank_selectedPart_eq_zero o e hinj he eT (S := ({w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} ∪ {w | ¬ ∃ a, SatAt w φ a} ∪ (∅ : Set (RamanujanSelberg.Pl D.K))))
      (fun w h => Or.inl (Or.inl h))
      (fun w h => by_contra fun h' => h (Or.inl (Or.inr h'))) hEv ?_
    by_contra hne
    exact hw ((hwt _).1 ((hP.2 (basic D) σ hσ U' Uw _ F (chosenSatakeParameter₂ φ) hn hL'.2.1 hL' hF
      (fun w h => hh w _ (chosenSatakeParameter_spec (by_contra fun g => h (Or.inl (Or.inr g)))))).2.1 ⟨i, hne⟩))

theorem zero_ram (hP : ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) (hw : HasWt (basic D) φ)
    {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N} (hl : ∀ w, ArtinGalois.Aut.Loc w φ (σw w))
    (hlF : ∀ w, ArtinGalois.Aut.Loc w (hn ▸ F.φ) (σw w))
    {v : RamanujanSelberg.Pl D.K} (hv : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) v) (hv' : ¬ ∃ a, SatAt v φ a) :
    Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) = 0 := by
  have hL' := level_union_exceptionalPlaces o e hinj he eT hF hh hwt hσ hφ hEv hL ∅ Set.finite_empty
  refine finrank_selectedPart_eq_zero o e hinj he eT (S := ({w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} ∪ {w | ¬ ∃ a, SatAt w φ a} ∪ (∅ : Set (RamanujanSelberg.Pl D.K))))
    (fun w h => Or.inl (Or.inl h))
    (fun w h => by_contra fun h' => h (Or.inl (Or.inr h'))) hEv ?_
  obtain ⟨e2, -⟩ := (hP.2 (basic D) σ hσ U' Uw _ F (chosenSatakeParameter₂ φ) hn hL'.2.1 hL' hF
      (fun w h => hh w _ (chosenSatakeParameter_spec (by_contra fun g => h (Or.inl (Or.inr g)))))).2.2 σw hlF ((hwt _).2 hw)
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz : e2 ⟨x, hx⟩ = 0 := tensor_zero ⟨v, hL'.2.1.mem_toFinset.2 (Or.inl (Or.inr hv'))⟩ (fun y => by
    apply Subtype.ext
    have := y.2
    have hb := fix_bot (ArtinGaloisProofs.f2_21pt.N_pos D) hφ (hl v) hv'
    rw [← hL.2.2.1 v hv] at hb
    exact (Submodule.mem_bot ℂ).1 (hb ▸ this)) _
  exact congrArg Subtype.val (e2.map_eq_zero_iff.1 hz)

end

end ArtinGaloisProofs.GenEigenspaceTensorSums
