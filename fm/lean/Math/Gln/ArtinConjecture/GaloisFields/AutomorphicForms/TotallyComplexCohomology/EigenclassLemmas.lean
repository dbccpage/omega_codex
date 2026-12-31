import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev localComponentGL)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology coefficientModule)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (map_twist twist_map)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_a2i
section nu
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}
theorem nu_val (x : ℝ) (g : GLa E N) : (nuH E N x g : ℂ) = ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, g) : AutomorphicRepresentationsGL.GA E (Fin N))) ^ x : ℝ) : ℂ) := rfl
theorem nu_prod (x : ℝ) {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (hJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) {g : GLa E N}
    (hg : g ∈ prodGL J) : nuH E N x g = 1 := by
  refine Units.ext ?_
  rw [nu_val]
  have e : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, g) : AutomorphicRepresentationsGL.GA E (Fin N))) = 1 := by
    have h1 : ∀ v, ‖AutomorphicRepresentationsGL.ev v g.val.det‖ = 1 := fun v => by
      have m : localComponentGL v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := hJ v ((Subgroup.mem_iInf.1 hg) v)
      have := SymplecticTransfer.norm_det_integralGLSubgroup m
      rw [← this, (AutomorphicRepresentationsGL.ev v).map_det]; rfl
    simp [AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet, h1]
  simp [e]
theorem nu_loc (x : ℝ) (w : Pl E) (r : GLv (Fin N) w) : (nuH E N x (localToAdelicGL w r) : ℂ) = ((‖r.val.det‖ : ℝ) : ℂ) ^ (x : ℂ) := by
  rw [nu_val, show ((1, localToAdelicGL w r) : AutomorphicRepresentationsGL.GA E (Fin N)) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w r from rfl, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion,
    Complex.ofReal_cpow (norm_nonneg _)]
  rfl
theorem nu_lev {L : Level ℂ (GLa E N)} {S : Finset (Pl E)} (hLS : ArtinGalois.RCt.IsLevelOutsideGL L S) (x : ℝ) : ∀ u ∈ L.K, nuH E _ x u = 1 :=
  fun u hu => by
  obtain ⟨J, hJ, e, -⟩ := hLS.prod
  exact nu_prod x (fun w => (hJ.1 w).2) (e ▸ hu)
theorem nu_neg (x : ℝ) : nuH E N (-x) = (nuH E N x)⁻¹ := by
  ext g
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, nu_val, nu_val, Real.rpow_neg (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le]
  push_cast; rfl
theorem alg_tw {w : Pl E} (ρ : Rp (GLv (Fin N) w)) (x : ℝ) (r : MonoidAlgebra ℂ (GLv (Fin N) w)) (y : ρ.Y) :
    (ρ.tw (x : ℂ)).π.asAlgebraHom r y = ρ.π.asAlgebraHom (twist ((nuH E N x).comp (localToAdelicGL w)) r) y := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp; rfl
  | add s t hs ht =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hs ht
  | single g c =>
    rw [twist_single, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
    show c • ((((‖g.val.det‖ : ℝ) : ℂ) ^ (x : ℂ)) • ρ.π g y) = (c * ((nuH E N x (localToAdelicGL w g) : ℂ))) • ρ.π g y
    rw [nu_loc, mul_smul]
theorem tw_iso (π : Cusp E (Fin N)) (w : Pl E) (x : ℝ) : ∃ e : (π.loc w).Y ≃ₗ[ℂ] ((π.twAbs (x : ℂ)).loc w).Y,
    (∀ r y, ((π.twAbs (x : ℂ)).loc w).π.asAlgebraHom r (e y) = e ((π.loc w).π.asAlgebraHom (twist ((nuH E N x).comp (localToAdelicGL w)) r) y)) ∧
    ∀ g y, ((π.twAbs (x : ℂ)).loc w).π g (e y) = (nuH E N x (localToAdelicGL w g) : ℂ) • e ((π.loc w).π g y) := by
  have h1 := (LocalHarmonicAnalysis.locAll.1 E N (π.twAbs (x : ℂ)) w).2.2.1 _ ((LocalHarmonicAnalysis.locAll.1 E N π w).2.2.2.2.1 (x : ℂ))
  obtain ⟨e, he⟩ := h1
  let e' : (π.loc w).Y ≃ₗ[ℂ] ((π.twAbs (x : ℂ)).loc w).Y := e
  refine ⟨e', fun r y => ?_, fun g y => ?_⟩
  · exact (AutomorphicCohomology.LocalComponentTwistIso.alg_iso e he r y).symm.trans (congrArg e (alg_tw (π.loc w) x r y))
  · exact (he g y).symm.trans ((map_smul e' _ _).trans (by rw [nu_loc]))
end nu
section ops
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ}
theorem groupIso_apply_inverse (x : GLa E (n + 1)) : eN E n (AutomorphicCohomology.TwistCharacterVanishing.eI x) = x := (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.apply_symm_apply x
theorem inverse_apply_groupIso (x : GfN E n) : AutomorphicCohomology.TwistCharacterVanishing.eI (eN E n x) = x := (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.symm_apply_apply x
theorem eN_injective₂ : Function.Injective (eN E n) := fun x y e => by rw [← inverse_apply_groupIso x, e, inverse_apply_groupIso]
theorem eN_surjective₂ : Function.Surjective (eN E n) := fun x => ⟨_, groupIso_apply_inverse x⟩
variable {L : Level ℂ (GLa E (n + 1))} {T : Type} [CommRing T] [Algebra ℂ T]
theorem map_op {x : ℝ} {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} (hc : OperatorCoefficientsRelated x a a') (t : T) :
    MonoidAlgebra.mapDomain (eN E n) (a'.op t) = twist (nuH E _ x) (a.op t) :=
  map_twist _ eN_injective₂ eN_surjective₂ _ _ _ fun g => hc t g
theorem q_arith (hq : 0 < cohomologyBottomDegree E (n + 1)) : 1 ≤ lz E (n + 1) := by
  unfold cohomologyBottomDegree at hq
  unfold lz
  have hc : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.pos_of_ne_zero fun e => by simp [e] at hq
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by subst e; simp at hq
  have : 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1) := by nlinarith
  omega
theorem coh_top (hC : AutomorphicCohomology.CohIso) {δ : Type} [Fintype δ] [DecidableEq δ] (a : L.Act T) (W : GLq E (n + 1) →* Matrix δ δ ℂ)
    (k : ℕ) : Nonempty (coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) k ≃ₗ[T]
      coefficientCohomology a (matRep W) (rationalToAdelicGL₅ E _) k) := by
  have ht : standardParabolic E (n + 1) ∅ = ⊤ := by simp [standardParabolic]
  exact hC.1 T _ _ ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv) (coefficientModule a _ _) (coefficientModule a _ _) (LinearEquiv.refl T _)
    (fun γ x => rfl) k
end ops
end ArtinGaloisProofs.t5_a2i
