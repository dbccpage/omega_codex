import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PrincipalSeriesReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SimpleSupercuspidalClasses
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.TrivialInertiaDescent
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
theorem unr_of_const {x : Pt} (n : ℕ) (φ : Par x) (hic : LocalLanglandsCorrespondence.IC x n (chP x φ))
    (u : ∀ g ∈ LocalInertiaGroup x.k x.P, chP x φ g = chP x φ 1) : ∀ a ∈ φ, IsUnramifiedIrreducible a.1.1 := by
  intro a m
  have hd := SolubleTowers.UnramifiedConstituents.unr_all hic u
  have : (((a.1.1, 0), a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - (0 : ℕ))) : IrrF x × ℝ) ∈ sup φ :=
    Multiset.mem_bind.2 ⟨a, m, Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩
  rw [← SolubleTowers.UnramifiedConstituents.parC_chP] at this
  obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 this
  have e1 : p.1 = a.1.1 := congrArg (·.1.1) e
  exact e1 ▸ hd p hp

theorem weilCharacter_point_self (x : Pt) (A : AutomorphicTensorProduct.Isob x.k) : LocalLanglandsCorrespondence.wI (ptP x.k x.fd x.P x.max) A = LocalLanglandsCorrespondence.wI x A := by
  obtain ⟨k, fd, v, P, max, ov⟩ := x
  have hv : (ptP k fd P max).v = v := HeightOneSpectrum.ext ov
  subst hv
  rfl
theorem point_above_place {L : Fld} [NumberField L] (y : AutomorphicTensorProduct.Pl L) : (PolarisedDeformation.pt L (ptV L y).P (ptV L y).max).v = y :=
  HeightOneSpectrum.ext (ptV L y).ov
theorem weilSystem_apply_place {L : Fld} [NumberField L] (A : AutomorphicTensorProduct.Isob L) (y : AutomorphicTensorProduct.Pl L) :
    SolubleTowers.N.wS A (ptV L y).P = LocalLanglandsCorrespondence.wI (ptV L y) A :=
  (dif_pos (ptV L y).max).trans (weilCharacter_point_self (ptV L y) A)
theorem restrictSystem_add (L : Fld) (Θ Θ' : SolubleTowers.N.PrimeIndexedFunctionSystem) : SolubleTowers.N.CharacterSystemRestriction L (Θ + Θ') = SolubleTowers.N.CharacterSystemRestriction L Θ + SolubleTowers.N.CharacterSystemRestriction L Θ' := by
  funext P g
  by_cases m : g ∈ WW L P
  · simp [SolubleTowers.N.CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, m]
  · simp [SolubleTowers.N.CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, m]
theorem unr_lift (H : Prerequisites₂) {K L : Fld} [NumberField K] [NumberField L] (A : AutomorphicTensorProduct.Isob K) (A' : AutomorphicTensorProduct.Isob L)
    (e : SolubleTowers.N.wS A' = SolubleTowers.N.CharacterSystemRestriction L (SolubleTowers.N.wS A)) (y : AutomorphicTensorProduct.Pl L)
    (hy : ∀ u ∈ Ine (ptV L y).P ⊓ Gal L, ∀ g, SolubleTowers.N.wS A (ptV L y).P (g * u) = SolubleTowers.N.wS A (ptV L y).P g) :
    ∀ a ∈ (isobaricFamily A').fin y, IsUnramifiedIrreducible a.1.1 := by
  have key : ∀ g ∈ WW L (ptV L y).P, chP (ptV L y) ((isobaricFamily A').fin y) g = SolubleTowers.N.wS A (ptV L y).P g := fun g hg => by
    have h1 : chP (ptV L y) ((isobaricFamily A').fin y) = SolubleTowers.N.wS A' (ptV L y).P := (weilSystem_apply_place A' y).symm
    rw [h1, e]
    simp [SolubleTowers.N.CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  refine unr_of_const _ _ (((H.recS H.Z (ptV L y)).2 ((isobaricFamily A').fin y) 0).2.2.2) fun g hg => ?_
  have h1 : (1 : G) ∈ WW L (ptV L y).P := one_mem _
  rw [key g (localInertiaGroup_le_weilGroup hg), key 1 h1]
  have := hy g hg 1
  rwa [one_mul] at this
theorem parameterDominates_of_baseChange {K L : Fld} [NumberField K] [NumberField L] (RL : ParameterRestrictionLaws) (h : K ≤ L) {X Z B : AutomorphicTensorProduct.Isob K}
    {X' Z' B' : AutomorphicTensorProduct.Isob L} (x : AutomorphicTensorProduct.Pl L) (rX : ResFin h (isobaricFamily X) (isobaricFamily X')) (rZ : ResFin h (isobaricFamily Z) (isobaricFamily Z'))
    (rB : ResFin h (isobaricFamily B) (isobaricFamily B'))
    (M : ParameterMajorizedBy (tenP ((isobaricFamily X').fin x) ((isobaricFamily Z').fin x)) ((isobaricFamily B').fin x)) :
    ParameterMajorizedBy (tenP ((isobaricFamily X).fin (und h x)) ((isobaricFamily Z).fin (und h x))) ((isobaricFamily B).fin (und h x)) := by
  have ov := CyclicBaseChange.ExponentsOverExtension.over_placeBelow h x
  have o := _root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ov
  intro θ
  have a := (RL _ _ _ o ((isobaricFamily X).fin (und h x)) ((isobaricFamily Z).fin (und h x))).1 θ
  have b := (RL _ _ _ o ((isobaricFamily B).fin (und h x)) ((isobaricFamily Z).fin (und h x))).1 θ
  have t := (RL _ _ _ o ((isobaricFamily X).fin (und h x)) ((isobaricFamily Z).fin (und h x))).2.1
  have m := M θ
  rw [rX _ _ ov, rZ _ _ ov, rB _ _ ov, ← t, (RL _ _ _ o _ ((isobaricFamily Z).fin (und h x))).1 θ, b] at m
  exact m
end AdmissibleField.TrivialInertiaDescent
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.TrivialInertiaDescent
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open AdmissibleField.In

theorem sph_unr (S : SupercuspidalCorrespondenceExists) {K : Fld} [NumberField K] (ρ : CF K) (v : AutomorphicTensorProduct.Pl K) :
    (ρ.f.loc v).Sph ↔ SymmetricPowerDeduction.Loc.Unr (ρ.f.par (ptV K v)) :=
  (LocalCoefficients.Det.parOps S _ (ptV K v) ρ.f).2.2.2.2.2.1
theorem par_shift (S : SupercuspidalCorrespondenceExists) {K : Fld} [NumberField K] (ρ : CF K) (v : AutomorphicTensorProduct.Pl K) :
    ρ.f.par (ptV K v) = SymmetricPowerDeduction.Loc.shift (UnitarityOfLifts.yy ρ) ((UnitarityOfLifts.uu ρ).par (ptV K v)) :=
  (congrArg (fun f => Cusp.par (ptV K v) f) (UnitarityOfLifts.f_eq ρ)).trans ((LocalCoefficients.Det.parOps S _ (ptV K v) (UnitarityOfLifts.uu ρ)).2.2.1 _)
theorem sat_par (H : Prerequisites₂) {K : Fld} [NumberField K] (ρ : CF K) (v : AutomorphicTensorProduct.Pl K) (s : (ρ.f.loc v).Sph) :
    AutomorphicTensorProduct.sat (ρ.f.loc v) = SymmetricPowerDeduction.Loc.sat (ρ.f.par (ptV K v)) := by
  have e := par_shift H.Z ρ v
  have su : ((UnitarityOfLifts.uu ρ).loc v).Sph := (LocalCoefficients.Det.parOps H.Z _ (ptV K v) (UnitarityOfLifts.uu ρ)).2.2.2.2.2.1.2
    (SymmetricPowerDeduction.Loc.unr_shift.1 (e ▸ (sph_unr H.Z ρ v).1 s))
  have p : SymmetricPowerDeduction.Loc.sat ((UnitarityOfLifts.uu ρ).par (ptV K v)) = AutomorphicTensorProduct.sat ((UnitarityOfLifts.uu ρ).loc v) :=
    (H.parU K ⟨⟨ρ.rk, UnitarityOfLifts.uu ρ⟩, ρ.2, UnitarityOfLifts.unitaryNormalisation_unitary ρ⟩ v).2 su
  have qe : (GaloisComparison.qq (ptV K v).k (ptV K v).P : ℂ) = (SymplecticTransfer.qv v : ℂ) := by
    have := RamanujanSelberg.Ba.q_eq K v
    exact_mod_cast this
  rw [(UnitarityOfLifts.satake_eq_map_unitaryNormalisation H.I.glob H.I.exp ρ v su).2, e, AutomorphicRepresentationsGL.sat_shift' WeilDeligneTheory.weil, p, qe]
theorem spherical_iff_parameter_unramified (S : SupercuspidalCorrespondenceExists) {K : Fld} [NumberField K] (A : AutomorphicTensorProduct.Isob K) (v : AutomorphicTensorProduct.Pl K) :
    SphI A v ↔ SymmetricPowerDeduction.Loc.Unr (LocalLanglandsCorrespondence.parI (ptV K v) A) := by
  constructor
  · intro s a m
    obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 m
    exact (sph_unr S ρ v).1 (s ρ hρ) a m
  · intro s ρ hρ
    exact (sph_unr S ρ v).2 fun a m => s a (Multiset.mem_bind.2 ⟨ρ, hρ, m⟩)
theorem satake_eq_satake_parameter₃ (H : Prerequisites₂) {K : Fld} [NumberField K] (A : AutomorphicTensorProduct.Isob K) (v : AutomorphicTensorProduct.Pl K) (s : SphI A v) :
    satI A v = SymmetricPowerDeduction.Loc.sat (LocalLanglandsCorrespondence.parI (ptV K v) A) := by
  rw [LocalLanglandsCorrespondence.parI, RamanujanSelberg.Ba.sat_bind]
  exact Multiset.bind_congr fun ρ hρ => sat_par H ρ v (s ρ hρ)
end AdmissibleField.TrivialInertiaDescent
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
namespace TrivialInertiaDescent
theorem adm_of_cm (H : Prerequisites₂) {k L : Fld} [NumberField k] [IsCMField k] (s : SolStep k L) : SolubleTowers.Adm L := by
  obtain ⟨n, hn⟩ := H.twF.2.1 k L inferInstance s
  exact (H.twF.1 n k L hn).2.2.2.2.2 inferInstance ((H.twF.2.2.2.2.2.1 k).1 (.inr inferInstance))
theorem unit_add {k : Fld} [NumberField k] {X Z : AutomorphicTensorProduct.Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) : AutomorphicTensorProduct.Unit (X + Z) := fun π m =>
  (Multiset.mem_add.1 m).elim (uX π) (uZ π)
end TrivialInertiaDescent
open AdmissibleField.TrivialInertiaDescent
theorem tensorDominanceAdmissible_holds (H : Prerequisites₂) (FS : SplittingExtensionExists) (DL : DominanceOverSolubleExtension) (LF : Lifts) (ER : ExRes) (RL : ParameterRestrictionLaws) : In.TensorDominanceAdmissible := by
  intro K _ aK X Z B v uX uZ W
  obtain ⟨k, L, _, _, _, h, h', x, bk, st, ex, s1, s2, hin⟩ := FS K aK (X + Z) v
  have aL : SolubleTowers.Adm L := adm_of_cm H st
  obtain ⟨X', wX, -, uX', -⟩ := (LF K L h aK aL).1 X
  obtain ⟨Z', wZ, -, uZ', -⟩ := (LF K L h aK aL).1 Z
  obtain ⟨B', wB, -, -, -⟩ := (LF K L h aK aL).1 B
  obtain ⟨eX, rX⟩ := ER K L h aK aL X X' wX
  obtain ⟨eZ, rZ⟩ := ER K L h aK aL Z Z' wZ
  obtain ⟨eB, rB⟩ := ER K L h aK aL B B' wB
  have eS : SolubleTowers.N.wS (X' + Z') = SolubleTowers.N.CharacterSystemRestriction L (SolubleTowers.N.wS (X + Z)) := by
    rw [(H.ws L X' Z').2.1, (H.ws K X Z).2.1, restrictSystem_add, eX, eZ]
  have M := DL k L h' x X' Z' B' bk st s1 s2 (uX' uX) (uZ' uZ) (AutomorphicTensorProduct.wten_of_weak_base_change h W wX wZ wB) fun y hy =>
    unr_lift H (X + Z) (X' + Z') eS y (hin _ _ (by rwa [point_above_place]))
  have := parameterDominates_of_baseChange RL h x rX rZ rB M
  rwa [ex] at this

theorem tensorDominanceCM_holds (H : Prerequisites₂) (TQ : In.TensorDominanceAbelianParameters) (HD : HgD) (LF : Lifts) (ER : ExRes) (RL : ParameterRestrictionLaws) : TensorDominanceCM := by
  intro k _ _ X Z B v uX uZ W
  obtain ⟨Q, -, -⟩ := TotallyRealFunctoriality.v4 k ∅ (.inr inferInstance)
  have ak : SolubleTowers.Adm k := (H.twF.2.2.2.2.2.1 k).1 (.inr inferInstance)
  have aQ : SolubleTowers.Adm Q.k := (H.twF.2.2.2.2.2.1 Q.k).1 (.inr inferInstance)
  obtain ⟨A₁, wA₁, -, uA₁, -⟩ := (LF k Q.k Q.le ak aQ).1 (X + Z)
  obtain ⟨x, ex⟩ := AutomorphicTensorProduct.exists_placeUnder_eq Q.le v
  obtain ⟨k', _, _, h, A', bK, tow, uA, wb, hR⟩ := H.h90 Q.k Q.base A₁ {x, cv x} (uA₁ (unit_add uX uZ))
  obtain ⟨w, e⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h x
  have ak' : SolubleTowers.Adm k' := (H.twF.2.2.2.2.2.1 k').1 (.inr inferInstance)
  have h2 : k ≤ k' := Q.le.trans h
  obtain ⟨X', wX, -, uX', -⟩ := (LF k k' h2 ak ak').1 X
  obtain ⟨Z', wZ, -, uZ', -⟩ := (LF k k' h2 ak ak').1 Z
  obtain ⟨B', wB, -, -, -⟩ := (LF k k' h2 ak ak').1 B
  have rX := (ER k k' h2 ak ak' X X' wX).2
  have rZ := (ER k k' h2 ak ak' Z Z' wZ).2
  have rB := (ER k k' h2 ak ak' B B' wB).2
  have eA : A' = X' + Z' := H.I.smo k' _ _ uA (unit_add (uX' uX) (uZ' uZ)) (by
    filter_upwards [BaseChangeAndInduction.weakBaseChange_trans₃ wA₁ wb, BaseChangeAndInduction.weakBaseChange_add₃ wX wZ] with u p q
    rw [p, q])
  subst eA
  have pA : ∀ u, und h u ∈ ({x, cv x} : Finset (AutomorphicTensorProduct.Pl Q.k)) → AbP ((isobaricFamily (X' + Z')).fin u) := fun u m =>
    ((HD k' (X' + Z') 0 u 0).2.2.1).1 fun c mc => by
      obtain ⟨z, rfl⟩ := (hR u m).2 c mc
      exact dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z)
  have M := (TQ k' bK X' Z' B' w (uX' uX) (uZ' uZ) (AutomorphicTensorProduct.wten_of_weak_base_change h2 W wX wZ wB) (pA w (by simp [e]))
    (pA (cv w) (by simp [AutomorphicTensorProduct.placeBelow_conjPlace, e]))).1
  have := parameterDominates_of_baseChange RL h2 w rX rZ rB M
  rwa [AutomorphicTensorProduct.placeUnder_trans Q.le h w, e, ex] at this

theorem tenOf (H : Prerequisites₂) (TA : WeakTensorProductsExist) (T3 : T3A) (JP : SupportEqOfDominance) : TenOf := by
  intro K _ aK D X Z uX uZ
  obtain ⟨B, rk, W⟩ := TA K aK X Z uX uZ
  refine ⟨B, rk, fun v _ sX sZ => ?_, fun v pX pZ => AutomorphicTensorProduct.ps_sup H.I uX uZ W pX pZ⟩
  have L := LocalCoefficients.wlf.laws (ptV K v)
  have q0 : (WeilDeligneTheory.locOf (ptV K v)).q ≠ 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos (ptV K v)).ne'
  have nX := (spherical_iff_parameter_unramified H.Z X v).1 sX
  have nZ := (spherical_iff_parameter_unramified H.Z Z v).1 sZ
  have nT := L.unramified_tensorParameter nX nZ
  have rS := (H.recS H.Z (ptV K v)).2
  have cB : chP (ptV K v) (LocalLanglandsCorrespondence.parI (ptV K v) B) =
      chP (ptV K v) (tenP (LocalLanglandsCorrespondence.parI (ptV K v) X) (LocalLanglandsCorrespondence.parI (ptV K v) Z)) := by
    rw [(rS _ _).2.1]
    have := congrFun (T3 K aK X Z B uX uZ W) (ptV K v).P
    rw [Pi.mul_apply, weilSystem_apply_place, weilSystem_apply_place, weilSystem_apply_place] at this
    exact this
  have sB : sup (LocalLanglandsCorrespondence.parI (ptV K v) B) = tenP (LocalLanglandsCorrespondence.parI (ptV K v) X) (LocalLanglandsCorrespondence.parI (ptV K v) Z) :=
    ((rS _ _).1.1 cB).trans (L.sup_unr nT)
  have M : ParameterMajorizedBy (sup (LocalLanglandsCorrespondence.parI (ptV K v) B)) (LocalLanglandsCorrespondence.parI (ptV K v) B) := by
    rw [sB]
    exact D X Z B v uX uZ W
  have eB : LocalLanglandsCorrespondence.parI (ptV K v) B = tenP (LocalLanglandsCorrespondence.parI (ptV K v) X) (LocalLanglandsCorrespondence.parI (ptV K v) Z) := (JP _ _ M).symm.trans sB
  have nB : SymmetricPowerDeduction.Loc.Unr (LocalLanglandsCorrespondence.parI (ptV K v) B) := eB ▸ nT
  have tB := (spherical_iff_parameter_unramified H.Z B v).2 nB
  refine ⟨tB, ?_⟩
  rw [satake_eq_satake_parameter₃ H B v tB, satake_eq_satake_parameter₃ H X v sX, satake_eq_satake_parameter₃ H Z v sZ, eB, L.satakeClass_tensorParameter q0 nX nZ]
  rfl
end AdmissibleField
end
end
