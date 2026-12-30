import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SplitPlaceLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnramifiedSupports
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.SupercuspidalComponents
section
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass)
open WeilDeligneTheory (ptV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ConjugatePlaceRepresentation
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {u w : Pl E}
def cE (h : cP u = w) (h' : cP w = u) : Fv E u ≃+* Fv E w :=
  RingEquiv.ofRingHom (UnitaryLift.cL h) (UnitaryLift.cL h') (RingHom.ext (UnitaryLift.cL_cL' h' h)) (RingHom.ext (UnitaryLift.cL_cL' h h'))
theorem tpE (h : cP u = w) (h' : cP w = u) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (cE h h') :=
  ⟨UnitaryLift.norm_cL h, by rw [← h]; exact (UnitaryLift.residueCard_conjPlace₅ u).symm⟩
def rc (h : cP u = w) (ρ : Rp (GLv (Fin N) w)) : Rp (GLv (Fin N) u) := ⟨ρ.Y, ρ.π.comp (OrbitalEulerProduct.ConjugateTransposeInverse h)⟩
theorem rc_eq (h : cP u = w) (h' : cP w = u) (ρ : Rp (GLv (Fin N) w)) :
    rc h ρ = AutomorphicRepresentationsGL.Red.du (AutomorphicRepresentationsGL.Ld.pull (cE h h') ρ) := by
  have e : (OrbitalEulerProduct.ConjugateTransposeInverse h : GLv (Fin N) u →* GLv (Fin N) w) = (AutomorphicRepresentationsGL.Ld.gm (cE h h')).comp AutomorphicRepresentationsGL.Red.it :=
    MonoidHom.ext fun x => Units.ext (Matrix.ext fun i j => rfl)
  unfold rc
  rw [e]
  rfl
theorem rc_good (h : cP u = w) (h' : cP w = u) {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) : (rc h ρ).Good := by
  rw [rc_eq h h']
  exact AutomorphicRepresentationsGL.Red.good_dual₂ ((tpE h h').good g)
theorem rc_sc (h : cP u = w) (h' : cP w = u) {ρ : Rp (GLv (Fin N) w)} (g : AutomorphicRepresentationsGL.SC ρ) : AutomorphicRepresentationsGL.SC (rc h ρ) := by
  rw [rc_eq h h']
  exact LocalHarmonicAnalysis.DescendingProductExponents.supercuspidal_dual (x := ptV E u) ((tpE h h').sc g)
theorem rc_sph (h : cP u = w) (h' : cP w = u) {ρ : Rp (GLv (Fin N) w)} : (rc h ρ).Sph ↔ ρ.Sph := by
  constructor
  · rintro ⟨y, y0, hy⟩
    refine ⟨y, y0, fun k hk => ?_⟩
    have := hy _ (OrbitalEulerProduct.conjugateTransposeInverse_mem_maximalCompact h' hk)
    show ρ.π k y = y
    have e : OrbitalEulerProduct.ConjugateTransposeInverse h (OrbitalEulerProduct.ConjugateTransposeInverse h' k) = k := OrbitalEulerProduct.Jm_Jm_eq_self h' h k
    rw [← e]
    exact this
  · rintro ⟨y, y0, hy⟩
    exact ⟨y, y0, fun k hk => hy _ (OrbitalEulerProduct.conjugateTransposeInverse_mem_maximalCompact h hk)⟩
theorem supp_dp {x y : WeilDeligneTheory.Pt} {c : y.K ≃+* x.K} (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (hN : 0 < N) {ρ : Rp (GLv (Fin N) x.v)} (g : ρ.Good)
    {Z Z' : Multiset ℂ} (a : supp (cl ρ) = Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) {ρ₁ : Rp (GLv (Fin N) y.v)}
    (e₁ : ρ₁ = AutomorphicRepresentationsGL.Red.du (AutomorphicRepresentationsGL.Ld.pull c ρ)) (b : supp (cl ρ₁) = Z'.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu y z)) :
    Z'.map (fun z => (SymplecticTransfer.qv y.v : ℂ) ^ (-z)) = (Z.map (-·)).map fun z => (SymplecticTransfer.qv y.v : ℂ) ^ (-z) := by
  subst e₁
  have ec : cl (AutomorphicRepresentationsGL.Red.du (AutomorphicRepresentationsGL.Ld.pull c ρ)) = mirrorClass (BaseChangeAndInduction.pull c.toRingHom (cl ρ)) := by
    rw [BaseChangeAndInduction.pull_cl, mirrorClass_cl]
    rfl
  have dN' : 0 < dm (cl ρ) := by
    rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]
    simpa using hN
  have dN : 0 < dm (BaseChangeAndInduction.pull c.toRingHom (cl ρ)) := by
    rwa [BaseChangeAndInduction.rank_pull_class tp]
  rw [ec, BaseChangeAndInduction.support_classDual dN, BaseChangeAndInduction.supp_pull tp dN', a, BaseChangeAndInduction.TwistActionPoleCount.pull_unr tp, Multiset.map_map] at b
  refine BaseChangeAndInduction.CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq (b.symm.trans ?_)
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]
  rw [BaseChangeAndInduction.classDual_character, BaseChangeAndInduction.nu_neg]
theorem th_dp {x y : WeilDeligneTheory.Pt} {c : y.K ≃+* x.K} {ρ : Rp (GLv (Fin N) x.v)} {a : Cl y}
    (e : mirrorClass a = BaseChangeAndInduction.pull c.toRingHom (cl ρ)) : cl (AutomorphicRepresentationsGL.Red.du (AutomorphicRepresentationsGL.Ld.pull c ρ)) = a := by
  have ec : cl (AutomorphicRepresentationsGL.Red.du (AutomorphicRepresentationsGL.Ld.pull c ρ)) = mirrorClass (BaseChangeAndInduction.pull c.toRingHom (cl ρ)) := by
    rw [BaseChangeAndInduction.pull_cl, mirrorClass_cl]
    rfl
  rw [ec, ← e, mirrorClass_mirrorClass]
theorem rc_sat (hN : 0 < N) (h : cP u = w) (h' : cP w = u) {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) (s : ρ.Sph) :
    AutomorphicTensorProduct.sat (rc h ρ) = (AutomorphicTensorProduct.sat ρ).map (·⁻¹) := by
  have g' := rc_good h h' g
  have s' := (rc_sph h h').2 s
  obtain ⟨α, ⟨-, z, hz, ez⟩, es⟩ := TameTaylorWilesSystems.sat_spec g s
  obtain ⟨β, ⟨-, z', hz', ez'⟩, es'⟩ := TameTaylorWilesSystems.sat_spec g' s'
  have a := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := ptV E w) g hz
  have b := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := ptV E u) g' hz'
  have key := supp_dp (x := ptV E w) (y := ptV E u) (c := cE (E := E) h h') (tpE h h') hN g a (rc_eq h h' ρ) b
  have q : SymplecticTransfer.qv u = SymplecticTransfer.qv w := (tpE h h').q
  rw [es, es']
  have e1 : AutomorphicRepresentationsGL.ms β = (Finset.univ.val.map z').map fun z => (SymplecticTransfer.qv u : ℂ) ^ (-z) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => ez' i
  have e2 : AutomorphicRepresentationsGL.ms α = (Finset.univ.val.map z).map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => ez i
  refine e1.trans (Eq.trans key ?_)
  rw [e2]
  simp only [Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  show (SymplecticTransfer.qv u : ℂ) ^ (- -(z i)) = ((SymplecticTransfer.qv w : ℂ) ^ (-(z i)))⁻¹
  rw [q, neg_neg, Complex.cpow_neg, inv_inv]
theorem ex_cL (h : cP u = w) (h' : cP w = u) :
    WeilDeligneTheory.F.Ex (IsCMField.complexConj E).toRingEquiv.toRingHom (v := u) (w := w) (cE h h').toRingHom := by
  refine ⟨UnitaryLift.cL_cont h, fun a => ?_⟩
  exact UnitaryLift.completionConj_embedding h a
theorem rc_cusp (G : BaseChangeAndInduction.Glob) (hN : 0 < N) {Pi : AutomorphicRepresentationsGL.Cusp E (Fin N)} (hc : UnitaryBaseChange.IsConjugateSelfDual₂ Pi) (h : cP u = w) (h' : cP w = u)
    {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) (i : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (Pi.loc w)) : AutomorphicRepresentationsGL.IsIsomorphicRep (rc h ρ) (Pi.loc u) := by
  have hu : AutomorphicTensorProduct.cv w = u := (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply w).trans h'
  subst hu
  obtain ⟨⟨f, hf⟩, hcj⟩ := (G E N Pi w hN).2.2.2.2.2.2.2.2.1 (IsCMField.complexConj E).toRingEquiv
  have e1 : AutomorphicTensorProduct.localComponentClass (Pi.cj (IsCMField.complexConj E).toRingEquiv) (AutomorphicTensorProduct.cv w) = BaseChangeAndInduction.pull f.toRingHom (AutomorphicTensorProduct.localComponentClass Pi w) :=
    hcj _ f hf
  rw [show Pi.cj (IsCMField.complexConj E).toRingEquiv = Pi.dual from hc, BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_dual] at e1
  have ef : f.toRingHom = (cE h h').toRingHom := WeilDeligneTheory.F.Ex.uniq hf (ex_cL h h')
  rw [ef] at e1
  have e2 : AutomorphicTensorProduct.localComponentClass Pi w = cl (x := ptV E w) ρ := (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (x := ptV E w) i).symm
  rw [e2] at e1
  have e3 := th_dp (x := ptV E w) (y := ptV E (AutomorphicTensorProduct.cv w)) (c := cE (E := E) h h') e1
  rw [rc_eq h h']
  exact LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV E (AutomorphicTensorProduct.cv w)) (AutomorphicRepresentationsGL.Red.good_dual₂ ((tpE h h').good g)) (G E N Pi _ hN).1 e3
end UnitaryTraceFormula.ConjugatePlaceRepresentation
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open ConjugatePlaceRepresentation
theorem conjugatePlaceReduction_holds : ConjugatePlaceReduction := fun h0 hR G E _ _ N 𝔅 _ _ _ _ _ A q hN M Y w ρ hw hL => by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
  have h' : cP w = cP w := rfl
  have g := hL.1
  obtain ⟨j, j0, jY, jπ⟩ := hL.2
  refine ⟨rc h ρ, ⟨rc_good h h' g, j, j0, jY, fun x hx y => ?_⟩, rc_sc h h', rc_sph h h', rc_sat hN h h' g,
    fun Pi _ hc i => rc_cusp G hN hc h h' g i⟩
  have e : OrbitalEulerProduct.ConjugateTransposeInverse h (SimpleTraceFormula.cp (cP w) (q.e x.1)) = SimpleTraceFormula.cp w (q.e x.1) :=
    (OrbitalEulerProduct.mem_finiteAdelicUnitary_iff_localComponent.1 (SplitPlaceFrame.e_mem q x) _ _ h).symm
  show j (ρ.π (OrbitalEulerProduct.ConjugateTransposeInverse h (SimpleTraceFormula.cp (cP w) (q.e x.1))) y) = _
  rw [e]
  refine jπ x (fun v v1 v2 => hx v v2 ?_) y
  rwa [h]
end UnitaryTraceFormula
end
end
