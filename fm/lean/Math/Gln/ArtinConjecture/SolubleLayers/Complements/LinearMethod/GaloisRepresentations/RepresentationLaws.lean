import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.Specialisation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.Blocks
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.ThetaPrimitive
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.EulerBranch
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.TorusVanishing
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Rep.Real
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : L.Model G B} (s : M.Slices) (hF : Main.FamilyTheorems)
  {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one}

attribute [local instance] R.Slice.Ext.isLocalHom

theorem whole_eq (hV : V.Laws) (t b) (S : Fix.Lev M.setting.K) (h : M.setting.pR ⊆ S.S) :
    ((M.whole hF hV t b).map s.cut.f).Θ S = Edge.spec _ s.E.f (s.𝒯.Θ (Z.reached_K _) V b S.S t) := by
  rw [Whole.map_Θ, L.Model.whole_Θ, spec_comp _ s.f_eq, s.theta_eq hF hV h]

theorem through (hV : Input M.setting V V₁) (t b) : Fix.Through M.setting.toR ((M.whole hF hV.laws t b).map s.cut.f).sys.Θ :=
  Whole.through _ (Z := M.setting.pR \ pPlaces J.p) fun 𝓛 h d => by
    obtain ⟨T, _, x, y, z, k⟩ := M.prim hF hV _ 𝓛 M.setting.isGoodModulus_basePlaces.toIsLevel subset_rfl h d
    exact ⟨T, ‹_›, x, y, z, (through_spec (j := s.cut.f)).2 (k b t)⟩

theorem vanishes (hV : V.Laws) (t b w) (hw : w ∈ M.setting.R) (τ φ : M.setting.GK) (hq : Marked.IsOver ⟨w, τ, φ⟩ M.setting.K) :
    ((M.whole hF hV t b).map s.cut.f).sys.Vanishes τ φ (cond b (s.X.δ ⟨w, τ, φ⟩) 1) (cond b s.X.Hminus s.X.Hplus ⟨w, τ, φ⟩) := by
  have l := s.cut₀.laws
  refine (congrArg₂ _ ?_ ?_).mpr (Whole.vanishes hV _ s.𝒯 s.E.f (whole_eq s hF hV t b) hw hq (s.eulerDvd hF b hw hq) (n := s.X₀.n) ?_ ?_) <;> cases b
  exacts [s.E.f.map_one.symm, s.E.δ _, s.E.Hplus _, s.E.Hminus _, one_pow _, l.δ_pow _ hw hq, (l.Hplus_spec _ hw hq).1, (l.Hminus_spec _ hw hq).1]

theorem flips (hV : Input M.setting V V₁) (t b) : ((M.whole hF hV.laws t b).map s.cut.f).sys.Flips :=
  Whole.flips _ fun _ => Whole.flip_of_tower hV.laws _ s.𝒯 s.E.f (whole_eq s hF hV.laws t b) (s.prim hF hV) (SliceTheory.Inst.c_notMem_E₀ _)
    (fun w n => fam_H s n ▸ s.cut₀.laws.H_natDegree w n) fun w n => by
      rw [fam_H s n, fam_H s (mt (Shear.mem_of_c ⟨_, M.setting.isGoodModulus_basePlaces.toIsLevel⟩ M.setting.conjStable_basePlaces w) n)]
      exact s.cut₀.laws.H_c w n

theorem _root_.ArtinSoluble.L.Model.Slices.repLaws (hV : Input M.setting V V₁) (hH : HeckeLaws s.X)
    (hG : ∀ b, Fam.IsGalois M.setting s.X.V b (fun T _ t => Edge.spec _ ((Ideal.Quotient.mk s.X.𝔓).comp s.cut.f) (M.theta hF V b T t))) (t : Bool) :
    Laws fun b => ((M.whole hF hV.laws t b).map s.cut.f).sys where
  toHeckeLaws := hH
  H_eq _ := funext fun w => (Polynomial.map_map ..).trans (s.cut.H w).symm
  b_eq _ := rfl
  isTrue b := Whole.isTrue _ (hG b) t fun S => by rw [Whole.map_Θ, L.Model.whole_Θ]; exact spec_comp _ rfl _
  through := through s hF hV t
  vanishes := vanishes s hF hV.laws t
  flips := flips s hF hV t _

end ArtinSoluble.L.Rep.Real
