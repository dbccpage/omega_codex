import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ClassGroupLaws
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.PrimitiveLevel
noncomputable section
namespace ArtinSoluble.L.Rep.Real
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : L.Model G B} (s : M.Slices) (hF : Main.FamilyTheorems)
  {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one}

theorem fam_H {w} (n : w ∉ M.setting.pR) : (s.𝒯.fam _ (Z.reached_K _)).H w = s.X₀.H w := by
  obtain ⟨v, g, hg, e⟩ := Z.exists_ofSeq_mem_prime M.S.K w
  have n' : Place.ofSeq J.p v ∉ M.S.pR := e ▸ mt (M.S.isGoodModulus_basePlaces.stable.smul_mem_iff hg).1 n
  have l (n) : ArtinGalois.Fam.Lies (v n).ideal (Main.LayerFamilies.pl G.D.K (v n)) := ⟨QPlace.isMaximal _, rfl⟩
  rw [← Z.Family.H_smul _ w g hg, ← s.cut₀.laws.H_smul w n g hg, e, s.cut₀.H]
  refine (s.fake.H v _ n' l).trans ?_
  rw [← M.H v _ n' l, Polynomial.map_map]
  exact congrArg (Polynomial.map · _) (RingHom.ext fun a => (congrArg (fun t => s.e (s.Sl.s t)) (M.extendedEquiv_algebraMap a).symm).trans (s.e_s _))

theorem spec_comp {p : ℕ} [Fact p.Prime] {H A₁ A₂ A₃ : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (E : Edge p H)
    [CommRing A₁] [CA.IsCNL A₁] [PComplete p A₁] [CommRing A₂] [CA.IsCNL A₂] [PComplete p A₂] [CommRing A₃] [CA.IsCNL A₃] [PComplete p A₃]
    {f : A₁ →+* A₂} {g : A₂ →+* A₃} {h : A₁ →+* A₃} [IsLocalHom f] [IsLocalHom g] [IsLocalHom h] (e : h = g.comp f) (x) :
    E.spec h x = E.spec g (E.spec f x) := by
  subst e; exact (Fix.Grp.map_map' E.isHom_id E.isHom_id E.isHom_id (fun _ => rfl) f g x).symm

attribute [local instance] R.Slice.Ext.isLocalHom

end ArtinSoluble.L.Rep.Real
