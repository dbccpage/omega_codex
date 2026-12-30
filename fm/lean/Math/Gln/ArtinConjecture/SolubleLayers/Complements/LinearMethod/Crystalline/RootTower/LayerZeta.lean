import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.FamilyZeta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerDefs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Preliminaries
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.EulerBranch
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}
  {C A : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[J.p] C] [NormedAlgebra (PadicAlgCl J.p) C]
  [NormedAlgebra ℂ_[J.p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl J.p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[J.p]) C]

variable {hF : Main.FamilyTheorems} {𝔰 : Fam.Source B} {R : Root J.p C A} {M : Model G B} {f : M.Y.𝕋W →+* R.Λ}

@[reducible] def Floor.zeta (F : Floor hF 𝔰 R M f) (h2 : Main.PartB2 Δ) : R.Zeta M.setting where
  Λ := M.Y.𝕋W
  f := f
  isLocal := F.isLocal
  V := 𝔰.values _
  𝔏 := F.𝔏
  X := (M.lims hF).forms
  H w := (M.Y.H w).map (algebraMap _ _)
  carries := ⟨M.exists_family.choose_spec.2.1.subset, fun _ _ => M.hasΘ hF (𝔰.laws M.setting.κ_pos) false, fun w n => by
    have := M.euler_branch hF false n (M.setting.isFrob_someFrob _ le_rfl w)
    rwa [show M.setting.branch M.Y.𝕋W false = 1 from rfl, MonoidHom.one_apply, Units.val_one, Polynomial.C_1, one_mul, Polynomial.comp_X] at this⟩
  θ t := (M.whole hF (𝔰.laws M.setting.κ_pos) t false).sys
  Θ_eq _ _ := rfl
  H_eq _ := rfl
  b_eq _ := rfl
  prim S := by
    obtain ⟨T, l, h, -, -, k⟩ := M.prim hF (Fix.input 𝔰 M) _ ∅ (S.2.union M.S.isGoodModulus_basePlaces.toIsPrimeSet) Set.subset_union_right ⟨fun _ _ _ => id, by simp⟩ (by simp)
    exact ⟨⟨T, l.out⟩, fun _ m => h (.inl m), fun t => (k false t).primitive⟩
  ρ := F.ρ.map (algebraMap _ _)
  isDet := M.isDet F.isRho
  frob w a b c φ d := congrArg (Polynomial.map _) (F.isRho.frob w a b c φ d)
  ρ_eq := F.ρ_eq
  root a h := (Polynomial.eval_one_map _ _).trans ((congrArg _ (F.root a h)).trans (map_zero _))
  tie := M.whole_system_tie_map_algebraMap hF h2 𝔰 _ F.isRho true false
  η := F.η
  mv := F.mv
  σ _ := F.σ
  η_eq := F.η_eq

end ArtinSoluble.L.Crys.CrystallineJets
