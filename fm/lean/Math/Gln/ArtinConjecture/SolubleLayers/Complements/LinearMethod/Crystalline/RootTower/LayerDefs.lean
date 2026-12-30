import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.FamilyZeta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}
  {C A : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[J.p] C] [NormedAlgebra (PadicAlgCl J.p) C]
  [NormedAlgebra ℂ_[J.p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl J.p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[J.p]) C]

structure Floor (hF : Main.FamilyTheorems) (𝔰 : Fam.Source B) (R : Root J.p C A) (M : Model G B) (f : M.Y.𝕋W →+* R.Λ) where
  [isLocal : IsLocalHom f]
  act : ∀ g ∈ M.S.K, M.S.act g = R.D.act g
  ψ_eq : ∀ g ∈ M.S.K, M.S.rot g = 0 → M.seed.ψ 0 g = R.seed.ψ 0 g
  lin : ∀ w, R.ι (f (M.cst w)) = algebraMap C A (algebraMap (Ultra ℂ_[J.p]) C w.1)
  res : ∀ t, IsJet.r (C := C) (R.ι (f (algebraMap M.Y.𝕋 _ t))) = algebraMap (PadicAlgCl J.p) C (M.eO (M.Y.origin t)).1
  ρ : Det M.S.GK (ZMod J.p) M.Y.𝕋
  isRho : ArtinSoluble.R.IsRho M.Y ρ
  ρ_eq : ∀ le : M.S.K.toSubgroup ≤ R.D.K.toSubgroup, (ρ.map (algebraMap _ _)).map f = .of (R.ρ.res le)
  root : ∀ a ∈ R.D.K, (ρ.poly (Lines.inK _ (a * R.γ * a⁻¹))).eval 1 = 0
  𝔏 : Multivectors.Locals J.p
  η : Multivectors.Blocks M.setting.basic.N A fun v : M.setting.B.PrimesAboveP M.setting.K => v.K
  mv : Multivectors.OnJet C (B := M.setting.B) (𝔰.values _) 𝔏 (M.lims hF).forms f R.ι η
  σ : Fin M.setting.basic.N ≃ ZMod J.p
  η_eq : ∀ (v : M.setting.B.PrimesAboveP M.setting.K) i u, Multivectors.base M.setting.basic 1 η v i u = R.ψ (B.place v.emb) (σ i) (B.dec v.emb (art _ u)) *
    (∏ e : Emb J.p v.K, Blk.emb A e ^ (M.setting.basic.top - R.seed.w (B.place v.emb) (σ i) (side e)).toNat) u

end ArtinSoluble.L.Crys.CrystallineJets
