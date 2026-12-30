import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.ScalarExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.VertexCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Pivot
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Jet
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.HeckeBaseChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.JetDefs
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Lines Main.CrystallineBoundaryPoints

theorem isFractionRing_of_norm {O E : Type} [CommRing O] [NormedField E] [Algebra O E] (inj : Function.Injective (algebraMap O E))
    (h : ∀ x : E, ‖x‖ ≤ 1 → ∃ o, algebraMap O E o = x) : IsFractionRing O E := by
  have := (faithfulSMul_iff_algebraMap_injective O E).2 inj
  refine .of_field O E fun x => ?_
  obtain l | l := le_total ‖x‖ 1
  · obtain ⟨o, e⟩ := h x l; exact ⟨o, 1, by simp [e]⟩
  · obtain ⟨o, e⟩ := h x⁻¹ (by simpa using inv_le_one_of_one_le₀ l); exact ⟨1, o, by simp [e]⟩

theorem isPoint_const {p : ℕ} [Fact p.Prime] (O : Fam.Coef p) (C : Type) [NormedField C] [NormedAlgebra (Ultra ℂ_[p]) C] :
    IsPoint ((algebraMap _ C).comp O.WW.subtype) := by simpa only [IsPoint, RingHom.comp_apply, norm_algebraMap'] using O.isPoint_ultralimitRing

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)
  {C A A₀ Q : Type} [NormedField C] [NormedAlgebra (PadicAlgCl J.p) C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra (Ultra ℂ_[J.p]) C]
  [CommRing Q] [IsLocalRing Q] [Algebra c.Ep Q] [FiniteDimensional c.Ep Q] [CommRing A₀] [IsLocalRing A₀] [Algebra (PadicAlgCl J.p) A₀] [Module.Finite (PadicAlgCl J.p) A₀]
  {a : Q →ₐ[c.Ep] c.Ep} {f : G.fam.TT →+* Q} {r : MatRep M.S.GK (ZMod J.p) Q} (hF : Main.FamilyTheorems) (h : OfGerm a f) (hr : IsLift M a f r) {q : Q →+* A}
  (tow : ∀ x, algebraMap (Ultra ℂ_[J.p]) C (algebraMap ℂ_[J.p] _ (algebraMap (PadicAlgCl J.p) _ x)) = algebraMap _ C x)
  (hq : ∀ x, q (algebraMap c.Ep Q x) = algebraMap C A (algebraMap (PadicAlgCl J.p) C x.1)) (bs : Bases c.Ep C q)
include hF h hr tow hq bs

variable [NormedAlgebra (PadicAlgCl J.p) A] [IsScalarTower (PadicAlgCl J.p) C A] [Crys.IsJet C A]

structure Fits (R : Root J.p C A) (φ : G.fam.TT →+* A) (r : MatRep M.S.GK (ZMod J.p) A) (z : M.Y.𝕋W →+* R.Λ) : Prop where
  D_eq : R.D = M.setting
  ψ_eq : R.seed.ψ = M.seed.ψ
  w_eq : R.seed.w = M.seed.w
  inj : Function.Injective R.ι
  isLocal : IsLocalHom z
  lin : ∀ w, R.ι (z (M.cst w)) = algebraMap C A (algebraMap (Ultra ℂ_[J.p]) C w.1)
  comp : ∀ t, R.ι (z (algebraMap M.Y.𝕋 _ t)) = φ (M.e t)
  ρ_eq : ∀ g, R.ρ.map R.ι (inK _ g) = r (inK _ g)
  pivot : ∀ (G' : Main.Ground Δ c) (M' : Model G' B), Down G G' → ∀ a ∈ R.D.K, M'.S.IsNontrivialInGamma (a * R.γ * a⁻¹) ∧
    ∀ ρ, ArtinSoluble.R.IsRho M'.Y ρ → ArtinSoluble.R.FamilyAxisAndDeterminant M'.Y ρ → (ρ.poly (inK _ (a * R.γ * a⁻¹))).eval 1 = 0

end ArtinSoluble.L.Crys.CrystallineJets
