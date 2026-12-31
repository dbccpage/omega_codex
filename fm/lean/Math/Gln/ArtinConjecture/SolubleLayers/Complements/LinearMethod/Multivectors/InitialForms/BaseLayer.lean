import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.FamilyComparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerDefs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerZeta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Preliminaries
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.InitialForms.Main
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.CrystallineJets
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}
  {C A : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[J.p] C] [NormedAlgebra (PadicAlgCl J.p) C]
  [NormedAlgebra ℂ_[J.p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl J.p) A] [IsScalarTower (PadicAlgCl J.p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra (Ultra ℂ_[J.p]) C] {hF : Main.FamilyTheorems} {𝔰 : Fam.Source B} {R : Root J.p C A} {M : Model G B} {f : M.Y.𝕋W →+* R.Λ}

theorem Floor.isTrue (F : Floor hF 𝔰 R M f) (h2 : Main.PartB2 Δ)
    (lin : ∀ a : PadicAlgCl J.p, algebraMap (Ultra ℂ_[J.p]) C (algebraMap ℂ_[J.p] _ a) = algebraMap _ C a) : (F.zeta h2).IsTrue := fun L T le _ => by
  have := F.isLocal
  have sub : M.S.pR ⊆ T.S := L.geo.sub.trans le
  obtain ⟨z, hz, -⟩ := L.τ_mem
  obtain ⟨Λ, _, _, _, q, _, κ, pt, inj, e, val⟩ := Multivectors.SeedGaloisForm.Tr.exists_image (Fam.edge M.setting.B M.setting.K T.S) R.point (IsJet.r (C := C)) f
  obtain ⟨β, rings, -⟩ := M.exists_isAxis hF
  obtain ⟨a, _, ax, ha⟩ := Multivectors.SeedGaloisForm.Tr.exists_origin (p := J.p) rings (q.comp f) inj (fun o => algebraMap (PadicAlgCl J.p) C (M.eO o).1) fun t => (e _).trans (F.res t)
  replace val (t) := val _ (F.mv.isOver T.S (M.exists_family.choose_spec.2.1.subset.trans sub) t)
  have seed (g : M.S.GK) (i j) : κ (L.geo.ρ.map q g i j) = if i = M.S.act g j then algebraMap (PadicAlgCl J.p) C (R.seed.ψ j g) else 0 := by
    rw [F.act g g.2]; exact (e _).trans (R.ρ_seed ⟨g.1, L.le g.2⟩ i j)
  rw [show L.geo.ρ.map L.geo.ι₀ = (L.geo.ρ.map q).map κ from MonoidHom.ext fun _ => Matrix.ext fun _ _ => (e _).symm]
  refine Multivectors.SeedGaloisForm.Tr.isTrue (D := M.setting) pt ((L.geo.rep.mono sub).localHom q) (fun g i j n => inj ((seed g i j).trans ((if_neg n.symm).trans κ.map_zero.symm)))
    ⟨le hz.1, hz.2 ∘ .inl⟩ (Fix.input 𝔰 M).laws₁ 𝔰.isStd ((q.comp f).comp M.cst) (fun w x h => (e (f (M.cst w))).trans ?_)
    (M.truth hF (Fix.input 𝔰 M) false sub (q.comp f) a ax) (fun t => (val t).1) (fun g => inj ((seed ⟨g.1, g.2.1⟩ 0 0).trans (.trans ?_ (ha (M.psi (toCl _ _ g))).symm)))
    F.𝔏 fun t => (val t).2
  · rw [F.lin, AlgHom.commutes, h, lin]; rfl
  · rw [if_pos (M.act_zero g).symm, ← F.ψ_eq g g.2.1 g.2.2, M.seed_eq, Model.psi, M.exists_psi.choose_spec.2, M.ind_zero]; simp

end ArtinSoluble.L.Crys.CrystallineJets
