import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Multivectors
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerDefs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.Relations
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.GermOnJet
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Lines Multivectors.Germ Polynomial

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p} {M : Model G B} (M' : Model G' B) {A₀ P A : Type}
  [CommRing A₀] [IsLocalRing A₀] [Algebra (PadicAlgCl J.p) A₀]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl J.p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[J.p]) A]
  [IsJet (Ultra ℂ_[J.p]) A] [IsLocalRing A] [NormedAlgebra ℂ_[J.p] A] [IsScalarTower ℂ_[J.p] (Ultra ℂ_[J.p]) A]
  [NormedAlgebra (PadicAlgCl J.p) (Ultra ℂ_[J.p])] [IsScalarTower (PadicAlgCl J.p) ℂ_[J.p] (Ultra ℂ_[J.p])] [IsScalarTower (PadicAlgCl J.p) (Ultra ℂ_[J.p]) A]
  [NormedCommRing P] [NormedAlgebra (PadicAlgCl J.p) P] [NormedAlgebra ℂ_[J.p] P] [IsScalarTower (PadicAlgCl J.p) ℂ_[J.p] P]
  [NormOneClass P] [IsUltrametricDist P] [CompleteSpace P] [FiniteDimensional ℂ_[J.p] P] [IsLocalRing P] [Algebra P A] [IsScalarTower ℂ_[J.p] P A] [Module.Free P A]

theorem Fits.exists_floor {R : Root J.p (Ultra ℂ_[J.p]) A} {φ r z} (h : Fits M R φ r z) (hF : Main.FamilyTheorems) (h2 : Main.PartB2 Δ) (𝔰 : Fam.Source B)
    (hR : ArtinSoluble.R.HasRho M.Y) (hR' : ArtinSoluble.R.HasRho M'.Y) (d : Down G G') (det : ∀ ρ, ArtinSoluble.R.IsRho M.Y ρ → ρ.map (φ.comp M.e.toRingHom) = .of r)
    (res : ∀ t, IsJet.r (C := Ultra ℂ_[J.p]) (φ (d.f t)) = algebraMap (PadicAlgCl J.p) _ (Main.CrystallineBoundaryPoints.origin G' t).1)
    {a : A₀ →ₐ[PadicAlgCl J.p] _} {V : Vert M.seed a} {i : A₀ →ₐ[PadicAlgCl J.p] A} (eψ : R.ψ = V.ψ i) (k : A₀ →ₐ[PadicAlgCl J.p] P) (ik : ∀ x, i x = algebraMap P A (k x))
    {g : G'.fam.TT →+* A₀} (hg : IsGerm G'.fam g) (ig : ∀ t, φ (d.f t) = i (g t))
    (euler : ∀ e ∈ B.E₀, EulerAt G'.fam g (Main.LayerFamilies.pl _ ((toAbsoluteGalois J.p e)⁻¹ • B.v₀)) (∏ j, (1 - C (V.α e j (B.fld M'.S.K e)).1 * X))) :
    ∃ f, Nonempty (Floor hF 𝔰 R M' f) ∧ ∀ t, R.ι (f (algebraMap M'.Y.𝕋 _ t)) = φ (d.f (M'.e t)) := by
  obtain ⟨f, _, comp, lin⟩ : ∃ f : M'.Y.𝕋W →+* R.Λ, IsLocalHom f ∧ (∀ t, R.ι (f (algebraMap M'.Y.𝕋 _ t)) = φ (d.f (M'.e t))) ∧
      ∀ w, R.ι (f (M'.cst w)) = algebraMap _ A w.1 := by
    obtain ⟨j, _, onT, onW, -⟩ := exists_rel M M' hF d.bc
    have := h.isLocal
    exact ⟨z.comp j, inferInstance, fun t => by rw [RingHom.comp_apply, onT, h.comp, RingEquiv.apply_symm_apply], fun w => by rw [RingHom.comp_apply, onW, h.lin]; rfl⟩
  have σ : Fin M'.setting.basic.N ≃ ZMod J.p := (finCongr M'.setting.N_eq).trans (ZMod.finEquiv J.p).toEquiv
  have bc := d.isBaseChange M M' h2
  obtain ⟨𝔏, η, ⟨mv⟩, hη⟩ := M'.exists_onJet hF 𝔰 (germ_map hg k.toRingHom) f R.point h.inj (fun t => (comp t).trans ((ig _).trans (ik _))) lin
    (fun v j => Units.map (k : A₀ →* P) (V.α v.emb (σ j) v.K)) (fun v w e => by
      obtain rfl : Main.LayerFamilies.pl _ ((toAbsoluteGalois J.p v.emb)⁻¹ • B.v₀) = w := IsDedekindDomain.HeightOneSpectrum.ext e
      have := (euler _ v.emb_mem).map k.toRingHom
      rw [Polynomial.map_prod, ← σ.prod_comp] at this
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X] at this
      exact this) fun v x y ne n => ⟨Multivectors.Par.ϖ _, by
      simp only [Multivectors.Par.unr_apply, Multivectors.Par.ord_ϖ, zpow_one, Multivectors.modul, ← zpow_mul]
      generalize (-_ * n : ℤ) = n
      have := (V.α_generic v.emb_mem bc.le (σ.injective.ne ne) n).map k
      rwa [map_sub, map_smul, ← algebraMap_smul ℂ_[J.p], map_zpow₀, map_natCast] at this⟩
  obtain ⟨ρ, hρ, -⟩ := hR.existsUnique
  obtain ⟨ρ', hρ', -⟩ := hR'.existsUnique
  refine ⟨f, ⟨{
    act := fun g m => ?_, ψ_eq := fun g m e => ?_, lin, res := fun t => by rw [comp, res, Main.CrystallineBoundaryPoints.origin_e], ρ := ρ', isRho := hρ', ρ_eq := fun le => ?_
    root := fun a m => (h.pivot G' M' d a m).2 ρ' hρ' (hR'.a ρ' hρ'), 𝔏, η, mv, σ, η_eq := fun v j u => ?_ }⟩, comp⟩
  · rw [h.D_eq]; unfold ArtinSoluble.R.Setting.act; rw [bc.rot_eq g m, bc.ω_eq g m]
  · rw [h.ψ_eq, Units.ext_iff, M.seed_eq, M'.seed_eq]
    exact (Main.CrystallineBoundaryPoints.psi_eq M'.toMain ⟨g, m⟩ e).1.trans (Main.CrystallineBoundaryPoints.psi_eq M.toMain ⟨g, bc.le m⟩ ((bc.rot_eq g m).symm.trans e)).1.symm
  · suffices e : ((ρ'.map (algebraMap _ _)).map f).map R.ι = (Det.of (R.ρ.res le)).map R.ι from
      Det.ext (_root_.funext fun g => Polynomial.map_injective _ h.inj (congrArg (·.poly g) e))
    have e : (R.ι.comp f).comp (algebraMap M'.Y.𝕋 _) = (φ.comp M.e.toRingHom).comp (d.hom M M') :=
      RingHom.ext fun t => (comp t).trans (congrArg φ (M.e.apply_symm_apply _).symm)
    rw [Det.map_map, Det.map_map, e, ← Det.map_map, (hR.a ρ hρ).baseChange _ _ _ bc ρ' hρ', Det.map_of]
    refine Det.ext (_root_.funext fun g => ?_)
    have e := h.ρ_eq g
    rw [inK_of_mem (le g.2), inK_of_mem (K := M.S.K.toSubgroup) (bc.le g.2)] at e
    exact (congrArg (·.poly ⟨g, bc.le g.2⟩) (det ρ hρ)).trans (congrArg Matrix.charpolyRev e.symm)
  · rw [eψ, h.w_eq]
    exact base_eq V i bc.le η v j (σ j) u (by rw [ik]; exact (hη v j u).trans (by rw [Multivectors.Par.unr_apply, ← map_zpow]; rfl))

end ArtinSoluble.L.Crys.CrystallineJets
