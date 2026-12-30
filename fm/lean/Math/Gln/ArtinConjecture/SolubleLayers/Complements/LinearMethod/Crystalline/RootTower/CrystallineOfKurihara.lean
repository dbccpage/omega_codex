import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Application
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.Construction
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.Fields
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerDefs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerZeta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.Satake
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.CrystallineJets
open Lines
open PadicHodge (Qp)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B) {Q A₀ : Type}
  [NormedAlgebra ℚ_[J.p] (Ultra ℂ_[J.p])] [NormedAlgebra (Qp J.p) (Ultra ℂ_[J.p])] [IsScalarTower (Qp J.p) ℂ_[J.p] (Ultra ℂ_[J.p])]
  (H : Given Δ c B) (h2 : Main.PartB2 Δ) (hc : Δ.Large c) (cl : Main.CrystallineBoundaryPoints.Claims Δ) (st : Crys.Statement J.p)
  (rho : ∀ (G : Main.Ground Δ c) (M : Model G B), R.HasRho M.Y) (low : G.D.F = Δ.d9.F) (𝔰 : Fam.Source B)
  (kurihara₂ : ∀ (A : Type) [NormedCommRing A] [NormedAlgebra (Ultra ℂ_[J.p]) A] [IsJet (Ultra ℂ_[J.p]) A] [NormedAlgebra (Qp J.p) A] [IsScalarTower (Qp J.p) (Ultra ℂ_[J.p]) A]
    [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsLocalRing A] [NormedAlgebra ℂ_[J.p] A] [IsScalarTower ℂ_[J.p] (Ultra ℂ_[J.p]) A]
    (R : Root J.p (Ultra ℂ_[J.p]) A) (G : Main.Ground Δ c) (M : Model G B) f (F : Floor H.partF 𝔰 R M f) L, ∃ K, (F.zeta h2).IsKurihara₂ L K)
include hc cl st rho low kurihara₂

theorem isCrystallineAtEmb_map [CommRing Q] [IsLocalRing Q] [Algebra c.Ep Q] [FiniteDimensional c.Ep Q] [CommRing A₀] [IsLocalRing A₀] [Algebra (Qp J.p) A₀] [Module.Finite (Qp J.p) A₀]
    {a : Q →ₐ[c.Ep] c.Ep} {f r} (h : OfGerm a f) (hr : IsLift M a f r) (a₀ : A₀ →ₐ[Qp J.p] Qp J.p) (j : Q →+* A₀)
    (hj : ∀ x, j (algebraMap c.Ep Q x) = algebraMap (Qp J.p) A₀ x.1) (b₀ : Bases c.Ep (Qp J.p) j) {g} (mem : g ∈ B.E₀) (bar : g ∉ B.LimitFieldOfE)
    (emb : (B.pr M.S.K g).emb = g) : IsCrystallineAtEmb M.setting (r.map j) g := by
  have hF := H.partF
  have hS := Fam.Partner.moreF.weights
  obtain ⟨V, euler⟩ := exists_vert M hF (r := a₀) (germ_map (h.isGerm hF hS) j)
    ((Main.CrystallineBoundaryPoints.atOrigin_iff_eq_origin hF hS G).2 (RingHom.ext fun t => (red_eq a a₀ j hj _).trans (h.res t)))
  obtain ⟨P, _, _, _, a₁, _, _, _, _, _, -, b₁, e₁⟩ := exists_jet a₀ ℂ_[J.p]
  obtain ⟨A, _, _, _, a₂, _, _, _, _, _, _, b₂, e₂⟩ := exists_jet a₁ (Ultra ℂ_[J.p])
  have : IsJet (Ultra ℂ_[J.p]) A := ⟨a₂, fun _ => nil_of a₂⟩
  have ex (k C A : Type) [NormedField k] [NormedField C] [NormedAlgebra k C] [NormedCommRing A] [NormedAlgebra C A] : ∃ _ : NormedAlgebra k A, IsScalarTower k C A :=
    let i := NormedAlgebra.restrictScalars k C A; ⟨i, .of_algebraMap_eq' rfl⟩
  obtain ⟨_, _⟩ := ex (Qp J.p) ℂ_[J.p] P
  obtain ⟨_, _⟩ := ex (Qp J.p) (Ultra ℂ_[J.p]) A
  obtain ⟨_, _⟩ := ex ℂ_[J.p] (Ultra ℂ_[J.p]) A
  have : IsScalarTower ℂ_[J.p] P A := .of_algebraMap_eq fun x => by rw [e₂, ← IsScalarTower.algebraMap_apply]
  have tow (x) := (IsScalarTower.algebraMap_apply (Qp J.p) ℂ_[J.p] (Ultra ℂ_[J.p]) x).symm
  obtain ⟨i, ik, b⟩ : ∃ i : A₀ →ₐ[Qp J.p] A, (∀ x, i x = algebraMap P A (algebraMap A₀ P x)) ∧ Bases (Qp J.p) (Ultra ℂ_[J.p]) i.toRingHom :=
    ⟨⟨(algebraMap P A).comp (algebraMap A₀ P), fun x => (congrArg (algebraMap P A) (e₁ x)).trans (by rw [e₂, tow, ← IsScalarTower.algebraMap_apply])⟩,
      fun _ => rfl, b₂.comp b₁⟩
  have hq (x) : i.toRingHom.comp j (algebraMap c.Ep Q x) = algebraMap (Ultra ℂ_[J.p]) A (algebraMap (Qp J.p) _ x.1) :=
    (congrArg i (hj x)).trans ((i.commutes _).trans (IsScalarTower.algebraMap_apply ..))
  obtain ⟨R, z, F, rfl, eψ⟩ := exists_fits (C := Ultra ℂ_[J.p]) M hF h hr tow hq (b.comp b₀) h2 cl low (rho G M) V i mem bar
  obtain ⟨fields⟩ := nonempty_fields (hF := hF) (𝔰 := 𝔰) h2 hc F.inj cl low F.D_eq emb ((i.toRingHom.comp j).comp f) fun G' d => by
    obtain ⟨M'⟩ := H.model G'
    have h' := h.comp hF hS d.bc
    have hg := germ_map (h'.isGerm hF hS) j
    rw [← RingHom.comp_assoc] at hg
    obtain ⟨y, ⟨Y⟩, e⟩ := F.exists_floor M' hF h2 𝔰 (rho G M) (rho G' M') d
      (fun ρ k => by rw [RingHom.comp_assoc, ← Det.map_map, hr.det ρ k, Det.map_of]; rfl)
      (fun t => (red_eq a _ _ hq _).trans (congrArg _ (h'.res t))) eψ
      ⟨algebraMap A₀ P, fun x => (e₁ x).trans (IsScalarTower.algebraMap_apply ..).symm⟩ ik hg (fun _ => rfl) (euler G' M' d hg)
    exact ⟨M', y, Y, e, fun a m => (F.pivot G' M' d a m).1, kurihara₂ A R G' M' y Y⟩
  have loc (s) : R.loc s = (r (inK _ (B.dec R.g s))).map (i.toRingHom.comp j) := by rw [Root.loc, F.ρ_eq, F.D_eq]; rfl
  rw [IsCrystallineAtEmb, ← Base.fixingSubgroup_fld]
  refine st R fields i _ _ (by rw [F.D_eq]) b.isBaseChange (fun s => loc s) ?_ (fun _ _ => by rw [eψ]; exact V.ψ_mem ..) fun s d => ⟨1, ?_⟩
  · refine (exists_finite (k := c.Ep) ℚ_[J.p] _ (i.toRingHom.comp j) fun x => by exact hq _).imp fun _ k => ⟨k.1, ?_⟩
    rintro _ ⟨s, x, y, rfl⟩
    rw [loc]; exact k.2 _
  · obtain ⟨ρ, hρ, -⟩ := (rho G M).existsUnique
    rw [loc, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Det.det_of, ← hr.det ρ hρ, Det.det_map, ((rho G M).a ρ hρ).det, RingHom.map_one]
    refine (congrArg _ (h.central M hF (g := R.g) _ ?_)).trans (RingHom.map_one _)
    rw [inK_of_mem (show B.dec R.g s ∈ M.S.K.toSubgroup from (B.loc M.S.K R.g s).2)]; exact B.dec_mem_I.2 d

theorem crystalline_of_kurihara (P : Ideal AlgebraicIntegers₃) : M.Crystalline P :=
  crystalline M H.partF Fam.Partner.moreF.weights (rho G M) (fun Q _ _ _ _ a f r h hr g mem bar emb => by
    obtain ⟨a₀, -, nil⟩ := exists_aug (Qp J.p) a fun _ => nil_of a
    have := isLocal_of_nil a₀ nil
    exact isCrystallineAtEmb_map M H h2 hc cl st rho low 𝔰 kurihara₂ h hr a₀ _ Algebra.TensorProduct.includeRight.commutes
      (fun _ b => ⟨b.baseChange _, fun k => (b.baseChange_apply _ k).symm⟩) mem bar emb) P

end ArtinSoluble.L.Crys.CrystallineJets
