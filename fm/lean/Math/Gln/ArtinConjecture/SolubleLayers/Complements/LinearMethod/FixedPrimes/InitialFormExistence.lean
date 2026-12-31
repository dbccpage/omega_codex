import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InitialFamily
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.ThetaCharacter
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open Polynomial

section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {V : Values B W} {K : LimitField p}
  {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ'] (e : Λ ≃+* Λ')

end

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}

variable (M : Model G B) {k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ J.p} {m : ℕ} {s : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c} {X : ArtinGalois.ReciprocityTheoremAssembly.Fam M.S k m}
  (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam G.fam s X) (lev : X.lev = ∅) {ρ : Det M.S.GK (ZMod J.p) X.T} (hρ : ArtinGalois.ReciprocityTheoremAssembly.IsRho X ρ)
include lev

include hρ
theorem exists_seed [B.Over M.S.K.toSubgroup] (hF : Main.FamilyTheorems) {V : Values B ⟨J.b, J.κ⟩} {V₁} (hV : Fam.Input M.setting V V₁)
    (tie : ∀ ρ, ArtinSoluble.R.IsRho M.Y ρ → ∃ θ : Rep.Sys M.setting M.Y.𝕋W, θ.b = false ∧ θ.Θ = theta V (M.lims hF).forms ∧
      (∀ w, θ.H w = (M.Y.H w).map (algebraMap _ _)) ∧ Rep.IsDet (D := M.setting) (ρ.map (algebraMap _ _)) θ.H ∧ θ.KuriharaIdentity (ρ.map (algebraMap _ _))) :
    ∃ Y, IsOn G.fam l.eW Y ∧ IsSeed V X ρ Y := by
  have : Fam.IsIso B := M.isIso
  obtain ⟨e, he⟩ : ∃ e : M.Y.𝕋W ≃+* X.TW, e = M.eW.trans l.eW.symm := ⟨_, rfl⟩
  have e1 : e.toRingHom.comp M.eW.symm.toRingHom = l.eW.symm.toRingHom := RingHom.ext fun _ => by simp [he]
  have e2 : (e.toRingHom.comp (algebraMap M.Y.𝕋 M.Y.𝕋W)).comp (l.eT.trans M.e.symm).toRingHom = algebraMap _ _ :=
    RingHom.ext fun _ => l.eW.injective (by simp [he, M.extendedEquiv_algebraMap, l.algW])
  have eH (w) (hw : w ∉ M.S.pR) : ((M.Y.H w).map (algebraMap _ M.Y.𝕋W)).map e.toRingHom = LimitHeckePolynomial X w := by
    rw [← H_eq M l lev hw, map_map, map_map, e2, LimitHeckePolynomial]
  have spec := M.exists_family.choose_spec
  rw [← Model.family] at spec
  obtain ⟨-, S₀, pts, π, H⟩ := spec
  have isΘ (b S) [Fact (IsLevel M.S.K.toSubgroup S)] (h : M.S.pR ⊆ S) := carry_isΘ e (M.hasΘ hF hV.laws b h)
  have eΘ (b S) [Fact (IsLevel M.S.K.toSubgroup S)] (h : M.S.pR ⊆ S) := (isΘ b S h).hasΘ.unique hV.laws (isΘ b S h)
  have prim : Fam.Prim M.setting V (carry e (M.lims hF).forms) := fun S 𝓛 a b c d => by
    obtain ⟨T, _, h1, h2, h3, h4⟩ := M.prim hF hV S 𝓛 a b c d
    exact ⟨T, ‹_›, h1, h2, h3, fun x t => by rw [eΘ x T (b.trans h1)]; exact (Fam.through_spec _).2 (h4 x t)⟩
  refine ⟨carry e (M.lims hF).forms, ⟨M.X, M.fake, fun x => and_congr ?_ ?_, fun x => (π _).trans ?_⟩,
    ⟨S₀.le, fun S _ h => (isΘ false S h).hasΘ, fun w hw x hx => ?_⟩, fun S h => ?_, through_of_prim prim false true, fun γ hγ => ?_⟩
  · rw [pts, RingHom.comp_assoc, e1]
  · rw [M.level, S₀]; exact pt_iff e x _
  · rw [RingHom.comp_assoc, e1]
  · obtain ⟨φ, hφ⟩ := Place.exists_isFrob M.S.K w
    have := (M.lims hF).euler .one (fun h => hw (.inl h)) (fun x hx v hv => M.family.euler x hx v (S₀ ▸
      (System.disjoint_prime M.S.isGoodModulus_basePlaces.stable hw).notMem_of_mem_right hv)) (fun _ _ => rfl) (φ := ⟨φ, hφ.1⟩) hφ (a := 1) (by simp) _ hx
    rw [map_one, one_mul, comp_X, H] at this
    rw [← eH w hw, map_map]; exact this
  · obtain ⟨T, hT, h1, -, -, h4⟩ := prim S.S ∅ S.level h ⟨fun _ _ _ => id, by simp⟩ (Set.disjoint_empty _)
    exact ⟨⟨T, hT.1⟩, h1, fun t => (h4 false t).primitive⟩
  · obtain ⟨θ, hb, h1, h2, det, tie⟩ := tie _ (isRho M l lev hρ)
    have := (tie_of_isPivot tie hb det (fun g x h => congrArg (Polynomial.map _) ((isRho M l lev hρ).level g x
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right h)))) ⟨hγ.good, hγ.eps, hγ.ell, (eval_one_map _ _).trans (by simp [eval_one_map, hγ.root])⟩).map
      e.toRingHom (H₁ := LimitHeckePolynomial X) fun w hw => by rw [h2, eH w hw]
    rw [Det.map_map, Det.map_map, e2, h1] at this
    refine this.congr fun S hS => ?_
    rw [push_self, theta, Edge.spec_map]
    exact congrArg _ (congrFun (eΘ false S.S (pR_subset_of_isGoodModulus₂ hS)) true).symm

end ArtinSoluble.L.Fix
