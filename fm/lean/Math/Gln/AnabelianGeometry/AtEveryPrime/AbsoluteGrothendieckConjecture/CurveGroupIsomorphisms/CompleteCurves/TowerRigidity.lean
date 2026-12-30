import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerRigidity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.ClosedSurfaceTowers (BaseAtEveryPrime ArithAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tower_differential_map_mul_derivation_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hPnt : Pnt_Cut_atEveryPrime p) (T : PreAtEveryPrime A) (θ : T.KK ≃ₐ[Qb p] T.KK)
    (hθ : ∀ d ∈ T.D, ∀ z : T.KK, θ (T.a d z) = T.a d (θ z))
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} {w : X.F → ℂ_[p]} {g : T.KK}
    (hg : T.IsDifferentialFormOf V w g) : T.IsDifferentialFormOf V w (θ g * Dx (θ T.x)) := by
  classical
  obtain ⟨m, c, P, h1, h2, h3⟩ := hg
  refine ⟨m, c, P, h1, h2, ?_⟩
  intro n G io q L x0 F hL D hio hxC hxL hD hEv
  obtain ⟨-, hext, -, -⟩ := ((hPnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L x0 F hL D hxL hD
  obtain ⟨L', x1, F', hL', D', hle, hB, hD', hag⟩ := hext {θ T.x}
  have hyL : io (θ T.x) ∈ L' := hB _ (Finset.mem_singleton_self _)
  obtain ⟨-, -, -, hder⟩ := ((hPnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L' x1 F' hL' D' (hle hxL) hD'
  let io' : T.KK →+* G.CC := io.comp (θ : T.KK →+* T.KK)
  have hio' : ∀ s : Qb p, io' (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s) := fun s => by
    show io (θ _) = _
    rw [θ.commutes, hio]
  have hyC : io' T.x ∉ G.C' := fun k => hxC (by
    have k2 : io (θ (θ.symm T.x)) ∈ G.C' := point_mem_constants_of_coordinate_mem_atEveryPrime hGal T.toPre0AtEveryPrime G io' hio' k (θ.symm T.x)
    rwa [θ.apply_symm_apply] at k2)
  obtain ⟨S, hS, hS2⟩ := hEv
  obtain ⟨k1, k2⟩ := h3 n G io' q L' x1 F' hL' D' hio' hyC hyL hD' ⟨S, hS, fun σ hσ => by
    obtain ⟨a1, a2⟩ := hS2 σ hσ
    refine ⟨a1, fun z => ?_⟩
    show σ.1 (io (θ z)) = io (θ _)
    rw [hθ _ a1.1]; exact a2 _⟩
  refine ⟨k1, fun k => (k2 k).trans ?_⟩
  have e : D' k (io (θ T.x)) = io (Dx (θ T.x)) * D k (io T.x) := by
    rw [hder Dx hDx _ hyL k, hag k _ hxL]
  show _ * D' k (io (θ T.x)) = _
  rw [e]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, map_mul]
  show G.io 1 * io (θ g) * _ = _
  ring

theorem z0_rig_atEveryPrime (T : PreAtEveryPrime A) (θ : T.KK ≃ₐ[Qb p] T.KK) (hT : T.Tower)
    (hθ : ∀ d ∈ T.D, ∀ z : T.KK, θ (T.a d z) = T.a d (θ z)) (z : T.KK) : θ z = z := by
  have hG := (closedSurfaceTowers_Gal_atEveryPrime p)
  have hO := (closedSurfaceTowers_Om_atEveryPrime p)
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime hG T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (hO X A T ⊤ htop).2
  have key : (θ : T.KK →+* T.KK) = RingHom.id _ := by
    refine e3_uniq_atEveryPrime hG hO T hT _ _ (fun s => θ.commutes s) fun V hV w hw w' hw' => ?_
    have a1 := characterForm_eq_of_isForm_atEveryPrime hG hO T hV hw (tower_differential_map_mul_derivation_atEveryPrime hG (closedSurfaceTowers_Pnt_atEveryPrime p) T θ hθ Dx hDx (isForm_characterForm_atEveryPrime hG hO T hV hw))
    have a2 := characterForm_eq_of_isForm_atEveryPrime hG hO T hV hw' (tower_differential_map_mul_derivation_atEveryPrime hG (closedSurfaceTowers_Pnt_atEveryPrime p) T θ hθ Dx hDx (isForm_characterForm_atEveryPrime hG hO T hV hw'))
    show θ (characterFormAtEveryPrime T.toPre0AtEveryPrime V w / characterFormAtEveryPrime T.toPre0AtEveryPrime V w') = characterFormAtEveryPrime T.toPre0AtEveryPrime V w / characterFormAtEveryPrime T.toPre0AtEveryPrime V w'
    by_cases hc : Dx (θ T.x) = 0
    · rw [hc, mul_zero] at a2
      rw [a2, div_zero, map_zero]
    · conv_rhs => rw [a1, a2, mul_div_mul_right _ _ hc]
      rw [map_div₀]
  exact congrArg (fun f : T.KK →+* T.KK => f z) key

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
