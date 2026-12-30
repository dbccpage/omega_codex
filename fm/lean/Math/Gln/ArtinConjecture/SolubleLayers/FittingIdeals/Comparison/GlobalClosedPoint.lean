import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalModelMaps
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Shapiro

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}

namespace Small

def InvariantCoordinateMatrix : Matrix Unit (ZMod p) V.R := .of fun _ => Pi.single 0 1

def CocycleCoordinateMatrix (h : B.Splits Q) : Matrix D.GK (Fin (V.residualModelX h).T.P.n) V.R :=
  (V.residualModelX h).T.rows (fun g : D.GK => inK _ (g : 𝔾 p)) fun _ => Pi.single 0 1

variable {k : Type} [AddCommGroup k] [Module V.R k] (hk : ∀ r ∈ maximalIdeal V.R, ∀ x : k, r • x = 0)

theorem mvec_invariantCoordinateMatrix (x : ZMod p → k) (u) : mvec V.InvariantCoordinateMatrix x u = x 0 := by simp [mvec, InvariantCoordinateMatrix, Pi.single_apply]

theorem mvec_cocycleCoordinateMatrix_up (h : B.Splits Q) (x : _ → k) (g) : mvec (V.CocycleCoordinateMatrix h) x (ShapiroX.up B g) = (V.residualModelX h).T.P.ev x g 0 := by
  rw [CocycleCoordinateMatrix, FunctorComplex.mv_rows, show inK B.U.toSubgroup (ShapiroX.up B g : 𝔾 p) = g from inK_coe _ g]
  simp [dot_apply, Pi.single_apply]

theorem mulVec_thyX_d_eq_tensor_sub (h : B.Splits Q) (x : ZMod p → k) (g) : mvec ((V.residualModelX h).T.d g) x = (V.res B).tensor k g x - x :=
  (sub_mv (V.res B g) 1 x).trans (by rw [matVec_one]; rfl)

include hk

theorem mv_ρ_act (g : D.GK) (x : ZMod p → k) (j) : mvec (V.ρ g) x (D.act g j) = x j := by
  have inj : Injective (D.act g) := LeftInverse.injective (g := D.act (g : 𝔾 p)⁻¹) fun j => by
    rw [← D.act_mul (inv_mem (D.K_le_F g.2)) (D.K_le_F g.2)]; simp
  have (i j) (y : k) : V.ρ g i j • y = D.PermutationModuleBar V.R g i j • y := by
    rw [← sub_eq_zero, ← sub_smul, hk _ (V.resid g i j)]
  simp [mvec, this, Setting.PermutationModuleBar, D.V_apply, inj.eq_iff]

theorem mv_ρ_zero {g : D.GK} (hg : g ∈ D.basisVectorStabilizer) (x : ZMod p → k) : mvec (V.ρ g) x 0 = x 0 := by
  simpa [Setting.act, mem_basisVectorStabilizer.1 hg] using V.mv_ρ_act hk g x 0

theorem res_tensor_rot (g) (x : ZMod p → k) (j) : (V.res B).tensor k g x j = x (j - ShapiroX.rt g) :=
  Eq.trans (congrArg _ ((D.act_Kω (B.le_Kω g.2) _).trans (add_sub_cancel _ _)).symm)
    (V.mv_ρ_act hk (ShapiroX.up B g) x _)

theorem readsX0 (h : B.Splits Q) (hB : B.IsAnticyclotomic₂) :
    Reads k (V.residualModelX h).T.D0 V.InvariantCoordinateMatrix (· = 0) (fun _ => True) fun _ => True := by
  refine ⟨fun _ _ => trivial, fun f _ => ⟨fun _ => f (), (FunctorComplex.D0_eq_zero _).2 fun g => ?_, fun _ _ => V.mvec_invariantCoordinateMatrix _ _⟩,
    fun x hx => ⟨fun e _ _ => by rw [V.mvec_invariantCoordinateMatrix, e]; rfl, fun e => funext fun j => ?_⟩⟩
  · rw [V.mulVec_thyX_d_eq_tensor_sub, sub_eq_zero]; exact funext (V.res_tensor_rot hk g _)
  · obtain ⟨s, -, hs⟩ := ShapiroX.exists_section hB.abelian
    have := (FunctorComplex.D0_eq_zero _).1 hx (s j)
    rw [V.mulVec_thyX_d_eq_tensor_sub, sub_eq_zero] at this
    rw [← this, V.res_tensor_rot hk, hs, sub_self]
    exact (V.mvec_invariantCoordinateMatrix x ()).symm.trans (e () trivial)

theorem readsX1 {n : ℕ} (lam) {B : D.Adm n} (h : B.L.Splits Q) (hB : B.L.IsAnticyclotomic₂) :
    Reads k (V.residualModelX h).T.D1 (V.CocycleCoordinateMatrix h) (fun x => ∃ y, mvec (V.residualModelX h).T.D0 y = x) (· ∈ B.L.sub ⊓ D.basisVectorStabilizer)
      ((D.frame n lam).IsH1 B) := by
  have hπ := V.res_tensor_rot (B := B.L) hk
  have coc (x : _ → k) (hx : mvec (V.residualModelX h).T.D1 x = 0) :
      IsContCocycle V.R ((V.res B.L).tensor k) (inertiaOff _ (pPlaces p)) ((V.residualModelX h).T.P.ev x) :=
    have e := mv_fromRows_eq_zero.1 hx
    (V.fixed h).lower ((V.residualModelX h).T.P.ev_mem e.1) subset_rfl fun i =>
      .inr (((V.residualModelX h).T.mv_S x i).symm.trans (congrFun e.2 i))
  refine ⟨fun x hx => ?_, fun f hf => ?_, fun x hx => ?_⟩
  · have c := coc x hx
    simp only [ShapiroX.isH1_iff, V.mvec_cocycleCoordinateMatrix_up]
    refine ⟨fun a ha b _ => by rw [c.mul, Pi.add_apply, hπ, ha, sub_zero], ?_, fun g hg => congrFun (c.unr g hg) 0⟩
    have := c.cont.isLocallyConstant (n := 1) fun r hr y => funext fun _ =>
      hk r (by rwa [pow_one, ringJacobson_eq_maximalIdeal] at hr) _
    exact (this.eventually_eq 1).mono fun g hg => congrFun (hg.trans c.one) 0
  · obtain ⟨c, hc, e⟩ := ShapiroX.exists_cocycle lam hπ hB.abelian hf
    have hτ (i) : c ((V.residualModelX h).T.τ i) = 0 :=
      hc.unr _ ⟨_, mt Place.smul_mem_pPlaces.1 i.1.1.notMem_pPlaces, (V.fixed h).τ_mem i⟩
    obtain ⟨x, hx, rfl⟩ := (V.residualModelX h).T.P.ev_surj (b := c)
      ⟨hc.anti (inertiaOff_anti Set.subset_union_left), fun i => ⟨0, (map_zero _).trans (hτ i).symm⟩⟩
    exact ⟨x, mv_fromRows_eq_zero.2 ⟨hx, funext fun i => by rw [FunctorComplex.mv_S, hτ, map_zero]; rfl⟩,
      ShapiroX.forall_mem.2 fun g hg => (V.mvec_cocycleCoordinateMatrix_up h x g).trans (e g hg)⟩
  · simp only [ShapiroX.forall_mem, V.mvec_cocycleCoordinateMatrix_up, (V.residualModelX h).T.D0_eq (mv_fromRows_eq_zero.1 hx).1, V.mulVec_thyX_d_eq_tensor_sub]
    exact ShapiroX.cobd_iff hπ hB.abelian (coc x hx)

theorem invariantCoordinateMatrix_natural {g : D.GK} (hg : g ∈ D.basisVectorStabilizer) (x : ZMod p → k) : mvec V.InvariantCoordinateMatrix (mvec (V.ρ g) x) = mvec V.InvariantCoordinateMatrix x :=
  funext fun _ => by rw [V.mvec_invariantCoordinateMatrix, V.mvec_invariantCoordinateMatrix, V.mv_ρ_zero hk hg]

theorem cocycleCoordinateMatrix_natural (h : B.Splits Q) (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') {g : D.GK} (hg : g ∈ D.basisVectorStabilizer) {x : _ → k}
    (hx : mvec (V.residualModelX h).T.D1 x = 0) {ω : D.GK} (hω : ω ∈ B'.sub ⊓ D.basisVectorStabilizer) :
    mvec (V.CocycleCoordinateMatrix h') (mvec (V.cocycleModelHom h h' hB hQ g).φ1 x) (g * ω * g⁻¹) = mvec (V.CocycleCoordinateMatrix h) x ω := by
  let a : B'.U.toSubgroup := ⟨g * ω * (g : 𝔾 p)⁻¹, B'.conj_mem _ (D.setting_le_conjugationFixedField g.2) _ hω.1⟩
  let b : B.U.toSubgroup := ⟨ω, hB hω.1⟩
  refine (V.mvec_cocycleCoordinateMatrix_up h' _ a).trans (Eq.trans ?_ (V.mvec_cocycleCoordinateMatrix_up h x b).symm)
  have e : (V.cocycleModelHom h h' hB hQ g).θ a = b := Subtype.ext (show (g : 𝔾 p)⁻¹ * (g * ω * (g : 𝔾 p)⁻¹) * g = ω by group)
  rw [FunctorComplex.Hom.ev_φ1 _ (mv_fromRows_eq_zero.1 hx).1, e]
  exact V.mv_ρ_zero hk hg _

end Small
end ArtinSoluble.R.ModelComparison₂
