import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.GaloisRepresentation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.ArcExistence.Frame
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.Companions₂.ParallelLocusPoints
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing MC
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP IsOrd V2)
open LocalAtP.CriticalPoints₂.Pn (LocalConditionAtAllEmbeddings v2_conj)
open Gal (up)
open Gal (toMat triangularAlgebraMul)

section
variable {n : ℕ} {R : Type} [CommRing R]

theorem wt_zero {i k : Fin (n + 1)} (l : k < i) : Gal.wt (0 : Fin n → R) i k = 0 := by
  unfold Gal.wt
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by have := Fin.lt_def.1 l; have := i.isLt; omega⟩) ?_
  rw [if_pos ⟨le_rfl, Fin.lt_def.1 l⟩]; rfl

theorem toMat_tri (y : Gal.Mat n R) : (toMat (0 : Fin n → R) y).BlockTriangular id := fun i k l => by
  rw [Gal.toMat_apply, wt_zero (show k < i from l), zero_mul]

theorem toMat_diag (y : Gal.Mat n R) (i) : toMat (0 : Fin n → R) y i i = y i i := by
  rw [Gal.toMat_apply, Gal.wt_of_le _ le_rfl, one_mul]

theorem toMat_of_tri {y : Gal.Mat n R} (h : ∀ i k, k < i → y i k = 0) : toMat (0 : Fin n → R) y = y := by
  ext i k
  rcases le_or_gt i k with l | l
  · rw [Gal.toMat_apply, Gal.wt_of_le _ l, one_mul]
  · rw [Gal.toMat_apply, h i k l, mul_zero]

theorem diag_mul {a b : Gal.Mat n R} (ha : a.BlockTriangular id) (hb : b.BlockTriangular id) (i) : (a * b) i i = a i i * b i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ ne
    rcases ne.lt_or_gt with l | l
    · rw [ha (show id j < id i from l), zero_mul]
    · rw [hb (show id i < id j from l), mul_zero]
  · simp

theorem unit_tri {F : Type} [Field F] {a : Gal.Mat n F} (ha : a.BlockTriangular id) (d : ∀ i, a i i ≠ 0) : IsUnit a := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular ha, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => d i
end

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))}
  (z : ParallelLocusPoint 𝔣 𝔫 𝔓) (h : z.IsGen) (u : D.B.PrimesAboveP D.K.K) {C : CompleteFieldOverPadicComplex p}

include h in
theorem main (q' : z.R →+* C) (hu : D.B.place u.emb ∈ D.V) (t0 : ∀ j, q' (z.sol.t j) = 0) (jd : ∀ v i, q' ((z.sol.j v).y i i) ≠ 0)
    (y : LocalAtP.Lo.TriangularComponentFamily D (2 * D.b) C) (tri : ∀ v : RankInduction₂.WildPrime D.K, Gal.up v.1 → ∀ g i k, k < i → y v g i k = 0)
    (hy : ∀ v g, (z.sol.c v g).y.map q' = LocalAtP.Lo.par y v g) (cont : ∀ v i k, Continuous fun g => y v g i k)
    (v2 : ∀ v : RankInduction₂.WildPrime D.K, Gal.up v.1 ∧ v ∈ RankInduction₂.DistinguishedWildPrimes D → LocalConditionAtAllEmbeddings (y v) (.last _) (D.h 0 - D.h (.last _)))
    (zc : ∀ a : ℤ_[p], q' (MC.const W z.R (algebraMap ℤ_[p] W a)) = algebraMap (PadicAlgCl p) (C : Type) (algebraMap ℤ_[p] _ a)) :
    IsOrd (cpt ((z.rep !An.inP u).map q') u) D.h ∧ V2 (cpt ((z.rep !An.inP u).map q') u) ⊤ (D.h 0 - D.h ⊤) := by
  set dual := !An.inP u with hd
  set v := wp u with hv
  set B := LocalAtP.base D v
  have ub : Gal.up B.1 := LocalAtP.Lo.up_base v
  let R : D.K.G → Gal.Mat (2 * D.b) C := fun g => (z.rep dual g).map q'
  have Rmul (a b) : R (a * b) = R a * R b := by simp [R, Matrix.map_mul]
  have Rone : R 1 = 1 := by simp [R]
  have t0' : q' ∘ z.sol.t = 0 := funext t0
  have Rval (g) : R g = toMat 0 ((cond dual (z.sol.x g⁻¹).yᵀ (z.sol.x g).y).map q') := by
    simp only [R, z.rep_apply h, Gal.map_toMat, t0']
  let Y : Gal.Dec v.1 → Gal.Mat (2 * D.b) C := fun g => y B (LocalAtP.Lo.pull v g)
  have Ytri (g) : (Y g).BlockTriangular id := fun i k l => tri B ub _ i k l
  obtain ⟨G, Gu, Gt, key⟩ : ∃ G : Gal.Mat (2 * D.b) C, IsUnit G ∧ G.BlockTriangular id ∧ ∀ g : Gal.Dec v.1, R g.1 * G = G * Y g := by
    have fr (g : Gal.Dec v.1) : triangularAlgebraMul z.sol.t (z.sol.x g.1).y (z.sol.j v).y = triangularAlgebraMul z.sol.t (z.sol.j v).y (z.sol.c v g).y := by
      have := (z.isPlain_sol h).frame v g
      simpa only [z.x_eq h, LocalAtP.Pl.mul, LocalAtP.dmul_zero_exp_eq_omul] using this
    cases hb : dual
    · have up : Gal.up v.1 := by rw [hv, show Gal.up (wp u).1 = _ from An.Find.up_eq u]; simpa [hd] using hb
      refine ⟨toMat 0 ((z.sol.j v).y.map q'), unit_tri (toMat_tri _) fun i => by rw [toMat_diag]; exact jd v i, toMat_tri _, fun g => ?_⟩
      have e := congrArg (fun M => toMat 0 (Matrix.map M q')) (fr g)
      simp only [Gal.map_orderMul, t0', Gal.toMat_orderMul, hy, LocalAtP.Lo.par, up, if_true] at e
      rw [toMat_of_tri fun i k l => Ytri g l] at e
      rw [Rval, hb]
      exact e
    · have up : ¬ Gal.up v.1 := by rw [hv, show Gal.up (wp u).1 = _ from An.Find.up_eq u]; simpa [hd] using hb
      let J := toMat (0 : Fin (2 * D.b) → C) ((z.sol.j v).y.map q')ᵀ
      have Ju : IsUnit J := unit_tri (toMat_tri _) fun i => by simp only [J]; rw [toMat_diag]; exact jd v i
      letI := Ju.invertible
      refine ⟨J⁻¹, Matrix.isUnit_nonsing_inv_iff.2 Ju, Matrix.blockTriangular_inv_of_blockTriangular (toMat_tri _), fun g => ?_⟩
      have e := congrArg (fun M : Gal.Mat (2 * D.b) z.R => toMat 0 (Matrix.map M q')ᵀ) (fr g⁻¹)
      simp only [Gal.map_orderMul, t0', Gal.orderMul_transpose, Gal.toMat_orderMul, hy, LocalAtP.Lo.par, up, if_false, inv_inv, Matrix.transpose_transpose, Bool.false_eq_true] at e
      rw [toMat_of_tri fun i k l => Ytri g l] at e
      have e' : J * R g.1 = Y g * J := by
        rw [Rval, hb]
        simpa [Matrix.transpose_map] using e
      calc R g.1 * J⁻¹ = J⁻¹ * (J * R g.1) * J⁻¹ := by rw [← mul_assoc, Matrix.inv_mul_of_invertible, one_mul]
        _ = J⁻¹ * Y g := by rw [e', mul_assoc, mul_assoc, Matrix.mul_inv_of_invertible, mul_one]
  let γ := R (mv u)⁻¹ * G
  let e : u.K.fixingSubgroup → Gal.Dec B.1 := fun s => LocalAtP.Lo.pull v (toDec u s)
  set V := cpt ((z.rep dual).map q') u with hV
  have conj (s) : V s * γ = γ * y B (e s) := by
    have val : (toDec u s).1 = mv u * D.B.loc D.K.K u.emb s * (mv u)⁻¹ := rfl
    have k := key (toDec u s)
    rw [val, Rmul, Rmul] at k
    change R (D.B.loc D.K.K u.emb s) * (R (mv u)⁻¹ * G) = R (mv u)⁻¹ * G * Y (toDec u s)
    rw [mul_assoc, mul_assoc] at k
    calc R (D.B.loc D.K.K u.emb s) * (R (mv u)⁻¹ * G)
        = R ((mv u)⁻¹ * mv u) * (R (D.B.loc D.K.K u.emb s) * (R (mv u)⁻¹ * G)) := by rw [inv_mul_cancel, Rone, one_mul]
      _ = _ := by rw [Rmul, mul_assoc, k, ← mul_assoc]
  have γt : γ.BlockTriangular id := by
    refine Matrix.BlockTriangular.mul ?_ Gt
    rw [Rval]; exact toMat_tri _
  have γu : IsUnit γ := ((Group.isUnit ((mv u)⁻¹)).map (⟨⟨R, Rone⟩, Rmul⟩ : D.K.G →* Gal.Mat (2 * D.b) C)).mul Gu
  have Vt (s) : (V s).BlockTriangular id := by
    change (R (D.B.loc D.K.K u.emb s)).BlockTriangular id
    rw [Rval]; exact toMat_tri _
  have γd (i) : γ i i ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 γu
    rw [Matrix.det_of_upperTriangular γt, isUnit_iff_ne_zero] at this
    exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
  have diag (s i) : V s i i = y B (e s) i i := by
    have := congrFun (congrFun (conj s) i) i
    rw [diag_mul (Vt s) γt, diag_mul γt (Ytri _), mul_comm (γ i i)] at this
    exact mul_right_cancel₀ (γd i) this
  constructor
  · refine ⟨?_, fun i k ne => ?_, fun s i k l => Vt s (show id k < id i from (anti (D := D)).lt_iff_gt.1 l), fun w d i => ?_⟩
    · have : (V : u.K.fixingSubgroup → Gal.Mat (2 * D.b) C) = fun s => γ * y B (e s) * γ⁻¹ := funext fun s => by
        letI := γu.invertible
        rw [← conj, mul_assoc, Matrix.mul_inv_of_invertible, mul_one]
      rw [this]
      exact (continuous_const.matrix_mul ((continuous_matrix (cont B)).comp (LocalAtP.Lo.pull_cont.comp (toDec u).continuous_toFun))).matrix_mul continuous_const
    · have := D.two_le_κ
      refine le_abs.2 (ne.lt_or_gt.imp ?_ ?_) <;> exact fun l => by have := D.h_gap l; omega
    · have hs : HasDeg (weilToGalois w).1 0 := (L.Blk.exists_weil_iff _ 0).1 ⟨w.1, rfl, d⟩
      change q' (cpt (z.rep dual) u (weilToGalois w) i i) = _
      rw [hd, z.diag_loc h q' t0, ← hd, (z.hasWeights_at_point h hu dual).eq i _ hs, z.scalars_eq]
      erw [zc]
      rw [LocalAtP.CriticalPoints₂.Pn.nrm_eq, d, zpow_zero, mul_one, ← map_zpow₀]
      exact congrArg _ ((congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[p] (PadicAlgCl p)).toMonoidHom) _ _)).trans (Units.val_zpow_eq_zpow_val ..))
  · have pl : D.B.place (u.emb * (D.K.mover (D.B.place u.emb))⁻¹ * LocalAtP.carry D v) = B.1.place := by
      rw [D.B.place_mul, D.B.place_mul, inv_inv, inv_smul_eq_iff, (LocalAtP.Lo.carry_spec v).2]
      exact D.K.mover_smul _
    have H := v2 B ⟨ub, (LocalAtP.Lo.base_mem_VV_iff v).2 (show v.1.place ∈ D.V from by
      change (D.K.prime _).place ∈ D.V
      rw [← D.K.mover_smul]; exact (D.isStable_V.smul_mem_iff (D.K_le_F (D.K.mover_mem _))).2 hu)⟩ _ _ e pl fun s => by
      simp only [e, LocalAtP.Lo.pull_val, toDec_val, D.B.dec_apply]; group
    exact v2_conj H 1 γu fun w' => ⟨w', by rw [mul_one, one_mul], conj _, diag _ _⟩

end ArtinAllFieldsProofs.ArcExistence.Frame
