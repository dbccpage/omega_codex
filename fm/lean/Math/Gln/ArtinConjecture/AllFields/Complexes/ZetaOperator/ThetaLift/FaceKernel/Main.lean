import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernel.CapHomotopies
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.HomotopyEquivalence
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open scoped ArtinAllFields.Cx.End
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)
variable {X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {H : Hyp n R X S}

theorem integ_kerL {π : Submodule R (GA K n → W)} {φ tr} (lev : IsLev p S) (T : IsColTr X S b tr) (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O)
    (mem : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π)) {μ : _ → R} (d : IsDist .univ μ) {I : Type} (o l g) (s : List I) (m) :
    integ μ (leviThetaKernel X S χ O (fun m => integ (radTr X S b tr (s.map (radFr X S b o l g m.1))) fun u => φ (X.cell b u m)) m) =
    aw (deg K * n) (fun t u => integ (X.cellTr n R S b (u.map g)) fun w => integ (R := R) (fun U => integ μ fun y => tr (t.map (colFr X b o l y)) {q | app b y q.1 ∈ U})
      (fun y a => ker X S χ O φ (a, y)) (X.cell b w.1 m)) s := by
  have k (s y) := integ_ker lev T o l g ch sm mem s y m
  refine (congrArg _ (funext fun y => (k s y).2.symm)).trans ?_
  simp only [aw]
  generalize s.take _ = t, s.drop _ = u
  replace k (y) := (k t y).1
  have sc : IsSch .univ fun (z : Mat K n n × Col n X b) a => ker X S χ O φ (a, app b z.1 z.2.1) := (ThetaLiftFace.isSch_ker sm mem lev.finite).precomp (closed_app n X b)
  generalize ker X S χ O φ = F at sc k
  have lc (U) := T.smooth (U := U) t (fun i y => colFr X b o l y i) fun i => (continuous_toPl_supportedOnPlaces.comp (continuous_id.matrix_mulVec continuous_const)).prodMk continuous_const
  have e (r y a) : (integ (tr r) fun q => F (a, app b y q.1)) = integ (tr r) (fun q a => F (a, app b y q.1)) a :=
    integ_map (T.dist _) (isSchwartz_slice_of_t2 sc y) (LinearMap.proj (φ := fun _ => W) a)
  simp only [e] at k ⊢
  have sy := isSchwartz_fibreIntegral (fun _ => (T.dist _).empty) lc sc
  refine (integ_comm d ((cell_co n R X b lev).dist _ trivial) (isSch_uncurry (sy.comp (fun f (w : CellCoordinates₂ n X S b) => f (X.cell b w.1 m)) rfl) k)).trans
    (congrArg _ (funext fun w => ?_))
  exact (integ_map d sy (LinearMap.proj (φ := fun _ => W) (X.cell b w.1 m))).trans
    (congrFun ((Bd.LatticeCount₂.fubini (fun _ => T.dist _) lc d sc).symm.trans (Bd.LatticeCount₂.integ_eq fun _ _ => rfl)) _)

theorem radFr_eqv (γ : par (endSub n K b)) (δ : GeneralLinearOver K n) (t a) (v : FVx n K) : radFr X S b (vertexOrigin b) (vertexLinearPart X b) (·.1.g) a (γ.1 • v.1, δ • v.2.1, t) =
    mvR X S b γ (radFr X S b (vertexOrigin b) (vertexLinearPart X b) (·.1.g) ((X.emb (lq n K b γ).1)⁻¹ * a * X.emb δ) v) := by
  have k (x y : GA K n) (τ : GA K 1) : a * ad true (y, τ) = ad true (x, τ) * (x⁻¹ * a * y) := Units.ext (by simp [val_ad, mul_assoc])
  simp only [radFr, mvR, vertexOrigin, vertexLinearPart, show (γ.1 • v.1).g = γ.1 * v.1.g from rfl, show (δ • v.2.1).g = δ * v.2.1.g from rfl, ret_mul, Prod.mk.injEq, and_true]
  refine ⟨origin_mul_eq_add_smul _ _, ?_⟩
  rw [map_mul (lq n K b), Prod.snd_mul, ← Prod.mk_mul_mk, map_mul (em X), map_mul (ad true), linearPartOnS, MonoidHom.comp_apply, ← map_mul (part S), ← mul_assoc, ← mul_assoc]
  simp only [MonoidHom.comp_apply, show ∀ m : LeviBlockGroup n K, em X m = (X.emb m.1, X.emb m.2) from fun _ => rfl, ← k]

theorem main (κ : X.KroneckerData R) (h : H.Ok χ) (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O) : ∃ tr, IsRadTr b tr ∧ Htpy R (-(deg K * (n + 2) * n : ℕ))
    (Sys.cap _ _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) ∘ facePushforward χ O b H (kernel κ _ _))
    (leviPushforward χ O H (kernel κ n n) ∘ trace X S O b tr _) := by
  have : NeZero n := ⟨h.pos⟩
  obtain ⟨tr, T, ex⟩ := exists_colTr (n := n) X S b ch κ h.lev
  obtain ⟨fr, eqv, rt⟩ := exists_rad h.lev T ch
  have v : ((face n X S O b).tot (base χ H)).Valid := (valid_big.piece (face_faceFib h.pos b)).tot valid_base
  have vl : ((lev n X S O).tot (base χ H)).Valid := valid_lev.tot valid_base
  have w := (h.shapiro b).1
  have u : (X.leviSys S H.π χ H.𝓘).Valid := End.valid_levi
  have hc := RankOneMeasure.kernel_cocycle (N₁ := n) (N₂ := n) X κ
  have E := EndMap.isCocycle h (cell_co n R X b h.lev)
  have L := ThetaLiftLevi.cocycleL sm h hc
  obtain ⟨k, co, h₁, hk⟩ := exists_faceKernelCap b h ch sm (RankOneMeasure.kernel_cocycle X κ)
    (fun s => by simp [colKer, fibrewiseCupProduct, (T.dist _).empty, integ_zero (hc.dist _ trivial).empty]) ex v w
  obtain ⟨C, h₃⟩ := Swap.cap_dbl (cocycle_frames (O := O) h ch T (fun a v => bif v.2 then fr v.1.1.g else radFr X S b (vertexOrigin b) (vertexLinearPart X b) (·.1.g) a v.1)
    (by rintro ⟨v, _ | _⟩ <;> simp only [cond_false, cond_true, radFr]; exacts [continuous_const.prodMk ((continuous_part S).comp (continuous_mul_const _)), continuous_const])
    (by rintro a ⟨v, _ | _⟩ <;> simp only [cond_false, cond_true, radFr]) (fun a a' e => by simp only [radFr, map_mul, e])
    (by rintro γ a v (_ | _) <;> simp only [cond_false, cond_true]; exacts [radFr_eqv b _ _ _ a v, eqv _ _])) v vl
  replace C := C false
  simp only [List.map_map, comp_def, cond_false, cond_true] at C h₃
  obtain ⟨B, e⟩ := L.1.comp C.1 v vl u
  have h₂ := cap_swap co E B v w u (.mul_left (by rw [mul_assoc, mul_comm _ n]; exact n.even_mul_succ_self.mul_left _) _) (by simp [h.pos]) rfl
    (funext fun v => Prod.ext (Vx.ext rfl (Set.image_comm fun _ => rfl)) rfl) (by simp only [dimX, deg]; ring) fun t l φ m => funext fun a => by
      rw [hk _ φ (v.sub_anti (List.ne_nil_of_length_pos (by rw [List.length_take]; omega)) (List.take_subset ..) m), cup, leviCap,
        integ_kerL b h.lev T ch sm (ThetaLiftFace.sub_cases m).1 (hc.dist _ trivial)]
      rw [mul_add_one, add_mul] at l
      unfold Side.endCap faceKernelCap colKer fibrewiseCupProduct
      simp only [Side.cellWt, RankOneMeasure.eps_eq_one X ch, Units.val_one, one_smul, aw, List.map_map]
      generalize deg K * n = g at l
      rw [show (t.drop (t.length - (2 * g + 1))).drop ((t.drop (t.length - (2 * g + 1))).length - (g + 1)) = t.drop (t.length - (g + 1)) by
          rw [List.drop_drop, List.length_drop]; congr 1; omega,
        show (t.take (t.length - g)).take ((t.take (t.length - g)).length - g) = t.take (t.length - 2 * g) by
          rw [List.take_take, List.length_take]; congr 1; omega,
        show (t.drop (t.length - (2 * g + 1))).take ((t.drop (t.length - (2 * g + 1))).length - g) =
            (t.take (t.length - g)).drop ((t.take (t.length - g)).length - (g + 1)) by
          rw [List.drop_take, List.length_take, List.length_drop]; exact congrArg₂ (fun i j => (t.drop i).take j) (by omega) (by omega)]
      rfl
  rw [← e] at h₂
  refine ⟨_, rt, ?_⟩
  unfold ZetaThetaLift.trace trCap
  simp only [List.map_map]
  refine ((h₁.left (E.isHom w u)).cast ?_).trans ((h₂.cast ?_).trans ((h₃.left (L.isHom vl u)).cast ?_)) <;>
    simp only [dimX, deg] <;> push_cast <;> ring

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
