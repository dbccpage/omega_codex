import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.ReductionToFinitePlaces
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.NestedLattices
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.CommonBases
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.GraphNeighbourhood

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Chain FormsAsCovers.Graph FormsAsCovers.Tube Patch NumberField
open Matrix hiding vec
open FormsAsCovers.Graph.Horoball (move)
open Complex (I)
variable {n k : ℕ} {K : Complexify n k} {a b : Matrix (Fin n) (Fin n) ℝ}

theorem complexDet_eq_det_of_intertwines {M : Matrix (Fin k) (Fin k) ℂ} (h : ∀ v, K.e (a *ᵥ v) = M *ᵥ K.e v) : complexDet K a = M.det := by simp [complexDet, h]; rfl

theorem exists_complex (h : Commute a K.J) : ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ v, K.e (a *ᵥ v) = M *ᵥ K.e v := by
  let f := K.e.toLinearMap ∘ₗ a.mulVecLin ∘ₗ K.e.symm.toLinearMap
  have rot (w) : f (I • w) = I • f w := by
    obtain ⟨v, rfl⟩ := K.e.surjective w
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, ← K.e_J, K.e.symm_apply_apply, mulVecLin_apply, mulVec_mulVec, h.eq]
  refine ⟨LinearMap.toMatrix' ⟨f.toAddHom, fun z w => show f _ = z • f w from ?_⟩, fun v => by rw [LinearMap.toMatrix'_mulVec]; simp [f]⟩
  rw [← z.re_add_im]
  simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, rot]

theorem complexDet_mul (h : Commute a K.J) (l : Commute b K.J) : complexDet K (a * b) = complexDet K a * complexDet K b := by
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro (exists_complex h) (exists_complex l)
  rw [complexDet_eq_det_of_intertwines x, complexDet_eq_det_of_intertwines y, ← det_mul]
  exact complexDet_eq_det_of_intertwines fun v => by simp only [← mulVec_mulVec, x, y]

theorem complexDet_smul (r : ℝ) : complexDet K (r • a) = r ^ k * complexDet K a := by
  refine .trans (congrArg det ?_) ((det_smul _ (r : ℂ)).trans (by rw [Fintype.card_fin, complexDet]))
  ext; simp [smul_mulVec]

theorem det_eq_norm (h : Commute a K.J) : a.det = ‖complexDet K a‖ ^ 2 := by
  obtain ⟨M, e⟩ := exists_complex h
  have : (toLin' M).restrictScalars ℝ = K.e ∘ₗ toLin' a ∘ₗ K.e.symm := LinearMap.ext fun v => by simp [e]
  have := congrArg LinearMap.det this
  rwa [LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin', LinearMap.det_toLin',
    Algebra.norm_complex_apply, ← Complex.sq_norm, ← complexDet_eq_det_of_intertwines e, eq_comm] at this

theorem complexDet_eq_map_det_of_semilinear {R : Type} [CommRing R] {ψ : R →+* ℂ} (e : (Fin k → R) →+ Fin n → ℝ) (smul : ∀ r v, K.e (e (r • v)) = ψ r • K.e (e v))
    (onto : ∀ j, ∃ v, e v = Pi.single j 1) (comm : Commute a K.J) {M : Matrix (Fin k) (Fin k) R} (h : ∀ v, a *ᵥ e v = e (M *ᵥ v)) : complexDet K a = ψ M.det := by
  obtain ⟨A, hA⟩ := exists_complex comm
  let E : Matrix (Fin k) (Fin k) ℂ := of fun i j => K.e (e (Pi.single j 1)) i
  have hE (v) : K.e (e v) = E *ᵥ ψ ∘ v := by
    conv_lhs => rw [pi_eq_sum_univ' v]; simp only [map_sum, smul]
    ext; simp [E, mulVec, dotProduct, mul_comm]
  have unit : IsUnit E := mulVec_surjective_iff_isUnit.1 <| K.e.surjective.forall.2 fun v => by
    rw [pi_eq_sum_univ' v, map_sum]
    refine (LinearMap.range E.mulVecLin).sum_mem fun j _ => ?_
    obtain ⟨w, k⟩ := onto j
    rw [map_smul, ← k, hE]
    exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩
  have : A * E = E * M.map ψ := ext_of_mulVec_single fun j => by
    rw [← show ψ ∘ Pi.single j 1 = Pi.single j 1 by ext; simp [Pi.single_apply, apply_ite ψ], ← mulVec_mulVec, ← hE, ← hA, h, hE, ← mulVec_mulVec]
    exact congrArg _ (funext (ψ.map_mulVec _ _))
  rw [complexDet_eq_det_of_intertwines hA, ψ.map_det]
  exact ((isUnit_iff_isUnit_det _).1 unit).mul_left_cancel (by rw [mul_comm, ← det_mul, this, det_mul]; rfl)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {i : 𝓞 (Fld n)}

theorem complexDet_eq_det_of_toInt {K : Complexify n (frank n)} (rot : K.rot = GraphBandOrders.acting n i) {φ : GaussianInt ≃+* 𝓞 (Fld n)} (eφ : ∀ z, φ z = z.re • 1 + z.im • i)
    (comm : Commute a K.J) {M} (eq : a = (toInt (Tube.coords n).vec M).map Int.cast) : complexDet K a = φ.symm M.det := by
  let e := Horoball.int.comp (Tube.coords n).vec.toAddMonoidHom
  have h (M v) : (toInt (Tube.coords n).vec M).map Int.cast *ᵥ e v = e (M *ᵥ v) :=
    funext fun j => ((Int.castRingHom ℝ).map_mulVec _ ((Tube.coords n).vec v) j).symm.trans (by rw [toInt_mulVec]; rfl)
  refine complexDet_eq_map_det_of_semilinear (ψ := GaussianInt.toComplex.comp φ.symm.toRingHom) e (φ.surjective.forall.2 fun z v => ?_)
    (fun j => ⟨(Tube.coords n).vec.symm (Pi.single j 1), by simp [e]⟩) comm (eq ▸ h M)
  have J : K.e (e (i • v)) = I • K.e (e v) := by rw [← K.e_J, Complexify.J, rot, GraphBandOrders.acting, h, smul_mulVec, one_mulVec]
  rw [show (GaussianInt.toComplex.comp φ.symm.toRingHom) (φ z) = z.re + z.im * I by simp [GaussianInt.toComplex_def], eφ]
  simp only [add_smul, smul_assoc, one_smul, map_add, map_zsmul, J, mul_smul, Int.cast_smul_eq_zsmul]

variable (n) in
abbrev Bases := GL (Fin n) ℝ × GL (Fin (base n)) ℝ

variable (K) (K' : Complexify (base n) 1)

structure Shows (p : Pair n) (g : Bases n) : Prop where
  comm : Commute g.1.1 K.J
  comm' : Commute g.2.1 K'.J
  stays : Stays (move (view p.chain 1) g.1)
  stays' : Stays (move (view p.det 1) g.2)

noncomputable def ratio (g : Bases n) : ℂ := complexDet K g.1 ^ 4 / complexDet K' g.2 ^ 4

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
variable {K} in
theorem complexDet_ne_zero {g : GL (Fin n) ℝ} (h : Commute g.1 K.J) : complexDet K g ≠ 0 := by simpa [det_eq_norm h] using g.det_ne_zero

variable {K K'}

theorem view_join (c : Chain n) (g) : view c (reframe (join g 1)) = move (view c 1) g := by rw [← one_mul (reframe _), view_reframe]

theorem absDet_reframe_join (g) : 𝔸.absDet (reframe (join (n := n) g 1)) = |g.1.det| := by
  simp [reframe, Horoball.absDet_join, mul_right_comm _ |_|, (𝔸.absDet_pos _).ne']

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem norm_ratio {g : Bases n} (a : Commute g.1.1 K.J) (b : Commute g.2.1 K'.J) : ‖ratio K K' g‖ = (|g.1.1.det| / |g.2.1.det|) ^ 2 := by
  simp [ratio, det_eq_norm a, det_eq_norm b, div_pow, ← pow_mul]

variable [IsGauss (Fld n)] (hi : i * i = -1) (two : fdeg n = 2) {K : Complexify n (frank n)} (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i)
include hi two

omit [IsGauss (Fld n)] in
theorem join_mem {K : Complexify n k} (rot : K.rot = GraphBandOrders.acting n i) {g : GL (Fin n) ℝ} (h : Commute g.1 K.J) : reframe (join g 1) ∈ linearGL n := by
  refine Boundary.Leaf.reframe_mem hi two (rot ▸ Matrix.ext fun u v => Prod.ext ?_ ?_) <;> simp only [mul_apply, Prod.fst_sum, Prod.snd_sum]
  · exact congrFun₂ h.eq u v
  · exact congrFun₂ ((Commute.one_left (K.rot.map Int.cast)).map 𝔸.Zhat.subtype.mapMatrix).eq u v

include rot rot'

theorem Shows.ratio_eq {p : Pair n} {g h : Bases n} (a : Shows K K' p g) (b : Shows K K' p h) (le : |g.1.1.det| ≤ |h.1.1.det|) (lt : |g.2.1.det| < |h.2.1.det|)
    (near : ‖ratio K K' h‖ < 4 * ‖ratio K K' g‖) (near' : ‖ratio K K' g‖ < 4 * ‖ratio K K' h‖) : ratio K K' h = ratio K K' g := by
  have mem {g} := join_mem (g := g) hi two rot
  have mem' {g} := join_mem (n := base n) (g := g) hi two rot'
  have ne {g} (a : Shows K K' p g) : graph p.det (-Real.log |g.2.1.det|) ≠ 0 := by
    have s := (view_join p.det g.2).symm ▸ a.stays'
    rw [← absDet_reframe_join, ← position, graph_position p.det_fixed (mem' a.comm') s]
    exact s.duration_pos.ne'
  have pos := abs_pos.2 g.1.det_ne_zero
  have pos' := abs_pos.2 g.2.det_ne_zero
  obtain ⟨v, leg, -⟩ := (graph_cases p.det_fixed (ne a)).resolve_right fun k => ne b (k.2 _ (neg_lt_neg (Real.log_lt_log pos' lt)).ne)
  rw [norm_ratio a.comm a.comm', norm_ratio b.comm b.comm', show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow, sq_lt_sq₀ (by positivity) (by positivity)] at near near'
  obtain ⟨h, rfl⟩ := mul_left_surjective g h
  have c : Commute h.1.1 K.J := by simpa only [Prod.fst_mul, Units.val_mul, Units.inv_mul_cancel_left] using a.comm.units_inv_left.mul_left b.comm
  have c' : Commute h.2.1 K'.J := by simpa only [Prod.snd_mul, Units.val_mul, Units.inv_mul_cancel_left] using a.comm'.units_inv_left.mul_left b.comm'
  simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, det_mul, abs_mul, le_mul_iff_one_le_right pos, lt_mul_iff_one_lt_right pos'] at le lt near near'
  have := abs_pos.2 h.2.det_ne_zero
  obtain ⟨M, M', e, e', u, same⟩ := same_determinant p (leg.trans_eq (Pair.zFin_det (n := n) v p)) (h := ⟨_, mem a.comm⟩) (h' := ⟨_, mem' a.comm'⟩)
    (by simpa only [view_join] using a.stays) (by simpa only [view_join] using a.stays') (mem c) (mem' c') (by simpa only [view_join, Horoball.move_move] using! b.stays)
    (by simpa only [view_join, Horoball.move_move] using! b.stays') le lt.le (by field_simp at near; linarith) (by field_simp at near'; linarith)
  obtain ⟨φ, eφ⟩ := Pole.exists_gaussian hi two
  have eq : complexDet K' h.2 ^ 4 = complexDet K h.1 ^ 4 := by
    rw [complexDet_eq_det_of_toInt rot eφ c e, show complexDet K' h.2 = φ.symm (M.det * u) from same ▸ complexDet_eq_det_of_toInt (n := base n) (K := K') rot' eφ c' e', ← map_pow, map_mul, mul_pow,
      Pole.pow_four (u.isUnit.map φ.symm), mul_one, map_pow]
  simp only [ratio, Prod.fst_mul, Prod.snd_mul, Units.val_mul, complexDet_mul a.comm c, complexDet_mul a.comm' c', mul_pow, eq]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (complexDet_ne_zero c))

end FormsAsCovers.Infinity.Phase
