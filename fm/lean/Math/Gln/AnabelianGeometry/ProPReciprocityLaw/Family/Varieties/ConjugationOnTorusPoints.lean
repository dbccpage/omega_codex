import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {σ : ℂ ≃+* ℂ}

namespace Points
open Forms.Prym (IsThetaFunction IsThetaEmbedding)
open Forms.Siegel hiding theta
open Forms.Siegel.ConjugateTorus hiding Carries exists_carries_add
open Motives.Adelic (toForms toForms_intCast)
open AnalyticThetaSeries.K hiding theta

def quarterTheta (Ω : Matrix (Fin g) (Fin g) ℂ) (c : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  letI b : V (Fin g) := (4⁻¹ : ℝ) • lat (characteristic c)
  ex (cx b.1 ⬝ᵥ (per Ω b + (8 : ℂ) • z)) * AnalyticThetaSeries.K.theta Ω ((4 : ℂ) • z + per Ω b)

theorem quarterTheta_period (h : Ω.IsSymm) (y : Fin g ⊕ Fin g → ℝ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c,
    quarterTheta Ω c (period Ω y) =
      κ * (e ((pairing (fun i => (c i : ℝ)) y : ℝ) / 2) * realTheta Ω fun i => 4 * y i + c i / 4) := by
  refine ⟨ex (-16 * (cx (characteristic y).1 ⬝ᵥ period Ω y)), ex_ne_zero₂ _, fun c => ?_⟩
  rw [show (fun i => 4 * y i + c i / 4) = (4 : ℝ) • y + (4⁻¹ : ℝ) • fun i => (c i : ℝ) by
    ext; simp [div_eq_inv_mul], realTheta_eq h, ← sym_characteristic, map_add, map_smul, map_smul,
    ← lat_characteristic, ← ex_eq, period_apply, quarterTheta, ThetaSeriesValue]
  generalize lat (characteristic c) = b
  generalize characteristic y = a
  simp only [← mul_assoc, ← ex_add₂, per_add₂, per_smul₂, Prod.fst_add, Prod.smul_fst,
    cx_add_vec, cx_smul₂, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, cx_dotProduct_per h b a]
  push_cast
  congr 2
  ring

theorem quarterTheta_add (h : IsPeriodMatrix Ω) (c l : Fin g ⊕ Fin g → ℤ) :
    ∃ t : ℂ, quarterTheta Ω (fun i => c i + 4 * l i) = t • quarterTheta Ω c := by
  refine ⟨e ((pairing c l : ℤ) / 8 + (splitForm l : ℤ) / 2),
    funext ((period_surjective (τ := Ω) h).forall.2 fun y => ?_)⟩
  obtain ⟨κ, -, H⟩ := quarterTheta_period h.1 y
  rw [Pi.smul_apply, H, H, show (fun i => 4 * y i + (c i + 4 * l i : ℤ) / 4) =
    (fun i => 4 * y i + c i / 4) + fun i => (l i : ℝ) by ext; simp; ring, realTheta_add_int,
    ← mul_smul_comm, smul_eq_mul, ← mul_assoc (e _), ← mul_assoc (e _), ← e_add, ← e_add]
  congr 3
  simp only [pairing, splitForm]
  push_cast
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quarterTheta_two_smul (c : Fin g ⊕ Fin g → ℤ) :
    quarterTheta Ω ((2 : ℤ) • c) = fun z => halfTheta Ω c ((2 : ℂ) • z) := by
  ext z
  simp only [quarterTheta, halfTheta, map_smul, ThetaTorsionValues.lat_smul, smul_smul]
  norm_num

theorem isThetaFunction_quarterTheta (h : IsPeriodMatrix Ω) (c : Fin g ⊕ Fin g → ℤ) :
    IsThetaFunction Ω 16 (quarterTheta Ω c) where
  differentiable := (differentiable_ex.comp (by simp only [dotProduct]; fun_prop)).mul
    ((differentiableOn_univ.1 (analyticOnNhd_theta_univ h).differentiableOn).comp (by fun_prop))
  automorphy z y := by
    have hb : (fun i => ((y (.inr i) : ℤ) : ℂ)) = -cx (lat (characteristic y)).1 := by
      ext
      simp [cx, lat, characteristic_apply]
    simp only [hb, ← per_lat, quarterTheta]
    generalize characteristic y = l
    generalize characteristic c = b
    have H := theta_add_per_lat h.1 ((4 : ℂ) • z + per Ω ((4⁻¹ : ℝ) • lat b)) ((4 : ℤ) • l)
    rw [ThetaTorsionValues.lat_smul, per_smul₂ _ (lat l), add_right_comm] at H
    push_cast at H
    rw [smul_add (4 : ℂ), H]
    simp only [← mul_assoc, ex_eq, ← e_add]
    congr 1
    refine Forms.Siegel.Theta.e_congr (b.1 ⬝ᵥ l.2 - b.2 ⬝ᵥ l.1) ?_
    simp only [per_smul₂, Prod.smul_fst, cx_smul₂, two_nsmul, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mulVec_smul, mulVec_neg, neg_dotProduct, dotProduct_neg,
      cx_dotProduct_per h.1 (lat b) (lat l), sym_lat_lat]
    push_cast
    ring

def holomorphicCoord (Ω : Matrix (Fin g) (Fin g) ℂ) (β : Quarter g) : (Fin g → ℂ) → ℂ :=
  quarterTheta Ω (toForms fun i => (β i : ℕ))

def position (Ω : Matrix (Fin g) (Fin g) ℂ) : (Fin (g + g) → ℝ) →+ Fin g → ℂ :=
  .mk' (fun x => period Ω ((4⁻¹ : ℝ) • toForms x)) fun x y => by
    rw [Profinite.toForms_add, smul_add, map_add]

theorem position_surjective_of_isPeriodMatrix (h : IsPeriodMatrix Ω) : Function.Surjective (position Ω) :=
  (period_surjective (τ := Ω) h).comp <| .comp (g := ((4⁻¹ : ℝ) • ·))
    (fun y => ⟨(4 : ℝ) • y, inv_smul_smul₀ four_ne_zero y⟩) Profinite.toForms_surjective

theorem position_point (N : ℕ) (m : Fin (g + g) → ℤ) :
    position Ω (Profinite.point N m) = torsion Ω N (toForms m) := by
  rw [torsion_eq]
  refine congrArg (period Ω) ?_
  ext (i | i) <;> simp [toForms, Profinite.point, div_div_eq_mul_div] <;> ring

theorem holomorphicCoord_position (h : IsPeriodMatrix Ω) (x : Fin (g + g) → ℝ) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ β, holomorphicCoord Ω β (position Ω x) = κ * coord Ω x β := by
  obtain ⟨κ, hκ, H⟩ := quarterTheta_period h.1 ((4⁻¹ : ℝ) • toForms x)
  refine ⟨κ, hκ, fun β => (H _).trans ?_⟩
  rw [coord, Motives.Adelic.theta_eq_realTheta, e, Profinite.riemannForm_eq_pairing]
  congr 3
  · simp only [pairing, toForms, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · ext (i | i) <;> simp [toForms, neg_div, add_comm]

theorem carries_position_iff (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') {x x'} :
    ConjugateTorus.Carries σ (holomorphicCoord Ω) (holomorphicCoord Ω') (position Ω x) (position Ω' x') ↔
      Carries σ Ω Ω' x x' := by
  obtain ⟨κ, hκ, H⟩ := holomorphicCoord_position h x
  obtain ⟨κ', hκ', H'⟩ := holomorphicCoord_position h' x'
  have := (map_ne_zero σ).2 hκ
  simp only [ConjugateTorus.Carries, Carries, H, H', funext_iff, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, map_mul]
  exact ⟨fun ⟨c, hc⟩ => ⟨c * κ' / σ κ, fun β => by field_simp; linear_combination hc β⟩,
    fun ⟨c, hc⟩ => ⟨σ κ * c / κ', fun β => by rw [hc]; field_simp⟩⟩

theorem exists_quarterTheta_eq (h : IsPeriodMatrix Ω) (c : Fin g ⊕ Fin g → ℤ) :
    ∃ (β : Quarter g) (t : ℂ), quarterTheta Ω c = t • holomorphicCoord Ω β := by
  obtain ⟨m, rfl⟩ := Profinite.toForms_surjective c
  have division (i) : ∃ (β : Fin 4) (l : ℤ), m i = (β : ℕ) + 4 * l :=
    ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by dsimp only; omega⟩
  choose β l H using division
  refine ⟨β, (quarterTheta_add h _ (toForms l)).imp fun t ht => .trans (congrArg _ ?_) ht⟩
  ext (i | i) <;> simp [toForms, H, add_comm]

theorem isThetaEmbedding (h : IsPeriodMatrix Ω) : IsThetaEmbedding Ω 16 (holomorphicCoord Ω) := by
  refine ⟨fun _ => isThetaFunction_quarterTheta h _, (position_surjective_of_isPeriodMatrix h).forall.2 fun x => ?_,
    (position_surjective_of_isPeriodMatrix h).forall₂.2 fun x y r H => ?_, fun z v r H => ?_⟩
  · obtain ⟨κ, hκ, H⟩ := holomorphicCoord_position h x
    exact (Function.ne_iff.1 (coord_ne_zero h x)).imp fun β hβ => H β ▸ mul_ne_zero hκ hβ
  · obtain ⟨m, hm⟩ := (coord_eq_smul_iff h x y).1 ((carries_position_iff (σ := 1) h h).1 ⟨r, H⟩)
    refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨toForms m, ?_⟩
    rw [← map_sub, show x - y = Profinite.point 1 m by ext; simp [Profinite.point, hm, mul_comm],
      position_point, torsion_apply, Nat.cast_one, inv_one, one_smul]
  · refine (isThetaEmbedding_halfTheta (τ := Ω) h (c := id) representative fun _ => rfl).immersive
      ((2 : ℂ) • z) v (r / 2) fun c => ?_
    obtain ⟨β, t, ht⟩ := exists_quarterTheta_eq h ((2 : ℤ) • c)
    rw [quarterTheta_two_smul] at ht
    have hd := congrArg (fderiv ℂ · z v) ht
    simp only [fderiv_comp_smul, fderiv_const_smul_field] at hd
    replace hd : 2 * fderiv ℂ (halfTheta Ω c) ((2 : ℂ) • z) v =
      t * fderiv ℂ (holomorphicCoord Ω β) z v := hd
    rw [id, congrFun ht z, Pi.smul_apply, smul_eq_mul]
    linear_combination (hd + t * H β) / 2

theorem exists_carries_add (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω')
    (x y : Fin (g + g) → ℝ) :
    ∃ x' y', Carries σ Ω Ω' x x' ∧ Carries σ Ω Ω' y y' ∧ Carries σ Ω Ω' (x + y) (x' + y') := by
  simp only [← carries_position_iff h h', map_add]
  refine (position_surjective_of_isPeriodMatrix h').exists₂.1 (ConjugateTorus.exists_carries_add (τ := Ω) (τ' := Ω') h h'
    (isThetaEmbedding h) (isThetaEmbedding h') (fun N hN => ?_) (position Ω x) (position Ω y))
  obtain ⟨u, hu⟩ := Profinite.exists_isMatrix h h' k
  obtain ⟨U, hU, -⟩ := hu.level N hN.ne'
  obtain ⟨U, rfl⟩ := Motives.Adelic.ofForms.surjective U
  refine ⟨(torsion Ω' N).comp U.mulVecLin.toAddMonoidHom, Profinite.toForms_surjective.forall.2 fun m => ?_⟩
  lift N to ℕ+ using hN
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, mulVecLin_apply,
    ← Motives.Adelic.toForms_mulVec, ← position_point, ← position_point, carries_position_iff h h',
    hu.carries_iff N.ne_zero (Galois.residue N), Motives.Adelic.map_eq_of_congr hU]
  exact ⟨_, rfl, Profinite.cast_mulVec ..⟩

end Points

theorem exists_carries (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω')
    (x : Fin (g + g) → ℝ) : ∃ x', Carries σ Ω Ω' x x' :=
  let ⟨x', _, hx, _⟩ := Points.exists_carries_add h h' k x 0
  ⟨x', hx⟩

theorem carries_add (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω')
    {x x' y y'} (hx : Carries σ Ω Ω' x x') (hy : Carries σ Ω Ω' y y') :
    Carries σ Ω Ω' (x + y) (x' + y') := by
  obtain ⟨x'', y'', hx', hy', c, hc⟩ := Points.exists_carries_add h h' k x y
  obtain ⟨m, hm⟩ := (coord_eq_smul_iff h' _ _).1 (Profinite.proportional_of_carries h hx' hx)
  obtain ⟨n, hn⟩ := (coord_eq_smul_iff h' _ _).1 (Profinite.proportional_of_carries h hy' hy)
  obtain ⟨d, hd⟩ := (coord_eq_smul_iff h' (x'' + y'') (x' + y')).2 ⟨m + n, fun i => by
    simp only [Pi.add_apply, Int.cast_add]
    linear_combination hm i + hn i⟩
  exact ⟨c * d, by rw [hc, hd, smul_smul]⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
