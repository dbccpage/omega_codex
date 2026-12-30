import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.TensorsAndAdjoint
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.StandardForm

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace V
variable {g k : ℕ}

theorem clr {ι : Type} [Fintype ι] (w : ι → ℚ) : ∃ (N : ℕ) (e : ι → ℤ), N ≠ 0 ∧ ∀ s, (e s : ℚ) = N * w s := by
  let A : Matrix Unit ι ℚ := of fun _ => w
  refine ⟨A.den, A.num (), A.den_ne_zero, fun s => ?_⟩
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den () s)

theorem descend {ι : Type} {G : Set (ι → ℚ)} {w : ι → ℚ}
    (h : (fun s => (w s : ℂ)) ∈ Submodule.span ℂ ((fun v s => ((v s : ℚ) : ℂ)) '' G)) : w ∈ Submodule.span ℚ G := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have key : ∀ v ∈ Submodule.span ℂ ((fun v s => ((v s : ℚ) : ℂ)) '' G), ∀ c : ℂ, (fun s => r (c * v s)) ∈ Submodule.span ℚ G := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, rfl⟩ := hv
      intro c
      convert Submodule.smul_mem _ (r c) (Submodule.subset_span hu) using 2 with s
      rw [mul_comm, ← Rat.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    | zero => intro c; simp only [Pi.zero_apply, mul_zero, map_zero]; exact zero_mem _
    | add x y _ _ a b => intro c; simp only [Pi.add_apply, mul_add, map_add]; exact add_mem (a c) (b c)
    | smul a x _ b => intro c; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]; exact b _
  convert key _ h 1 using 2 with s
  rw [one_mul]
  exact (LinearMap.congr_fun hr (w s)).symm

theorem tensorProdAction_mul {n r : ℕ} {S : Type} [CommRing S] (A B : Fin r → Mat S n) (v : (Fin r → Fin n) → S) :
    slotwiseTensorAction (fun s => A s * B s) v = slotwiseTensorAction A (slotwiseTensorAction B v) := by
  funext x
  simp only [slotwiseTensorAction, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul,
    Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm
theorem tensorProdAction_one {n r : ℕ} {S : Type} [CommRing S] (v : (Fin r → Fin n) → S) : slotwiseTensorAction (fun _ => 1) v = v := by
  simpa using Z.tensorPower_smul_one 1 v
theorem tensorProdAction_map {n r : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (A : Mat S n) (v : (Fin r → Fin n) → S) :
    (fun s => f (slotwiseTensorAction (fun _ => A) v s)) = slotwiseTensorAction (fun _ => A.map f) fun s => f (v s) := by
  funext s
  simp only [slotwiseTensorAction, map_sum, map_mul, map_prod, map_apply]

theorem gauss_pow (m : ℕ) : ∃ u v : ℤ, (3 + 4 * I) ^ (m + 1) = 3 + 4 * I + 5 * (u + v * I) := by
  induction m with
  | zero => exact ⟨0, 0, by simp⟩
  | succ m ih =>
    obtain ⟨u, v, e⟩ := ih
    refine ⟨-2 + 3 * u - 4 * v, 4 + 4 * u + 3 * v, ?_⟩
    rw [pow_succ, e]
    push_cast
    linear_combination (16 + 20 * v) * I_mul_I
theorem gauss_inj {a b : ℕ} (h : ((3 + 4 * I) / 5) ^ a = ((3 + 4 * I) / 5) ^ b) : a = b := by
  wlog l : a < b generalizing a b
  · exact (Nat.eq_or_lt_of_not_lt l).elim id fun l => (this h.symm l).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have z : (3 + 4 * I) / 5 ≠ 0 := div_ne_zero (fun e => by simpa using congrArg re e) (by norm_num)
  obtain ⟨u, v, e⟩ := gauss_pow m
  rw [add_assoc, pow_add, eq_comm, mul_eq_left₀ (pow_ne_zero _ z), div_pow, div_eq_one_iff_eq (by simp), e] at h
  have i := congrArg im h
  rw [show (5 : ℂ) ^ (m + 1) = ((5 ^ (m + 1) : ℝ) : ℂ) by simp, ofReal_im] at i
  have : ((4 + 5 * v : ℤ) : ℝ) = 0 := by simpa using i
  have : 4 + 5 * v = 0 := by exact_mod_cast this
  omega

def sg (b : Bool) : ℂ := if b then -I else I
theorem balance (ε : Fin (2 * k) → Bool) (h : ∏ s, (3 - 4 * sg (ε s)) / 5 = 1) :
    ∃ π : Fin k × Bool ≃ Fin (2 * k), ∀ t b, ε (π (t, b)) = b := by
  have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun s => ε s = true
  have e : ∀ s, (3 - 4 * sg (ε s)) / 5 = if ε s = true then (3 + 4 * I) / 5 else ((3 + 4 * I) / 5)⁻¹ := fun s => by
    cases ε s
    · exact eq_inv_of_mul_eq_one_left (by simp only [sg, Bool.false_eq_true, if_false]; linear_combination (-16 / 25) * I_mul_I)
    · simp [sg]
  simp only [e, Finset.prod_ite, Finset.prod_const, inv_pow] at h
  have d := gauss_inj (eq_of_mul_inv_eq_one h)
  rw [Finset.card_univ, Fintype.card_fin] at c
  simp only [Bool.not_eq_true] at c d
  have f : ∀ b, Nonempty (Fin k ≃ {s // ε s = b}) := fun b => ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype]; cases b <;> omega)⟩
  exact ⟨(Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight fun b => (f b).some).trans
    (Equiv.sigmaFiberEquiv ε))), fun t b => ((f b).some t).2⟩

def pj (J : Mx g ℂ) (b : Bool) : Mx g ℂ := (2⁻¹ : ℂ) • (1 + sg b • J)
theorem projector_mul_rational_rotation {J : Mx g ℂ} (h : J * J = -1) (b) :
    pj J b * ((3 / 5 : ℂ) • (1 : Mx g ℂ) + (4 / 5 : ℂ) • J) = ((3 - 4 * sg b) / 5) • pj J b := by
  have s : sg b * sg b = -1 := by cases b <;> simp [sg]
  simp only [pj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination (2 / 5 * J i j) * s
theorem eq_sum_tensorPower_projection (J : Mx g ℂ) (v : TensorCoordinates₂ g k ℂ) : v = ∑ ε : Fin (2 * k) → Bool, slotwiseTensorAction (fun s => pj J (ε s)) v := by
  have : ∀ i j, (1 : Mx g ℂ) i j = ∑ b, pj J b i j := fun i j => by simp [pj, sg]; ring
  conv_lhs => rw [← tensorProdAction_one v]
  funext x
  simp only [slotwiseTensorAction, this, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

theorem wt_span {J : Mx g ℚ} (h : J * J = -1) {w : TensorCoordinates₂ g k ℚ} (hw : W0 J w) {H : Mx g ℤ → Prop}
    (hH : ∀ B : Mx g ℚ, J * B * Jᵀ = B → ∃ (c : ℂ) (φ : Mx g ℤ), H φ ∧ ∀ i j, (B i j : ℂ) = c * bil φ i j) :
    w ∈ Submodule.span ℚ {w : TensorCoordinates₂ g k ℚ | ∃ (π : Fin k × Bool ≃ Fin (2 * k)) (φ : Fin k → Mx g ℤ), (∀ t, H (φ t)) ∧
      w = fun s => ∏ t, (bil (φ t) (s (π (t, false))) (s (π (t, true))) : ℚ)} := by
  let C : Mx g ℂ := J.map (Rat.castHom ℂ)
  have hC : C * C = -1 := by rw [← Matrix.map_mul, h, Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _)]
  have jj : ∀ a, J *ᵥ J *ᵥ a = -a := fun a => by rw [mulVec_mulVec, h, neg_mulVec, one_mulVec]
  have pr : ∀ u v, ∃ (c : Bool → ℂ) (φ : Bool → Mx g ℤ), (∀ b, H (φ b)) ∧
      ∀ i j, pj C true j v * pj C false i u = ∑ b, c b * bil (φ b) i j := fun u v => by
    obtain ⟨c, φ, a, e⟩ := hH (vecMulVec (Pi.single u 1) (Pi.single v 1) + vecMulVec (J *ᵥ Pi.single u 1) (J *ᵥ Pi.single v 1)) (by
      simp only [Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, jj, neg_vecMulVec, vecMulVec_neg,
        Matrix.neg_mul, neg_neg, add_comm])
    obtain ⟨c', φ', a', e'⟩ := hH (vecMulVec (J *ᵥ Pi.single u 1) (Pi.single v 1) - vecMulVec (Pi.single u 1) (J *ᵥ Pi.single v 1)) (by
      simp only [Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, jj, neg_vecMulVec, vecMulVec_neg,
        Matrix.neg_mul, neg_sub_neg])
    refine ⟨fun b => if b then c / 4 else I * c' / 4, fun b => if b then φ else φ', fun b => by cases b <;> assumption, fun i j => ?_⟩
    have o : ∀ i u : Fin (g + g), (((Pi.single u 1 : _ → ℚ) i : ℚ) : ℂ) = (1 : Mx g ℂ) i u := fun i u => by
      simp [Pi.single_apply, one_apply, apply_ite]
    have e1 := e i j
    have e2 := e' i j
    simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, mulVec_single_one, col_apply, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, o] at e1 e2
    simp only [pj, sg, C, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_apply, Rat.coe_castHom]
    linear_combination e1 / 4 + I * e2 / 4 - (J i u * J j v / 4 : ℂ) * I_mul_I
  choose c φ a e using pr
  apply descend
  have T := tensorProdAction_map (Rat.castHom ℂ) ((3 / 5 : ℚ) • (1 : Mx g ℚ) + (4 / 5 : ℚ) • J) w
  rw [hw _ _ (by norm_num), show Matrix.map _ _ = (3 / 5 : ℂ) • (1 : Mx g ℂ) + (4 / 5 : ℂ) • C by
    ext i j; simp [C, one_apply, apply_ite]] at T
  simp only [Rat.coe_castHom] at T
  rw [eq_sum_tensorPower_projection C fun s => (w s : ℂ)]
  refine sum_mem fun ε _ => ?_
  have U : slotwiseTensorAction (fun s => pj C (ε s)) (fun s => (w s : ℂ)) =
      (∏ s, (3 - 4 * sg (ε s)) / 5) • slotwiseTensorAction (fun s => pj C (ε s)) fun s => (w s : ℂ) := by
    conv_lhs => rw [T, ← tensorProdAction_mul]
    funext x
    simp only [projector_mul_rational_rotation hC, slotwiseTensorAction, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Pi.smul_apply, Finset.mul_sum, mul_assoc]
  by_cases b : ∏ s, (3 - 4 * sg (ε s)) / 5 = 1
  · obtain ⟨π, hπ⟩ := balance ε b
    have : slotwiseTensorAction (fun s => pj C (ε s)) (fun s => (w s : ℂ)) = ∑ y : Fin (2 * k) → Fin (g + g), ∑ f : Fin k → Bool,
        ((w y : ℂ) * ∏ t, c (y (π (t, false))) (y (π (t, true))) (f t)) • fun s => ((∏ t, (bil (φ (y (π (t, false))) (y (π (t, true))) (f t))
          (s (π (t, false))) (s (π (t, true))) : ℚ) : ℚ) : ℂ) := by
      funext x
      rw [slotwiseTensorAction, Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← π.prod_comp, Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, hπ, e, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_apply, Finset.sum_mul,
        Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul, Rat.cast_prod, Rat.cast_intCast]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact sum_mem fun y _ => sum_mem fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨π, _, fun t => a _ _ _, rfl⟩, rfl⟩)
  · have : slotwiseTensorAction (fun s => pj C (ε s)) (fun s => (w s : ℂ)) = 0 :=
      (smul_eq_zero_iff_right (sub_ne_zero.2 b)).1 ((sub_smul _ _ _).trans (by rw [← U, one_smul, sub_self]))
    rw [this]
    exact zero_mem _

theorem rows_of {O : Mx g ℂ} (h : AH.Leg O) {M : Matrix (Fin g) (Fin (g + g)) ℂ} (e : M * StandardAlternatingMatrix₂ ℂ g * (AH.top O)ᵀ = 0) :
    ∃ A : Mat ℂ g, M = A * AH.top O := by
  obtain ⟨X, rfl⟩ : ∃ X, M = X * O := ⟨M * O⁻¹, (nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.isUnit)).symm⟩
  have z : ∀ i m, X i (Fin.natAdd g m) = 0 := fun i m => by
    have a : (X * O * StandardAlternatingMatrix₂ ℂ g * Oᵀ) i (Fin.castAdd g m) = 0 := congrFun (congrFun e i) m
    rw [Matrix.mul_assoc X, Matrix.mul_assoc X, (Z.mul_adj AH.two_mul_pi_mul_I_ne_zero₂ h).2.2, Matrix.mul_smul, Matrix.smul_apply, mul_symplecticMatrix_castAdd,
      smul_eq_zero_iff_right AH.two_mul_pi_mul_I_ne_zero₂] at a
    exact neg_eq_zero.1 a
  refine ⟨X.submatrix id (Fin.castAdd g), ?_⟩
  ext i j
  simp only [mul_apply, Fin.sum_univ_add, z, zero_mul, Finset.sum_const_zero, add_zero]
  rfl
end V
open V

theorem lefRow : LefRow := by
  intro K₀ n g Φ Y c l _ hS hF k z δ w hδ hP hz hw
  have u := (isUnit_iff_isUnit_det _).1 hδ.isUnit
  have jj : δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ * (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ) = -1 := by
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u]
    rw [← Matrix.mul_assoc (StandardAlternatingMatrix₂ ℚ g), symplecticForm_mul_self, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, nonsing_inv_mul _ u]
  obtain ⟨N, e, N0, he⟩ := clr w
  refine ⟨N, e, N0, ?_, he⟩
  rw [Lef, funext he]
  refine Submodule.smul_mem _ (N : ℚ) (wt_span jj hw fun B hB => ?_)
  obtain ⟨M, f, M0, hf⟩ := clr fun s : _ × _ => (-(Bᵀ * StandardAlternatingMatrix₂ ℚ g)) s.1 s.2
  let φ : Mx g ℤ := of fun i j => f (i, j)
  let B' : Mx g ℂ := B.map (Rat.castHom ℂ)
  have a : φ.map ((↑) : ℤ → ℂ) = (M : ℂ) • -(B'ᵀ * StandardAlternatingMatrix₂ ℂ g) := by
    rw [← symplecticForm_map (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul]
    ext i j
    simpa [φ] using congrArg ((↑) : ℚ → ℂ) (hf (i, j))
  have b : φ.map ((↑) : ℤ → ℂ) * StandardAlternatingMatrix₂ ℂ g = (M : ℂ) • B'ᵀ := by
    rw [a, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, symplecticForm_mul_self, Matrix.mul_neg, neg_neg, Matrix.mul_one]
  have d : Φ.P z * B' * (Φ.P z)ᵀ = 0 := by
    have t := congrArg (fun X : Mx g ℚ => Φ.P z * X.map (Rat.castHom ℂ) * (Φ.P z)ᵀ) hB
    have hP' : Φ.P z * (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ).map (Rat.castHom ℂ) = I • Φ.P z := hP
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP', Matrix.mul_assoc _ _ (Φ.P z)ᵀ,
      ← transpose_mul, hP', transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I_mul_I, neg_one_smul] at t
    ext i j
    exact neg_eq_self.1 (congrFun (congrFun t i) j)
  refine ⟨(M : ℂ)⁻¹, φ, ?_, fun i j => ?_⟩
  · have := rows_of ((preRow K₀ n g Φ Y c l hS hF).1.dom.2.2 z hz).2 (M := Φ.P z * φ.map ((↑) : ℤ → ℂ)) (by
      rw [Z.top_per, Matrix.mul_assoc (Φ.P z), b, Matrix.mul_smul, Matrix.smul_mul]
      refine smul_eq_zero_of_right _ ?_
      simpa only [transpose_mul, transpose_transpose, transpose_zero, Matrix.mul_assoc] using congrArg transpose d)
    rwa [Z.top_per] at this
  · have := congrFun (congrFun b j) i
    rw [← symplecticForm_map (Int.castRingHom ℂ)] at this
    rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 M0)]
    simpa [bil, mul_apply, B'] using this.symm

end MumfordTateTateForms.LG.LevelRing
