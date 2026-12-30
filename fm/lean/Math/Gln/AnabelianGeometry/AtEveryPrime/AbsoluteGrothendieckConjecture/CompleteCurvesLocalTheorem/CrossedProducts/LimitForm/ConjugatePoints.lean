import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ConjugatePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.UltrafilterLimits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.DetectingSubgroup


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {X X1 : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} {M1 : L0.ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
variable (hT : TransportPreservesMultiplicityAtEveryPrime p)
include hT

theorem crossedTowerClassLimits_map_iff_atEveryPrime (x : z.G.CC) : z1.Cl (t.map x) ↔ z.Cl x := by
  unfold PtAtEveryPrime.Cl
  rw [(hT X X1 M M1 z z1 t x).1]

theorem eta_map_eq_matrix_mul_atEveryPrime {x : z.G.CC} (hx : z.Cl x) : z1.G.io (chi p t.y.σ) • Matrix.of (z1.eta (t.map x)) =
    transportLatticeMatrix₂AtEveryPrime t * (Matrix.of (z.eta x)).map t.γ * (transportFormMatrixAtEveryPrime t)ᵀ := by
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, (hT X X1 M M1 z z1 t x).2 hx, Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rfl

theorem classMatrix_map_eq_conj_transpose_atEveryPrime {x : z.G.CC} (hx : z.Cl x) :
    Matrix.of (z1.E (t.map x)) = transportFormMatrixAtEveryPrime t * (Matrix.of (z.E x)).map t.γ * (transportFormMatrixAtEveryPrime t)ᵀ := by
  ext j l
  apply mul_left_cancel₀ (io_chi_ne_zero₂_atEveryPrime t)
  have h1 : ∀ i, z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
      ∑ k, (transportLatticeMatrix₂AtEveryPrime t *ᵥ fun i => t.γ (z.eta x i k)) i * transportFormMatrixAtEveryPrime t l k := fun i =>
    congrFun (congrFun (eta_map_eq_matrix_mul_atEveryPrime t hT hx) i) l
  have h2 : z1.G.io (chi p t.y.σ) * z1.E (t.map x) j l =
      ∑ k, z1.G.frm (z1.c j) (transportLatticeMatrix₂AtEveryPrime t *ᵥ fun i => t.γ (z.eta x i k)) * transportFormMatrixAtEveryPrime t l k := by
    simp only [PtAtEveryPrime.E, GF.frm, Finset.mul_sum, Finset.sum_mul, mul_left_comm (z1.G.io (chi p t.y.σ)), h1, mul_assoc]
    exact Finset.sum_comm
  rw [Matrix.of_apply, h2, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [form_transportLatticeMatrix_mulVec_atEveryPrime, mul_assoc]; rfl

theorem at_map_mulVec_iff_atEveryPrime {x : z.G.CC} (hx : z.Cl x) (y : Fin (M.d + 1) → z.G.CC) :
    z1.BlockHasPointAt (t.map x) (transportFormMatrixAtEveryPrime t *ᵥ fun j => t.γ (y j)) ↔ z.BlockHasPointAt x y := by
  have hE := classMatrix_map_eq_conj_transpose_atEveryPrime t hT hx
  refine and_congr (not_congr ⟨fun h => eq_zero_of_transport_mul_eq_zero_atEveryPrime t (Matrix.of (z.eta x)) ?_, fun h => ?_⟩) ⟨fun h k => ?_, fun h l => ?_⟩
  · rw [← eta_map_eq_matrix_mul_atEveryPrime t hT hx, h]
    exact smul_zero _
  · have := eta_map_eq_matrix_mul_atEveryPrime t hT hx
    rw [h, show (Matrix.of (0 : Fin M.h → Fin (M.d + 1) → z.G.CC)).map t.γ = 0 from Matrix.map_zero _ (map_zero _),
      Matrix.mul_zero, Matrix.zero_mul] at this
    exact (smul_eq_zero.1 this).resolve_left (io_chi_ne_zero₂_atEveryPrime t)
  · obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix_atEveryPrime t
    choose la hla using h
    have e1 : Matrix.of (z1.E (t.map x)) = vecMulVec (transportFormMatrixAtEveryPrime t *ᵥ fun j => t.γ (y j)) la :=
      Matrix.ext fun j l => (hla l j).trans (mul_comm _ _)
    have e2 := congrArg (fun m => N' * m * N'ᵀ) (hE.symm.trans e1)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at e2
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.vecMulVec_mul] at e2
    refine ⟨t.γ.symm ((la ᵥ* N'ᵀ) k), fun j => t.γ.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, mul_comm]
    exact congrFun (congrFun e2 j) k
  · choose la hla using h
    have e1 : (Matrix.of (z.E x)).map t.γ = vecMulVec (fun j => t.γ (y j)) fun k => t.γ (la k) :=
      Matrix.ext fun j l => by rw [Matrix.map_apply, Matrix.of_apply, hla, map_mul, mul_comm]; rfl
    rw [e1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at hE
    exact ⟨_, fun j => (congrFun (congrFun hE j) l).trans (mul_comm _ _)⟩

theorem visible_mulVec_of_visible_atEveryPrime {y : Fin (M.d + 1) → z.G.CC} (hy : z.IsVisiblePoint₂ y) : z1.IsVisiblePoint₂ (transportFormMatrixAtEveryPrime t *ᵥ fun j => t.γ (y j)) := by
  classical
  obtain ⟨h0, XX, hX, hne⟩ := hy
  refine ⟨fun h => h0 ?_, XX.image t.map, ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun x hx => ?_⟩, fun h => hne ?_⟩
  · obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix_atEveryPrime t
    have := congrArg (N' *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact funext fun j => (map_eq_zero t.γ).1 (congrFun this j)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact (crossedTowerClassLimits_map_iff_atEveryPrime t hT u).2 (hX.1 u hu)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hx'
    rw [hX.2.1 u hu u' hu' ((eqv_transport_map_iff₂_atEveryPrime t _ _).1 e)]
  · obtain ⟨u, rfl⟩ := transport_map_surjective₂_atEveryPrime t x
    obtain ⟨u0, h1, h2⟩ := hX.2.2 u ((crossedTowerClassLimits_map_iff_atEveryPrime t hT u).1 hx)
    exact ⟨_, Finset.mem_image_of_mem _ h1, (eqv_transport_map_iff₂_atEveryPrime t _ _).2 h2⟩
  · refine eq_zero_of_transport_mul_eq_zero_atEveryPrime t (Matrix.of (z.etaAt XX y)) (Matrix.ext fun i l => ?_)
    have h1 := congrArg (z1.G.io (chi p t.y.σ) * ·) (congrFun (congrFun h i) l)
    simp only [Pi.zero_apply, mul_zero, PtAtEveryPrime.etaAt, Finset.sum_filter] at h1
    rw [Finset.sum_image fun a _ b _ e => transport_map_injective₂_atEveryPrime t e, Finset.mul_sum] at h1
    have h2 : (Matrix.of (z.etaAt XX y)).map t.γ =
        ∑ x ∈ XX, (if z.BlockHasPointAt x y then (z.m x : z1.G.CC) else 0) • (Matrix.of (z.eta x)).map t.γ := by
      ext i k
      simp only [Matrix.map_apply, Matrix.of_apply, PtAtEveryPrime.etaAt, Finset.sum_filter, map_sum, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.zero_apply]
    refine (Finset.sum_congr rfl fun x hx => ?_).trans h1
    rw [Matrix.mul_smul, Matrix.smul_mul, ← eta_map_eq_matrix_mul_atEveryPrime t hT (hX.1 x hx), (hT X X1 M M1 z z1 t x).1]
    by_cases hc : z.BlockHasPointAt x y
    · rw [if_pos hc, if_pos ((at_map_mulVec_iff_atEveryPrime t hT (hX.1 x hx) y).2 hc)]
      simp [mul_left_comm]
    · rw [if_neg hc, if_neg (mt (at_map_mulVec_iff_atEveryPrime t hT (hX.1 x hx) y).1 hc)]
      simp

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : ApAtEveryPrime A)

theorem levelMatrix_preserves_exponent_blocks₃_atEveryPrime (t : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) : ∀ (l : ℕ) (i j : Φ.J l), Φ.N l e i j ≠ 0 → Φ.e t l i = Φ.e t l j
  | 0, i, j, _ => (Φ.e0 t i).trans (Φ.e0 t j).symm
  | l + 1, i, j, h => by
    by_cases hi : i ∈ Set.range (Φ.s l).ι <;> by_cases hj : j ∈ Set.range (Φ.s l).ι
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [levelMatrix_succ_block_eq_atEveryPrime _ l he] at h
      rw [Φ.eι, Φ.eι, levelMatrix_preserves_exponent_blocks₃_atEveryPrime t he l i j h]
    · exact absurd (Φ.N_blk l e he i j (iff_of_true hi hj)) h
    · exact absurd (Φ.N_blk l e he i j (iff_of_false hi (not_not.2 hj))) h
    · exact Φ.same t l i j hi hj

theorem lattice_condition_levelMatrix_atEveryPrime (t l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (y : SymAtEveryPrime (Φ.M l) (Φ.M l)) (h1 : y.σ = glAtEveryPrime e)
    (h2 : ∀ v ∈ Φ.V l, y.φ v = cjAtEveryPrime e v) : y.Lat (Φ.zt t l) (Φ.zt t l) (Φ.N l e) := by
  have hi : Φ.N l e * (Φ.N l e⁻¹).map (glAtEveryPrime e • ·) = 1 := by
    rw [← levelMatrix_mul₂_atEveryPrime _ l he (inv_mem he), mul_inv_cancel]
    exact levelMatrix_inl_eq_one₄_atEveryPrime _ l (one_mem _)
  refine ⟨Φ.N_int l e he, ⟨_, fun j i => (norm_padicAbsGalois_smul _ _).trans_le (Φ.N_int l _ (inv_mem he) j i), hi,
    mul_eq_one_comm.1 hi⟩, fun i a => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_mem_ab_eq₃_atEveryPrime (Φ.M l) a
  rw [← y.hq v hv, h2 v hv, h1]
  change form (_ • _) _ = _ * ∑ j, _ * _ • form (_ • _) _
  simp only [form_smul, (Φ.N_eq l e he v hv).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : glAtEveryPrime e • (p : ℂ_[p]) ^ Φ.e t l j = (p : ℂ_[p]) ^ Φ.e t l j := by
    rw [← Nat.cast_pow, padicAbsGalois_smul_natCast]
  by_cases h : Φ.N l e i j = 0
  · simp [h]
  · rw [padicAbsGalois_smul_mul₂, hp, levelMatrix_preserves_exponent_blocks₃_atEveryPrime Φ t he l i j h]
    ring

theorem exists_transport_with_automorphism₃_atEveryPrime (hI : InAtEveryPrime p) (t l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (γ : Φ.C l ≃+* Φ.C l) (h1 : ∀ a, ‖γ a‖ = ‖a‖)
    (h2 : ∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a))
    (h3 : ∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j)) :
    ∃ T : TrAtEveryPrime (Φ.zt t l) (Φ.zt t l), T.N = Φ.N l e ∧ T.y.σ = glAtEveryPrime e ∧ T.γ = γ := by
  obtain ⟨y, a1, a2⟩ := (hI.pair.2 X (Φ.M l)).2.1 A e.left e.right (Φ.full l) fun w =>
    ⟨fun hw => (Φ.N_eq l e he w hw).1, fun hw => by
      have := (Φ.N_eq l _ (inv_mem he) _ hw).1
      change cjAtEveryPrime e⁻¹ (cjAtEveryPrime e w) ∈ _ at this
      rw [← crossed_conj_mul_atEveryPrime, inv_mul_cancel] at this
      simpa [cjAtEveryPrime] using this⟩
  obtain ⟨T, b1, b2⟩ := hI.pair.1 X X _ _ _ _ y _ (lattice_condition_levelMatrix_atEveryPrime Φ t l he y a1 a2)
  exact ⟨{ T with γ := γ, γ_norm := h1, mapEmbeddingEqSmul := by rw [b1, a1]; exact h2, γ_θ := by rw [b2]; exact h3 }, b2,
    (congrArg SymAtEveryPrime.σ b1).trans a1, rfl⟩

theorem visible_levelMatrix_mulVec₃_atEveryPrime (hI : InAtEveryPrime p) (t l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (γ : Φ.C l ≃+* Φ.C l) (h1 : ∀ a, ‖γ a‖ = ‖a‖)
    (h2 : ∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a))
    (h3 : ∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j))
    {y : Φ.J l → Φ.C l} (hy : (Φ.zt t l).IsVisiblePoint₂ y) :
    (Φ.zt t l).IsVisiblePoint₂ ((Φ.N l e).map (Φ.z l).G.io *ᵥ fun j => γ (y j)) := by
  obtain ⟨T, b1, -, b3⟩ := exists_transport_with_automorphism₃_atEveryPrime Φ hI t l he γ h1 h2 h3
  have := visible_mulVec_of_visible_atEveryPrime T hI.tr hy
  rwa [transportFormMatrixAtEveryPrime, b1, b3] at this

theorem exists_automorphism_extending_base₂_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (γ0 : Φ.C 0 →+* Φ.C 0) (g1 : ∀ a, ‖γ0 a‖ = ‖a‖)
    (g2 : ∀ a, γ0 ((Φ.z 0).G.io a) = (Φ.z 0).G.io (glAtEveryPrime e • a)) (g3 : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j) :
    ∃ γ : Φ.C l ≃+* Φ.C l, (∀ a, ‖γ a‖ = ‖a‖) ∧ (∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a)) ∧
      (∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j)) ∧
      ∀ a, γ (Φ.φ0 l a) = Φ.φ0 l (γ0 a) := by
  classical
  have hi : Φ.N l e * (Φ.N l e⁻¹).map (glAtEveryPrime e • ·) = 1 := by
    rw [← levelMatrix_mul₂_atEveryPrime _ l he (inv_mem he), mul_inv_cancel]
    exact levelMatrix_inl_eq_one₄_atEveryPrime _ l (one_mem _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n1, n2, n3, n4⟩ := levelMatricesCocycle_holds₅_atEveryPrime hI X A Φ.toScAtEveryPrime l
  have hcol : ∀ (m : ℕ) (i : Φ.J m) (j : Φ.J 0), Φ.N m e i (Φ.ι0 m j) = if i = Φ.ι0 m j then 1 else 0 := by
    intro m
    induction m with
    | zero => intro i j; rw [Φ.N_zero e he, Matrix.one_apply]
    | succ m ih =>
      intro i j
      change Φ.N (m + 1) e i ((Φ.s m).ι _) = if i = (Φ.s m).ι _ then 1 else 0
      by_cases h : i ∈ Set.range (Φ.s m).ι
      · obtain ⟨i, rfl⟩ := h
        rw [levelMatrix_succ_block_eq_atEveryPrime _ m he, ih]
        simp
      · rw [Φ.N_blk m e he i _ (iff_of_false h (not_not.2 ⟨_, rfl⟩)), if_neg fun h' => h ⟨_, h'.symm⟩]
  obtain ⟨φ, a1, a2, a3, a4⟩ := (hI.emb _ _ (Φ.z l).G (Φ.z l).G (glAtEveryPrime e) (Φ.N l e) _ (Φ.N_int l e he)
    (fun j i => (norm_padicAbsGalois_smul _ _).trans_le (Φ.N_int l _ (inv_mem he) j i)) (mul_eq_one_comm.1 hi)).2 _ (Φ.z 0).G
    ⟨Φ.ι0 l, n1⟩ (Φ.φ0 l) ((Φ.φ0 l).comp γ0) n2 n3 n4 (fun a => (n2 _).trans (g1 a))
    (fun a => (congrArg _ (g2 a)).trans (n3 _)) fun j => by
      simp [hcol, apply_ite, g3, n4]
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective, a4 hi⟩, a1, fun a => by
    rw [← n3, ← n3, ← g2]; exact a2 _, a3, a2⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

theorem classMatrix_rep_eq_pow_mul_atEveryPrime (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) (b : Φ.J 0) :
    (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l b) = (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j b := by
  simp only [PtAtEveryPrime.E, FamAtEveryPrime.Y, FamAtEveryPrime.et, GF.frm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Φ.z l).G.io ((p : ℂ_[p]) ^ _ * _) * _ = _
  rw [map_mul, map_pow, map_natCast]
  exact mul_assoc _ _ _

theorem sum_mul_levelMatrix_baseRow_atEveryPrime (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (b : Φ.J 0) (w : Φ.J l → Φ.C l) :
    ∑ k, w k * (Φ.z l).G.io (Φ.N l e (Φ.ι0 l b) k) = w (Φ.ι0 l b) := by
  classical
  have h : ∀ k, Φ.N l e (Φ.ι0 l b) k = if k = Φ.ι0 l b then 1 else 0 := fun k => by
    have := levelMatrix_action_base_index_atEveryPrime Φ.toScAtEveryPrime l he (Pi.single k 1) b
    apply (Φ.z 0).G.io.injective
    simpa [ScAtEveryPrime.nv, Pi.single_apply, eq_comm, apply_ite] using this
  simp [h, apply_ite]

theorem levelAction_mem_limitPoints_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (γ0 : Φ.C 0 →+* Φ.C 0)
    (g1 : ∀ a, ‖γ0 a‖ = ‖a‖) (g2 : ∀ a, γ0 ((Φ.z 0).G.io a) = (Φ.z 0).G.io (glAtEveryPrime e • a))
    (g3 : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j) {y : Φ.J l → Φ.C 0} (hy : y ∈ Φ.CrossedVisiblePointLimits a l) :
    Φ.nv l e (fun j => γ0 (y j)) ∈ Φ.CrossedVisiblePointLimits a l := by
  classical
  obtain ⟨h1, x, hv, hat⟩ := hy
  obtain ⟨γ, c1, c2, c3, c4⟩ := exists_automorphism_extending_base₂_atEveryPrime Φ.toApAtEveryPrime hI l he γ0 g1 g2 g3
  choose T d1 d2 d3 using fun t => exists_transport_with_automorphism₃_atEveryPrime Φ.toApAtEveryPrime hI t l he γ c1 c2 c3
  obtain ⟨x', hx'⟩ : ∃ x' : Φ.I l, ∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t l).β (Φ.rep l x' t) ((T t).map (Φ.rep l x t)) := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [Φ.reps l, cl_repCl_atEveryPrime Φ l] with t a1 a2
    obtain ⟨u, hu, e1⟩ := a1.2.2.2 _ ((crossedTowerClassLimits_map_iff_atEveryPrime (T t) hI.tr _).2 (a2 x))
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨u, e1⟩
  have hE : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, (Φ.zt t l).E (Φ.rep l x' t) j (Φ.ι0 l b) =
      ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ ((Φ.zt t l).E (Φ.rep l x t) i (Φ.ι0 l b)) := by
    filter_upwards [hx', cl_repCl_atEveryPrime Φ l] with t a1 a2 j b
    have e1 := (((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.1 _).2.2.2.1 _ a1).2
    have e2 := congrFun (congrFun (classMatrix_map_eq_conj_transpose_atEveryPrime (T t) hI.tr (a2 x)) j) (Φ.ι0 l b)
    rw [transportFormMatrixAtEveryPrime, d1, d3, Matrix.mul_apply] at e2
    refine Eq.trans ?_ (e2.trans (sum_mul_levelMatrix_baseRow_atEveryPrime Φ l he b _))
    simp only [PtAtEveryPrime.E, Matrix.of_apply, e1]
  have hY : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, Φ.Y l x' t j b = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ (Φ.Y l x t i b) := by
    filter_upwards [hE] with t a1 j b
    have hp : (p : Φ.C l) ^ Φ.e t l j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    apply mul_left_cancel₀ hp
    rw [← classMatrix_rep_eq_pow_mul_atEveryPrime, a1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Φ.N l e j i = 0
    · simp [h]
    · rw [classMatrix_rep_eq_pow_mul_atEveryPrime, map_mul, map_pow, map_natCast, levelMatrix_preserves_exponent_blocks₃_atEveryPrime Φ.toApAtEveryPrime t he l j i h]
      ring
  refine ⟨(levelMatrix_action_base_index_atEveryPrime _ l he _ a).trans (by rw [h1, map_one]), x', ?_, fun b j j' => ?_⟩
  · filter_upwards [hE, hv] with t a1 a2
    have := visible_levelMatrix_mulVec₃_atEveryPrime Φ.toApAtEveryPrime hI t l he γ c1 c2 c3 a2
    exact (funext fun j => a1 j a : (fun j => (Φ.zt t l).E (Φ.rep l x' t) j (Φ.ι0 l a)) = _) ▸ this
  · have n3 := (levelMatricesCocycle_holds₅_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hn : ∀ j, Φ.φ0 l (Φ.nv l e (fun j => γ0 (y j)) j) = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ (Φ.φ0 l (y i)) :=
      fun j => by simp only [ScAtEveryPrime.nv, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, n3, c4]
    have hc : Continuous γ := (AddMonoidHomClass.isometry_of_norm γ c1).continuous
    have lim : Tendsto (fun t => ∑ i, ∑ i', (Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i') *
        γ (Φ.Y l x t i b * Φ.φ0 l (y i') - Φ.Y l x t i' b * Φ.φ0 l (y i))) NonprincipalUltrafilter (𝓝 (∑ i : Φ.J l, ∑ i' : Φ.J l, 0)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => by
        have := ((hc.tendsto 0).comp (hat b i i')).const_mul
          ((Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i'))
        rwa [map_zero, mul_zero] at this
    simp only [Finset.sum_const_zero] at lim
    refine lim.congr' (hY.mono fun t ht => ?_)
    simp only [ht, hn, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem conjugate_mem_limitPoints₂_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (hF : SplitsOnHyperplanes p (Φ.C 0) δ Ch)
    (hK : HasAlgebraicCoefficients p Ch)
    (hD : ∀ y, y ∈ Φ.CrossedVisiblePointLimits a l ↔ y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0)
    {y : Φ.J l → Φ.C 0} (hy : y ∈ Φ.CrossedVisiblePointLimits a l) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (K : Type) [Field K] [Algebra (Qb p) K]
    (f : Φ.J l → K) (τ τ' : K →+* Φ.C 0) (hτ : Φ.IsEmbeddingOverAlgClosure τ) (hf : ∀ j, τ (f j) = y j)
    (hτ' : ∀ s : Qb p, τ' (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (glAtEveryPrime e s)))
    (hθ : ∑ j, (Φ.z 0).G.θ j * τ' (f (Φ.ι0 l j)) = 0) : Φ.nv l e (fun j => τ' (f j)) ∈ Φ.CrossedVisiblePointLimits a l := by
  classical
  have hn : ∀ i j : Φ.J 0, ‖(1 : Matrix (Φ.J 0) (Φ.J 0) ℂ_[p]) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨γ0, g1, g2, g3, g4⟩ := (hI.emb _ _ (Φ.z 0).G (Φ.z 0).G (glAtEveryPrime e) 1 1 hn hn (mul_one _)).1
  have g3' : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j := fun j => by simp [g3, Matrix.one_apply, apply_ite]
  let γ := RingEquiv.ofBijective γ0 ⟨γ0.injective, g4 (mul_one _)⟩
  let t : K →+* Φ.C 0 := γ.symm.toRingHom.comp τ'
  have ht : ∀ z, γ0 (t z) = τ' z := fun z => γ.apply_symm_apply _
  have htQ : Φ.IsEmbeddingOverAlgClosure t := fun s => γ0.injective (by
    rw [ht, hτ', g2]
    exact congrArg _ (padicAbsGalois_smul_coe _ _).symm)
  have hf1 : f (Φ.ι0 l a) = 1 := τ.injective (by rw [hf, hy.1, map_one])
  have h1 : t (f (Φ.ι0 l a)) = 1 := by rw [hf1, map_one]
  have hev : ∀ (s : K →+* Φ.C 0), Φ.IsEmbeddingOverAlgClosure s → ∀ P : MvPolynomial (Φ.J l) (PadicAlgCl p),
      MvPolynomial.aeval (fun j => s (f j)) P = s (MvPolynomial.aeval f P) := fun s hs P =>
    (MvPolynomial.comp_aeval_apply f (⟨s, hs⟩ : K →ₐ[Qb p] Φ.C 0) P).symm
  have hS : IsSpecializationOverAlgClosure p y fun j => t (f j) := fun k P _ h => by
    rw [← funext hf, hev τ hτ, map_eq_zero] at h
    rw [hev t htQ, h, map_zero]
  have hmem : (fun j => t (f j)) ∈ Φ.CrossedVisiblePointLimits a l := (hD _).2 ⟨h1, ((hI.dim (Φ.C 0) _ δ Ch y hF ((hD y).1 hy).2.1).2.2
    (Φ.C 0) _ fun h => one_ne_zero (h1.symm.trans (congrFun h _))).2 hK hS, γ0.injective (by
      simp only [map_sum, map_mul, g3', ht, hθ, map_zero])⟩
  simpa only [ht] using levelAction_mem_limitPoints_atEveryPrime Φ hI a l he γ0 g1 g2 g3' hmem

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt

end
