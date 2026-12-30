import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.InnerBlockRestriction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries M
open scoped MvPowerSeries.WithPiTopology
set_option maxHeartbeats 400000 in
theorem yf (rp : FamiliesDerivationsFromGenerators) (ek : PowerSeriesEvaluationSubalgebra) (_ : LinearisedRelationProperties) : TriangularFamily := by
  intro p _ X σ n _ _ _ _ si f
  obtain ⟨q0, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (f := fun q => ‖fun k l => (si q - 1) k l 0‖)
    (continuous_pi fun k => continuous_pi fun l => (f k l 0).1.sub continuous_const).norm.continuousOn
  obtain ⟨u, u0, u1⟩ := exists_lt_norm_lt_one (p := p) (θ := ‖fun k l => (si q0 - 1) k l 0‖) ((pi_norm_lt_iff one_pos).2 fun k => (pi_norm_lt_iff one_pos).2 fun l => ((f k l 0).2 q0).2)
  have hs : ∀ q k l, ‖((si q).map constantCoeff - 1) k l‖ < ‖u‖ := fun q k l => by
    rw [show ((si q).map constantCoeff - 1) k l = constantCoeff ((si q - 1) k l) by simp [one_apply, apply_ite constantCoeff]]
    exact (((norm_le_pi_norm (fun l => (si q - 1) k l 0) l).trans (norm_le_pi_norm (fun k l => (si q - 1) k l 0) k)).trans (mx trivial)).trans_lt u0
  replace u0 := (norm_nonneg _).trans_lt u0
  have un := norm_pos_iff.1 u0
  obtain ⟨x, x1, x2⟩ := exists_norm_eq_one_pairwise_norm_sub_eq_one (p := p) (Option n)
  have t1 : ∀ i, ‖Sum.elim (0 : σ → _) (fun _ : Unit => u) i‖ < 1 := by rintro (_ | _) <;> simp [u1]
  obtain ⟨e, e1, e2, e3⟩ := exists_evaluation_at_extra_variable ek t1
  have a1 : ∀ f I J, (rename Sum.inl f : PS p (σ ⊕ Unit)) (Finsupp.sumElim I J) = f I * (1 : PS p Unit) J := fun f I J => by rw [← rename_inl_mul_rename_inr_apply_sumElim, map_one, mul_one]
  obtain ⟨s, s1⟩ : ∃ s : X.Q →* Matrix n n (PS p (σ ⊕ Unit)), ∀ q, s q = (si q).map (rename Sum.inl) := ⟨(rename Sum.inl).mapMatrix.toMonoidHom.comp si, fun _ => rfl⟩
  have s2 : Continuous s := continuous_pi fun k => continuous_pi fun l => continuous_pi fun K => by
    rw [← Finsupp.comapDomain_sumElim_comapDomain K]
    simp only [s1, map_apply, a1]
    exact (f k l _).1.mul_const _
  obtain ⟨r, r1, r2⟩ : ∃ r : X.Q → Matrix n n (s3O p (σ ⊕ Unit)), (∀ q, (r q).map (s3O p _).subtype = s q) ∧ ∀ q, (r q).map e = (si q).map constantCoeff :=
    ⟨fun q => of fun k l => ⟨rename Sum.inl (si q k l), fun K => by
      rw [← Finsupp.comapDomain_sumElim_comapDomain K, coeff_apply, a1, norm_mul]
      exact mul_le_one₀ ((f k l _).2 q).1 (norm_nonneg _) ((s3O p Unit).one_mem _)⟩, fun q => (s1 q).symm, fun q => Matrix.ext fun k l => e2 _ _ rfl⟩
  obtain ⟨o, o', ne, hr⟩ := exists_surfaceRelation_fromBlocks (R := PS p (σ ⊕ Unit)) (n := n) (m := Option n) (G := X.Q) X.sf.1
  obtain ⟨ξ, y1, y2⟩ : ∃ ξ : X.I → Option n → ℂ_[p], ξ (.inl o) = x ∧ ∀ i ≠ .inl o, ξ i = 0 := ⟨Pi.single (.inl o) x, Pi.single_eq_same _ _, fun i n => Pi.single_eq_of_ne n _⟩
  have y3 : ∀ i j, ‖ξ i j‖ ≤ 1 := fun i j => by rcases eq_or_ne i (.inl o) with n | n <;> simp [n, y1, y2, x1]
  obtain ⟨μ, m1, m2⟩ : ∃ μ : s3O p (σ ⊕ Unit), constantCoeff μ.1 = 0 ∧ e μ = u := ⟨⟨_, s3_X (.inr ())⟩, constantCoeff_X _, e3⟩
  obtain ⟨ζ, z1⟩ : ∃ ζ : X.I → Option n → s3O p (σ ⊕ Unit), ∀ i j, (ζ i j).1 = C (ξ i j) :=
    ⟨fun i j => ⟨C (ξ i j), fun I => by classical rw [coeff_C]; split_ifs <;> simp [y3]⟩, fun _ _ => rfl⟩
  obtain ⟨c, c1, c2⟩ : ∃ c : X.I → Option n → s3O p (σ ⊕ Unit), (∀ i j, (c i j).1 = 1 + μ.1 * C (ξ i j)) ∧ ∀ i j, e (c i j) = 1 + u * ξ i j :=
    ⟨fun i j => 1 + μ * ζ i j, fun _ _ => by simp [z1], fun i j => by
      rw [map_add, map_mul, map_one, m2, e2 (ζ i j) (C (ξ i j)) (by rw [z1, rename_C]), constantCoeff_C]⟩
  have j0 : ∀ q j, e (r q - scalar n (c (.inl o) j)).det ≠ 0 := fun q j => by
    rw [e.map_det, map_sub, e.mapMatrix_apply, r2, e.mapMatrix_apply, scalar_apply, diagonal_map (map_zero e), c2, y1]
    exact det_sub_scalar_one_add_mul_ne_zero (hs q) (x1 j)
  obtain ⟨v, hv⟩ := exists_mul_sub_mul_diagonal_eq_mul_diagonal_det (r (X.b o * X.a o * (X.b o)⁻¹)) (c (.inl o)) ((r (X.a o' * X.b o' * (X.a o')⁻¹) - 1) * onesColumnIdentity n (s3O p (σ ⊕ Unit)) * diagonal (c (.inl o)))
  have j1 := j0 (X.b o * X.a o * (X.b o)⁻¹)
  obtain ⟨J, hJ⟩ : ∃ J : _ → _, ∀ j, (r (X.b o * X.a o * (X.b o)⁻¹) - scalar n (c (.inl o) j)).det = J j := ⟨_, fun _ => rfl⟩
  simp only [hJ] at hv j1
  obtain ⟨V, v1, v2, v3⟩ : ∃ V : X.I → Matrix n (Option n) (s3O p (σ ⊕ Unit)), V (.inr o) = v ∧ V (.inl o') = onesColumnIdentity n (s3O p (σ ⊕ Unit)) * diagonal J ∧ ∀ i ≠ .inr o, i ≠ .inl o' → V i = 0 :=
    ⟨Sum.elim (Pi.single o' _) (Pi.single o v), Pi.single_eq_same _ _, Pi.single_eq_same _ _, by
      rintro (i | i) a b
      exacts [Pi.single_eq_of_ne (fun e => b (congrArg _ e)) _, Pi.single_eq_of_ne (fun e => a (congrArg _ e)) _]⟩
  obtain ⟨α, β, g1, g2⟩ := hr s X.a X.b (fun i => (μ • V i).map (s3O p _).subtype) (fun i => (diagonal (c i)).map (s3O p _).subtype) X.sf.2.1
    (fun i => by
      rw [diagonal_map (map_zero _)]
      exact isUnit_diagonal.2 (Pi.isUnit_iff.2 fun j => isUnit_iff_constantCoeff.2 (by simp [c1, m1])))
    (fun i n => by rw [diagonal_map (map_zero _)]; simp [c1, y2 i n]) (fun i a b => by simp [v3 i a b]) (by
      rw [← r1, ← r1, ← Matrix.map_one (s3O p _).subtype (map_zero _) (map_one _)]
      simp only [← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _), v1, v2, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hv, Matrix.mul_assoc, diagonal_mul_diagonal, mul_comm (J _)])
  clear hr mx e2 e3 a1 hJ
  obtain ⟨G, hG⟩ : ∃ G : _ → _, ∀ i, fromBlocks (r (X.z i)) (μ • V i) 0 (diagonal (c i)) = G i := ⟨_, fun _ => rfl⟩
  replace g2 : ∀ i, (Sum.elim α β i).1 = (G i).map (s3O p _).subtype := fun i => by rw [g2, ← hG, fromBlocks_map, r1, Matrix.map_zero _ (map_zero _)]; rfl
  have g3 : ∀ i, ((G i).map (s3O p _).subtype).map constantCoeff = fromBlocks ((si (X.z i)).map constantCoeff) 0 0 1 := fun i => by
    rw [← hG, fromBlocks_map, r1, s1]
    ext (k | k) (l | l) <;> simp [m1, diagonal_apply, one_apply, apply_ite constantCoeff, c1]
  obtain ⟨ρ, ⟨fρ, g4⟩, -⟩ := rp.1 p X _ _ α β g1 fun i k l I => by
    rw [g2]
    refine ⟨(G i k l).2 I, ?_⟩
    show ‖(constantCoeff.mapMatrix ((G i).map (s3O p _).subtype - 1)) k l‖ < 1
    rw [map_sub, map_one, RingHom.mapMatrix_apply, g3, ← fromBlocks_one]
    rcases k with k | k <;> rcases l with l | l
    exacts [(hs _ k l).trans u1, by simp, by simp, by simp [one_apply]]
  simp only [g2] at g4
  have b1 := intertwine_of_intertwine_generators ρ s (continuous_of_isIntegralResiduallyTrivial fρ) s2 (fromRows 1 0) fun i => by rw [g4, ← hG, fromBlocks_map, r1]; simp [fromBlocks_mul_fromRows, fromRows_mul]
  have b2 := intertwine_of_intertwine_generators (constantCoeff.mapMatrix.toMonoidHom.comp ρ) (1 : X.Q →* Matrix (Option n) (Option n) ℂ_[p]) (continuous_pi fun k => continuous_pi fun l => (fρ k l 0).1)
    continuous_const (fromRows 0 1) fun i => by
      show (ρ (X.z i)).map constantCoeff * fromRows 0 1 = _
      rw [g4, g3]; simp [fromBlocks_mul_fromRows]
  have b3 : ∀ q k l, ρ q (.inl k) (.inl l) = rename Sum.inl (si q k l) := fun q k l => by simpa [mul_apply, one_apply, s1] using congrFun₂ (b1 q) (.inl k) l
  have b4 : ∀ q k l, ρ q (.inr k) (.inl l) = 0 := fun q k l => by simpa [mul_apply, one_apply] using congrFun₂ (b1 q) (.inr k) l
  have b5 : ∀ q k l, constantCoeff (ρ q k (.inr l)) = fromRows (0 : Matrix n _ _) 1 k l := fun q k l => by simpa [mul_apply, one_apply] using congrFun₂ (b2 q) k l
  obtain ⟨ρ1, d1, d2⟩ := ek.2 p X _ _ ρ fρ _ t1
  have d3 : ∀ i k l, ρ1 (X.z i) k l 0 = e (G i k l) := fun i k l => (d1.2 _ k l).unique (by rw [g4]; exact e1 _)
  obtain ⟨W, w1⟩ : ∃ W : X.I → Matrix n (Option n) ℂ_[p], ∀ i k j, e (V i k j) = W i k j * e (J j) := ⟨fun i k j => e (V i k j) / e (J j), fun i k j => (div_mul_cancel₀ _ (j1 j)).symm⟩
  have w0 : ∀ k j, e (onesColumnIdentity n _ k j) = onesColumnIdentity n _ k j ∧ ‖onesColumnIdentity n ℂ_[p] k j‖ ≤ 1 := by
    rintro k (_ | j) <;> simp [onesColumnIdentity, apply_ite e]
    split_ifs <;> simp
  have w2 : W (.inl o') = onesColumnIdentity n _ := Matrix.ext fun k j => mul_right_cancel₀ (j1 j) (by rw [← w1, v2, mul_diagonal, map_mul, (w0 k j).1])
  have w3 : ∀ i ≠ .inr o, i ≠ .inl o' → W i = 0 := fun i a b => Matrix.ext fun k j => mul_right_cancel₀ (j1 j) (by rw [← w1, v3 i a b]; simp)
  have w4 : ∀ i k j, ‖W i k j‖ ≤ 1 := fun i k j => by
    obtain rfl | a := eq_or_ne i (.inl o')
    · exact w2 ▸ (w0 k j).2
    obtain rfl | b := eq_or_ne i (.inr o)
    swap
    · simp [w3 i b a]
    refine norm_le_of_norm_sub_scalar_mulVec_le (hs (X.b o * X.a o * (X.b o)⁻¹)) (x1 j) (y := (W _ · j)) zero_le_one (fun k => ?_) k
    refine (congrArg norm (a₂ := (∑ l, ((si (X.a o' * X.b o' * (X.a o')⁻¹)).map constantCoeff - 1) k l * onesColumnIdentity n _ l j) * (1 + u * x j)) (mul_right_cancel₀ (j1 j) ?_)).trans_le ?_
    swap
    · rw [norm_mul]
      refine mul_le_mul (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg u0.le fun l _ => ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (by simp [x1, u1.le])) (norm_nonneg _) u0.le
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (w0 l j).2).trans (hs _ k l).le
    have := congrArg e (congrFun₂ hv k j)
    rw [Matrix.sub_apply, mul_diagonal, mul_diagonal, mul_diagonal, ← v1] at this
    simp only [mul_apply, map_sub, map_sum, map_mul, w1, c2, y1, (w0 _ _).1, Matrix.sub_apply, one_apply, apply_ite e, map_one, map_zero] at this
    simp only [← r2, sub_mulVec, scalar_apply, Pi.sub_apply, mulVec_diagonal, Matrix.sub_apply, one_apply, map_apply]
    rw [← this, sub_mul, mulVec, dotProduct, Finset.sum_mul]
    simp only [map_apply, mul_assoc]; ring
  have h1 : ∀ q k l, ‖(u⁻¹ • ((si q).map constantCoeff - 1)) k l‖ < 1 := fun q k l => by
    rw [Matrix.smul_apply, norm_smul, norm_inv, inv_mul_lt_one₀ u0]; exact hs q k l
  obtain ⟨Y, hY⟩ : ∃ Y : _ → _, ∀ i, Y i = fromBlocks (u⁻¹ • ((si (X.z i)).map constantCoeff - 1)) (W i) 0 (diagonal (ξ i)) := ⟨_, fun _ => rfl⟩
  have h2 : ∀ i k l, ‖Y i k l‖ ≤ 1 := by
    rintro i (k | k) (l | l) <;> rw [hY]
    exacts [(h1 _ k l).le, w4 i k l, by simp, by rw [fromBlocks_apply₂₂, diagonal_apply]; split_ifs <;> simp [y3]]
  obtain ⟨ρ2, k1, k2, k3⟩ := exists_conjugate_family_with_generators rp d2 (d := Sum.elim 1 fun j => e (J j)) (by rintro (_ | _) <;> simp [j1]) (Y := fun i => u • Y i)
    (fun i k l => (norm_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left u0.le u1 (h2 i k l))) fun i k l => by
      rw [d3, hY, ← hG]
      rcases k with k | k <;> rcases l with l | l
      · simpa [un, one_apply] using congrFun₂ (r2 (X.z i)) k l
      · simp [w1, m2, mul_assoc]
      · simp
      · rcases eq_or_ne k l with a | a <;> simp [a, c2, mul_comm]
  refine ⟨ρ, _, ρ1, ρ2, fρ, d1, k1, ⟨u, Y, un, u1, fun i k l => ⟨h2 i k l, k3 i k l⟩, fun Z z h => exists_scalar_near_of_almost_commute x1 x2 (h1 _) (h1 _) z
    (by rw [hY, w3 _ (by simp) (by simpa), y1]) (by rw [hY, w2, y2 _ (by simpa using ne.symm), diagonal_zero']) (h o) (h o')⟩, k2, fun q k l => ?_,
    isInnerUpToScalar_block_restriction b3 b4 (y := X.z (.inl o)) (c := fun j => (c (.inl o) j).1) (fun k l => ?_) fun j a => j0 (X.z (.inl o)) j ?_⟩
  · show constantCoeff _ = constantCoeff _
    rcases k with k | k <;> rcases l with l | l <;> simp [b3, b4, b5, one_apply, apply_ite constantCoeff]
  · rw [g4, ← hG, fromBlocks_map, diagonal_map (map_zero _)]; rfl
  · refine (congrArg e (Subtype.ext (((s3O p _).subtype.map_det _).trans ?_))).trans (map_zero e)
    rw [map_sub, RingHom.mapMatrix_apply, r1, s1, RingHom.mapMatrix_apply, scalar_apply, diagonal_map (map_zero _)]; exact a
end ProPGrothendieck.SurfaceGroupOuterActions.B
