import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.PartialCoefficientProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.ScalarModuloMaximalIdeal

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (s3O s3_X rename_inl_mul_rename_inr_apply_sumElim)
open ProPGrothendieck.SurfaceGroupOuterActions.B (partialCoeff_mul_rename_inl exists_norm_eq_one_pairwise_norm_sub_eq_one onesColumnIdentity)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
theorem intertwines_of_intertwines_generators {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ρ : X.Q →* Matrix n n R) (ρ' : X.Q →* Matrix m m R)
    (c : Continuous ρ) (c' : Continuous ρ') (P : Matrix n m R) (h : ∀ i, ρ (X.z i) * P = P * ρ' (X.z i)) (q) : ρ q * P = P * ρ' q :=
  mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{q | ρ q * P = P * ρ' q}, fun {x y} u v => by
    rw [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, Matrix.mul_assoc, v, ← Matrix.mul_assoc, u, Matrix.mul_assoc]⟩, by simp⟩
    (isClosed_eq (c.matrix_mul continuous_const) (continuous_const.matrix_mul c')) h q
theorem continuous_of_isIntegralFamily {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) : Continuous ρ := continuous_pi fun k => continuous_pi fun l => continuous_pi fun I => (f k l I).1
theorem isInnerUpToScalar_of_det_ne_zero [Finite σ] {τ : Type} [Finite τ] {ρ : X.Q →* Matrix (n ⊕ m) (n ⊕ m) (PS p (σ ⊕ τ))} {si : X.Q →* Matrix n n (PS p σ)}
    (h1 : ∀ q k l, ρ q (.inl k) (.inl l) = rename Sum.inl (si q k l)) (h2 : ∀ q k l, ρ q (.inr k) (.inl l) = 0) {y c} (h3 : ∀ k l, ρ y (.inr k) (.inr l) = diagonal c k l)
    (h4 : ∀ j, ((si y).map (rename Sum.inl) - scalar n (c j)).det ≠ 0) (T : X.F →ₗ[ℂ_[p]] X.F) (h : IsInnerUpToScalar₂ ρ (cw T ρ)) : IsInnerUpToScalar₂ si (cw T si) := by
  obtain ⟨s, Z, s0, w⟩ := h
  have a1 : ∀ f I J, (rename Sum.inl f : PS p (σ ⊕ τ)) (Finsupp.sumElim I J) = (1 : PS p τ) J * f I := fun f I J => by rw [mul_comm, ← rename_inl_mul_rename_inr_apply_sumElim, map_one, mul_one]
  have a2 : ∀ q k l, cw T ρ q (.inl k) (.inl l) = rename Sum.inl (cw T si q k l) := fun q k l => funext fun K => by
    rw [← Finsupp.comapDomain_sumElim_comapDomain K, a1]
    exact congrFun ((congrArg T (funext fun y => (congrFun (h1 y k l) _).trans (a1 _ _ _))).trans (T.map_smul _ fun y => si y k l _)) q
  have a3 : ∀ q k l, cw T ρ q (.inr k) (.inl l) = 0 := fun q k l => funext fun K =>
    congrFun ((congrArg T (funext fun y => congrFun (h2 y k l) K)).trans T.map_zero) q
  have a4 : ∀ k l, Z (.inr k) (.inl l) = 0 := fun k => congrFun (eq_zero_of_vecMul_eq_zero (h4 k) (funext fun l => by
    simpa [mul_apply, h1, h2, h3, a3, diagonal_apply, vecMul, dotProduct, mul_sub, mul_comm (c k)] using (congrFun₂ (w y) (.inr k) (.inl l)).symm))
  obtain ⟨K, o⟩ := Function.ne_iff.1 s0
  rw [← Finsupp.comapDomain_sumElim_comapDomain K] at o
  generalize K.comapDomain Sum.inr _ = J at o
  refine ⟨partialCoeff J s, of fun k l => partialCoeff J (Z (.inl k) (.inl l)), fun e => o (congrFun e _), fun q => Matrix.ext fun k l => ?_⟩
  simpa [mul_apply, h1, h2, a2, a4, partialCoeff_mul_rename_inl, mul_comm (rename Sum.inl _), mul_comm (si q _ _)] using congrArg (partialCoeff J) (congrFun₂ (w q) (.inl k) (.inl l))
theorem det_rename_sub_scalar_ne_zero [Finite σ] (a : Matrix n n (PS p σ)) {x : ℂ_[p]} (h : x ≠ 0) :
    (a.map (rename Sum.inl) - scalar n (1 + MvPowerSeries.X (Sum.inr ()) * C x : PS p (σ ⊕ Unit))).det ≠ 0 := fun e => by
  classical
  have u := eval_charpoly ((1 - a).map (rename (R := ℂ_[p]) (.inl : _ → σ ⊕ Unit)).toRingHom) (rename Sum.inr (monomial (.single () 1) (-x)))
  rw [charpoly_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, show _ - _ = a.map (rename Sum.inl) - scalar n (1 + MvPowerSeries.X (Sum.inr ()) * C x) by
    rw [show monomial (.single () 1) (-x) = -(MvPowerSeries.X () * C x) by rw [map_neg, X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial]; simp]
    ext1 k l
    by_cases k = l <;> simp [*]
    ring, e] at u
  have t : ∀ (g : PS p σ) i N, coeff ((0 : σ →₀ ℕ).sumElim (.single () N)) ((rename (R := ℂ_[p]) (.inl : _ → σ ⊕ Unit)).toRingHom g * rename Sum.inr (monomial (.single () 1) (-x)) ^ i) =
      coeff 0 g * if N = i then (-x) ^ i else 0 := fun g i N => by
    rw [← map_pow, monomial_pow]
    refine (rename_inl_mul_rename_inr_apply_sumElim g _ _ _).trans (congrArg _ ((coeff_monomial _ _ _).trans ?_))
    simp
  replace u := congrArg (coeff ((0 : σ →₀ ℕ).sumElim (.single () (1 - a).charpoly.natDegree))) u
  simp only [map_sum, t, mul_ite, mul_zero, Finset.sum_ite_eq, (charpoly_monic _).coeff_natDegree] at u
  simp [h] at u
theorem exists_eq_scalar_of_commute_fromBlocks {R : Type} [CommRing R] [IsDomain R] {a b : Matrix n n R} {c : Option n → R} {μ : R} (m0 : μ ≠ 0) (c0 : Function.Injective c) (d : ∀ j, (a - scalar n (c j)).det ≠ 0)
    {Z : Matrix (n ⊕ Option n) (n ⊕ Option n) R} (h : Z * fromBlocks a 0 0 (diagonal c) = fromBlocks a 0 0 (diagonal c) * Z)
    (h' : Z * fromBlocks b (μ • onesColumnIdentity n R) 0 1 = fromBlocks b (μ • onesColumnIdentity n R) 0 1 * Z) : ∃ s, Z = scalar _ s := by
  have c1 : ∀ l k, Z (.inl k) (.inr l) = 0 := fun l => congrFun (eq_zero_of_mulVec_eq_zero (d l) (funext fun k => by
    simpa [mul_apply, diagonal_apply, mulVec, dotProduct, sub_mul, mul_comm (c l), sub_eq_zero] using (congrFun₂ h (.inl k) (.inr l)).symm))
  have c2 : ∀ k l, Z (.inr k) (.inl l) = 0 := fun k => congrFun (eq_zero_of_vecMul_eq_zero (d k) (funext fun l => by
    simpa [mul_apply, diagonal_apply, vecMul, dotProduct, mul_sub, mul_comm (c k), sub_eq_zero] using congrFun₂ h (.inr k) (.inl l)))
  have c3 : ∀ k l, l ≠ k → Z (.inr k) (.inr l) = 0 := fun k l u => by simpa [mul_apply, diagonal_apply, mul_comm (c k), c0.ne u] using congrFun₂ h (.inr k) (.inr l)
  have c4 : ∀ k l, Z (.inl k) (.inl l) = Z (.inr (some k)) (.inr (some l)) := fun k l => by
    simpa [mul_apply, onesColumnIdentity, c1, c3, mul_comm μ, m0] using congrFun₂ h' (.inl k) (.inr (some l))
  have c5 : ∀ k, Z (.inr k) (.inr k) = Z (.inr none) (.inr none) := by
    rintro (_ | k)
    · rfl
    rw [← Finset.sum_eq_single (s := Finset.univ) (f := fun l => Z (.inr (some k)) (.inr (some l))) k (fun l _ u => c3 _ _ (by simpa)) (by simp)]
    simpa [mul_apply, onesColumnIdentity, c1, c3, c4, mul_comm μ, m0, ← Finset.sum_mul] using congrFun₂ h' (.inl k) (.inr none)
  refine ⟨Z (.inr none) (.inr none), Matrix.ext fun k l => ?_⟩
  obtain rfl | u := eq_or_ne l k
  · rcases l with l | l <;> simp [c4, c5]
  rw [scalar_apply, diagonal_apply_ne' _ u]
  rcases k with k | k <;> rcases l with l | l
  exacts [(c4 _ _).trans (c3 _ _ (by simpa using u)), c1 _ _, c2 _ _, c3 _ _ (by simpa using u)]
theorem unipotentFunctions_YF_of_RP : FamiliesFromGenerators₂ → TriangularFamilyScalarCentraliser := by
  intro rp p _ X σ n _ _ _ _ si f
  obtain ⟨x, x1, x2⟩ := exists_norm_eq_one_pairwise_norm_sub_eq_one (p := p) (Option n)
  have a1 : ∀ f I J, (rename Sum.inl f : PS p (σ ⊕ Unit)) (Finsupp.sumElim I J) = f I * (1 : PS p Unit) J := fun f I J => by rw [← rename_inl_mul_rename_inr_apply_sumElim, map_one, mul_one]
  obtain ⟨s, s1⟩ : ∃ s : X.Q →* Matrix n n (PS p (σ ⊕ Unit)), ∀ q, s q = (si q).map (rename Sum.inl) := ⟨(rename Sum.inl).mapMatrix.toMonoidHom.comp si, fun _ => rfl⟩
  have s2 : Continuous s := continuous_pi fun k => continuous_pi fun l => continuous_pi fun K => by
    rw [← Finsupp.comapDomain_sumElim_comapDomain K]
    simp only [s1, map_apply, a1]
    exact (f k l _).1.mul_const _
  have := NoZeroDivisors.to_isDomain (PS p (σ ⊕ Unit))
  obtain ⟨o, o', ne⟩ := exists_pair_ne X.I
  obtain ⟨c, c1⟩ : ∃ c : Option n → PS p (σ ⊕ Unit), ∀ j, c j = 1 + MvPowerSeries.X (.inr ()) * C (x j) := ⟨_, fun _ => rfl⟩
  have m0 : (MvPowerSeries.X (.inr ()) : PS p (σ ⊕ Unit)) ≠ 0 := fun e => by simpa using congrArg (coeff (.single (.inr ()) 1)) e
  have j0 : ∀ j, ((si (X.z o)).map (rename Sum.inl) - scalar n (c j)).det ≠ 0 := fun j => c1 j ▸ det_rename_sub_scalar_ne_zero _ (norm_ne_zero_iff.1 ((x1 j).trans_ne one_ne_zero))
  obtain ⟨G, g1, g2⟩ : ∃ G : X.I → _, G o = fromBlocks (s (X.z o)) 0 0 (diagonal c) ∧ ∀ i ≠ o, G i = fromBlocks (s (X.z i)) (MvPowerSeries.X (R := ℂ_[p]) (.inr () : σ ⊕ Unit) • onesColumnIdentity n _) 0 1 :=
    ⟨fun i => if i = o then _ else _, if_pos rfl, fun _ a => if_neg a⟩
  have g3 : ∀ i, (G i).map constantCoeff = fromBlocks ((si (X.z i)).map constantCoeff) 0 0 1 := fun i => by
    obtain rfl | a := eq_or_ne i o <;> [rw [g1]; rw [g2 i a]] <;> ext (k | k) (l | l) <;> simp [s1, diagonal_apply, one_apply, apply_ite constantCoeff, c1]
  have g5 : ∀ q k l, s q k l ∈ s3O p _ := fun q k l K => by
    rw [← Finsupp.comapDomain_sumElim_comapDomain K, s1, map_apply, coeff_apply, a1, norm_mul]
    exact mul_le_one₀ ((f k l _).2 q).1 (norm_nonneg _) ((s3O p Unit).one_mem _)
  have g6 : ∀ j, c j ∈ s3O p _ := fun j => c1 j ▸ add_mem (one_mem _) (mul_mem (s3_X _) fun I => by classical rw [coeff_C]; split_ifs <;> simp [x1])
  obtain ⟨ρ, ⟨fρ, g4⟩, -⟩ := rp.1 p X _ _ G fun i k l I => by
    refine ⟨(?_ : G i k l ∈ s3O p _) I, ?_⟩
    · obtain rfl | a := eq_or_ne i o <;> [rw [g1]; rw [g2 i a]] <;> rcases k with k | k <;> rcases l with l | _ | l <;>
        simp [g5, g6, onesColumnIdentity, s3_X, diagonal_apply, one_apply, apply_ite (· ∈ s3O p (σ ⊕ Unit))]
    show ‖(constantCoeff.mapMatrix (G i - 1)) k l‖ < 1
    rw [map_sub, map_one, RingHom.mapMatrix_apply, g3, ← fromBlocks_one]
    rcases k with k | k <;> rcases l with l | l
    exacts [(congrArg norm (a₂ := constantCoeff ((si (X.z i) - 1) k l)) (by simp [one_apply, apply_ite constantCoeff])).trans_lt ((f k l 0).2 _).2, by simp, by simp, by simp [one_apply]]
  replace g4 : ∀ i, ρ (X.z i) = G i := congrFun g4
  have b1 := intertwines_of_intertwines_generators ρ s (continuous_of_isIntegralFamily fρ) s2 (fromRows 1 0) fun i => by
    rw [g4]; obtain rfl | a := eq_or_ne i o <;> [rw [g1]; rw [g2 i a]] <;> simp [fromBlocks_mul_fromRows, fromRows_mul]
  have b2 := intertwines_of_intertwines_generators (constantCoeff.mapMatrix.toMonoidHom.comp ρ) (1 : X.Q →* Matrix (Option n) (Option n) ℂ_[p]) (continuous_pi fun k => continuous_pi fun l => (fρ k l 0).1)
    continuous_const (fromRows 0 1) fun i => by
      show (ρ (X.z i)).map constantCoeff * fromRows 0 1 = _
      rw [g4, g3]; simp [fromBlocks_mul_fromRows]
  have b3 : ∀ q k l, ρ q (.inl k) (.inl l) = rename Sum.inl (si q k l) := fun q k l => by simpa [mul_apply, one_apply, s1] using congrFun₂ (b1 q) (.inl k) l
  have b4 : ∀ q k l, ρ q (.inr k) (.inl l) = 0 := fun q k l => by simpa [mul_apply, one_apply] using congrFun₂ (b1 q) (.inr k) l
  have b5 : ∀ q k l, constantCoeff (ρ q k (.inr l)) = fromRows (0 : Matrix n _ _) 1 k l := fun q k l => by simpa [mul_apply, one_apply] using congrFun₂ (b2 q) k l
  refine ⟨ρ, fρ, fun Z h => exists_eq_scalar_of_commute_fromBlocks m0 (fun j l e => not_not.1 fun u => ?_) j0 (by rw [← s1, ← g1, ← g4, h]) (by rw [← g2 o' ne.symm, ← g4, h]), fun q k l => ?_,
    isInnerUpToScalar_of_det_ne_zero b3 b4 (fun k l => by rw [g4, g1]; rfl) j0⟩
  · rw [c1, c1, add_right_inj, mul_right_inj' m0] at e
    simpa [show x j = x l from congrArg constantCoeff e] using x2 j l u
  · show constantCoeff _ = constantCoeff _
    rcases k with k | k <;> rcases l with l | l <;> simp [b3, b4, b5, one_apply, apply_ite constantCoeff]
end ProPGrothendieck.SurfaceGroupOuterActions.K
