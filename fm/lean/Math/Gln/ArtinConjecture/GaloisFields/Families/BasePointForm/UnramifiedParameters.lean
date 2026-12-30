import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
set_option autoImplicit false
open Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedParameterAlgebra
open LocalCorrespondence.LF

theorem charpoly_nil {R : Type} [CommRing R] [IsDomain R] {n : ℕ} {K : Matrix (Fin n) (Fin n) R} (h : IsNilpotent K) :
    K.charpoly = X ^ n := by
  have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  simpa using sub_eq_zero.1 this

theorem charpoly_add_nil {n : ℕ} {A N : Matrix (Fin n) (Fin n) ℂ} (hc : Commute A N) (hN : IsNilpotent N) :
    (A + N).charpoly = A.charpoly := by
  set P := A.charmatrix with hP
  set M := N.map (C : ℂ →+* ℂ[X]) with hM
  have hAN : (A + N).charmatrix = P - M := by
    ext i j : 1
    simp [hP, hM, Matrix.charmatrix, sub_sub]
  have hPM : Commute P M := by
    rw [hP, Matrix.charmatrix]
    refine Commute.sub_left (Matrix.scalar_commute _ (fun r => Commute.all _ _) _) ?_
    exact (hc.map (C : ℂ →+* ℂ[X]).mapMatrix)
  set d := P.det with hd
  have hd0 : d ≠ 0 := A.charpoly_monic.ne_zero
  have hadj : Commute P.adjugate M := by
    have h1 : P.adjugate * (P * M) * P.adjugate = P.adjugate * (M * P) * P.adjugate := by rw [hPM.eq]
    rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_assoc, mul_assoc, mul_adjugate,
      mul_smul_comm, mul_one, mul_smul_comm] at h1
    exact (smul_right_injective _ hd0 h1).symm
  have hK : IsNilpotent (P.adjugate * M) := hadj.isNilpotent_mul_left (hN.map (C : ℂ →+* ℂ[X]).mapMatrix)
  have h2 : P.adjugate * (P - M) = Matrix.scalar (Fin n) d - P.adjugate * M := by
    rw [mul_sub, adjugate_mul, Matrix.smul_one_eq_diagonal]
    rfl
  have h3 : (Matrix.scalar (Fin n) d - P.adjugate * M).det = d ^ n := by
    rw [← Matrix.eval_charpoly, charpoly_nil hK, eval_pow, eval_X]
  have h4 : P.adjugate.det * (P - M).det = P.adjugate.det * d := by
    rw [← det_mul, h2, h3, hd, ← det_mul, adjugate_mul, det_smul, det_one, mul_one, Fintype.card_fin]
  have h5 : P.adjugate.det ≠ 0 := by
    rw [det_adjugate]
    exact pow_ne_zero _ hd0
  show (A + N).charmatrix.det = P.det
  rw [hAN]
  exact mul_left_cancel₀ h5 h4

theorem charpoly_mul_unip {n : ℕ} {A u : Matrix (Fin n) (Fin n) ℂ} (hc : Commute A u) (hu : IsNilpotent (u - 1)) :
    (A * u).charpoly = A.charpoly := by
  have h1 : Commute A (u - 1) := hc.sub_right (Commute.one_right A)
  have e : A * u = A + A * (u - 1) := by rw [mul_sub, mul_one, add_sub_cancel]
  rw [e]
  exact charpoly_add_nil ((Commute.refl A).mul_right h1) (h1.isNilpotent_mul_left hu)

theorem reverse_lin {R : Type} [CommRing R] [IsDomain R] (r : R) : (X - C r).reverse = 1 - C r * X := by
  rw [Polynomial.reverse, natDegree_X_sub_C]
  ext k
  rw [coeff_reflect]
  rcases k with _ | _ | k
  · rw [Polynomial.revAt_le zero_le_one]; simp [coeff_sub, coeff_X, coeff_C]
  · rw [Polynomial.revAt_le le_rfl]; simp [coeff_sub, coeff_X, coeff_C, coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; simp [coeff_sub, coeff_X, coeff_C, coeff_one]

theorem reverse_prod {R : Type} [CommRing R] [IsDomain R] (a : Multiset R) :
    (a.map fun r => X - C r).prod.reverse = (a.map fun r => 1 - C r * X).prod := by
  induction a using Multiset.induction with
  | empty => rw [Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
  | cons r a ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      reverse_mul_of_domain, ih, reverse_lin]

theorem charpolyRev_roots {L : Type} [Field L] [IsAlgClosed L] {n : ℕ} (M : Matrix (Fin n) (Fin n) L) :
    M.charpolyRev = (M.charpoly.roots.map fun r => 1 - C r * X).prod := by
  rw [← Matrix.reverse_charpoly, ← reverse_prod]
  exact congrArg reverse ((IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic)

theorem exists_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hs : Module.End.IsSemisimple A.mulVecLin) :
    ∃ (J : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ), IsUnit J ∧ A * J = J * Matrix.diagonal d := by
  set T : Set (Fin n → ℂ) := {v | ∃ c : ℂ, A *ᵥ v = c • v}
  have hT : Submodule.span ℂ T = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A.mulVecLin]
    refine iSup_le fun c v hv => ?_
    rw [hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hv
    exact Submodule.subset_span ⟨c, Module.End.mem_eigenspace_iff.1 hv⟩
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent ℂ T
  let E := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hT])
  haveI : Fintype b := @Fintype.ofFinite _ (Module.Finite.finite_basis E)
  have hcard : Fintype.card b = n := by simpa using (Module.finrank_eq_card_basis E).symm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  choose c hc using fun j => hbT (e j).2
  refine ⟨(Matrix.of fun j => ((e j : b) : Fin n → ℂ))ᵀ, c, ?_, ?_⟩
  · exact Matrix.linearIndependent_cols_iff_isUnit.1 (hli.comp _ e.injective)
  · ext i j
    rw [Matrix.mul_diagonal]
    have := congrFun (hc j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm (c j)] using this

variable {x : LocalCorrespondence.LF} {n : ℕ}

def chρ (d : ℂ) (hd : d ≠ 0) : x.W →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.scalar (Fin 1) (d ^ (-deg g))
  map_one' := by simp [F13_zero.deg_one']
  map_mul' g k := by rw [F13_zero.deg_mul, neg_add, zpow_add₀ hd, map_mul]

def chU (V : LocalCorrespondence.WD x n) (d : ℂ) (hd : d ≠ 0) (h : ∀ g, V.ρ g = 1 → d ^ (-deg g) = 1) : LocalCorrespondence.WD x 1 where
  ρ := chρ d hd
  N := 0
  smooth := by
    refine Subgroup.isOpen_mono (H₁ := V.ρ.ker) (H₂ := (chρ (x := x) d hd).ker) (fun g hg => ?_) V.smooth
    rw [MonoidHom.mem_ker] at hg ⊢
    show Matrix.scalar (Fin 1) _ = 1
    rw [h g hg, map_one]
  nil := IsNilpotent.zero
  rel g := by simp
  ss g := by
    rw [Module.End.isSemisimple_iff]
    intro p hp
    obtain ⟨q, hq⟩ := p.exists_isCompl
    refine ⟨q, fun v hv => ?_, hq⟩
    show Matrix.scalar (Fin 1) (d ^ (-deg g)) *ᵥ v ∈ q
    rw [show Matrix.scalar (Fin 1) (d ^ (-deg g)) *ᵥ v = (d ^ (-deg g)) • v by
      ext a; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]]
    exact q.smul_mem _ hv

theorem unr_toral {V : LocalCorrespondence.WD x n} (hV : V.Unr) {g0 : x.W} (h0 : deg g0 = -1) :
    ∃ U : Fin n → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ i, (U i).Unr := by
  obtain ⟨J, d, hJ, hd⟩ := exists_diag (V.ss g0)
  obtain ⟨J', hJ'⟩ := hJ
  subst hJ'
  have hdu : IsUnit (Matrix.diagonal d) := by
    have hg : IsUnit (V.ρ g0) := (Group.isUnit g0).map V.ρ
    have e : Matrix.diagonal d = (J'⁻¹).val * V.ρ g0 * J'.val := by rw [mul_assoc, hd, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e]
    exact ((J'⁻¹).isUnit.mul hg).mul J'.isUnit
  have hd0 : ∀ i, d i ≠ 0 := fun i => (Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 hdu) i).ne_zero
  have hpow : ∀ m : ℤ, V.ρ (g0 ^ m) * J'.val = J'.val * Matrix.diagonal (fun i => d i ^ m) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have e : Matrix.diagonal (fun i => d i ^ ((k : ℤ) + 1)) = Matrix.diagonal (fun i => d i ^ (k : ℤ)) * Matrix.diagonal d := by
        rw [Matrix.diagonal_mul_diagonal]; exact congrArg _ (funext fun i => zpow_add_one₀ (hd0 i) _)
      rw [_root_.zpow_add_one, map_mul, e, mul_assoc, hd, ← mul_assoc, ih, mul_assoc]
    | pred k ih =>
      have e : Matrix.diagonal (fun i => d i ^ (-(k : ℤ) - 1)) = Matrix.diagonal (fun i => d i ^ (-(k : ℤ))) * Matrix.diagonal (fun i => (d i)⁻¹) := by
        rw [Matrix.diagonal_mul_diagonal]; exact congrArg _ (funext fun i => zpow_sub_one₀ (hd0 i) _)
      have h1 : V.ρ g0⁻¹ * J'.val = J'.val * Matrix.diagonal (fun i => (d i)⁻¹) := by
        have h2 : V.ρ g0⁻¹ * (J'.val * Matrix.diagonal d) = J'.val := by
          rw [← hd, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
        have h3 : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          exact congrArg _ (funext fun i => mul_inv_cancel₀ (hd0 i))
        conv_rhs => rw [← h2]
        rw [mul_assoc, mul_assoc, h3, mul_one]
      rw [_root_.zpow_sub_one, map_mul, e, mul_assoc, h1, ← mul_assoc, ih, mul_assoc]
  have hρ : ∀ g, V.ρ g * J'.val = J'.val * Matrix.diagonal (fun i => d i ^ (-deg g)) := by
    intro g
    have e : V.ρ (g * (g0 ^ (-deg g))⁻¹) = 1 := F13_zero.rho_one hV (by
      rw [F13_zero.deg_mul, F13_zero.deg_inv, F13_zero.deg_zpow, h0]; ring)
    have e2 : V.ρ g = V.ρ (g0 ^ (-deg g)) := by
      conv_lhs => rw [← inv_mul_cancel_right g (g0 ^ (-deg g))]
      rw [map_mul, e, one_mul]
    rw [e2, hpow]
  have hker : ∀ i g, V.ρ g = 1 → d i ^ (-deg g) = 1 := fun i g hg => by
    have e := hρ g
    rw [hg, one_mul] at e
    have := congrFun (congrFun (J'.isUnit.mul_eq_left.1 e.symm) i) i
    rwa [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
  have hsum : LocalCorrespondence.WD.IsSum (fun i => chU V (d i) (hd0 i) (hker i)) 0 V := by
    refine F13_zero.sum_of_mat J'.val J'.isUnit ?_ fun g => ?_
    · rw [hV.1]; simp [chU]
    · rw [hρ g]
      simp [chU, chρ, F13_zero.cval]
  exact ⟨_, hsum, fun i => F13_zero.sum_unr hV hsum i⟩

end ArtinGaloisProofs.UnramifiedParameterAlgebra
