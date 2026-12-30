import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.UnramifiedCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OldFormDetection
open LocalCorrespondence (WD)
open ArtinGaloisProofs.BaseChangeFibres (unramifiedCharacter unramifiedCharacter_zero unramifiedCharacter_frob)
open ArtinGaloisProofs.l4 (degHom deg_eq deg_mul deg_zpow ofChar)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem isOpen_unramifiedCharacter (z : ℂˣ) : IsOpen {w : x.W | ((Units.coeHom ℂ).comp (unramifiedCharacter z)) w = 1} := by
  have h : Continuous (degHom x) := continuous_snd.comp continuous_subtype_val
  have e : {w : x.W | ((Units.coeHom ℂ).comp (unramifiedCharacter z)) w = 1} =
      (degHom x) ⁻¹' {k | ((z ^ (-k.toAdd) : ℂˣ) : ℂ) = 1} := rfl
  rw [e]
  exact (isOpen_discrete _).preimage h

def unramifiedCharWD (z : ℂˣ) : WD x 1 := ofChar ((Units.coeHom ℂ).comp (unramifiedCharacter z)) (isOpen_unramifiedCharacter z)

theorem unramifiedCharWD_ρ (z : ℂˣ) (w : x.W) : (unramifiedCharWD z).ρ w 0 0 = unramifiedCharacter z w := by simp [unramifiedCharWD, ofChar]

theorem unramifiedCharWD_N (z : ℂˣ) : (unramifiedCharWD (x := x) z).N = 0 := by simp [unramifiedCharWD, ofChar]

theorem unramifiedCharWD_unr (z : ℂˣ) : (unramifiedCharWD (x := x) z).Unr :=
  ArtinGaloisProofs.f42.unr_iff.2 ⟨unramifiedCharWD_N z, fun w hw => by simp [unramifiedCharWD_ρ, unramifiedCharacter_zero z w hw]⟩

def Diag (V : WD x n) (z : Fin n → ℂˣ) : Prop :=
  V.N = 0 ∧ ∃ J : GL (Fin n) ℂ, ∀ w, V.ρ w * J.val = J.val * diagonal fun k => (unramifiedCharacter (z k) w : ℂ)

theorem deg_zero_rho {V : WD x n} (hV : V.Unr) {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : V.ρ w = 1 := by
  have h : ∀ v : Fin n → ℂ, v ∈ V.inv := fun v => by rw [hV.2]; trivial
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := h v
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at this
  have := this w hw
  simpa [Matrix.sub_mulVec, sub_eq_zero] using this

theorem diag_of_unr {V : WD x n} (hV : V.Unr) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) : ∃ z : Fin n → ℂˣ, Diag V z := by
  set f : Module.End ℂ (Fin n → ℂ) := (V.ρ Φ).mulVecLin
  have hsp : Submodule.span ℂ {v | ∃ μ : ℂ, v ∈ f.eigenspace μ} = ⊤ := by
    rw [eq_top_iff, ← (V.ss Φ).iSup_eigenspace_eq_top]
    exact iSup_le fun μ v hv => Submodule.subset_span ⟨μ, hv⟩
  let B := Module.Basis.ofSpan hsp.ge
  haveI : Fintype _ := FiniteDimensional.fintypeBasisIndex B
  let B' := B.reindex (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]))
  have hB : ∀ k, ∃ μ : ℂ, B' k ∈ f.eigenspace μ := fun k => by
    have := Module.Basis.ofSpan_subset hsp.ge (Set.mem_range_self ((Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun])).symm k))
    simpa [B', B] using this
  choose μ hμ using hB
  let M : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix B'
  have hM : IsUnit M := by
    haveI := (Pi.basisFun ℂ (Fin n)).invertibleToMatrix B'
    exact isUnit_of_invertible M
  obtain ⟨J, hJ⟩ := hM
  have he : V.ρ Φ * J.val = J.val * diagonal μ := by
    ext a k
    rw [Matrix.mul_diagonal, hJ]
    have := congrFun (Module.End.mem_eigenspace_iff.1 (hμ k)) a
    simpa [f, M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix, mul_comm] using this
  let g : x.W →* (Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun w => J⁻¹.val * V.ρ w * J.val
      map_one' := by simp
      map_mul' := fun u v => by
        rw [map_mul]
        simp only [mul_assoc, Units.mul_inv_cancel_left] }
  have hg : g Φ = diagonal μ := by
    show J⁻¹.val * V.ρ Φ * J.val = _
    rw [mul_assoc, he, ← mul_assoc, Units.inv_mul, one_mul]
  have hμ0 : ∀ k, μ k ≠ 0 := fun k hk => by
    have hu : IsUnit (g Φ) := (Group.isUnit Φ).map g
    rw [hg, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hu
    exact hu k (Finset.mem_univ k) hk
  let d : x.W →* (Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun w => diagonal fun k => (unramifiedCharacter (Units.mk0 (μ k) (hμ0 k)) w : ℂ)
      map_one' := by simp
      map_mul' := fun u v => by simp [Matrix.diagonal_mul_diagonal] }
  have key : g.toHomUnits = d.toHomUnits := MonoidHom.ext fun w => by
    have h1 : g.toHomUnits Φ = d.toHomUnits Φ := by
      ext1; show g Φ = d Φ
      rw [hg]
      simp [d, unramifiedCharacter_frob _ hΦ]
    have h0 : LocalCorrespondence.LF.deg (Φ ^ LocalCorrespondence.LF.deg w * w) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
    have h2 : g.toHomUnits (Φ ^ LocalCorrespondence.LF.deg w * w) = d.toHomUnits (Φ ^ LocalCorrespondence.LF.deg w * w) := by
      ext1; show g _ = d _
      simp [g, d, deg_zero_rho hV h0, unramifiedCharacter_zero _ _ h0]
    rwa [map_mul, map_mul, map_zpow, map_zpow, h1, mul_left_cancel_iff] at h2
  refine ⟨fun k => Units.mk0 (μ k) (hμ0 k), hV.1, J, fun w => ?_⟩
  have := congrArg Units.val (DFunLike.congr_fun key w)
  change J⁻¹.val * V.ρ w * J.val = d w at this
  show _ = J.val * d w
  rw [← this, mul_assoc, Units.mul_inv_cancel_left]

theorem diag_roots {V : WD x n} {z : Fin n → ℂˣ} (h : Diag V z) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    (V.ρ Φ).charpoly.roots = Finset.univ.val.map fun k => (z k : ℂ) := by
  obtain ⟨-, J, hJ⟩ := h
  have : V.ρ Φ = J.val * diagonal (fun k => (z k : ℂ)) * J⁻¹.val := by
    have e := hJ Φ
    simp only [unramifiedCharacter_frob _ hΦ] at e
    rw [← e, mul_assoc, Units.mul_inv, mul_one]
  rw [this, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun k _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Multiset.bind_singleton]

theorem diag_perm {V : WD x n} {z z' : Fin n → ℂˣ} (h : Diag V z)
    (he : Finset.univ.val.map (fun k => (z k : ℂ)) = Finset.univ.val.map fun k => (z' k : ℂ)) : Diag V z' := by
  have hf : ∀ y : ℂ, Fintype.card {k // (z' k : ℂ) = y} = Fintype.card {k // (z k : ℂ) = y} := fun y => by
    have := congrArg (Multiset.count y) he
    simp only [Multiset.count_map] at this
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val, eq_comm (b := y)]
    exact this.symm
  let σ : Fin n ≃ Fin n := Equiv.ofFiberEquiv fun y => Fintype.equivOfCardEq (hf y)
  have hσ : ∀ k, z (σ k) = z' k := fun k => Units.ext (Equiv.ofFiberEquiv_map (f := fun k => (z' k : ℂ)) (g := fun k => (z k : ℂ)) (fun y => Fintype.equivOfCardEq (hf y)) k)
  obtain ⟨hN, J, hJ⟩ := h
  refine ⟨hN, ⟨J.val.submatrix id σ, J⁻¹.val.submatrix σ id, ?_, ?_⟩, fun w => ?_⟩
  · rw [Matrix.submatrix_mul_equiv]; simp
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Units.inv_mul, Matrix.submatrix_one_equiv]
  · ext a k
    have := congrFun (congrFun (hJ w) a) (σ k)
    rw [Matrix.mul_diagonal, hσ] at this
    rw [Matrix.mul_diagonal]
    exact this

theorem diag_sum {V : WD x n} {z : Fin n → ℂˣ} (h : Diag V z) : WD.IsSum (fun k => unramifiedCharWD (z k)) 0 V := by
  obtain ⟨hN, J, hJ⟩ := h
  refine ⟨by simp, fun k => Matrix.of fun a _ => J.val a k, ?_, fun k => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro v _
    have : v = ∑ k, (J⁻¹.val *ᵥ v) k • fun a => J.val a k := by
      ext a
      have e : J.val *ᵥ (J⁻¹.val *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      conv_lhs => rw [← e]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun k _ => ?_
    refine (le_iSup (fun k : Fin n => LinearMap.range (Matrix.of fun a (_ : Fin 1) => J.val a k).mulVecLin) k) ?_
    exact ⟨fun _ => (J⁻¹.val *ᵥ v) k, by ext a; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
  · simp [hN, unramifiedCharWD_N]
  · rw [Pi.zero_apply, ArtinGaloisProofs.f42.nrm_zero, one_smul]
    ext a c
    have := congrFun (congrFun (hJ w) a) k
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    rw [Fin.fin_one_eq_zero c, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, unramifiedCharWD_ρ]
    exact this

theorem diag_dual_exists {V : WD x n} {z : Fin n → ℂˣ} (h : Diag V z) :
    ∃ V' : WD x n, WD.IsDual V V' := by
  obtain ⟨hN, J, hJ⟩ := h
  let d : x.W →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun w => diagonal fun k => (unramifiedCharacter (z k)⁻¹ w : ℂ)
      map_one' := by simp
      map_mul' := fun u v => by simp [Matrix.diagonal_mul_diagonal] }
  refine ⟨{ ρ := d, N := 0, smooth := ?_, nil := IsNilpotent.zero, rel := fun w => by simp, ss := fun w => ?_ },
    ⟨(J⁻¹.val)ᵀ, J.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, by simp [hN], fun w => ?_⟩
  · have hc : Continuous (degHom x) := continuous_snd.comp continuous_subtype_val
    have e : {w : x.W | d w = 1} = (degHom x) ⁻¹' {m | (diagonal fun k => (((z k)⁻¹ ^ (-m.toAdd) : ℂˣ) : ℂ)) = 1} := rfl
    rw [e]
    exact (isOpen_discrete _).preimage hc
  · let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear (J.val).mulVecLin (J⁻¹.val).mulVecLin
      (by rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one])
    refine (LinearEquiv.isSemisimple_iff _ (V.ρ w⁻¹).mulVecLin e ?_).2 (V.ss _)
    show (J.val).mulVecLin ∘ₗ (d w).mulVecLin = (V.ρ w⁻¹).mulVecLin ∘ₗ (J.val).mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hJ w⁻¹]
    simp [d, unramifiedCharacter, deg_eq, map_inv]
  · show (V.ρ w)ᵀ * (J⁻¹.val)ᵀ * diagonal (fun k => (unramifiedCharacter (z k)⁻¹ w : ℂ)) = (J⁻¹.val)ᵀ
    have e : J⁻¹.val * V.ρ w = diagonal (fun k => (unramifiedCharacter (z k) w : ℂ)) * J⁻¹.val := by
      have e1 := congrArg (fun M => J⁻¹.val * M * J⁻¹.val) (hJ w)
      simp only [← mul_assoc, Units.inv_mul, one_mul] at e1
      rwa [mul_assoc _ J.val, Units.mul_inv, mul_one] at e1
    rw [← Matrix.transpose_mul, e, Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc,
      Matrix.diagonal_mul_diagonal]
    convert mul_one (J⁻¹.val)ᵀ using 2
    rw [← Matrix.diagonal_one]
    congr 1
    funext k
    rw [← Units.val_mul, show unramifiedCharacter (z k) w * unramifiedCharacter (z k)⁻¹ w = 1 by simp [unramifiedCharacter, _root_.inv_zpow], Units.val_one]

theorem diag_dual {V V' : WD x n} {z : Fin n → ℂˣ} (h : Diag V z) (hV : WD.IsDual V V') :
    Diag V' (fun k => (z k)⁻¹) := by
  obtain ⟨hN, J, hJ⟩ := h
  obtain ⟨B, hBN, hB⟩ := hV
  refine ⟨?_, ?_⟩
  · rw [hN, Matrix.transpose_zero, zero_mul, eq_comm, neg_eq_zero] at hBN
    exact (Units.mul_right_eq_zero B).1 hBN
  · let Jt : GL (Fin n) ℂ := ⟨J.valᵀ, (J⁻¹.val)ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
    refine ⟨(Jt * B)⁻¹, fun w => ?_⟩
    have e : diagonal (fun k => (unramifiedCharacter (z k) w : ℂ)) * (Jt * B).val * V'.ρ w = (Jt * B).val := by
      rw [Units.val_mul, ← mul_assoc, show diagonal (fun k => (unramifiedCharacter (z k) w : ℂ)) * Jt.val = Jt.val * (V.ρ w)ᵀ by
        show _ * J.valᵀ = J.valᵀ * _
        rw [← Matrix.transpose_mul, hJ w, Matrix.transpose_mul, Matrix.diagonal_transpose], mul_assoc, mul_assoc,
        ← mul_assoc (V.ρ w)ᵀ, hB]
    have e2 : (Jt * B).val * V'.ρ w = diagonal (fun k => (unramifiedCharacter (z k)⁻¹ w : ℂ)) * (Jt * B).val := by
      conv_rhs => rw [← e]
      rw [← mul_assoc, ← mul_assoc, Matrix.diagonal_mul_diagonal]
      have h1 : (fun i => (unramifiedCharacter (z i)⁻¹ w : ℂ) * (unramifiedCharacter (z i) w : ℂ)) = fun _ => 1 := funext fun i => by
        rw [← Units.val_mul, show unramifiedCharacter (z i)⁻¹ w * unramifiedCharacter (z i) w = 1 by simp [unramifiedCharacter, _root_.inv_zpow], Units.val_one]
      rw [h1, Matrix.diagonal_one, one_mul, Units.val_mul]
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, e2, mul_assoc, Units.mul_inv, mul_one]

end ArtinGaloisProofs.OldFormDetection
