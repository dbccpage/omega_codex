import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.CongruenceSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.EllipticFormTranslates
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

section iso
variable {w w' : RamanujanSelberg.Pl K} (cl : w'.adicCompletion K ≃+* w.adicCompletion K) (hI : Isometry cl)
include hI

theorem cl_norm (x : w'.adicCompletion K) : ‖cl x‖ = ‖x‖ := hI.norm_map_of_map_zero (map_zero cl) x

theorem cl_symm_norm (y : w.adicCompletion K) : ‖cl.symm y‖ = ‖y‖ := by
  rw [← cl_norm cl hI, RingEquiv.apply_symm_apply]

def clO : w'.adicCompletionIntegers K ≃+* w.adicCompletionIntegers K where
  toFun x := ⟨cl x, (SymplecticTransfer.mem_int_iff _).2 (by rw [cl_norm cl hI]; exact (SymplecticTransfer.mem_int_iff _).1 x.2)⟩
  invFun y := ⟨cl.symm y, (SymplecticTransfer.mem_int_iff _).2 (by rw [cl_symm_norm cl hI]; exact (SymplecticTransfer.mem_int_iff _).1 y.2)⟩
  left_inv x := Subtype.ext (cl.symm_apply_apply _)
  right_inv y := Subtype.ext (cl.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul cl _ _)
  map_add' x y := Subtype.ext (map_add cl _ _)

theorem integersTransport_coe (x : w'.adicCompletionIntegers K) : ((clO cl hI x : w.adicCompletionIntegers K) : w.adicCompletion K) = cl x := rfl

def rc : IsLocalRing.ResidueField (w'.adicCompletionIntegers K) ≃+* IsLocalRing.ResidueField (w.adicCompletionIntegers K) :=
  IsLocalRing.ResidueField.mapEquiv (clO cl hI)

theorem rc_res (x : w'.adicCompletionIntegers K) :
    IsLocalRing.residue _ (clO cl hI x) = rc cl hI (IsLocalRing.residue _ x) := by
  have : IsLocalHom (clO cl hI).toRingHom := ⟨fun a ha => by simpa using ha.map (clO cl hI).symm.toRingHom⟩
  exact (IsLocalRing.ResidueField.map_residue (clO cl hI).toRingHom x).symm

theorem residueCard_eq : SymplecticTransfer.qv w' = SymplecticTransfer.qv w := by
  have a1 : ‖cl (SymplecticTransfer.unif w').val‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
    rw [← SymplecticTransfer.norm_lt_one_iff, cl_norm cl hI, SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w')
  have a2 : ‖cl.symm (SymplecticTransfer.unif w).val‖ ≤ (SymplecticTransfer.qv w')⁻¹ := by
    rw [← SymplecticTransfer.norm_lt_one_iff, cl_symm_norm cl hI, SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  rw [cl_norm cl hI, SymplecticTransfer.norm_unif] at a1
  rw [cl_symm_norm cl hI, SymplecticTransfer.norm_unif] at a2
  have h1 := SymplecticTransfer.residueCard_pos₃ w
  have h2 := SymplecticTransfer.residueCard_pos₃ w'
  exact inv_inj.1 (le_antisymm a1 a2)

theorem unif_symm {ϖ : (w.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) :
    RamanujanSelberg.Unif w' (Units.map cl.symm.toRingHom.toMonoidHom ϖ) := by
  have hn : ‖(Units.map cl.symm.toRingHom.toMonoidHom ϖ).val‖ = (SymplecticTransfer.qv w')⁻¹ := by
    show ‖cl.symm ϖ.val‖ = _
    rw [cl_symm_norm cl hI, norm_unif hϖ, residueCard_eq cl hI]
  set x := (Units.map cl.symm.toRingHom.toMonoidHom ϖ).val
  have hx : x ≠ 0 := (Units.map cl.symm.toRingHom.toMonoidHom ϖ).ne_zero
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  have e := SymplecticTransfer.norm_of_val w' hk
  rw [hn, ← zpow_neg_one] at e
  have hk1 : k = -1 := ((zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w') (SymplecticTransfer.one_lt_residueCard₇ w').ne') e).symm
  show Valued.v x = WithZero.exp (-1 : ℤ)
  rw [hk, hk1]

theorem isCongruenceElement_map {ϖ' : (w'.adicCompletion K)ˣ} {ϖ : (w.adicCompletion K)ˣ} (hc : cl ϖ'.val = ϖ.val) {m : ℕ}
    {g : GL (Fin n) (w'.adicCompletion K)} {X : Matrix (Fin n) (Fin n) (w'.adicCompletionIntegers K)}
    (h : IsCongruenceElement ϖ' m g X) : IsCongruenceElement ϖ m (Matrix.GeneralLinearGroup.map cl.toRingHom g) (X.map (clO cl hI)) := by
  unfold IsCongruenceElement at h ⊢
  refine Matrix.ext fun i j => ?_
  show cl (g.val i j) = _
  rw [h]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul, map_pow, hc,
    integersTransport_coe, Matrix.one_apply]
  split_ifs <;> simp
end iso

section star
variable {w : RamanujanSelberg.Pl K}

theorem val_eq_of_isCongruenceElement {ϖ : (w.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {m : ℕ} {g : GL (Fin n) (w.adicCompletion K)}
    {X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)} (h : IsCongruenceElement ϖ m g X) :
    g.val = (1 + (⟨ϖ.val, unif_int hϖ⟩ : w.adicCompletionIntegers K) ^ m • X).map (w.adicCompletionIntegers K).subtype := by
  rw [h]
  refine Matrix.ext fun i j => ?_
  simp [Matrix.one_apply]
  split_ifs <;> simp

theorem isCongruenceElement_starGL {ϖ : (w.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {m : ℕ} (hm : 0 < m) {g : GL (Fin n) (w.adicCompletion K)}
    {X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)} (h : IsCongruenceElement ϖ m g X) :
    ∃ Z, IsCongruenceElement ϖ m (SymplecticTransfer.starGL g) Z ∧
      Z.map (IsLocalRing.residue _) = -((X.map (IsLocalRing.residue _))ᵀ.submatrix Fin.rev Fin.rev) := by
  have hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m := (mem_principalCongruenceSubgroupGL_iff₂ hϖ hm g).2 ⟨X, h⟩
  obtain ⟨W, hW⟩ := (mem_principalCongruenceSubgroupGL_iff₂ hϖ hm g⁻¹).1 (inv_mem hg)
  set P : w.adicCompletionIntegers K := ⟨ϖ.val, unif_int hϖ⟩ ^ m with hP
  have hP0 : P ≠ 0 := by
    intro h0
    have : ((P : w.adicCompletionIntegers K) : w.adicCompletion K) = 0 := by rw [h0]; rfl
    rw [hP, SubmonoidClass.coe_pow] at this
    exact pow_ne_zero m ϖ.ne_zero this
  have hPr : IsLocalRing.residue _ P = 0 := by
    rw [hP, map_pow, unif_res hϖ, zero_pow hm.ne']
  have inj : Function.Injective (fun M : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K) =>
      M.map (w.adicCompletionIntegers K).subtype) := Matrix.map_injective Subtype.val_injective
  have e1 : (1 + P • X) * (1 + P • W) = 1 := inj (by
    show ((1 + P • X) * (1 + P • W)).map (w.adicCompletionIntegers K).subtype = (1 : Matrix _ _ _).map _
    rw [Matrix.map_mul, ← val_eq_of_isCongruenceElement hϖ h, ← val_eq_of_isCongruenceElement hϖ hW, Matrix.map_one _ (map_zero _) (map_one _)]
    exact g.mul_inv)
  have e2 : P • (X + W + P • (X * W)) = 0 := by
    have : (1 + P • X) * (1 + P • W) = 1 + P • (X + W + P • (X * W)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]
      abel
    rw [this] at e1
    exact add_eq_left.1 e1
  have e3 : X + W + P • (X * W) = 0 := (smul_eq_zero.1 e2).resolve_left hP0
  have e4 : W.map (IsLocalRing.residue _) = -(X.map (IsLocalRing.residue _)) := by
    refine Matrix.ext fun i j => ?_
    have := congrArg (IsLocalRing.residue (w.adicCompletionIntegers K)) (congrFun (congrFun e3 i) j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hPr, zero_mul, add_zero,
      Matrix.zero_apply, map_zero] at this
    simp only [Matrix.map_apply, Matrix.neg_apply]
    exact eq_neg_of_add_eq_zero_right this
  refine ⟨Wᵀ.submatrix Fin.rev Fin.rev, ?_, ?_⟩
  · unfold IsCongruenceElement at hW ⊢
    show ((g⁻¹).val)ᵀ.submatrix Fin.rev Fin.rev = _
    rw [hW]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, Fin.rev_inj]
    simp only [eq_comm]
  · refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e4 (Fin.rev j)) (Fin.rev i)
    simpa only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply] using this
end star

section tr
variable {R : Type} [CommRing R]

theorem tr_rev (A M : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (A * Mᵀ.submatrix Fin.rev Fin.rev) = Matrix.trace (Aᵀ.submatrix Fin.rev Fin.rev * M) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine (Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_))
  refine (Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_))
  simp [Fin.rev_rev]
end tr

end ArtinGaloisProofs.EllipticFormTranslates
