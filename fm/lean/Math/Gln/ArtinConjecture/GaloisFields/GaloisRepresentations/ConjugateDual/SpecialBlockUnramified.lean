import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.SpecialBlockInvariants
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section sp
variable {x : LocalCorrespondence.LF} {m n k : ℕ} {W : WD x m} {U : WD x n} {j : Matrix (Fin n) (Fin m) ℂ}

theorem U_unr (hρ : ∀ w, U.ρ w * j = LocalCorrespondence.LF.nrm (-k / 2) w • (j * W.ρ w))
    (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k)) (hWu : ∀ w, LocalCorrespondence.LF.deg w = 0 → W.ρ w = 1)
    {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : U.ρ w = 1 := by
  refine rho_eq_one_of fun y => ?_
  obtain ⟨a, rfl⟩ := hb.2 y
  rw [rho_mulVec_comb hρ hw]
  congr 1
  funext l
  rw [hWu w hw, Matrix.one_mulVec]

theorem nrm_real (s : ℝ) (w : x.W) : LocalCorrespondence.LF.nrm (s : ℂ) w = (((x.q : ℝ) ^ ((LocalCorrespondence.LF.deg w : ℝ) * s) : ℝ) : ℂ) := by
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

theorem star_cf_eq_cf_inv {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) : star (cf x k k Φ) = cf x k 0 Φ⁻¹ := by
  have hq : (0 : ℝ) < x.q := by
    have : 0 < x.q := Nat.pos_of_ne_zero (by
      unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot)
    exact_mod_cast this
  have e1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := by simp
  have e2 : (-(k : ℂ) / 2) = ((-(k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have a1 : LocalCorrespondence.LF.nrm 1 Φ = (((x.q : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    rw [e1, nrm_real, hΦ]; norm_num
  have a2 : LocalCorrespondence.LF.nrm (-(k : ℂ) / 2) Φ = (((x.q : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [e2, nrm_real, hΦ]; congr 2; push_cast; ring
  have a3 : LocalCorrespondence.LF.nrm (-(k : ℂ) / 2) Φ⁻¹ = (((x.q : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [e2, nrm_real, deg_inv, hΦ]; congr 2; push_cast; ring
  unfold cf
  rw [a1, a2, a3, pow_zero, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem RF_dualWD_eq_map_star_of_unramified_block (hW : W.Irr) (hρ : ∀ w, U.ρ w * j = LocalCorrespondence.LF.nrm (-k / 2) w • (j * W.ρ w))
    (htop : U.N ^ (k + 1) * j = 0) (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k))
    (hWu : ∀ w, LocalCorrespondence.LF.deg w = 0 → W.ρ w = 1) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hd : ‖(W.ρ Φ).det‖ = 1) :
    InertiaInvariantFrobeniusRoots (dualWeilDeligne₃ U) Φ = (InertiaInvariantFrobeniusRoots U Φ).map star := by
  let f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (U.N ^ k * j).mulVecLin
  have fmem : ∀ b, f b ∈ U.inertiaInvariantsKerMonodromy := fun b => by
    rw [mem_inertiaInvariants_ker_iff]
    refine ⟨fun w hw => by rw [U_unr hρ hb hWu hw, Matrix.one_mulVec], ?_⟩
    show U.N *ᵥ ((U.N ^ k * j) *ᵥ b) = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', htop, Matrix.zero_mulVec]
  have fcomb : ∀ b, f b = ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k (Pi.single (Fin.last k) b) := fun b => by
    rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, Finset.sum_eq_single (Fin.last k) (fun l _ hl => by simp [hl]) (by simp)]
    simp [f]
  obtain ⟨E, hE⟩ : ∃ E : (Fin m → ℂ) ≃ₗ[ℂ] U.inertiaInvariantsKerMonodromy, ∀ b, (E b).1 = (U.N ^ k * j) *ᵥ b := ⟨LinearEquiv.ofBijective (f.codRestrict U.inertiaInvariantsKerMonodromy fmem)
    ⟨fun a b h => by
      have h' : f a = f b := congrArg Subtype.val h
      rw [fcomb, fcomb] at h'
      have := congrFun (hb.1 h') (Fin.last k)
      simpa using this,
     fun ⟨y, hy⟩ => by
      obtain ⟨b, rfl⟩ := exists_top_layer_of_monodromy_mulVec_eq_zero hb htop ((mem_inertiaInvariants_ker_iff U y).1 hy).2
      exact ⟨b, rfl⟩⟩, fun b => rfl⟩
  have hT : (U.ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN U Φ) =
      E.conj (cf x k k Φ • (W.ρ Φ).mulVecLin) := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    obtain ⟨b, rfl⟩ := E.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    show U.ρ Φ *ᵥ (E b).1 = (E _).1
    rw [hE, hE]
    show U.ρ Φ *ᵥ ((U.N ^ k * j) *ᵥ b) = (U.N ^ k * j) *ᵥ (cf x k k Φ • (W.ρ Φ *ᵥ b))
    rw [Matrix.mulVec_mulVec, WeilDeligneDictionary.WeilDeligneSpecial.B_rel Φ (hρ Φ) k, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul]
    rfl
  have R1 : InertiaInvariantFrobeniusRoots U Φ = ((W.ρ Φ).mulVecLin.charpoly.roots).map (cf x k k Φ * ·) := by
    unfold InertiaInvariantFrobeniusRoots
    rw [hT, LinearEquiv.charpoly_conj, roots_smul _ (by
      unfold cf; exact mul_ne_zero (pow_ne_zero _ (nrm_ne' _ _)) (nrm_ne' _ _))]
  let L := bottomFunctional hb
  let g : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (Lᵀ).mulVecLin
  have gmem : ∀ b, g b ∈ (dualWeilDeligne₃ U).inertiaInvariantsKerMonodromy := fun b => by
    rw [mem_inertiaInvariants_ker_iff]
    refine ⟨fun w hw => ?_, ?_⟩
    · show (U.ρ w⁻¹)ᵀ *ᵥ (Lᵀ *ᵥ b) = Lᵀ *ᵥ b
      rw [U_unr hρ hb hWu (by rw [deg_inv, hw, neg_zero]), Matrix.transpose_one, Matrix.one_mulVec]
    · show -(U.N)ᵀ *ᵥ (Lᵀ *ᵥ b) = 0
      rw [Matrix.mulVec_mulVec, Matrix.neg_mul, ← Matrix.transpose_mul, bottomFunctional_mul_monodromy hb htop]
      simp
  obtain ⟨E', hE'⟩ : ∃ E' : (Fin m → ℂ) ≃ₗ[ℂ] (dualWeilDeligne₃ U).inertiaInvariantsKerMonodromy, ∀ b, (E' b).1 = Lᵀ *ᵥ b := ⟨LinearEquiv.ofBijective (g.codRestrict _ gmem)
    ⟨fun a b h => by
      have h' := congrArg (fun y => jᵀ *ᵥ y) (congrArg Subtype.val h)
      simp only [LinearMap.codRestrict_apply, g, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul] at h'
      rw [show L * j = 1 from bottomFunctional_mul_eq_one hb, Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h'
      exact h',
     fun ⟨y, hy⟩ => by
      have hN : (U.N)ᵀ *ᵥ y = 0 := by
        have := ((mem_inertiaInvariants_ker_iff _ y).1 hy).2
        have e : (dualWeilDeligne₃ U).N *ᵥ y = -((U.N)ᵀ *ᵥ y) := by
          show -(U.N)ᵀ *ᵥ y = _
          rw [Matrix.neg_mulVec]
        rw [e, neg_eq_zero] at this
        exact this
      exact ⟨jᵀ *ᵥ y, Subtype.ext (bottomFunctional_transpose_mulVec_of_ker_monodromy hb htop hN)⟩⟩, fun b => rfl⟩
  have hLρ : L * U.ρ Φ⁻¹ = cf x k 0 Φ⁻¹ • (W.ρ Φ⁻¹ * L) := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    obtain ⟨a, rfl⟩ := hb.2 y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, rho_comb hρ, Matrix.smul_mulVec]
    rw [bottomFunctional_mulVec_comb, bottomFunctional_mulVec_comb]
    simp [Matrix.mulVec_smul]
  have hT' : ((dualWeilDeligne₃ U).ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN (dualWeilDeligne₃ U) Φ) =
      E'.conj (cf x k 0 Φ⁻¹ • ((W.ρ Φ⁻¹)ᵀ).mulVecLin) := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    obtain ⟨b, rfl⟩ := E'.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    show (U.ρ Φ⁻¹)ᵀ *ᵥ (E' b).1 = (E' _).1
    rw [hE', hE']
    show (U.ρ Φ⁻¹)ᵀ *ᵥ (Lᵀ *ᵥ b) = Lᵀ *ᵥ (cf x k 0 Φ⁻¹ • ((W.ρ Φ⁻¹)ᵀ *ᵥ b))
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLρ, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have R2 : InertiaInvariantFrobeniusRoots (dualWeilDeligne₃ U) Φ = (((W.ρ Φ⁻¹)ᵀ).mulVecLin.charpoly.roots).map (cf x k 0 Φ⁻¹ * ·) := by
    unfold InertiaInvariantFrobeniusRoots
    rw [hT', LinearEquiv.charpoly_conj, roots_smul _ (by
      unfold cf; exact mul_ne_zero (pow_ne_zero _ (nrm_ne' _ _)) (nrm_ne' _ _))]
  have R3 : ((W.ρ Φ⁻¹)ᵀ).mulVecLin.charpoly.roots = ((W.ρ Φ).mulVecLin.charpoly.roots).map (·⁻¹) := by
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_transpose, ← Matrix.charpoly_mulVecLin]
    refine roots_inv (W.ρ Φ).mulVecLin (W.ρ Φ⁻¹).mulVecLin ?_ ?_
    · refine LinearMap.ext fun y => ?_
      rw [Module.End.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, rho_mul_inv,
        Matrix.one_mulVec, Module.End.one_apply]
    · refine LinearMap.ext fun y => ?_
      rw [Module.End.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, rho_inv_mul,
        Matrix.one_mulVec, Module.End.one_apply]
  rw [R2, R3, R1, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun μ hμ => ?_
  have hμ' : μ ∈ (W.ρ Φ).charpoly.roots := by
    rwa [Matrix.charpoly_mulVecLin] at hμ
  obtain ⟨y, hy, he⟩ := eig_of_root' _ hμ'
  have h1 : ‖μ‖ = 1 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.norm_eig W hW Φ hΦ hd μ y hy (.inl he)
  have hinv : μ⁻¹ = star μ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
    simp [Complex.star_def]
  simp only [Function.comp_apply, star_mul', star_cf_eq_cf_inv hΦ, hinv]

end sp
end ArtinGaloisProofs.a12_b41
