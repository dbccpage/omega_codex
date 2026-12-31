import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SubspaceDeterminants
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.SubspaceDeterminants
variable {x : LocalCorrespondence.LF} {n : ℕ}

lemma deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := by simp [deg]
lemma deg_inv (a : x.W) : deg a⁻¹ = -deg a := by simp [deg]

lemma mem_inv {V : WD x n} {a : Fin n → ℂ} : a ∈ V.inv ↔ ∀ w : x.W, deg w = 0 → V.ρ w *ᵥ a = a := by
  simp [WD.inv, Submodule.mem_iInf, sub_eq_zero]

lemma inv_stab (V : WD x n) (u : x.W) : Stab (V.ρ u) V.inv := fun a ha => by
  rw [mem_inv] at ha ⊢
  intro w hw
  have h0 : deg (u⁻¹ * w * u) = 0 := by rw [deg_mul, deg_mul, deg_inv, hw]; ring
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, show w * u = u * (u⁻¹ * w * u) by group, map_mul,
    ← Matrix.mulVec_mulVec, ha _ h0]

lemma nrm_deg0 {w : x.W} (h : deg w = 0) (s : ℂ) : nrm s w = 1 := by simp [nrm, h]

lemma nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  have q0 : (x.q : ℂ) ≠ 0 := by
    have : x.q ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    exact_mod_cast this
  simp [nrm, Complex.cpow_eq_zero_iff, q0]

lemma inertiaMonodromyInvariants_stable (V : WD x n) (u : x.W) : Stab (V.ρ u) V.inertiaInvariantsKerMonodromy := fun a ha => ⟨inv_stab V u a ha.1, by
  have h0 : V.N *ᵥ a = 0 := ha.2
  have h := congrArg (· *ᵥ a) (V.rel u)
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, h0, Matrix.mulVec_zero] at h
  show V.N *ᵥ (V.ρ u *ᵥ a) = 0
  exact (smul_eq_zero.1 h.symm).resolve_left (nrm_ne 1 u)⟩

lemma detOn_smul_rho_mul (V : WD x n) (u : x.W) {c d : ℂ} (hcd : c * d = 1) {S : Submodule ℂ (Fin n → ℂ)}
    (h : ∀ u, Stab (V.ρ u) S) : detOn (c • V.ρ u) S * detOn (d • V.ρ u⁻¹) S = 1 := by
  rw [detOn_mul (stab_smul (h u) c) (stab_smul (h u⁻¹) d), Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul,
    mul_inv_cancel, map_one, hcd, one_smul, detOn_one]

def Im (V : WD x n) : Finset (LocalCorrespondence.Mat n) := (ArtinGaloisProofs.WeilDeligneUnramifiedTwist.finite_I V.ρ V.smooth).toFinset

lemma mem_Im {V : WD x n} {M : LocalCorrespondence.Mat n} : M ∈ Im V ↔ ∃ w : x.W, deg w = 0 ∧ V.ρ w = M := by
  simp [Im]

lemma Im_card (V : WD x n) : ((Im V).card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, mem_Im.2 ⟨1, by simp [deg], map_one _⟩⟩)

def pj (V : WD x n) : LocalCorrespondence.Mat n := ((Im V).card : ℂ)⁻¹ • ∑ M ∈ Im V, M

lemma inertiaProjector_mulVec_of_mem (V : WD x n) {a : Fin n → ℂ} (ha : a ∈ V.inv) : pj V *ᵥ a = a := by
  rw [pj, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.sum_congr rfl (fun M hM => ?_), Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Im_card V), one_smul]
  obtain ⟨w, hw, rfl⟩ := mem_Im.1 hM
  exact mem_inv.1 ha w hw

lemma range_inertiaProjector (V : WD x n) : LinearMap.range (pj V).mulVecLin = V.inv := by
  refine le_antisymm ?_ fun a ha => ⟨a, inertiaProjector_mulVec_of_mem V ha⟩
  rintro _ ⟨a, rfl⟩
  rw [mem_inv]
  intro w hw
  show V.ρ w *ᵥ (pj V *ᵥ a) = pj V *ᵥ a
  rw [Matrix.mulVec_mulVec, pj, Matrix.mul_smul, Finset.mul_sum]
  congr 2
  refine Finset.sum_nbij' (fun M => V.ρ w * M) (fun M => V.ρ w⁻¹ * M) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro M hM
    obtain ⟨v, hv, rfl⟩ := mem_Im.1 hM
    exact mem_Im.2 ⟨w * v, by rw [deg_mul, hw, hv]; rfl, map_mul _ _ _⟩
  · intro M hM
    obtain ⟨v, hv, rfl⟩ := mem_Im.1 hM
    exact mem_Im.2 ⟨w⁻¹ * v, by rw [deg_mul, deg_inv, hw, hv]; rfl, map_mul _ _ _⟩
  · intro M _; simp [← mul_assoc, ← map_mul]
  · intro M _; simp [← mul_assoc, ← map_mul]

lemma inertiaProjector_comm (V : WD x n) (u : x.W) : V.ρ u * pj V = pj V * V.ρ u := by
  rw [pj, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_nbij' (fun M => V.ρ u * M * V.ρ u⁻¹) (fun M => V.ρ u⁻¹ * M * V.ρ u) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨v, hv, rfl⟩ := mem_Im.1 hM
    exact mem_Im.2 ⟨u * v * u⁻¹, by rw [deg_mul, deg_mul, deg_inv, hv]; ring, by rw [map_mul, map_mul]⟩
  · intro M hM
    obtain ⟨v, hv, rfl⟩ := mem_Im.1 hM
    exact mem_Im.2 ⟨u⁻¹ * v * u, by rw [deg_mul, deg_mul, deg_inv, hv]; ring, by rw [map_mul, map_mul]⟩
  · intro M _
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · intro M _
    simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · intro M _
    show V.ρ u * M = V.ρ u * M * V.ρ u⁻¹ * V.ρ u
    rw [mul_assoc _ (V.ρ u⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]

lemma monodromy_mul_inertiaProjector (V : WD x n) : V.N * pj V = pj V * V.N := by
  rw [pj, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun M hM => ?_
  obtain ⟨v, hv, rfl⟩ := mem_Im.1 hM
  rw [V.rel v, nrm_deg0 hv, one_smul]

lemma rel_inv {V : WD x n} {u : x.W} : V.ρ u * (V.N * pj V) = nrm 1 u • (V.N * pj V * V.ρ u) := by
  rw [← mul_assoc, V.rel u, Matrix.smul_mul, mul_assoc, inertiaProjector_comm V u, ← mul_assoc]

lemma ratio_range (V : WD x n) (u : x.W) {c : ℂ} (hc : c ≠ 0) :
    detOn (c • V.ρ u) V.inv / detOn (c • V.ρ u) V.inertiaInvariantsKerMonodromy =
      detOn ((c / nrm 1 u) • V.ρ u) (LinearMap.range (V.N * pj V).mulVecLin) := by
  have hne : detOn (c • V.ρ u) V.inertiaInvariantsKerMonodromy ≠ 0 :=
    left_ne_zero_of_mul_eq_one (detOn_smul_rho_mul V u (mul_inv_cancel₀ hc) (inertiaMonodromyInvariants_stable V))
  have hN : V.N * (c • V.ρ u) = (nrm 1 u)⁻¹ • ((c • V.ρ u) * V.N) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, V.rel u, smul_comm c (nrm 1 u), smul_smul, inv_mul_cancel₀ (nrm_ne 1 u),
      one_smul]
  rw [div_eq_iff hne, detOn_split hN (stab_smul (inv_stab V u) c), smul_smul, inv_mul_eq_div,
    Matrix.mulVecLin_mul, LinearMap.range_comp, range_inertiaProjector, mul_comm]
  rfl

lemma range_neg (M : LocalCorrespondence.Mat n) : LinearMap.range (-M).mulVecLin = LinearMap.range M.mulVecLin := by
  ext a
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor <;> rintro ⟨b, rfl⟩ <;> exact ⟨-b, by simp [Matrix.neg_mulVec, Matrix.mulVec_neg]⟩

lemma ratio_dual {R V : WD x n} (h : R.IsDual V) (u : x.W) :
    detOn ((-1 : ℂ) • R.ρ u) R.inv / detOn ((-1 : ℂ) • R.ρ u) R.inertiaInvariantsKerMonodromy *
      (detOn ((-nrm 1 u) • V.ρ u) V.inv / detOn ((-nrm 1 u) • V.ρ u) V.inertiaInvariantsKerMonodromy) = 1 := by
  obtain ⟨B, hBN, hB⟩ := h
  have hr := nrm_ne (x := x) 1 u
  have hVρ : ∀ w, B.val * V.ρ w = (R.ρ w⁻¹)ᵀ * B.val := fun w => by
    have := congrArg ((R.ρ w⁻¹)ᵀ * ·) (hB w)
    simp only [← mul_assoc, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one,
      one_mul] at this
    exact this
  have hP : (pj R)ᵀ * B.val = B.val * pj V := by
    rw [pj, pj, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_sum, Finset.sum_mul,
      Finset.mul_sum]
    have e : ∀ M ∈ Im V, ∃ w : x.W, deg w = 0 ∧ V.ρ w = M := fun M hM => mem_Im.1 hM
    let T : LocalCorrespondence.Mat n → LocalCorrespondence.Mat n := fun M => B⁻¹.val * Mᵀ * B.val
    let T' : LocalCorrespondence.Mat n → LocalCorrespondence.Mat n := fun M => (B.val * M * B⁻¹.val)ᵀ
    have t1 : ∀ w, T (R.ρ w⁻¹) = V.ρ w := fun w => by
      show B⁻¹.val * (R.ρ w⁻¹)ᵀ * B.val = _
      rw [mul_assoc, ← hVρ, ← mul_assoc, Units.inv_mul, one_mul]
    have t2 : ∀ M, T' (T M) = M := fun M => by
      show (B.val * (B⁻¹.val * Mᵀ * B.val) * B⁻¹.val)ᵀ = M
      rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one,
        Matrix.transpose_transpose]
    have t3 : ∀ M, T (T' M) = M := fun M => by simp [T, T', mul_assoc]
    have m1 : ∀ M ∈ Im R, T M ∈ Im V := fun M hM => by
      obtain ⟨w, hw, rfl⟩ := mem_Im.1 hM
      exact mem_Im.2 ⟨w⁻¹, by rw [deg_inv, hw]; rfl, by rw [← t1, inv_inv]⟩
    have m2 : ∀ M ∈ Im V, T' M ∈ Im R := fun M hM => by
      obtain ⟨w, hw, rfl⟩ := mem_Im.1 hM
      exact mem_Im.2 ⟨w⁻¹, by rw [deg_inv, hw]; rfl, by rw [← t1 w, t2]⟩
    have hc : (Im R).card = (Im V).card :=
      Finset.card_nbij' T T' m1 m2 (fun M _ => t2 M) (fun M _ => t3 M)
    rw [hc]
    congr 1
    refine Finset.sum_nbij' T T' m1 m2 (fun M _ => t2 M) (fun M _ => t3 M) fun M _ => ?_
    simp [T, ← mul_assoc]
  have hK : B.val * (V.N * pj V) = -((R.N * pj R)ᵀ * B.val) := by
    have hN : B.val * V.N = -(R.Nᵀ * B.val) := by rw [hBN, neg_neg]
    rw [← mul_assoc, hN, neg_mul, mul_assoc, ← hP, ← mul_assoc, ← Matrix.transpose_mul, ← monodromy_mul_inertiaProjector R]
  rw [ratio_range R u (neg_ne_zero.2 one_ne_zero), ratio_range V u (neg_ne_zero.2 hr), neg_div (nrm 1 u) (nrm 1 u),
    div_self hr]
  have hs : Stab ((-1 : ℂ) • V.ρ u) (LinearMap.range (V.N * pj V).mulVecLin) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨(-nrm 1 u) • (V.ρ u *ᵥ a), ?_⟩
    simp [Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.smul_mulVec, rel_inv, Matrix.mul_assoc]
  rw [← detOn_conj (A' := (-1 : ℂ) • (R.ρ u⁻¹)ᵀ) B (by rw [Matrix.smul_mul, Matrix.mul_smul, hVρ]) hs,
    ← LinearMap.range_comp, ← Matrix.mulVecLin_mul, hK, ← neg_mul, Matrix.mulVecLin_mul (-(R.N * pj R)ᵀ) B.val,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 B.isUnit)), range_neg,
    detOn_transpose (nrm_ne 1 u⁻¹) rel_inv]
  refine detOn_smul_rho_mul R u ?_ fun v => ?_
  · have : nrm (x := x) 1 u * nrm 1 u⁻¹ = 1 := by
      rw [nrm, nrm, ← Complex.cpow_add _ _ (by
        have : x.q ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
        exact_mod_cast this), deg_inv]
      simp
    rw [div_mul_div_comm, this]; norm_num
  · rintro _ ⟨a, rfl⟩
    exact ⟨nrm 1 v • (R.ρ v *ᵥ a), by simp [Matrix.mulVec_mulVec, rel_inv, Matrix.smul_mulVec, Matrix.mul_assoc]⟩

end ArtinGaloisProofs.SubspaceDeterminants
