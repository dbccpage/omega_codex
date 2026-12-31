import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.MultiplicityLinearity
set_option autoImplicit false
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF
variable {x y : LocalCorrespondence.LF} {m n l : ℕ}

section la
variable {ι : Type} [Fintype ι] {d : ι → ℕ}

def bm (A : ∀ i, Module.End ℂ (Fin (d i) → ℂ)) : Module.End ℂ (∀ i, Fin (d i) → ℂ) :=
  LinearMap.pi fun i => (A i).comp (LinearMap.proj i)

theorem trace_blockDiagonal_eq_sum (A : ∀ i, Module.End ℂ (Fin (d i) → ℂ)) :
    LinearMap.trace ℂ _ (bm A) = ∑ i, LinearMap.trace ℂ _ (A i) := by
  let V := fun i => Fin (d i) → ℂ
  have h2 : bm A = ∑ i, (bm A ∘ₗ LinearMap.single ℂ V i) ∘ₗ LinearMap.proj i := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  ext v
  simp [bm, V]

def SumOfBlockMaps {n : ℕ} (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] Fin n → ℂ :=
  ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i

theorem sumMulVecMap_apply {n : ℕ} (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (v) : SumOfBlockMaps j v = ∑ i, j i *ᵥ v i := by
  simp [SumOfBlockMaps, LinearMap.sum_apply]

theorem sumMulVecMap_bijective {n : ℕ} {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (hn : n = ∑ i, d i)
    (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) : Function.Bijective (SumOfBlockMaps j) := by
  have hs : Function.Surjective (SumOfBlockMaps j) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 (h ▸ iSup_le fun i => ?_))
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single i a, ?_⟩
    rw [sumMulVecMap_apply, Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  simp [hn, Module.finrank_pi_fintype]

end la

def chr (V : WD x m) : x.W →* ℂˣ := ((detMonoidHom (n := Fin m) (R := ℂ)).comp V.ρ).toHomUnits

theorem chrApp (V : WD x m) (w) : (chr V w : ℂ) = (V.ρ w).det := rfl

theorem chrTr (h : m = 1) (V : WD x m) (w) : (chr V w : ℂ) = V.tr w := by
  subst h; simp [chrApp, WD.tr, det_fin_one, trace_fin_one]

theorem chrOpen (V : WD x m) : IsOpen {w | chr V w = 1} := by
  have e : (V.ρ.toHomUnits.ker : Set x.W) = {w | V.ρ w = 1} := by ext w; exact kerMem _ _
  have := Subgroup.isOpen_mono (H₁ := V.ρ.toHomUnits.ker) (H₂ := (chr V).ker) (fun w hw => by
    rw [kerMem] at hw; rw [MonoidHom.mem_ker, Units.ext_iff, chrApp, hw]; simp) (by rw [e]; exact V.smooth)
  exact this

theorem conjTr (T : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (A : Mat m) (B : Mat n) (a : ℂ)
    (h : ∀ v, B *ᵥ T v = a • T (A *ᵥ v)) : B.trace = a * A.trace := by
  rw [← trMv, ← trMv]
  have : B.mulVecLin = a • T.conj A.mulVecLin := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := T.surjective v
    simp [LinearEquiv.conj_apply, h]
  rw [this, map_smul, LinearMap.trace_conj', smul_eq_mul]

theorem sumTr {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) (w : x.W) : U.tr w = ∑ i, nrm (s i) w * (V i).tr w := by
  obtain ⟨hn, j, hj, hr⟩ := h
  let T := LinearEquiv.ofBijective (SumOfBlockMaps j) (sumMulVecMap_bijective hn hj)
  let A : ∀ i, Module.End ℂ (Fin (d i) → ℂ) := fun i => nrm (s i) w • ((V i).ρ w).mulVecLin
  have : (U.ρ w).mulVecLin = T.conj (bm A) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := T.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [T, LinearEquiv.ofBijective_apply, sumMulVecMap_apply, mulVecLin_apply, mulVec_sum,
      bm, LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.comp_apply, A, LinearMap.smul_apply, mulVec_smul, mulVec_mulVec, (hr _).2, smul_mulVec]
  show (U.ρ w).trace = _
  rw [← trMv, this, LinearMap.trace_conj', trace_blockDiagonal_eq_sum]
  simp [A, trMv, WD.tr]

theorem exists_linearEquiv_of_isTen_rank_one {V : WD x m} {c : WD x n} {U : WD x l} (hn : n = 1) (h : V.IsTensorProductWD c U) :
    ∃ T : (Fin m → ℂ) ≃ₗ[ℂ] (Fin l → ℂ), ∀ w v, U.ρ w *ᵥ T v = (chr c w : ℂ) • T (V.ρ w *ᵥ v) := by
  subst hn
  obtain ⟨rfl, t, ht, hr⟩ := h
  have hs : Function.Surjective (t.flip fun _ => (1 : ℂ)) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 (ht ▸ Submodule.span_le.2 ?_))
    rintro _ ⟨a, b, rfl⟩
    refine ⟨b 0 • a, ?_⟩
    have : b = b 0 • fun _ : Fin 1 => (1 : ℂ) := by funext i; simp [Subsingleton.elim i 0]
    conv_rhs => rw [this]
    simp
  have hb : Function.Bijective (t.flip fun _ => (1 : ℂ)) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hs, hs⟩
  refine ⟨LinearEquiv.ofBijective _ hb, fun w v => ?_⟩
  have : c.ρ w *ᵥ (fun _ : Fin 1 => (1 : ℂ)) = (chr c w : ℂ) • fun _ : Fin 1 => (1 : ℂ) := by
    funext i; simp [chrApp, det_fin_one, mulVec, dotProduct, Subsingleton.elim i 0]
  simp only [LinearEquiv.ofBijective_apply, LinearMap.flip_apply, ((hr v _).2 w), this, map_smul]

theorem tr_eq_chr_mul_tr_of_isTen {V : WD x m} {c : WD x n} {U : WD x l} (hn : n = 1) (h : V.IsTensorProductWD c U) (w : x.W) :
    U.tr w = (chr c w : ℂ) * V.tr w := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_of_isTen_rank_one hn h
  exact conjTr T _ _ _ (hT w)

theorem abel_of_isTen_rank_one {V : WD x m} {c : WD x n} {U : WD x l} (hn : n = 1) (h : V.IsTensorProductWD c U) (hV : ArtinGalois.Par.Abel V) :
    ArtinGalois.Par.Abel U := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_of_isTen_rank_one hn h
  intro a b
  refine Matrix.ext_of_mulVec_single fun k => ?_
  obtain ⟨u, hu⟩ := T.surjective (Pi.single k 1)
  rw [← hu, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mulVec_smul, mulVec_smul, hT, hT, mulVec_mulVec,
    mulVec_mulVec, hV a b, smul_smul, smul_smul, mul_comm]

theorem dualChr {V U : WD x n} (h : V.IsDual U) (w : x.W) : chr U w = (chr V w)⁻¹ := by
  obtain ⟨B, _, hB⟩ := h
  have := congrArg Matrix.det (hB w)
  rw [det_mul, det_mul, det_transpose] at this
  have hb : B.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  refine eq_inv_of_mul_eq_one_right (Units.ext ?_)
  show (V.ρ w).det * (U.ρ w).det = 1
  refine mul_left_cancel₀ hb ?_
  rw [mul_one]; linear_combination this

theorem resTr {e : Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) {w' w} (hw : e.Im w' w) :
    U.tr w' = V.tr w := by
  obtain ⟨X, _, hX⟩ := h
  have : U.ρ w' = X.val * V.ρ w * X⁻¹.val := by rw [← hX w' w hw, mul_assoc, Units.mul_inv, mul_one]
  rw [WD.tr, WD.tr, this, trace_units_conj]

theorem inertiaMultiplicity_le_of_isRes {e : Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) (μ : x.W →* ℂˣ) (μ' : y.W →* ℂˣ)
    (hμ : ∀ w', deg w' = 0 → ∃ w, deg w = 0 ∧ e.Im w' w ∧ μ' w' = μ w) : d V μ ≤ d U μ' := by
  obtain ⟨X, _, hX⟩ := h
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := X.val.mulVecLin
  refine LinearMap.finrank_le_finrank_of_injective (f := T.restrict ?_) ?_
  · intro v hv
    simp only [Submodule.mem_iInf, twFix] at hv ⊢
    intro w' hw'
    obtain ⟨w, hw, hI, e⟩ := hμ w' hw'
    conv_rhs => rw [← hv w hw]
    simp only [T, mulVecLin_apply, twApp, smul_mulVec, mulVec_mulVec, smul_mul_assoc, hX w' w hI, e, mulVec_smul]
  · intro a b e
    exact Subtype.ext (Matrix.mulVec_injective_of_isUnit X.isUnit (congrArg Subtype.val e))

theorem unrRho {V : WD x n} (h : V.inv = ⊤) {w : x.W} (hw : deg w = 0) : V.ρ w = 1 := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have : Pi.single k (1 : ℂ) ∈ V.inv := h ▸ Submodule.mem_top
  simp only [WD.inv, Submodule.mem_iInf] at this
  have := this w hw
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero] at this
  exact this

theorem unrTr {V : WD x n} (h : V.inv = ⊤) {w : x.W} (hw : deg w = 0) : V.tr w = n := by
  simp [WD.tr, unrRho h hw]

theorem unrAbel {V : WD x n} {Φ : x.W} (hΦ : deg Φ = -1) (h : V.inv = ⊤) : ArtinGalois.Par.Abel V := by
  intro a b
  have key : ∀ w, V.ρ w = V.ρ (Φ ^ (- deg w)) := fun w => by
    have h1 := unrRho h (show deg (w * Φ ^ deg w) = 0 by rw [dgMul, weil_deg_zpow, hΦ]; ring)
    rw [_root_.zpow_neg]
    calc V.ρ w = V.ρ (w * Φ ^ deg w) * V.ρ (Φ ^ deg w)⁻¹ := by rw [← map_mul, mul_inv_cancel_right]
      _ = _ := by rw [h1, one_mul]
  rw [key a, key b, ← map_mul, ← map_mul, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]

theorem unrOf (V : WD x n) {Φ : x.W} (hΦ : deg Φ = -1)
    (h : ∀ w w', deg w = deg w' → deg w < 0 → V.tr w = V.tr w') : V.inv = ⊤ := by
  have tr0 : ∀ s, deg s = 0 → V.tr s = n := by
    intro s hs
    set p := (V.ρ Φ).charpoly
    have h0 := Matrix.aeval_self_charpoly (V.ρ Φ)
    have hc : p.coeff 0 ≠ 0 := by
      intro e
      have hu : IsUnit (V.ρ Φ).det := (Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit Φ).map V.ρ)
      exact hu.ne_zero (by rw [det_eq_sign_charpoly_coeff, show (V.ρ Φ).charpoly.coeff 0 = 0 from e, mul_zero])
    have h2 : ∀ t, deg t = 0 → ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * V.tr (t * Φ ^ k) = 0 := by
      intro t _
      have := congrArg (fun A => (V.ρ t * A).trace) h0
      simp only [p, Polynomial.aeval_eq_sum_range, Finset.mul_sum, trace_sum, mul_zero, trace_zero, mul_smul_comm,
        trace_smul, smul_eq_mul] at this
      simpa only [p, WD.tr, map_mul, map_pow] using this
    have h3 : ∀ t, deg t = 0 → p.coeff 0 * V.tr t = - ∑ k ∈ Finset.range p.natDegree, p.coeff (k + 1) * V.tr (Φ ^ (k + 1)) := by
      intro t ht
      have := h2 t ht
      rw [Finset.sum_range_succ'] at this
      simp only [pow_zero, mul_one] at this
      rw [eq_neg_iff_add_eq_zero, add_comm, ← this]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h (t * Φ ^ (k + 1)) (Φ ^ (k + 1)) (by rw [dgMul, ht, zero_add]) (by rw [dgMul, ht, dgPow, hΦ]; push_cast; linarith)]
    have := (h3 s hs).trans (h3 1 weil_deg_one).symm
    rw [mul_left_cancel₀ hc this]
    simp [WD.tr]
  let V0 : WD x n :=
    { ρ := 1, N := 0, smooth := by simp, nil := IsNilpotent.zero, rel := by simp
      ss := fun w => by simp [Matrix.mulVecLin_one, Module.End.isSemisimple_id] }
  have h1 := (lin hΦ (fun b : Bool => if b then V else V0) (fun _ => 1) (fun _ => by simp) (fun b => if b then 1 else -1)).1
    fun w hw => by
      have := tr0 w hw
      simp [V0, WD.tr] at this ⊢
      simp [this]
  have h0 : d V0 1 = n := by
    unfold d
    rw [show (⨅ w, ⨅ _ : deg w = 0, LinearMap.ker (V0.ρ w - (((1 : x.W →* ℂˣ) w : ℂˣ) : ℂ) • (1 : Mat n)).mulVecLin) = ⊤ from
      eq_top_iff.2 fun v _ => by simp only [Submodule.mem_iInf, twFix]; intro w _; simp [twApp, V0]]
    simp
  have hd : d V 1 = n := by
    simp [h0] at h1
    exact_mod_cast (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h1) : (d V 1 : ℂ) = n)
  have e : V.inv = ⨅ w, ⨅ _ : deg w = 0, LinearMap.ker (V.ρ w - (((1 : x.W →* ℂˣ) w : ℂˣ) : ℂ) • (1 : Mat n)).mulVecLin := by
    simp [WD.inv]
  exact e.trans (Submodule.eq_top_of_finrank_eq (hd.trans (by simp)))

end ArtinGaloisProofs.e_e53
