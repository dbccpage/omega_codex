import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.Equivariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingKirillovForms
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} {Q : QS G} {n r : ℕ}

def lastRowFunction (Q : QS G) (n : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g : Q.x.G r) (xr : Fin r → Q.y.K) : ℂ :=
  Q.SplitPartialOrbitalIntegral n r Φ g.val 1 xr

set_option maxHeartbeats 400000 in
theorem sX_mul_sX_eq_sX_add (X Y : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r X * Q.sX n r Y = Q.sX n r (X + Y) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun c _ hc => ?_) (by simp)]
    · simp [QS.sX]
    · by_cases hi : r ≤ i.val
      · simp [QS.sX, hc, Nat.not_lt.2 hi]
      · simp [QS.sX, Ne.symm hc, hi]
  · by_cases h : r ≤ i.val ∧ j.val < r
    · rw [Fintype.sum_eq_add i j hij fun c hc => ?_]
      · simp only [QS.sX, Matrix.of_apply, if_true, one_mul, mul_one, if_neg hij, dif_pos h, Pi.add_apply, map_add, mul_add]
        exact add_comm _ _
      · by_cases hc' : r ≤ c.val
        · simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm hc.1), dif_neg (show ¬(r ≤ i.val ∧ c.val < r) by omega), zero_mul]
        · simp only [QS.sX, Matrix.of_apply, if_neg hc.2, dif_neg (show ¬(r ≤ c.val ∧ j.val < r) by omega), mul_zero]
    · rw [Finset.sum_eq_zero fun c _ => ?_]
      · simp [QS.sX, hij, h]
      · by_cases hc : i = c
        · subst hc; simp [QS.sX, hij, h]
        · by_cases hc' : r ≤ i.val ∧ c.val < r
          · have : c ≠ j := fun e => h ⟨hc'.1, e ▸ hc'.2⟩
            simp [QS.sX, this, Nat.not_le.2 hc'.2]
          · simp [QS.sX, hc, hc']

theorem sX_zero_eq_one₂ : Q.sX n r 0 = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [QS.sX, h, Matrix.one_apply]

theorem isUnit_sX (X : Fin (n - r) → Fin r → Q.y.K) : IsUnit (Q.sX n r X) :=
  ⟨⟨Q.sX n r X, Q.sX n r (-X), by rw [sX_mul_sX_eq_sX_add, add_neg_cancel, sX_zero_eq_one₂], by rw [sX_mul_sX_eq_sX_add, neg_add_cancel, sX_zero_eq_one₂]⟩, rfl⟩

theorem isUnit_lowerRightUnitriangular (u : QL.Tri (n - r) → Q.x.K) : IsUnit (Q.lrU n r u) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
  have ht : (Q.lrU n r u).BlockTriangular id := fun i j (h : j < i) => by
    have h1 : i ≠ j := h.ne'
    have h2 : ¬(r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val) := fun c => by
      have := Fin.lt_def.1 h; omega
    simp only [QS.lrU, Matrix.of_apply, if_neg h1, dif_neg h2]
  rw [Matrix.det_of_upperTriangular ht]
  simp [QS.lrU]

variable {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}

theorem upperLeftBlockEmbed_continuous₂ : Continuous fun a : Matrix (Fin r) (Fin r) Q.x.K => (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i.val < r ∧ j.val < r
  · simpa [upperLeftBlockEmbed, h] using continuous_id.matrix_elem _ _
  · simpa [upperLeftBlockEmbed, h] using continuous_const

theorem isLocallyConstant_lastRowFunction (hr : r < n) (hT : Q.Test ω Φ) : IsLocallyConstant (lastRowFunction (r := r) Q n Φ) := by
  obtain ⟨⟨V, hV, hinv⟩, -, -⟩ := hT
  refine ArtinGaloisProofs.SupercuspidalFixedPlace.lc_right (V := {k : Q.x.G r | upperLeftBlockEmbed n k.val ∈ V} ∩ ↑(SymplecticTransfer.IntegralGLSubgroup Q.x.v (Fin r))) (inter_mem ?_ (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _))) fun g k hk => ?_
  · refine (upperLeftBlockEmbed_continuous₂.comp Units.continuous_val).continuousAt.preimage_mem_nhds ?_
    simpa [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂] using hV
  funext xr
  simp only [lastRowFunction, QS.SplitPartialOrbitalIntegral, Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup hk.2, mul_one, upperLeftBlockEmbed_mul₅ Q hr.le,
    ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂, ← Matrix.mul_assoc, Matrix.mul_inv_rev]
  congr 1
  refine integral_congr_ae (.of_forall fun p => congrArg (· * _) ?_)
  have h1 : (1 : Matrix (Fin n) (Fin n) Q.x.K) ∈ V := mem_of_mem_nhds hV
  simpa [Matrix.mul_assoc] using
    hinv ((upperLeftBlockEmbed n g.val)⁻¹ * (Q.lrU n r p.2)⁻¹ * Q.sX n r _) (upperLeftBlockEmbed n k.val) 1 hk.1 h1 ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_upperLeftBlockEmbed Q hr.le k)) (by simp)

theorem isLocallyConstant_lastRowFunction_apply (hr : r < n) (hT : Q.Test ω Φ) (g : Q.x.G r) : IsLocallyConstant (lastRowFunction Q n Φ g) := by
  obtain ⟨⟨V, hV, hinv⟩, -, -⟩ := hT
  let R : (Fin r → Q.y.K) → Fin (n - r) → Fin r → Q.y.K := fun d i => if i.val < n - r - 1 then 0 else d
  have hc : Continuous fun d => Q.sX n r (R d) := by
    refine continuous_matrix fun i j => ?_
    by_cases h : i ≠ j ∧ r ≤ i.val ∧ j.val < r
    · by_cases hl : i.val - r < n - r - 1
      · simpa [QS.sX, R, h.1, h.2, hl] using continuous_const
      · simp [QS.sX, R, h.1, h.2, hl]
        exact continuous_const.mul (Q.e.cont.comp (continuous_apply _))
    · by_cases e : i = j
      · simpa [QS.sX, e] using continuous_const
      · have : ¬(r ≤ i.val ∧ j.val < r) := fun c => h ⟨e, c⟩
        simpa [QS.sX, e, this] using continuous_const
  have h0 : R 0 = 0 := funext fun i => by simp [R]
  have hN : {d | Q.sX n r (R d) ∈ V} ∈ 𝓝 0 := hc.continuousAt.preimage_mem_nhds (by rw [h0, sX_zero_eq_one₂]; exact hV)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have ht : Tendsto (fun b => b - a) (𝓝 a) (𝓝 0) := by
    have := (show Continuous fun b : Fin r → Q.y.K => b - a from continuous_id.sub continuous_const).tendsto a
    rwa [sub_self] at this
  filter_upwards [ht hN] with b hb
  simp only [lastRowFunction, QS.SplitPartialOrbitalIntegral, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂, Matrix.mul_one]
  congr 1
  refine integral_congr_ae (.of_forall fun p => congrArg (· * _) ?_)
  have h1 : (1 : Matrix (Fin n) (Fin n) Q.x.K) ∈ V := mem_of_mem_nhds hV
  set L := Q.lrU n r p.2 * upperLeftBlockEmbed n g.val
  set X := fun (c : Fin r → Q.y.K) (i : Fin (n - r)) => if h : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else c
  have e : X b = X a + R (b - a) := funext fun i => by
    simp only [X, R, Pi.add_apply]; split_ifs <;> simp
  show Φ (L⁻¹ * Q.sX n r (X b)) = Φ (L⁻¹ * Q.sX n r (X a))
  rw [e, ← sX_mul_sX_eq_sX_add, ← Matrix.mul_assoc]
  simpa using hinv (L⁻¹ * Q.sX n r (X a)) 1 _ h1 hb (by simp) ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sX _))

theorem box_cpt (B : ℝ) : IsCompact {g : Q.x.G r | (∀ i j, ‖g.val i j‖ ≤ B) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ B} := by
  have hK : IsCompact {M : Matrix (Fin r) (Fin r) Q.x.K | ∀ i j, ‖M i j‖ ≤ B} := by
    have := isCompact_univ_pi (s := fun _ : Fin r => Set.univ.pi fun _ : Fin r => Metric.closedBall (0 : Q.x.K) B)
      fun i => isCompact_univ_pi fun j => isCompact_closedBall 0 B
    refine (this.image (f := Matrix.of) (by exact continuous_id)).of_isClosed_subset ?_ fun M hM => ?_
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (continuous_norm.comp (continuous_id.matrix_elem i j)) continuous_const
    · exact ⟨fun i j => M i j, fun i _ j _ => mem_closedBall_zero_iff.2 (hM i j), rfl⟩
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hK.prod (hK.image MulOpposite.continuous_op)) |>.of_isClosed_subset (by
      simp only [Set.setOf_and, Set.setOf_forall]
      exact (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le (continuous_norm.comp (Units.continuous_val.matrix_elem i j)) continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le (continuous_norm.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j)) continuous_const))
    fun g hg => ⟨hg.1, _, hg.2, rfl⟩

theorem phi_supp (hr : r < n) (hT : Q.Test ω Φ) :
    ∃ B : ℝ, ∀ (g : Q.x.G r) (xr : Fin r → Q.y.K), lastRowFunction Q n Φ g xr ≠ 0 →
      ((∀ i j, ‖g.val i j‖ ≤ B) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ B) ∧ ∀ i, ‖xr i‖ ≤ B := by
  obtain ⟨-, ⟨C, hC, hCu, hsup⟩, -⟩ := hT
  have b1 : ∀ i j, ∃ B, ∀ M ∈ C, ‖M i j‖ ≤ B ∧ ‖M⁻¹ i j‖ ≤ B := fun i j => by
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (continuous_id.matrix_elem i j).continuousOn
    obtain ⟨B', hB'⟩ := hC.exists_bound_of_continuousOn (f := fun M => M⁻¹ i j) fun M hM => by
      have h1 : ContinuousAt Inv.inv M := continuousAt_matrix_inv M (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hCu M hM).ne_zero)
      exact (((continuous_id.matrix_elem i j).continuousAt).comp h1).continuousWithinAt
    exact ⟨max B B', fun M hM => ⟨(hB M hM).trans (le_max_left _ _), (hB' M hM).trans (le_max_right _ _)⟩⟩
  choose Bf hBf using b1
  obtain ⟨A, hA⟩ : ∃ A, ∀ i j, Bf i j ≤ A :=
    ⟨∑ i, ∑ j, |Bf i j|, fun i j => le_trans (le_abs_self _) <| le_trans
      (Finset.single_le_sum (f := fun j => |Bf i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i => ∑ j, |Bf i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))⟩
  set R := max 1 A
  set c := ‖(2 : Q.x.K) * Q.dv‖
  have c0 : 0 < c := norm_pos_iff.2 (ArtinGaloisProofs.SupercuspidalFixedPlace.two_mul_dv_ne_zero Q)
  refine ⟨max (R * R) ((r : ℝ) * (R * R) * (R * R) / c), fun g xr h => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K),
      Φ ((Q.lrU n r p.2 * upperLeftBlockEmbed n g.val)⁻¹ * Q.sX n r (fun i => if h : i.val < n - r - 1 then
        (fun c => p.1 (⟨i.val, h⟩, c)) else xr)) ≠ 0 := by
    by_contra! hall
    apply h
    simp [lastRowFunction, QS.SplitPartialOrbitalIntegral, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂, hall]
  set X := fun i : Fin (n - r) => if h : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else xr
  set L := Q.lrU n r p.2 * upperLeftBlockEmbed n g.val with hL
  set N := L⁻¹ * Q.sX n r X
  have uL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).1 ((isUnit_lowerRightUnitriangular _).mul (isUnit_upperLeftBlockEmbed Q hr.le g))
  have LN : L * N = Q.sX n r X := Matrix.mul_nonsing_inv_cancel_left _ _ uL
  set M := Q.sX n r (-X) * L
  have MN : M * N = 1 := by rw [Matrix.mul_assoc, LN, sX_mul_sX_eq_sX_add, neg_add_cancel, sX_zero_eq_one₂]
  obtain ⟨-, z, hz⟩ := hsup N hp
  have z0 : (z : Q.x.K) ≠ 0 := z.ne_zero
  have hzi : ((z : Q.x.K) • N)⁻¹ = (z : Q.x.K)⁻¹ • M :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ z0, MN, one_smul])
  have e1 : ∀ i j, ‖(z : Q.x.K)‖ * ‖N i j‖ ≤ R := fun i j => by
    have := ((hBf i j _ hz).1.trans (hA i j)).trans (le_max_right 1 A)
    rwa [Matrix.smul_apply, smul_eq_mul, norm_mul] at this
  have e2 : ∀ i j, ‖(z : Q.x.K)‖⁻¹ * ‖M i j‖ ≤ R := fun i j => by
    have := ((hBf i j _ hz).2.trans (hA i j)).trans (le_max_right 1 A)
    rwa [hzi, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv] at this
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : ¬ l.val < r := by show ¬ n - 1 < r; omega
  have Lrow : ∀ j, L l j = if l = j then 1 else 0 := fun j => by
    rw [hL, lowerRightUnitriangular_mul_upperLeftBlockEmbed_comm, Matrix.mul_apply, Finset.sum_eq_single l (fun c _ hc => by simp [upperLeftBlockEmbed, hl, Ne.symm hc]) (by simp)]
    by_cases e : l = j
    · subst e; simp [upperLeftBlockEmbed, hl, QS.lrU]
    · have : ¬(r ≤ l.val ∧ r ≤ j.val ∧ l.val < j.val) := fun c => by
        have : n - 1 < j.val := c.2.2
        omega
      simp only [upperLeftBlockEmbed, QS.lrU, Matrix.of_apply, dif_neg (show ¬(l.val < r ∧ l.val < r) by omega), if_true, one_mul,
        if_neg e, dif_neg this]
  have Lup : ∀ i : Fin n, i.val < r → ∀ j, L i j = upperLeftBlockEmbed n g.val i j := fun i hi j => by
    rw [hL, Matrix.mul_apply, Finset.sum_eq_single i (fun c _ hc => by simp [QS.lrU, Ne.symm hc, hi]) (by simp)]
    simp [QS.lrU]
  have Lcol : ∀ i j : Fin n, j.val < r → L i j = upperLeftBlockEmbed n g.val i j := fun i j hj => by
    rw [hL, lowerRightUnitriangular_mul_upperLeftBlockEmbed_comm, Matrix.mul_apply, Finset.sum_eq_single j (fun c _ hc => by simp [QS.lrU, hc, Nat.not_le.2 hj]) (by simp)]
    simp [QS.lrU]
  have Nll : N l l = 1 := by
    have := congrFun (congrFun LN l) l
    rw [Matrix.mul_apply] at this
    simpa [Lrow, QS.sX] using this
  have Mll : M l l = 1 := by
    show (Q.sX n r (-X) * L) l l = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single l (fun c _ hc => ?_) (by simp), Lrow]
    · simp [QS.sX]
    · by_cases hcr : c.val < r
      · rw [Lup c hcr]; simp [upperLeftBlockEmbed, hl, hc]
      · simp [QS.sX, Ne.symm hc, hcr]
  have zu : ‖(z : Q.x.K)‖ ≤ R := by simpa [Nll] using e1 l l
  have zl : ‖(z : Q.x.K)‖⁻¹ ≤ R := by simpa [Mll] using e2 l l
  have zp : 0 < ‖(z : Q.x.K)‖ := norm_pos_iff.2 z0
  have R0 : (0 : ℝ) ≤ R := zero_le_one.trans (le_max_left _ _)
  have bN : ∀ i j, ‖N i j‖ ≤ R * R := fun i j => by
    calc ‖N i j‖ = ‖(z : Q.x.K)‖⁻¹ * (‖(z : Q.x.K)‖ * ‖N i j‖) := (inv_mul_cancel_left₀ zp.ne' _).symm
      _ ≤ R * R := mul_le_mul zl (e1 i j) (by positivity) R0
  have bM : ∀ i j, ‖M i j‖ ≤ R * R := fun i j => by
    calc ‖M i j‖ = ‖(z : Q.x.K)‖ * (‖(z : Q.x.K)‖⁻¹ * ‖M i j‖) := (mul_inv_cancel_left₀ zp.ne' _).symm
      _ ≤ R * R := mul_le_mul zu (e2 i j) (by positivity) R0
  let q := Fin.castLE hr.le
  have hg : ∀ i j, g.val i j = M (q i) (q j) := fun i j => by
    show _ = (Q.sX n r (-X) * L) (q i) (q j)
    rw [Matrix.mul_apply, Finset.sum_eq_single (q i) (fun c _ hc => by simp [QS.sX, Ne.symm hc, q]) (by simp),
      Lup (q i) i.isLt]
    simp [QS.sX, upperLeftBlockEmbed, q]
  have hgN : g.val * N.submatrix q q = 1 := Matrix.ext fun i j => by
    have := congrFun (congrFun LN (q i)) (q j)
    rw [Matrix.mul_apply, ← Fintype.sum_of_injective q (Fin.castLE_injective hr.le)
      (fun c => L (q i) (q c) * N (q c) (q j)) _ (fun c hc => ?_) fun _ => rfl] at this
    · refine Eq.trans ?_ (this.trans ?_)
      · rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun c _ => by simp [Lup (q i) i.isLt, upperLeftBlockEmbed, q]
      · simp [QS.sX, q, Matrix.one_apply, Nat.not_le.2 i.isLt]
    · have hcr : ¬ c.val < r := fun e => hc ⟨⟨c.val, e⟩, rfl⟩
      rw [Lup (q i) i.isLt]
      simp [upperLeftBlockEmbed, q, hcr, show q i ≠ c from fun e => hcr (e ▸ i.isLt)]
  have hgi : (g⁻¹).val = N.submatrix q q := by
    rw [Matrix.coe_units_inv]; exact Matrix.inv_eq_right_inv hgN
  refine ⟨⟨fun i j => (hg i j ▸ bM _ _).trans (le_max_left _ _),
    fun i j => (le_of_eq_of_le (by rw [hgi]; rfl) (bN (q i) (q j))).trans (le_max_left _ _)⟩, fun i => le_trans ?_ (le_max_right _ _)⟩
  rw [le_div_iff₀ c0]
  let v : Fin r → Q.x.K := fun j => 2 * Q.dv * Q.e.f (xr j)
  have hv : ∀ j, (v ᵥ* g.val) j = -M l (q j) := fun j => by
    show _ = -(Q.sX n r (-X) * L) l (q j)
    rw [Matrix.mul_apply, ← Fintype.sum_of_injective q (Fin.castLE_injective hr.le)
      (fun c => Q.sX n r (-X) l (q c) * L (q c) (q j)) _ (fun c hc => ?_) fun _ => rfl]
    · rw [← Finset.sum_neg_distrib, vecMul, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Lcol _ _ j.isLt]
      have : l ≠ q c := fun e => hl (e ▸ c.isLt)
      simp [QS.sX, this, upperLeftBlockEmbed, q, v, X, Nat.le_of_not_lt hl, show ¬ l.val - r < n - r - 1 by show ¬ n - 1 - r < _; omega]
    · have hcr : ¬ c.val < r := fun e => hc ⟨⟨c.val, e⟩, rfl⟩
      rw [Lcol _ _ j.isLt]
      simp [upperLeftBlockEmbed, q, hcr, show c ≠ q j from fun e => hcr (e ▸ j.isLt)]
  have : v i = ∑ j, (v ᵥ* g.val) j * (g⁻¹).val j i := by
    show _ = ((v ᵥ* g.val) ᵥ* (g⁻¹).val) i
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  calc ‖xr i‖ * c = ‖v i‖ := by rw [norm_mul, ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1, mul_comm]
    _ ≤ ∑ j, ‖(v ᵥ* g.val) j * (g⁻¹).val j i‖ := this ▸ norm_sum_le _ _
    _ ≤ ∑ _j : Fin r, (R * R) * (R * R) := Finset.sum_le_sum fun j _ => by
      rw [norm_mul, hv, norm_neg, hgi]
      exact mul_le_mul (bM _ _) (bN _ _) (norm_nonneg _) (by positivity)
    _ = _ := by simp [Finset.sum_const]; ring

end ArtinGaloisProofs.SplitPlaceFold
