import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeLevels
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LastRowIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.RightInvariance
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_iter
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n r : ℕ}

def Inv (r c : ℕ) (δ P R : ℝ) (F : x.G n → ℂ) : Prop :=
  ∀ g h : x.G n, AveragedInvarianceShape r c δ P R (h.val - 1) → F (g * h) = F g

theorem nhds_ball {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} (hV : V₀ ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖(M - 1) i j‖ ≤ δ) → M ∈ V₀ := by
  let e : (Fin n → Fin n → x.K) → Matrix (Fin n) (Fin n) x.K := fun X => 1 + Matrix.of X
  have he : Continuous e := continuous_const.add continuous_id
  have e0 : e 0 = 1 := add_zero _
  have : e ⁻¹' V₀ ∈ 𝓝 0 := he.continuousAt.preimage_mem_nhds (e0.symm ▸ hV)
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 this
  refine ⟨η / 2, half_pos hη, fun M hM => ?_⟩
  have h1 : (fun i j => (M - 1) i j) ∈ Metric.ball (0 : Fin n → Fin n → x.K) η := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ (half_lt_self hη)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => hM i j
  have h2 := hb h1
  simp only [Set.mem_preimage, e] at h2
  rwa [show (1 : Matrix (Fin n) (Fin n) x.K) + Matrix.of (fun i j => (M - 1) i j) = M from add_sub_cancel 1 M] at h2

theorem eval_mul_columnUnipotent {c : ℕ} (hc : r ≤ c) (W : x.G n → ℂ) (g : x.G n) (z : Fin r → x.K) :
    LocalCorrespondence.ev W (g.val * upperUnipotentColumn n r c z) = W (g * ColumnBlockUnipotent n hc z) := by
  rw [nCol_eq hc, ← Units.val_mul, ev_val]

theorem col_eq (D : LocalCorrespondence.Ms x) {c : ℕ} (hc : r ≤ c) (l : ℕ) (W : x.G n → ℂ) (g : x.G n) :
    columnAverage D n r c l W g = ∫ z in VectorClosedBall x r ((x.q : ℝ) ^ l), W (g * ColumnBlockUnipotent n hc z) ∂mu D (Fin r) := by
  unfold columnAverage
  rw [set_eq _ (by positivity)]
  simp only [eval_mul_columnUnipotent hc]

theorem flat_inv (D : LocalCorrespondence.Ms x) {r' L : ℕ} (hr : r' + 1 < n) {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδρ : δ ≤ ρ)
    (hψ : ∀ b, ‖b‖ ≤ ρ → D.ψ b = 1) {W : x.G n → ℂ}
    (hW : ∀ g h : x.G n, (∀ i j, ‖(h.val - 1) i j‖ ≤ δ) → W (g * h) = W g) :
    Inv (r' + 1) (r' + 1) δ ((x.q : ℝ) ^ L) ((x.q : ℝ) ^ L) (twistedColumnAverage D n r' L W) := by
  intro g h hh
  have hq : 1 ≤ (x.q : ℝ) := (SymplecticTransfer.one_lt_residueCard₇ x.v).le
  have hP : 1 ≤ (x.q : ℝ) ^ L := one_le_pow₀ hq
  have e : ∀ g : x.G n, twistedColumnAverage D n r' L W g = ∫ z in VectorClosedBall x (r' + 1) ((x.q : ℝ) ^ L),
      (D.ψ (-(z (Fin.last r'))) : ℂ) * W (g * ColumnBlockUnipotent n (le_refl (r' + 1)) z) ∂mu D (Fin (r' + 1)) := fun g => by
    unfold twistedColumnAverage
    rw [set_eq _ (by positivity)]
    simp only [eval_mul_columnUnipotent (le_refl (r' + 1))]
  rw [e, e]
  refine inv_step D (c := ⟨r' + 1, hr⟩) le_rfl hδ hδ1 hP le_rfl
    (F := W) (fun g h hp => hW g h fun i j => (hp i j).2.2.2)
    (φ := fun z => (D.ψ (-(z (Fin.last r'))) : ℂ)) (fun z w hw => ?_) g h hh
  rw [mul_div_assoc, div_self (zero_lt_one.trans_le hP).ne', mul_one] at hw
  have h1 : D.ψ (-(w (Fin.last r'))) = 1 :=
    hψ _ (by rw [norm_neg]; exact ((norm_le_pi_norm w _).trans hw).trans hδρ)
  show ((D.ψ (-((z + w) (Fin.last r'))) : Circle) : ℂ) = _
  rw [Pi.add_apply, neg_add, AddChar.map_add_eq_mul, h1, mul_one]

theorem col_inv (D : LocalCorrespondence.Ms x) {c₀ c : ℕ} (h₀ : r ≤ c₀) (hc : c₀ < c) (hcn : c < n) {δ P R₀ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hP : 1 ≤ P) (hR₀ : P ≤ R₀) {l : ℕ} (hl : R₀ ≤ (x.q : ℝ) ^ l) {F : x.G n → ℂ}
    (hF : Inv r c₀ δ P R₀ F) : Inv r c δ P ((x.q : ℝ) ^ l) (columnAverage D n r c l F) := by
  intro g h hh
  have hrc : r ≤ c := h₀.trans hc.le
  rw [col_eq D hrc, col_eq D hrc]
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have := inv_step D (c := ⟨c, hcn⟩) hrc hδ hδ1 hP (hR₀.trans hl) (F := F)
    (fun g h hp => hF g h (shp_of_pre h₀ hc hδ.le hP0 (hP0.trans_le hR₀) hl hp)) (φ := fun _ => 1) (fun _ _ _ => rfl) g h hh
  simpa using this

theorem whittakerUnipotentIntegral_succ_column (hA : WhittakerOrbitalStep) (D : LocalCorrespondence.Ms x) {ρ : ℝ} (hρ : 0 < ρ) (hψ1 : ∀ b, ‖b‖ ≤ ρ → D.ψ b = 1)
    (hψ2 : ∃ b, ‖b‖ ≤ ρ * x.q ∧ D.ψ b ≠ 1) {σ : LocalCorrespondence.Irr x n} {F : x.G n → ℂ} (hFW : F ∈ σ.Wh D.ψ) {i : ℕ}
    (hi : r + i + 1 < n) {δ P R : ℝ} (hδ : 0 ≤ δ) (hP : 1 ≤ P) (hR : 1 ≤ R) (hF : Inv r (r + i) δ P R F) {l : ℕ}
    (hl : ρ / (x.q : ℝ) ^ l ≤ δ / (R * P)) (a : x.G r) :
    WhittakerUnipotentIntegral D n r (r + i) (fun g => LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n a.val)) =
      ((‖a.val.det‖ : ℝ) : ℂ) *
        WhittakerUnipotentIntegral D n r (r + i + 1) (fun g => LocalCorrespondence.ev (columnAverage D n r (r + i + 1) l F) (g.val * upperLeftBlockEmbed n a.val)) := by
  have hq : 0 < (x.q : ℝ) := SymplecticTransfer.residueCard_pos₃ x.v
  have hT : 0 < (x.q : ℝ) ^ l := pow_pos hq l
  set s : ℝ := ρ / (x.q : ℝ) ^ l with hsdef
  have hs : 0 < s := div_pos hρ hT
  have hrn : r ≤ n := by omega
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hrj : r ≤ r + i + 1 := by omega
  have key := hA x D n r (r + i + 1) (by omega) hi σ F hFW _ (ind_lc (x := x) (r := r) hs.ne') (ind_supp (x := x) (r := r) s) a
  have eL : ∀ g : x.G n, (∫ v, (VectorClosedBall x r s).indicator (fun _ => (1 : ℂ)) v *
      LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n a.val * lowerUnipotentRow n r (r + i + 1) v) ∂mu D (Fin r)) =
      vol D r s * LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n a.val) := fun g => by
    rw [← int_ind]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    show _ * _ = _
    by_cases hv : v ∈ VectorClosedBall x r s
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, one_mul, nRow_eq,
        show upperLeftBlockEmbed n a.val = (UpperLeftBlockUnit hrn a).val from rfl, ← Units.val_mul, ← Units.val_mul, ev_val, ev_val]
      refine hF _ _ fun p t => ?_
      rw [← nRow_eq]
      simp only [lowerUnipotentRow, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
      by_cases h1 : p = t
      · simp only [h1, if_true, sub_self, norm_zero]
        exact ⟨fun _ _ => trivial, fun _ _ => by positivity, fun _ _ => by positivity, fun _ => by positivity, hδ⟩
      · simp only [if_neg h1, sub_zero]
        by_cases h2 : p.val + 1 = r + i + 1 ∧ t.val < r
        · rw [dif_pos h2]
          have hb := ((mem_vectorClosedBall hs.le).1 hv ⟨t.val, h2.2⟩).trans hl
          refine ⟨fun _ u => absurd u (by omega), fun u => absurd u (by omega), fun _ _ => hb, fun _ => ?_, ?_⟩
          · exact hb.trans (div_le_div_of_nonneg_left hδ hR0 (le_mul_of_one_le_right hR0.le hP))
          · exact hb.trans (div_le_self hδ (le_trans hR (le_mul_of_one_le_right hR0.le hP)))
        · rw [dif_neg h2, norm_zero]
          exact ⟨fun _ _ => rfl, fun _ _ => by positivity, fun _ _ => by positivity, fun _ => by positivity, hδ⟩
    · simp [hv]
  have eR : ∀ g : x.G n, (∫ z, (∫ v, (VectorClosedBall x r s).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ)
      ∂mu D (Fin r)) * LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n a.val * upperUnipotentColumn n r (r + i + 1) z) ∂mu D (Fin r)) =
      vol D r s * LocalCorrespondence.ev (columnAverage D n r (r + i + 1) l F) (g.val * upperLeftBlockEmbed n a.val) := fun g => by
    simp only [hsdef, int_psi D hρ hψ1 hψ2 l]
    rw [show upperLeftBlockEmbed n a.val = (UpperLeftBlockUnit hrn a).val from rfl, ← Units.val_mul, ev_val, col_eq D hrj,
      ← integral_indicator (measurableSet_vectorClosedBall _), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show _ * _ = _ * _
    by_cases hz : z ∈ VectorClosedBall x r ((x.q : ℝ) ^ l)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, eval_mul_columnUnipotent hrj]
    · simp [hz]
  erw [show (fun g : x.G n => _) = _ from funext eL, show (fun g : x.G n => _) = _ from funext eR] at key
  have pull : ∀ (k : ℕ) (G : x.G n → ℂ), WhittakerUnipotentIntegral D n r k (fun g => vol D r s * G g) = vol D r s * WhittakerUnipotentIntegral D n r k G :=
    fun k G => by simp only [WhittakerUnipotentIntegral, nLow_eq, ev_val, integral_const_mul]
  rw [pull, pull, show r + i + 1 - 1 = r + i by omega, mul_left_comm] at key
  exact mul_left_cancel₀ (vol_ne D hs) key

set_option maxHeartbeats 800000 in
theorem iter (hA : WhittakerOrbitalStep) (hwh : WhittakerAverageMemModel) (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ) (hn : 2 * (r' + 1) < n)
    (V₀ : Set (Matrix (Fin n) (Fin n) x.K)) (hV : V₀ ∈ 𝓝 1) : ∃ L₀ : ℕ, ∀ (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ,
    (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) → ∀ (L : ℕ) (lv : ℕ → ℕ), 2 * L + L₀ ≤ lv 0 →
    (∀ i, lv i + L + L₀ ≤ lv (i + 1)) → ∀ a : x.G (r' + 1),
    WhittakerUnipotentIntegral D n (r' + 1) (n - 1) (fun g => LocalCorrespondence.ev (iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L W)) (g.val * upperLeftBlockEmbed n a.val)) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ (-((n : ℂ) - (r' + 1) - 1)) *
        WhittakerUnipotentIntegral D n (r' + 1) (r' + 1) (fun g => LocalCorrespondence.ev (twistedColumnAverage D n r' L W) (g.val * upperLeftBlockEmbed n a.val)) := by
  obtain ⟨η, hη, hηV⟩ := nhds_ball hV
  obtain ⟨ρ, hρ, hψ1, hψ2⟩ := level D
  set δ : ℝ := min (min η ρ) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hη hρ) one_half_pos
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hq1 : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ x.v
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (ρ / δ) hq1
  refine ⟨L₀, fun σ W hW hinv L lv h0 hstep a => ?_⟩
  set P : ℝ := (x.q : ℝ) ^ L with hP
  let e : ℕ → ℕ := fun i => if i = 0 then L else lv (i - 1)
  let Fi : ℕ → x.G n → ℂ := fun i =>
    (List.range i).foldl (fun Ψ i => columnAverage D n (r' + 1) (r' + 1 + 1 + i) (lv i) Ψ) (twistedColumnAverage D n r' L W)
  have hFsucc : ∀ i, Fi (i + 1) = columnAverage D n (r' + 1) (r' + 1 + 1 + i) (lv i) (Fi i) := fun i => by
    simp [Fi, List.range_succ]
  have hFW : ∀ i, Fi i ∈ σ.Wh D.ψ := fun i => by
    induction i with
    | zero => exact (hwh x D n σ W hW).2 r' L
    | succ i ih => rw [hFsucc]; exact (hwh x D n σ _ ih).1 _ _ _
  have he : ∀ i, L ≤ e i ∧ e i + L + L₀ ≤ lv i := fun i => by
    induction i with
    | zero => exact ⟨le_rfl, by simp only [e, if_true]; omega⟩
    | succ i ih =>
      simp only [e, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact ⟨by omega, hstep i⟩
  have hP1 : 1 ≤ P := one_le_pow₀ hq1.le
  have hinvI : ∀ i, i < n - (r' + 1) → Inv (r' + 1) (r' + 1 + i) δ P ((x.q : ℝ) ^ e i) (Fi i) := by
    intro i hi
    induction i with
    | zero =>
      exact flat_inv D (r' := r') (L := L) (by omega) hδ hδ1 hδρ hψ1
        (fun g h hh => hinv g h (hηV _ fun i j => (hh i j).trans hδη))
    | succ i ih =>
      rw [hFsucc, show e (i + 1) = lv i from rfl, show r' + 1 + (i + 1) = r' + 1 + 1 + i by omega]
      exact col_inv D (c₀ := r' + 1 + i) (by omega) (by omega) (by omega) hδ hδ1 hP1
        (pow_le_pow_right₀ hq1.le (he i).1) (pow_le_pow_right₀ hq1.le (le_trans (by omega) (he i).2)) (ih (by omega))
  have hstep' : ∀ i, r' + 1 + i + 1 < n →
      WhittakerUnipotentIntegral D n (r' + 1) (r' + 1 + i) (fun g => LocalCorrespondence.ev (Fi i) (g.val * upperLeftBlockEmbed n a.val)) = ((‖a.val.det‖ : ℝ) : ℂ) *
        WhittakerUnipotentIntegral D n (r' + 1) (r' + 1 + (i + 1)) (fun g => LocalCorrespondence.ev (Fi (i + 1)) (g.val * upperLeftBlockEmbed n a.val)) := by
    intro i hi
    have h1 : ρ / (x.q : ℝ) ^ lv i ≤ δ / ((x.q : ℝ) ^ e i * P) := by
      rw [hP, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
      calc ρ * (x.q : ℝ) ^ (e i + L) ≤ δ * (x.q : ℝ) ^ L₀ * (x.q : ℝ) ^ (e i + L) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [mul_comm δ]; exact ((div_lt_iff₀ hδ).1 hL₀).le
        _ ≤ δ * (x.q : ℝ) ^ lv i := by
            rw [mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le (by linarith [(he i).2])) hδ.le
    rw [whittakerUnipotentIntegral_succ_column hA D hρ hψ1 hψ2 (hFW i) hi hδ.le hP1 (one_le_pow₀ hq1.le) (hinvI i (by omega)) h1 a, hFsucc,
      show r' + 1 + (i + 1) = r' + 1 + i + 1 by omega, show r' + 1 + 1 + i = r' + 1 + i + 1 by omega]
  have htel : ∀ i, r' + 1 + i < n → WhittakerUnipotentIntegral D n (r' + 1) (r' + 1) (fun g => LocalCorrespondence.ev (twistedColumnAverage D n r' L W) (g.val * upperLeftBlockEmbed n a.val)) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ i * WhittakerUnipotentIntegral D n (r' + 1) (r' + 1 + i) (fun g => LocalCorrespondence.ev (Fi i) (g.val * upperLeftBlockEmbed n a.val)) := by
    intro i hi
    induction i with
    | zero => simp [Fi]
    | succ i ih => rw [ih (by omega), hstep' i (by omega), pow_succ, mul_assoc]
  obtain ⟨k, rfl⟩ : ∃ k, n = r' + 1 + k + 1 := ⟨n - r' - 2, by omega⟩
  have hd : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero a)
  rw [htel k (by omega), show (-(((r' + 1 + k + 1 : ℕ) : ℂ) - (r' + 1) - 1)) = -(k : ℂ) by push_cast; ring,
    Complex.cpow_neg, Complex.cpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hd), one_mul,
    show r' + 1 + k + 1 - 1 = r' + 1 + k by omega]
  simp only [iteratedColumnAverage, Fi, show r' + 1 + k + 1 - (r' + 1) - 1 = k by omega]

end ArtinGaloisProofs.a5x_iter

namespace ArtinGalois.EllipticWhittakerLocal

theorem x4iter2_holds : ArtinGalois.EllipticWhittakerLocal.X4iter2 := by
  unfold ArtinGalois.EllipticWhittakerLocal.X4iter2 ArtinGalois.EllipticWhittakerLocal.X4iter2St
  intro hA hwh x D n r' hn V₀ hV
  obtain ⟨L₀, h⟩ := ArtinGaloisProofs.a5x_iter.iter hA hwh x D n r' hn V₀ hV
  exact ⟨L₀, fun σ W hW hinv L lv _ h0 hstep a => h σ W hW hinv L lv h0 hstep a⟩

end ArtinGalois.EllipticWhittakerLocal
