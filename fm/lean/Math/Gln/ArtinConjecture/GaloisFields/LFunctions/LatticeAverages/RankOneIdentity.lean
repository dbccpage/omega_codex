import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.DualLattices
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5e_sharp
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem t_inv {t : x.G n} {d : Fin n → x.Kˣ} (ht : t.val = Matrix.diagonal fun i => (d i : x.K)) :
    (t⁻¹).val = Matrix.diagonal fun i => ((d i : x.K))⁻¹ := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [ht, Matrix.diagonal_mul_diagonal]
  simp [Matrix.diagonal_one]

theorem norm_unif' {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := by
  rw [NumberField.FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

theorem norm_mul_le {A B : Matrix (Fin n) (Fin n) x.K} (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ∀ i j, ‖(A * B) i j‖ ≤ 1 := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA i k) (norm_nonneg _) (hB k j)

def SupportedFixedVectors {L : Lam x n} {σ : LocalCorrespondence.Irr x n} (T : σ.V →ₗ[ℂ] (x.G n → L.V)) (e : ℕ) (ϖ : x.Kˣ) (t : x.G n) :
    Submodule ℂ σ.V where
  carrier := {v | (∀ h, (¬ ∃ k ∈ CenterMulIntegralPoints x n, h = k * t⁻¹) → T v h = 0) ∧
    ∀ (X : Matrix (Fin n) (Fin n) x.K) (g : x.G n), (∀ i j, ‖X i j‖ ≤ 1) →
      g.val = t.val * (1 + ((ϖ : x.K) ^ e) • X) * (t⁻¹).val → σ.π g v = v}
  zero_mem' := ⟨fun h _ => by simp, fun X g _ _ => map_zero _⟩
  add_mem' := fun {a b} ha hb => ⟨fun h hh => by simp [ha.1 h hh, hb.1 h hh],
    fun X g h1 h2 => by rw [map_add, ha.2 X g h1 h2, hb.2 X g h1 h2]⟩
  smul_mem' := fun c a ha => ⟨fun h hh => by simp [ha.1 h hh], fun X g h1 h2 => by rw [map_smul, ha.2 X g h1 h2]⟩

theorem apply_mem_Sp_of_conj_integral {L : Lam x n} {σ : LocalCorrespondence.Irr x n} {T : σ.V →ₗ[ℂ] (x.G n → L.V)}
    (hT : ∀ g a h, T (σ.π g a) h = T a (h * g)) {e : ℕ} {ϖ : x.Kˣ} {t C : x.G n} {v : σ.V}
    (hk : (t⁻¹ * C * t) ∈ CenterMulIntegralPoints x n) (h1 : ∀ i j, ‖(t⁻¹ * C * t).val i j‖ ≤ 1)
    (h2 : ∀ i j, ‖((t⁻¹ * C * t)⁻¹).val i j‖ ≤ 1) (hv : v ∈ SupportedFixedVectors T e ϖ t) : σ.π C v ∈ SupportedFixedVectors T e ϖ t := by
  refine ⟨fun h hh => ?_, fun X g hX hg => ?_⟩
  · rw [hT]
    refine hv.1 _ fun ⟨k, hk', e'⟩ => hh ⟨k * (t⁻¹ * C * t)⁻¹, centreCompact_mul_mem hk' (centreCompact_inv_mem hk), ?_⟩
    rw [eq_mul_inv_of_mul_eq e']
    group
  · set k := t⁻¹ * C * t with hkdef
    have e1 : g * C = C * (C⁻¹ * g * C) := by group
    have e2 : C = t * k * t⁻¹ := by rw [hkdef]; group
    have e3 : (C⁻¹ * g * C).val = t.val * (1 + ((ϖ : x.K) ^ e) • ((k⁻¹).val * X * k.val)) * (t⁻¹).val := by
      have : C⁻¹ * g * C = t * (k⁻¹ * (t⁻¹ * g * t) * k) * t⁻¹ := by rw [e2]; group
      rw [this]
      simp only [Units.val_mul, hg]
      simp only [← mul_assoc, Units.inv_mul, one_mul]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Units.inv_mul_cancel_left]
      simp only [mul_assoc]
    rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply,
      hv.2 _ _ (norm_mul_le (norm_mul_le h2 hX) h1) e3]

variable {t : x.G n} {d : Fin n → x.Kˣ} (ht : t.val = Matrix.diagonal fun i => (d i : x.K))
include ht

theorem conj_le {o c : Fin n} (ho : o.val = 0) {j : ℕ} (hc : c.val = j) (hj : 1 ≤ j) {z : Fin 1 → x.K}
    (hz : ‖z 0‖ * ‖(d c : x.K)‖ ≤ ‖(d o : x.K)‖) : ∀ i k, ‖(t⁻¹ * ColumnBlockUnipotent n hj z * t).val i k‖ ≤ 1 := by
  intro i k
  rw [Units.val_mul, Units.val_mul, t_inv ht, ht, Matrix.mul_diagonal, Matrix.diagonal_mul, ← nCol_eq]
  simp only [upperUnipotentColumn, Matrix.of_apply]
  split_ifs with h1 h2
  · subst h1
    rw [mul_one, inv_mul_cancel₀ (Units.ne_zero _), norm_one]
  · obtain rfl : i = o := Fin.ext (by omega)
    obtain rfl : k = c := Fin.ext (by omega)
    rw [norm_mul, norm_mul, norm_inv,
      Subsingleton.elim (⟨_, h2.2⟩ : Fin 1) 0, mul_assoc,
      inv_mul_le_iff₀ (norm_pos_iff.2 (Units.ne_zero _)), mul_one]
    exact hz
  · simp

theorem conj_columnUnipotent_mem_centerMulCompact {o c : Fin n} (ho : o.val = 0) {j : ℕ} (hc : c.val = j) (hj : 1 ≤ j) {z : Fin 1 → x.K}
    (hz : ‖z 0‖ * ‖(d c : x.K)‖ ≤ ‖(d o : x.K)‖) : (t⁻¹ * ColumnBlockUnipotent n hj z * t) ∈ CenterMulIntegralPoints x n := by
  refine mem_centreCompact_of_mem_integralGL (mem_maximalCompact_of_integral_of_det_eq_one (conj_le ht ho hc hj hz) ?_)
  have hC : IsUpperUnitriangularLocal (ColumnBlockUnipotent n hj z) := by
    refine ⟨fun i k (hik : k < i) => ?_, fun i => ?_⟩
    · have hik' : k.val < i.val := hik
      rw [Cu_val_eq_one_add_Ym, Matrix.add_apply, Matrix.one_apply_ne hik.ne']
      simp only [ColumnBlockMatrix₂, Matrix.of_apply]
      rw [dif_neg fun h => by omega]
      simp
    · rw [Cu_val_eq_one_add_Ym, Matrix.add_apply, Matrix.one_apply_eq]
      simp only [ColumnBlockMatrix₂, Matrix.of_apply]
      rw [dif_neg fun h => by omega]
      simp
  have h1 : (t⁻¹).val.det * t.val.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, uni_det hC, mul_one, h1]

theorem row_fix {L : Lam x n} {σ : LocalCorrespondence.Irr x n} {T : σ.V →ₗ[ℂ] (x.G n → L.V)} {e : ℕ} {ϖ : x.Kˣ} {w : σ.V}
    (hw : w ∈ SupportedFixedVectors T e ϖ t) {o p : Fin n} (ho : o.val = 0) {l : ℕ} (hp : p.val = l + 1) {v : Fin 1 → x.K}
    (hv : ‖v 0‖ ≤ ‖(ϖ : x.K) ^ e * (d p : x.K) / (d o : x.K)‖) :
    σ.π (LowerBlockUnipotent₅ n (jn (0 : Fin l × Fin 1 → x.K) v)) w = w := by
  have hne : (ϖ : x.K) ^ e * (d p : x.K) / (d o : x.K) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (Units.ne_zero _)) (Units.ne_zero _)
  refine hw.2 (Matrix.of fun i k => if i = p ∧ k = o then v 0 / ((ϖ : x.K) ^ e * (d p : x.K) / (d o : x.K)) else 0)
    _ (fun i k => ?_) ?_
  · simp only [Matrix.of_apply]
    split_ifs
    · rw [norm_div]
      exact div_le_one_of_le₀ hv (norm_nonneg _)
    · simp
  · rw [← nRow_eq, t_inv ht, ht]
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [lowerUnipotentRow, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h1 : i = k
    · subst h1
      rw [if_pos rfl, if_pos rfl, if_neg fun h => by have := congrArg Fin.val (h.1.symm.trans h.2); omega]
      field_simp [Units.ne_zero]
      simp
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i = p ∧ k = o
      · obtain ⟨rfl, rfl⟩ := h2
        rw [dif_pos ⟨by omega, by omega⟩, if_pos ⟨rfl, rfl⟩, Subsingleton.elim (⟨k.val, _⟩ : Fin 1) 0, zero_add]
        have := Units.ne_zero (d i)
        have := Units.ne_zero (d k)
        have := Units.ne_zero ϖ
        field_simp
      · rw [dif_neg fun h => h2 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩, if_neg h2]
        simp

end ArtinGaloisProofs.a5e_sharp

namespace ArtinGaloisProofs.a5e_sharp
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem step (hA : WhittakerOrbitalStep) (D : LocalCorrespondence.Ms x) (hψ : PsiUnr D.ψ) {L : Lam x n} {σ : LocalCorrespondence.Irr x n}
    {T : σ.V →ₗ[ℂ] (x.G n → L.V)} (hT : ∀ g a h, T (σ.π g a) h = T a (h * g)) {e : ℕ} {ϖ : x.Kˣ}
    (hϖ : RamanujanSelberg.Unif x.v ϖ) {t : x.G n} (hd : IsDiagonalWithRatio e t) {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : IsWhittakerFunctional D.ψ σ Λ) {w : σ.V}
    (hw : w ∈ SupportedFixedVectors T e ϖ t) (l : ℕ) (hl : l + 2 < n) :
    ∃ w' ∈ SupportedFixedVectors T e ϖ t, ∀ a : x.G 1,
      WhittakerUnipotentIntegral D n 1 (l + 1) (fun g => LocalCorrespondence.ev (fun h => Λ (σ.π h w)) (g.val * upperLeftBlockEmbed n a.val)) =
        (‖a.val.det‖ : ℂ) * WhittakerUnipotentIntegral D n 1 (l + 2) (fun g => LocalCorrespondence.ev (fun h => Λ (σ.π h w')) (g.val * upperLeftBlockEmbed n a.val)) := by
  obtain ⟨d, ht, hd'⟩ := hd
  have : D.dx.IsAddHaarMeasure := D.haar
  let o : Fin n := ⟨0, by omega⟩
  let p : Fin n := ⟨l + 1, by omega⟩
  let c : Fin n := ⟨l + 2, hl⟩
  set r₀ : x.K := (ϖ : x.K) ^ e * (d p : x.K) / (d o : x.K) with hr
  have hne : r₀ ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (Units.ne_zero _)) (Units.ne_zero _)
  have hn : 0 < ‖r₀‖ := norm_pos_iff.2 hne
  have hdc : ‖(d c : x.K)‖ = ‖r₀‖ * ‖(d o : x.K)‖ := by
    have := hd' p (show (l + 1) + 1 < n by omega)
    rw [show (⟨p.val + 1, _⟩ : Fin n) = c from rfl, norm_div,
      div_eq_iff (norm_ne_zero_iff.2 (Units.ne_zero _))] at this
    rw [hr, norm_div, norm_mul, norm_pow, norm_unif' hϖ, this, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (Units.ne_zero _))]
    have hq : (x.q : ℝ) ≠ 0 := (zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ x.v)).ne'
    rw [inv_pow]
    field_simp
  have hj : 1 ≤ l + 2 := by omega
  let f : (Fin 1 → x.K) → σ.V := fun z => σ.π (ColumnBlockUnipotent n hj z) w
  have hf : IsLocallyConstant f := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun z₀ => ?_
    refine ⟨(fun z => (ColumnBlockUnipotent n hj z₀)⁻¹ * ColumnBlockUnipotent n hj z) ⁻¹' {g | σ.π g w = w},
      (σ.smooth w).preimage (continuous_const.mul (continuous_Cu hj)), by simp, fun z hz => ?_⟩
    have hz' : σ.π ((ColumnBlockUnipotent n hj z₀)⁻¹ * ColumnBlockUnipotent n hj z) w = w := hz
    show σ.π (ColumnBlockUnipotent n hj z) w = σ.π (ColumnBlockUnipotent n hj z₀) w
    conv_rhs => rw [← hz']
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have hfS : f '' RankOneClosedBall x ‖r₀‖⁻¹ ⊆ SupportedFixedVectors T e ϖ t := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z 0‖ * ‖(d c : x.K)‖ ≤ ‖(d o : x.K)‖ := by
      rw [hdc, ← mul_assoc]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [← le_div_iff₀ hn, one_div]
      exact (mem_rankOneClosedBall (inv_nonneg.2 hn.le)).1 hz
    have hneg : (ColumnBlockUnipotent n hj z)⁻¹ = ColumnBlockUnipotent n hj (-z) := by
      apply Units.ext
      show 1 - ColumnBlockMatrix₂ n (l + 2) z = 1 + ColumnBlockMatrix₂ n (l + 2) (-z)
      refine Matrix.ext fun i k => ?_
      simp only [ColumnBlockMatrix₂, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Pi.neg_apply]
      split_ifs <;> simp [sub_eq_add_neg]
    refine apply_mem_Sp_of_conj_integral hT (conj_columnUnipotent_mem_centerMulCompact ht (o := o) (c := c) rfl rfl hj hz') (conj_le ht (o := o) (c := c) rfl rfl hj hz')
      ?_ hw
    rw [show (t⁻¹ * ColumnBlockUnipotent n hj z * t)⁻¹ = t⁻¹ * (ColumnBlockUnipotent n hj z)⁻¹ * t by group, hneg]
    exact conj_le ht (o := o) (c := c) rfl rfl hj (by simpa using hz')
  obtain ⟨w', hw', hint⟩ := avg D hf ‖r₀‖⁻¹
  refine ⟨w', Submodule.span_le.2 hfS hw', fun a => ?_⟩
  have hWh : (fun h => Λ (σ.π h w)) ∈ σ.Wh D.ψ := ⟨Λ, w, hΛ, rfl⟩
  have key := hA x D n 1 (1 + l + 1) (by omega) (by omega) σ _ hWh _ (ind_lc (x := x) hn.ne')
    (ind_supp (x := x) ‖r₀‖) a
  have eL : ∀ g : x.G n, (∫ v, (RankOneClosedBall x ‖r₀‖).indicator (fun _ => (1 : ℂ)) v *
      LocalCorrespondence.ev (fun h => Λ (σ.π h w)) (g.val * upperLeftBlockEmbed n a.val * lowerUnipotentRow n 1 (1 + l + 1) v) ∂mu D (Fin 1)) =
      vol D ‖r₀‖ * LocalCorrespondence.ev (fun h => Λ (σ.π h w)) (g.val * upperLeftBlockEmbed n a.val) := fun g => by
    rw [← int_ind]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    show _ * _ = _
    by_cases hv : v ∈ RankOneClosedBall x ‖r₀‖
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, one_mul, nRow_eq,
        show upperLeftBlockEmbed n a.val = (UpperLeftBlockUnit (show 1 ≤ n by omega) a).val from rfl, ← Units.val_mul, ← Units.val_mul, ev_val, ev_val]
      show Λ (σ.π (_ * _) w) = _
      rw [map_mul, Module.End.mul_apply, row_fix ht hw (o := o) (p := p) rfl rfl ((mem_rankOneClosedBall hn.le).1 hv)]
    · simp [hv]
  have eR : ∀ g : x.G n, (∫ z, (∫ v, (RankOneClosedBall x ‖r₀‖).indicator (fun _ => (1 : ℂ)) v * (D.ψ (-(∑ i, v i * z i)) : ℂ)
      ∂mu D (Fin 1)) * LocalCorrespondence.ev (fun h => Λ (σ.π h w)) (g.val * upperLeftBlockEmbed n a.val * upperUnipotentColumn n 1 (1 + l + 1) z) ∂mu D (Fin 1)) =
      vol D ‖r₀‖ * LocalCorrespondence.ev (fun h => Λ (σ.π h w')) (g.val * upperLeftBlockEmbed n a.val) := fun g => by
    simp only [int_psi D hψ hne]
    have e1 : (1 + l + 1) = l + 2 := by omega
    rw [show upperLeftBlockEmbed n a.val = (UpperLeftBlockUnit (show 1 ≤ n by omega) a).val from rfl, ← Units.val_mul, ev_val]
    show _ = vol D ‖r₀‖ * (Λ ∘ₗ σ.π (g * UpperLeftBlockUnit (show 1 ≤ n by omega) a)) w'
    rw [← hint, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show _ * _ = _ * _
    by_cases hz : z ∈ RankOneClosedBall x ‖r₀‖⁻¹
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, e1, nCol_eq hj, ← Units.val_mul, ev_val, map_mul,
        Module.End.mul_apply]
      rfl
    · simp [hz]
  erw [show (fun g : x.G n => _) = _ from funext eL, show (fun g : x.G n => _) = _ from funext eR] at key
  have hv0 := vol_ne D hn
  have pull : ∀ (k : ℕ) (F : x.G n → ℂ), WhittakerUnipotentIntegral D n 1 k (fun g => vol D ‖r₀‖ * F g) = vol D ‖r₀‖ * WhittakerUnipotentIntegral D n 1 k F :=
    fun k F => by
      simp only [WhittakerUnipotentIntegral, nLow_eq, ev_val, integral_const_mul]
  rw [pull, pull, show 1 + l + 1 - 1 = l + 1 by omega, show 1 + l + 1 = l + 2 by omega, mul_left_comm] at key
  exact mul_left_cancel₀ hv0 key

theorem base (D : LocalCorrespondence.Ms x) (W : x.G n → ℂ) (a : x.G 1) :
    LocalCorrespondence.ev W (upperLeftBlockEmbed n a.val) = WhittakerUnipotentIntegral D n 1 1 (fun g => LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val)) := by
  have e : WhittakerUnipotentIntegral D n 1 1 (fun g => LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val)) =
      ∫ X : Fin 0 × Fin 1 → x.K, LocalCorrespondence.ev W ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n a.val) ∂mu D (Fin 0 × Fin 1) := by
    simp only [WhittakerUnipotentIntegral, nLow_eq, ev_val]
  rw [e, mu, Measure.pi_of_empty, integral_dirac]
  rw [Lu_val_eq_one_add_Mm, show ∀ X : Fin 0 × Fin 1 → x.K, LowerBlockMatrix₃ n X = 0 from fun X => Matrix.ext fun i k => by
    simp only [LowerBlockMatrix₃, Matrix.of_apply, Matrix.zero_apply]
    exact dif_neg fun h => by omega, add_zero, one_mul]

end ArtinGaloisProofs.a5e_sharp

namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.a5e_sharp in
theorem e5Sharp_holds : ArtinGalois.EllipticWhittakerLocal.E5Sharp := by
  unfold ArtinGalois.EllipticWhittakerLocal.E5Sharp ArtinGalois.EllipticWhittakerLocal.SharpSt
  intro hA x D n e ϖ L σ T t Λ v₁ hn _ hϖ hψ hd hΛ _ _ hT hsupp hfix
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have H : ∀ m, m ≤ k → ∃ w ∈ SupportedFixedVectors T e ϖ t, ∀ a : x.G 1,
      LocalCorrespondence.ev (fun g => Λ (σ.π g v₁)) (upperLeftBlockEmbed (k + 2) a.val) = (‖a.val.det‖ : ℂ) ^ m *
        WhittakerUnipotentIntegral D (k + 2) 1 (m + 1) (fun g => LocalCorrespondence.ev (fun h => Λ (σ.π h w)) (g.val * upperLeftBlockEmbed (k + 2) a.val)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨v₁, ⟨fun h hh => by_contra fun e => hh (hsupp h e), hfix⟩, fun a => ?_⟩
      rw [pow_zero, one_mul]
      exact base D _ a
    | succ m ih =>
      intro hm
      obtain ⟨w, hw, hweq⟩ := ih (by omega)
      obtain ⟨w', hw', he⟩ := step hA D hψ hT hϖ hd hΛ hw m (by omega)
      refine ⟨w', hw', fun a => ?_⟩
      rw [hweq, he, pow_succ, mul_assoc]
  obtain ⟨w, hw, he⟩ := H k le_rfl
  refine ⟨w, 1, one_ne_zero, fun h hh => by_contra fun e => hh (hw.1 h e), fun a => ?_⟩
  rw [he, one_mul, absDetCpow, show ((k + 2 : ℕ) : ℂ) - 2 = (k : ℂ) by push_cast; ring, Complex.cpow_natCast,
    show k + 2 - 1 = k + 1 by omega]

end ArtinGalois.EllipticWhittakerLocal
