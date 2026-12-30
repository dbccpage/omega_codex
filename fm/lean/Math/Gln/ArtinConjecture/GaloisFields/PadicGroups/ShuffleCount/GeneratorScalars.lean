import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.LeviScalars
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGaloisProofs.JacquetOperatorsCommute (Lev LeviIntegralPoints₃ LeviDoubleCoset hfn)

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem residueCard_eq_qv (x : LocalCorrespondence.LF) : (x.q : ℝ) = SymplecticTransfer.qv x.v := rfl

theorem val_ord {z : x.K} (hz : z ≠ 0) : Valued.v z = WithZero.exp (-valuationOrder z) := by
  rw [valuationOrder, neg_neg, WithZero.exp_log (by simpa using hz)]

theorem characterOnField_mul (χ0 : x.Kˣ →* ℂˣ) {y z : x.K} (hy : y ≠ 0) (hz : z ≠ 0) : cK χ0 (y * z) = cK χ0 y * cK χ0 z := by
  rw [cK, cK, cK, dif_pos (mul_ne_zero hy hz), dif_pos hy, dif_pos hz, ← Units.val_mul, ← map_mul]
  congr 2; exact Units.ext rfl

theorem characterOnField_coe (χ0 : x.Kˣ →* ℂˣ) (z : x.Kˣ) : cK χ0 (z : x.K) = ((χ0 z : ℂˣ) : ℂ) := by
  rw [cK, dif_pos z.ne_zero]; congr 2; exact Units.ext rfl

def unitPart₂ (ϖ : x.Kˣ) (z : x.K) : x.K := z * ((ϖ ^ (-valuationOrder z) : x.Kˣ) : x.K)

theorem valuation_unitPart (hu : RamanujanSelberg.Unif x.v ϖ) {z : x.K} (hz : z ≠ 0) : Valued.v (unitPart₂ ϖ z) = 1 := by
  rw [unitPart₂, map_mul, val_ord hz, Units.val_zpow_eq_zpow_val, map_zpow₀,
    show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu, ← WithZero.exp_zsmul, ← WithZero.exp_add]
  simp

theorem uniformizer_pow_order_mul_unitPart (ϖ : x.Kˣ) (z : x.K) : ((ϖ ^ valuationOrder z : x.Kˣ) : x.K) * unitPart₂ ϖ z = z := by
  rw [unitPart₂, zpow_neg, mul_comm z, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem cK_eq_uniformizer_zpow_mul_unitPart (hu : RamanujanSelberg.Unif x.v ϖ) (χ0 : x.Kˣ →* ℂˣ) {z : x.K} (hz : z ≠ 0) :
    cK χ0 z = cK χ0 (ϖ : x.K) ^ valuationOrder z * cK χ0 (unitPart₂ ϖ z) := by
  conv_lhs => rw [← uniformizer_pow_order_mul_unitPart ϖ z]
  rw [characterOnField_mul χ0 (Units.ne_zero _) (fun e => by have := valuation_unitPart hu hz; rw [e, map_zero] at this; exact zero_ne_one this),
    characterOnField_coe, characterOnField_coe, map_zpow, Units.val_zpow_eq_zpow_val]

theorem chi_split (hχ : IsChi c ϖ χ) (z : x.K) : χ z = χ (unitPart₂ ϖ z) := by
  rw [unitPart₂, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hχ.2.1, one_zpow, mul_one]

theorem norm_ord {z : x.K} (hz : z ≠ 0) : ‖z‖ = SymplecticTransfer.qv x.v ^ (-valuationOrder z) := norm_of_val x.v (val_ord hz)

theorem inv_sum (w : Shuffle₂ n i) (o : Fin n → ℝ) :
    ∑ p : TransversalCoordinates w, (o p.1.1.1 - o p.1.1.2) = ∑ a : Fin n, o a * (((w.1 a).val : ℝ) - a.val) := by
  have cnt : ∀ a : Fin n, ∑ c : Fin n, (if c < a then (1 : ℝ) else 0) = a.val := fun a => by
    rw [Finset.sum_boole, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have cnt' : ∀ a : Fin n, ∑ c : Fin n, (if w.1 c < w.1 a then (1 : ℝ) else 0) = (w.1 a).val := fun a => by
    rw [← cnt (w.1 a)]
    exact Equiv.sum_comp w.1 fun c => if c < w.1 a then (1 : ℝ) else 0
  let F : Fin n × Fin n → ℝ := fun p => o p.1 * ((if w.1 p.2 < w.1 p.1 then (1 : ℝ) else 0) - if p.2 < p.1 then 1 else 0)
  let G : Fin n × Fin n → ℝ := fun p => if p.1 < p.2 ∧ w.1 p.2 < w.1 p.1 then o p.1 - o p.2 else 0
  have hR : ∑ a : Fin n, o a * (((w.1 a).val : ℝ) - a.val) = ∑ p, F p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = ∑ c, o a * (_ - _)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, cnt, cnt']
  have hL : ∑ p : TransversalCoordinates w, (o p.1.1.1 - o p.1.1.2) = ∑ p, G p := by
    rw [show ∑ p, G p = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w.1 p.2 < w.1 p.1),
      (o p.1 - o p.2) from (Finset.sum_filter _ _).symm]
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ (fun p _ => rfl)
    · intro p _
      have := p.1.2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 (by omega), p.2⟩
    · intro p _ q _ h; exact Subtype.ext (Subtype.ext h)
    · intro p hp
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
      have : p.1.val < i ∧ i ≤ p.2.val := by
        by_contra hne
        refine lt_asymm h2 (w.2 p.1 p.2 ?_ h1)
        have := Fin.lt_def.1 h1
        omega
      exact ⟨⟨⟨p, this⟩, h2⟩, Finset.mem_univ _, rfl⟩
  have hs : ∀ H : Fin n × Fin n → ℝ, ∑ p : Fin n × Fin n, H p.swap = ∑ p, H p := fun H => Equiv.sum_comp (Equiv.prodComm _ _) H
  have h2 : ∑ p : Fin n × Fin n, (F p + F p.swap) = ∑ p : Fin n × Fin n, (G p + G p.swap) := Finset.sum_congr rfl fun (p : Fin n × Fin n) _ => by
    obtain ⟨a, b⟩ := p
    rcases lt_trichotomy a b with h | rfl | h
    · rcases lt_or_gt_of_ne (w.1.injective.ne h.ne) with h' | h' <;>
        simp [F, G, h, h', not_lt.2 h.le, not_lt.2 h'.le] <;> ring
    · simp [F, G]
    · rcases lt_or_gt_of_ne (w.1.injective.ne h.ne) with h' | h' <;>
        simp [F, G, h, h', not_lt.2 h.le, not_lt.2 h'.le] <;> ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs F, hs G] at h2
  rw [hL, hR]; linarith

theorem Tw_eq (w : Shuffle₂ n i) (d : Fin n → x.K) (hd : ∀ a, d a ≠ 0) :
    DiagonalShuffleScalar C w d = (δnh x.v (fun a => valuationOrder (d a)) : ℂ) * ∏ a, cK (C (w.1 a)) (d a) := by
  have q0 : 0 < SymplecticTransfer.qv x.v := residueCard_pos₃ x.v
  have f1 : ∀ a, fac C (w.1 a) (d a) = cK (C (w.1 a)) (d a) *
      ((SymplecticTransfer.qv x.v ^ (-(valuationOrder (d a) : ℝ) * (((n : ℝ) - 1 - 2 * ((w.1 a).val : ℝ)) / 2)) : ℝ) : ℂ) := fun a => by
    rw [fac, Real.rpow_mul q0.le, show SymplecticTransfer.qv x.v ^ (-(valuationOrder (d a) : ℝ)) = ‖d a‖ by
      rw [norm_ord (hd a), ← Real.rpow_intCast]; push_cast; rfl, Complex.ofReal_cpow (norm_nonneg _)]
    push_cast; rfl
  have f2 : ∀ p : TransversalCoordinates w, ((‖d p.1.1.1‖ / ‖d p.1.1.2‖ : ℝ) : ℂ) =
      ((SymplecticTransfer.qv x.v ^ (-(valuationOrder (d p.1.1.1) : ℝ) - -(valuationOrder (d p.1.1.2) : ℝ)) : ℝ) : ℂ) := fun p => by
    rw [Real.rpow_sub q0, norm_ord (hd _), norm_ord (hd _), ← Real.rpow_intCast, ← Real.rpow_intCast]
    push_cast; rfl
  simp only [DiagonalShuffleScalar, f1, f2, Finset.prod_mul_distrib]
  rw [mul_assoc, mul_comm (δnh x.v _ : ℂ)]
  congr 1
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_inj, δnh,
    ← Real.rpow_sum_of_pos q0, ← Real.rpow_sum_of_pos q0, ← Real.rpow_sum_of_pos q0, ← Real.rpow_add q0]
  congr 1
  rw [inv_sum w fun a => -(valuationOrder (d a) : ℝ), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

def par (C : Fin n → (x.Kˣ →* ℂˣ)) (ϖ : x.Kˣ) (w : Shuffle₂ n i) (a : Fin n) : ℂ := cK (C (w.1 a)) (ϖ : x.K)

theorem Phi_sph (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w)
    {g : GL (Fin n) x.K} (hg : IsLev i g) : Phi C χ w g = iwasawaSphericalFunction (v := x.v) (par C ϖ w) g := by
  obtain ⟨⟨b, k⟩, hl, hu, hk, rfl⟩ := levi_iwasawa_decomposition₂ hg
  have hd : ∀ a, b.val a a ≠ 0 := fun a e => by
    have h0 : b.val.det = 0 := by
      rw [Matrix.det_of_upperTriangular hu]; exact Finset.prod_eq_zero (Finset.mem_univ a) e
    exact (Matrix.GeneralLinearGroup.det b).ne_zero h0
  have hI : ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell x.v (b * k) (fun a => valuationOrder (b.val a a)) :=
    ⟨b, hu, by rw [inv_mul_cancel_left]; exact (mem_integralLevi_iff.1 hk).2, fun a => val_ord (hd a)⟩
  rw [leviScalar_borel_mul_integralLevi h hχ hc hadm hl hu hk, Tw_eq w _ hd, ArtinGaloisProofs.a12_satake.sphericalFunction_eq_of_iwasawa x.v _ hI]
  have e2 : secondBlockDet i b = ∏ a ∈ Finset.univ.filter (fun a : Fin n => i ≤ a.val), b.val a a := by
    have ht : (b.val.submatrix (fun j : {a : Fin n // i ≤ a.val} => j.1) fun j => j.1).BlockTriangular id :=
      fun p q hpq => hu (show q.1 < p.1 from hpq)
    rw [secondBlockDet, Matrix.det_of_upperTriangular ht]
    exact (Finset.prod_subtype _ (by simp) fun a : Fin n => b.val a a).symm
  have e3 : χ (secondBlockDet i b) = ∏ a, cK (C (w.1 a)) (unitPart₂ ϖ (b.val a a)) := by
    rw [e2, map_prod, Finset.prod_filter]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hadm a _ (valuation_unitPart hχ.1 (hd a))]
    by_cases ha : i ≤ a.val
    · rw [if_pos ha, if_neg (not_lt.2 ha), chi_split hχ]
    · rw [if_neg ha, if_pos (not_le.1 ha)]
  have e4 : ∏ a, cK (C (w.1 a)) (b.val a a) = (∏ a, par C ϖ w a ^ valuationOrder (b.val a a)) * χ (secondBlockDet i b) := by
    rw [e3, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => cK_eq_uniformizer_zpow_mul_unitPart hχ.1 _ (hd a)
  have n0 : χ (secondBlockDet i b) ≠ 0 := chi_ne (by rw [e2]; exact Finset.prod_ne_zero_iff.2 fun a _ => hd a)
  rw [e4]; field_simp

end ArtinGaloisProofs.ShuffleOrbitFiltration
