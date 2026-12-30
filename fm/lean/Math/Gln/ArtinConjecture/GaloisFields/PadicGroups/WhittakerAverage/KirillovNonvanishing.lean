import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.KirillovInjectivity
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertMirabolicAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_2 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

def IsMirabolic₂ {n : ℕ} (g : x.G (n + 1)) : Prop := ∀ i, g.val (Fin.last n) i = if i = Fin.last n then 1 else 0

theorem mir_Mb_apply (h : x.G m) (c : Fin m → x.K) : IsMirabolic₂ (MirabolicElement₂ h c) := fun i => by
  rw [Mb_val_eq_B4]; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [Fin.castSucc_ne_last]

theorem chain {a : Fin m → ℤ} {C : ℕ} (h : ∀ i j : Fin m, i.val + 1 = j.val → -(C : ℤ) ≤ a i - a j) :
    ∀ (d : ℕ) (i j : Fin m), i.val + d = j.val → -((d * C : ℕ) : ℤ) ≤ a i - a j := by
  intro d
  induction d with
  | zero => intro i j e; rw [show i = j from Fin.ext (by omega)]; simp
  | succ d ih =>
    intro i j e
    have hk : i.val + 1 < m := by have := j.2; omega
    have h1 := h i ⟨i.val + 1, hk⟩ rfl
    have h2 := ih ⟨i.val + 1, hk⟩ j (by simp; omega)
    push_cast at h1 h2 ⊢
    nlinarith

theorem entry_eq (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m) (u p : x.G (m + 1))
    (hu : u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) (hp : IsMirabolic₂ p)
    (he : mirabolicMatrix (tA D a * k.1).val 0 = u.val * p.val) (l j : Fin m) (hl : l.val + 1 = m) :
    (D.ϖ ^ a l).val * k.1.val l j = p.val l.castSucc j.castSucc := by
  have h := congrFun (congrFun he l.castSucc) j.castSucc
  have hL : mirabolicMatrix (tA D a * k.1).val 0 l.castSucc j.castSucc = (tA D a * k.1).val l j := by
    simp [mirabolicMatrix]
  rw [hL, tA_mul_apply, Matrix.mul_apply] at h
  rw [h, Finset.sum_eq_single l.castSucc]
  · rw [hu.2, one_mul]
  · intro s _ hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have h0 : u.val l.castSucc s = 0 := hu.1 hlt
      rw [h0, zero_mul]
    · have hs' : s = Fin.last m := Fin.ext (by have := s.2; simp [Fin.lt_def] at hgt; simp; omega)
      rw [hs', hp, if_neg (Fin.castSucc_ne_last j), mul_zero]
  · simp

theorem supp_bd (D : LocalCorrespondence.Ms x) {W : x.G (m + 1) → ℂ} (hG : Good D.ψ⁻¹ W) (P0 : Subgroup (x.G (m + 1)))
    (hc : IsCompact (P0 : Set (x.G (m + 1)))) (hP : ∀ p ∈ P0, IsMirabolic₂ p)
    (hsupp : ∀ (h : x.G m) (c : Fin m → x.K), LocalCorrespondence.ev W (mirabolicMatrix h.val c) ≠ 0 →
      ∃ (u p : x.G (m + 1)), (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ p ∈ P0 ∧ mirabolicMatrix h.val c = u.val * p.val) :
    ∃ L : ℕ, ∀ (a : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m), W (MirabolicElement₂ (tA D a * k.1) 0) ≠ 0 → ∀ i, -(L : ℤ) ≤ a i ∧ a i ≤ m * L := by
  obtain ⟨U, hU, hU1, hUW⟩ := hG.2
  obtain ⟨ε, ε0, hε⟩ := a5_avg.radius hU hU1
  have hI : a5_avg.Inv W ε := fun g k hk => hUW g k (hε k hk)
  obtain ⟨C, hC⟩ := gauge D hG ε0 hI
  obtain ⟨B, hB⟩ := bound_P0 P0 hc
  have hq1 := one_lt_residueCard₇ x.v
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B hq1
  refine ⟨N + m * C, fun a k hne i => ?_⟩
  obtain ⟨u, p, hu, hp, he⟩ := hsupp (tA D a * k.1) 0 (by rwa [ev_mirab])
  have hm : 1 ≤ m := by have := i.2; omega
  set l : Fin m := ⟨m - 1, by omega⟩ with hl
  have hal : -(N : ℤ) < a l := by
    obtain ⟨j, hj⟩ := unit_row k l
    have hE := entry_eq D a k u p hu (hP p hp) he l j (by simp [l]; omega)
    have hb := hB p hp l.castSucc j.castSucc
    rw [← hE, norm_mul, norm_uniformizer_zpow_eq_inv_zpow] at hb
    have hpos : 0 < (qv x.v)⁻¹ ^ (a l) := zpow_pos (inv_pos.2 (residueCard_pos₃ x.v)) (a l)
    have h3 : (qv x.v)⁻¹ ^ (a l) ≤ B := by nlinarith
    rw [_root_.inv_zpow'] at h3
    have h4 : (qv x.v) ^ (-(a l)) < (qv x.v) ^ ((N : ℕ) : ℤ) := by rw [zpow_natCast]; linarith
    have := (zpow_lt_zpow_iff_right₀ hq1).1 h4
    omega
  have hch := chain (hC a k hne)
  have hlow : ∀ i, -((N + m * C : ℕ) : ℤ) ≤ a i := fun i => by
    have h5 := hch (l.val - i.val) i l (by simp [l]; omega)
    have hle : (l.val - i.val) * C ≤ m * C := Nat.mul_le_mul_right _ (by simp [l]; omega)
    have hle' : (((l.val - i.val) * C : ℕ) : ℤ) ≤ ((m * C : ℕ) : ℤ) := by exact_mod_cast hle
    push_cast at hle' h5 ⊢
    linarith
  have hdet : ‖(mirabolicMatrix (tA D a * k.1).val 0).det‖ = ‖(u.val * p.val).det‖ := by rw [he]
  rw [mirab_eq, det_mirabolicBlock, det_mul, norm_mul, det_P0 P0 hc p hp, mul_one,
    det_of_upperTriangular hu.1] at hdet
  simp only [hu.2, Finset.prod_const_one, norm_one] at hdet
  rw [Units.val_mul, det_mul, norm_mul, norm_det_tA, norm_det_eq_one_of_integral, mul_one] at hdet
  have hs0 : ∑ j, a j = 0 := by
    have e1 : (qv x.v)⁻¹ ^ (∑ j, a j) = (qv x.v)⁻¹ ^ (0 : ℤ) := by rw [hdet, zpow_zero]
    exact zpow_right_injective₀ (inv_pos.2 (residueCard_pos₃ x.v)) (inv_ne_one.2 hq1.ne') e1
  refine ⟨hlow i, ?_⟩
  have hsum : a i + ∑ j ∈ Finset.univ.erase i, a j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hs0
  have h6 : ∑ j ∈ Finset.univ.erase i, (-((N + m * C : ℕ) : ℤ)) ≤ ∑ j ∈ Finset.univ.erase i, a j :=
    Finset.sum_le_sum fun j _ => hlow j
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h6
  have h7 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [Nat.cast_sub hm]; ring
  rw [h7] at h6
  have hL0 : (0 : ℤ) ≤ ((N + m * C : ℕ) : ℤ) := by positivity
  nlinarith

theorem kirillovInnerProduct_self_ne_zero₂ (D : LocalCorrespondence.Ms x) {W : x.G (m + 1) → ℂ} (hG : Good D.ψ⁻¹ W) (P0 : Subgroup (x.G (m + 1)))
    (hc : IsCompact (P0 : Set (x.G (m + 1)))) (hP : ∀ p ∈ P0, IsMirabolic₂ p)
    (hO : ∃ O : Set (x.G (m + 1)), IsOpen O ∧ (P0 : Set (x.G (m + 1))) = O ∩ {g | IsMirabolic₂ g})
    (hsupp : ∀ (h : x.G m) (c : Fin m → x.K), LocalCorrespondence.ev W (mirabolicMatrix h.val c) ≠ 0 →
      ∃ (u p : x.G (m + 1)), (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ p ∈ P0 ∧ mirabolicMatrix h.val c = u.val * p.val)
    (hconst : ∀ p ∈ P0, W p = W 1) (h1 : W 1 ≠ 0) : kirillovInnerProduct D W W ≠ 0 := by
  have := D.haarK m
  have := compactSpace_maximalCompact₂ x m
  obtain ⟨L, hL⟩ := supp_bd D hG P0 hc hP hsupp
  obtain ⟨O, hOo, hOe⟩ := hO
  set R : (Fin m → ℤ) → ℝ := fun a => (qv x.v) ^ (∑ i : Fin m, ((m : ℤ) - 1 - 2 * i) * a i) *
    ∫ z, Complex.normSq (W (MirabolicElement₂ (tA D a * z.1) 0)) ∂D.dk m with hR
  have hfe : ∀ a : Fin m → ℤ, (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i) * a i)) *
      ∫ k, LocalCorrespondence.ev (fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val)))
        (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m = (R a : ℂ) := fun a => by
    simp only [ev_t, ev_d1_eq_apply_Mb, Complex.mul_conj]
    rw [integral_complex_ofReal, hR, Complex.ofReal_mul, Complex.ofReal_zpow, residueCard_real_eq_natCast, Complex.ofReal_natCast]
    congr 1
    have hq : (x.q : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← residueCard_real_eq_natCast]; exact Complex.ofReal_ne_zero.2 (residueCard_pos₃ x.v).ne'
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hq, ih]
  have hk : kirillovInnerProduct D W W = ((∑' a, R a : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; unfold kirillovInnerProduct LocalCorrespondence.iwasawaIntegral₂; exact tsum_congr hfe
  have hnn : ∀ a, 0 ≤ R a := fun a =>
    mul_nonneg (zpow_nonneg (residueCard_pos₃ x.v).le _) (integral_nonneg fun z => Complex.normSq_nonneg _)
  have hzero : ∀ a ∉ Finset.Icc (fun _ : Fin m => -(L : ℤ)) (fun _ => (m : ℤ) * L), R a = 0 := fun a ha => by
    by_contra hne
    have : ∃ z : RamanujanSelberg.KO x.v m, W (MirabolicElement₂ (tA D a * z.1) 0) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne; simp [hR, hall]
    obtain ⟨z, hz⟩ := this
    apply ha; rw [Finset.mem_Icc]; exact ⟨fun i => (hL a z hz i).1, fun i => (hL a z hz i).2⟩
  have hsum : Summable R := summable_of_ne_finset_zero hzero
  have htA : tA D (0 : Fin m → ℤ) = 1 := Units.ext (by show diagonal _ = 1; simp)
  have hmir : ∀ h : x.G m, IsMirabolic₂ (MirabolicElement₂ h 0) := fun h i => by
    rw [Mb_val_eq_B4]; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [Fin.castSucc_ne_last]
  set N : Set (RamanujanSelberg.KO x.v m) := {z | MirabolicElement₂ z.1 0 ∈ O} with hN
  have hNo : IsOpen N := hOo.preimage (continuous_Mb_zero.comp continuous_subtype_val)
  have hmem : ∀ z ∈ N, MirabolicElement₂ z.1 0 ∈ P0 := fun z hz => by
    have : MirabolicElement₂ z.1 0 ∈ (P0 : Set (x.G (m + 1))) := by rw [hOe]; exact ⟨hz, hmir _⟩
    exact this
  have hN1 : (1 : RamanujanSelberg.KO x.v m) ∈ N := by
    show MirabolicElement₂ (1 : RamanujanSelberg.KO x.v m).1 0 ∈ O
    have : (1 : x.G (m + 1)) ∈ (P0 : Set (x.G (m + 1))) := P0.one_mem
    rw [hOe] at this
    simpa [mirabolicElement_one] using this.1
  have hNpos : 0 < (D.dk m).real N := ENNReal.toReal_pos (hNo.measure_pos _ ⟨1, hN1⟩).ne' (measure_ne_top _ _)
  set g : RamanujanSelberg.KO x.v m → ℝ := fun z => Complex.normSq (W (MirabolicElement₂ z.1 0)) with hg
  have hgc : Continuous g := Complex.continuous_normSq.comp ((Good.cont hG).comp (continuous_Mb_zero.comp continuous_subtype_val))
  have hgi : Integrable g (D.dk m) := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hge : Complex.normSq (W 1) * (D.dk m).real N ≤ ∫ z, g z ∂D.dk m := by
    calc Complex.normSq (W 1) * (D.dk m).real N = ∫ z in N, Complex.normSq (W 1) ∂D.dk m := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ z in N, g z ∂D.dk m := setIntegral_congr_fun hNo.measurableSet fun z hz => by
          simp only [hg]; rw [hconst _ (hmem z hz)]
      _ ≤ _ := setIntegral_le_integral hgi (ae_of_all _ fun z => Complex.normSq_nonneg _)
  have hR0 : 0 < R 0 := by
    have e : R 0 = ∫ z, g z ∂D.dk m := by simp [hR, hg, htA]
    rw [e]
    exact lt_of_lt_of_le (mul_pos (Complex.normSq_pos.2 h1) hNpos) hge
  rw [hk]
  exact_mod_cast (lt_of_lt_of_le hR0 (hsum.le_tsum 0 (fun j _ => hnn j))).ne'

end ArtinGaloisProofs.InertMirabolicAverage
