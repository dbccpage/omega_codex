import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.LeftEquivariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovNormNonvanishing
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_1 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

theorem diag_mul_tri {n : ℕ} {M N : Matrix (Fin n) (Fin n) x.K} (hM : M.BlockTriangular id)
    (hN : N.BlockTriangular id) (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  · simp

theorem unitUpperTriangular_mul_val {n : ℕ} {u v : x.G n} (hu : u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1)
    (hv : v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) :
    (u * v).val.BlockTriangular id ∧ ∀ i, (u * v).val i i = 1 := by
  refine ⟨?_, fun i => ?_⟩
  · rw [Units.val_mul]; exact hu.1.mul hv.1
  · rw [Units.val_mul, diag_mul_tri hu.1 hv.1, hu.2, hv.2, one_mul]

theorem Mb_mem_Pr (h : x.G m) (c : Fin m → x.K) : MirabolicElement₂ h c ∈ (MirabolicSet (m + 1) : Set (x.G (m + 1))) := fun i j hi => by
  have e : i = Fin.last m := Fin.ext (by simp; omega)
  subst e
  rw [mir_Mb_apply h c j]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem kirillovInnerProduct_self_ne_zero (D : LocalCorrespondence.Ms x) {W : x.G (m + 1) → ℂ} (hG : Good D.ψ⁻¹ W) (P0 : Subgroup (x.G (m + 1)))
    (hc : IsCompact (P0 : Set (x.G (m + 1)))) (hP : ∀ p ∈ P0, IsMirabolic₂ p)
    (hO : ∃ O : Set (x.G (m + 1)), IsOpen O ∧ (P0 : Set (x.G (m + 1))) = O ∩ {g | IsMirabolic₂ g})
    (hsupp : ∀ (h : x.G m) (c : Fin m → x.K), LocalCorrespondence.ev W (mirabolicMatrix h.val c) ≠ 0 →
      ∃ (u p : x.G (m + 1)), (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ p ∈ P0 ∧ mirabolicMatrix h.val c = u.val * p.val)
    (hnorm : ∀ p ∈ P0, Complex.normSq (W p) = Complex.normSq (W 1)) (h1 : W 1 ≠ 0) : kirillovInnerProduct D W W ≠ 0 := by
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
          simp only [hg]; rw [hnorm _ (hmem z hz)]
      _ ≤ _ := setIntegral_le_integral hgi (ae_of_all _ fun z => Complex.normSq_nonneg _)
  have hR0 : 0 < R 0 := by
    have e : R 0 = ∫ z, g z ∂D.dk m := by simp [hR, hg, htA]
    rw [e]
    exact lt_of_lt_of_le (mul_pos (Complex.normSq_pos.2 h1) hNpos) hge
  rw [hk]
  exact_mod_cast (lt_of_lt_of_le hR0 (hsum.le_tsum 0 (fun j _ => hnn j))).ne'

end ArtinGaloisProofs.KirillovNormNonvanishing
