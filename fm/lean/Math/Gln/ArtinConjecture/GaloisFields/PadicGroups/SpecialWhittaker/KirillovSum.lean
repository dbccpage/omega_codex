import Gln.ArtinConjecture.GaloisFields.PadicGroups.SpecialWhittaker.Mirabolic
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SpecialWhittakerExistence₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem iwasawa_exponent_eq_zero (D : LocalCorrespondence.Ms x) {a : Fin m → ℤ} {v k g : x.G m} (hv : SymplecticTransfer.UniT v)
    (h1 : ∀ i j, ‖(g * k⁻¹).val i j‖ ≤ 1) (h2 : ∀ i j, ‖(k * g⁻¹).val i j‖ ≤ 1)
    (e : diagonal (fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K)) * k.val = (v * g).val) : a = 0 := by
  set T : x.G m := SymplecticTransfer.dg (fun i => D.ϖ ^ a i) with hTdef
  have hT : T * k = v * g := Units.ext (by rw [Units.val_mul, SymplecticTransfer.diagonalGL_val]; exact e)
  have e1 : v⁻¹ * T = g * k⁻¹ := by
    calc v⁻¹ * T = v⁻¹ * (T * k) * k⁻¹ := by group
      _ = g * k⁻¹ := by rw [hT]; group
  have e2 : T⁻¹ * v = k * g⁻¹ := by
    calc T⁻¹ * v = T⁻¹ * (v * g) * g⁻¹ := by group
      _ = k * g⁻¹ := by rw [← hT]; group
  have hnorm : ∀ z : ℤ, ‖((D.ϖ ^ z : x.Kˣ) : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.a5_e1c.norm_unif D.unif]
  have hTi : (T⁻¹).val = diagonal (fun i => ((D.ϖ ^ (-a i) : x.Kˣ) : x.K)) := by
    have : T⁻¹ = SymplecticTransfer.dg (fun i => D.ϖ ^ (-a i)) := by
      refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
      rw [Units.val_mul, SymplecticTransfer.diagonalGL_val, hTdef, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul_diagonal, Units.val_one,
        ← Matrix.diagonal_one]
      congr 1; funext j; rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    rw [this, SymplecticTransfer.diagonalGL_val]
  funext i
  have d1 : ‖((D.ϖ ^ a i : x.Kˣ) : x.K)‖ ≤ 1 := by
    have := h1 i i
    rwa [← e1, Units.val_mul, hTdef, SymplecticTransfer.diagonalGL_val, Matrix.mul_diagonal, hv.inv i i le_rfl, Matrix.one_apply_eq,
      one_mul] at this
  have d2 : ‖((D.ϖ ^ (-a i) : x.Kˣ) : x.K)‖ ≤ 1 := by
    have := h2 i i
    rwa [← e2, Units.val_mul, hTi, Matrix.diagonal_mul, hv i i le_rfl, Matrix.one_apply_eq, mul_one] at this
  rw [hnorm] at d1 d2
  have t1 := (zpow_le_one_iff_right_of_lt_one₀ (SymplecticTransfer.inv_residueCard_pos₂ x.v) (SymplecticTransfer.inv_residueCard_lt_one₂ x.v)).1 d1
  have t2 := (zpow_le_one_iff_right_of_lt_one₀ (SymplecticTransfer.inv_residueCard_pos₂ x.v) (SymplecticTransfer.inv_residueCard_lt_one₂ x.v)).1 d2
  simp only [Pi.zero_apply]; omega

theorem supp_open (l : ℕ) : IsOpen (Supp x m l) := by
  have : Supp x m l = ⋃ v : {v : x.G m // SymplecticTransfer.UniT v},
      (fun h => (v : x.G m)⁻¹ * h) ⁻¹' (SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l : Set (x.G m)) := by
    ext h
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, Supp, Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, hv, g, hg, rfl⟩; exact ⟨⟨v, hv⟩, by simpa using hg⟩
    · rintro ⟨⟨v, hv⟩, hh⟩; exact ⟨v, hv, _, hh, by group⟩
  rw [this]
  exact isOpen_iUnion fun v => (SymplecticTransfer.principalCongruenceSubgroupGL_open l).preimage (continuous_const.mul continuous_id)

def IntegralSupportPart (x : LocalCorrespondence.LF) (m l : ℕ) : Set (RamanujanSelberg.KO x.v m) := {k | (k : x.G m) ∈ Supp x m l}

theorem isOpen_integralSupportPart (l : ℕ) : IsOpen (IntegralSupportPart x m l) := (supp_open l).preimage continuous_subtype_val

theorem measurableSet_integralSupportPart (l : ℕ) : MeasurableSet (IntegralSupportPart x m l) := by
  have : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
  exact (isOpen_integralSupportPart l).measurableSet

theorem vol_pos (D : LocalCorrespondence.Ms x) (l : ℕ) : 0 < (D.dk m).real (IntegralSupportPart x m l) := by
  have := D.haarK m
  have : CompactSpace (RamanujanSelberg.KO x.v m) := isCompact_iff_compactSpace.1 ArtinGaloisProofs.a5_e1b.isCompact_integralGL₄
  have hne : (IntegralSupportPart x m l).Nonempty := ⟨1, ⟨1, SymplecticTransfer.UniT.one, 1, one_mem _, by simp⟩⟩
  exact ENNReal.toReal_pos ((isOpen_integralSupportPart l).measure_pos _ hne).ne' (measure_ne_top _ _)

theorem norm_entries_le_one_of_mem_integralGL {k : x.G m} (hk : k ∈ RamanujanSelberg.KO x.v m) : ∀ i j, ‖k.val i j‖ ≤ 1 :=
  (ArtinGaloisProofs.a5_e1b.mem_maximalCompact_iff_mem_integralGL.2 hk).1.1

theorem kirillovSum_eq_measure_integralSupportPart_mul (D : LocalCorrespondence.Ms x) (l : ℕ) (F : x.G m → ℂ) (a₀ : ℂ)
    (hF : ∀ h, F h = if h ∈ Supp x m l then a₀ else 0) :
    LocalCorrespondence.iwasawaIntegral₂ D F = ((D.dk m).real (IntegralSupportPart x m l) : ℂ) * a₀ := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [tsum_eq_single 0]
  · simp only [Pi.zero_apply, mul_zero, zpow_zero, Units.val_one, Matrix.diagonal_one, Matrix.one_mul,
      Finset.prod_const_one, one_mul]
    have hfun : (fun k : RamanujanSelberg.KO x.v m => LocalCorrespondence.ev F (k : x.G m).val) = (IntegralSupportPart x m l).indicator (fun _ => a₀) := by
      funext k
      rw [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.ev_val, hF]
      by_cases hk : (k : x.G m) ∈ Supp x m l
      · rw [if_pos hk, Set.indicator_of_mem (show k ∈ IntegralSupportPart x m l from hk)]
      · rw [if_neg hk, Set.indicator_of_notMem (show k ∉ IntegralSupportPart x m l from hk)]
    rw [hfun, integral_indicator_const _ (measurableSet_integralSupportPart l), Complex.real_smul]
  · intro a ha
    have hz : (fun k : RamanujanSelberg.KO x.v m => LocalCorrespondence.ev F ((Matrix.diagonal fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K)) *
        (k : x.G m).val)) = fun _ => 0 := by
      funext k
      unfold LocalCorrespondence.ev
      split_ifs with hdet
      · rw [hF, if_neg]
        rintro ⟨v, hv, g, hg, e⟩
        have hk : (k : x.G m) ∈ RamanujanSelberg.KO x.v m := k.2
        have hki : (k : x.G m)⁻¹ ∈ RamanujanSelberg.KO x.v m := inv_mem hk
        have hg1 := SymplecticTransfer.Cong.integralMatrix_of_congruent hg.1
        have hg2 := SymplecticTransfer.Cong.integralMatrix_of_congruent hg.2
        refine ha (iwasawa_exponent_eq_zero D hv (fun i j => ?_) (fun i j => ?_) (congrArg Units.val e))
        · rw [Units.val_mul]; simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one zero_le_one hg1 (norm_entries_le_one_of_mem_integralGL hki) i j
        · rw [Units.val_mul]; simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one zero_le_one (norm_entries_le_one_of_mem_integralGL hk) hg2 i j
      · rfl
    rw [hz, integral_zero, mul_zero]

end ArtinGaloisProofs.SpecialWhittakerExistence₂
