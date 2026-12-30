import Gln.ArtinConjecture.GaloisFields.PadicGroups.SpecialWhittaker.KirillovSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SpecialWhittakerExistence₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

theorem V_iff {r' l : ℕ} (p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K) :
    p ∈ {p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K | ∀ i j, ‖(p - 1) i j‖ ≤ (x.q : ℝ) ^ (-(l : ℤ))} ↔
      SymplecticTransfer.Cong x.v l p := by
  have : (x.q : ℝ) ^ (-(l : ℤ)) = (SymplecticTransfer.qv x.v)⁻¹ ^ l := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]; rfl
  simp only [Set.mem_setOf_eq, this]; rfl

theorem special (D : LocalCorrespondence.Ms x) (r' : ℕ) (σ : LocalCorrespondence.Irr x (r' + 1)) (hσ : σ.Generic) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∃ W ∈ σ.Wh D.ψ,
      SpecialD D {p | ∀ i j, ‖(p - 1) i j‖ ≤ (x.q : ℝ) ^ (-(l : ℤ))} W := by
  obtain ⟨c₀, hc0, hc⟩ := ArtinGaloisProofs.KirillovCellSupport.psi_one D
  refine ⟨c₀, fun l hl => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le hc0 hl
  have hv0 : 0 < (D.dk r').real (IntegralSupportPart x r' l) := vol_pos D l
  obtain ⟨vol, hvol⟩ : ∃ vol : ℝ, (D.dk r').real (IntegralSupportPart x r' l) = vol := ⟨_, rfl⟩
  rw [hvol] at hv0
  obtain ⟨C, hC⟩ : ∃ C : ℂ, ((vol⁻¹ : ℝ) : ℂ) = C := ⟨_, rfl⟩
  have hCc : conj C = C := by rw [← hC, Complex.conj_ofReal]
  have hequi : ∀ (h v : x.G r'), (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) →
      C * fψ D l (v * h) =
        (D.ψ (∑ i : Fin r', ∑ j : Fin r', if i.val + 1 = j.val then v.val i j else 0) : ℂ) * (C * fψ D l h) := by
    intro h v hv
    rw [fψ_left D hc hl ((ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff v).2 hv) h, ← ArtinGaloisProofs.KirillovCellSupport.superdiagonalSum_eq_sum_sum]; ring
  have hsupp : ∃ (ϖ : x.Kˣ) (l' : ℕ) (Cs : Finset (x.G r')), RamanujanSelberg.Unif x.v ϖ ∧ 1 ≤ l' ∧
      (∀ (X : IntegralLocalMatrix x r') (h g : x.G r'), InCongruenceSubgroup₂ ϖ l' X g → C * fψ D l (h * g) = C * fψ D l h) ∧
      ∀ h, C * fψ D l h ≠ 0 → ∃ u ∈ Cs, ∃ (v g : x.G r') (X : IntegralLocalMatrix x r'),
        (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) ∧ InCongruenceSubgroup₂ ϖ l' X g ∧ h = v * u * g := by
    refine ⟨D.ϖ, l, {1}, D.unif, hl0, fun X h g hX => ?_, fun h hne => ?_⟩
    · rw [fψ_right D hc hl (mem_principalCongruenceSubgroup_of_unif_inKm D.unif hl0 hX) h]
    · have hs : h ∈ Supp x r' l := by
        by_contra hs; apply hne; rw [fψ, dif_neg hs, mul_zero]
      obtain ⟨v, hv, g, hg, rfl⟩ := hs
      obtain ⟨X, hX⟩ := exists_inKm_of_mem_principalCongruenceSubgroup D.unif hl0 hg
      exact ⟨1, Finset.mem_singleton_self _, v, g, X, (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff v).1 hv, hX, by rw [mul_one]⟩
  obtain ⟨W, hW, hWf⟩ := ArtinGaloisProofs.KirillovCellSupport.main x D r' σ hσ (fun h => C * fψ D l h) hequi hsupp
  have hWf' : ∀ h : x.G r', LocalCorrespondence.ev W (QL.d1 h.val) = C * fψ D l h := hWf
  have hW1 : W 1 = C := by
    have h1 := hWf' 1
    have h2 : fψ D l (1 : x.G r') = 1 := by
      have := fψ_eq (m := r') D hc hl (v := 1) (g := 1) SymplecticTransfer.UniT.one (one_mem _)
      rw [one_mul] at this
      rw [this, Units.val_one, SymplecticTransfer.superdiagonalSum_one, AddChar.map_zero_eq_one, Circle.coe_one]
    rw [ArtinGaloisProofs.KirillovCellSupport.ev_E, map_one, h2, mul_one] at h1
    exact h1
  have hdet : ∀ h : x.G r', h.val.det ≠ 0 := fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  have key : ∀ (h : x.G r') (c : Fin r' → x.K),
      LocalCorrespondence.ev W (mirabolicMatrix h.val c) = (D.ψ (SymplecticTransfer.supA (mirabolicMatrix 1 c)) : ℂ) * (C * fψ D l h) := by
    intro h c
    have hY : (QL.d1 h.val).det ≠ 0 := by rw [d1_eq, det_mirabolicMatrix_zero]; exact hdet h
    have e : mirabolicMatrix h.val c = (uG (mirabolicMatrix 1 c) (mirabolicMatrix_unitriangular (fun i j _ => rfl) c) *
        GeneralLinearGroup.mkOfDetNeZero (QL.d1 h.val) hY).val := by
      rw [Units.val_mul, val_unitriangularElement]
      show _ = mirabolicMatrix 1 c * QL.d1 h.val
      rw [d1_eq, mirab_mul]; simp
    rw [e, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.ev_val, ArtinGaloisProofs.SupercuspidalFixedPlace.whittaker_unitriangular_mul₂ hW (unitriangularElement_isUnitriangular _ _), val_unitriangularElement]
    have hw : W (GeneralLinearGroup.mkOfDetNeZero (QL.d1 h.val) hY) = LocalCorrespondence.ev W (QL.d1 h.val) :=
      (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.ev_val W _).symm
    rw [hw, hWf' h]
  refine ⟨W, hW, ?_, ?_, ?_, ?_⟩
  · intro h c hne
    rw [key h c] at hne
    have hs : h ∈ Supp x r' l := by
      by_contra hs; apply hne; rw [fψ, dif_neg hs, mul_zero, mul_zero]
    obtain ⟨v, hv, g, hg, e⟩ := hs
    have hvM : ∀ i j, j ≤ i → v.val i j = (1 : Matrix (Fin r') (Fin r') x.K) i j := hv
    refine ⟨uG (mirabolicMatrix v.val c) (mirabolicMatrix_unitriangular hvM c), QL.d1 g.val,
      (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff _).1 (unitriangularElement_isUnitriangular _ _), ?_, ?_⟩
    · rw [V_iff, d1_eq, cong_mirab]
      exact ⟨hg.1, fun i => by rw [Pi.zero_apply, norm_zero]; exact pow_nonneg (SymplecticTransfer.inv_residueCard_pos₂ x.v).le _⟩
    · have e' := congrArg Units.val e
      rw [Units.val_mul] at e'
      rw [val_unitriangularElement, d1_eq, mirab_mul, Matrix.mulVec_zero, zero_add]
      exact congrArg (fun M => mirabolicMatrix M c) e'
  · intro h c hV
    rw [V_iff, cong_mirab] at hV
    have hk : h ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin r') l := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hl0).2 hV.1
    rw [key h c]
    have huc : uG (mirabolicMatrix 1 c) (mirabolicMatrix_unitriangular (fun i j _ => rfl) c) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin (r' + 1)) c₀ :=
      SymplecticTransfer.principalCongruenceSubgroupGL_anti hl ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hl0).2 (cong_mirab.2 ⟨SymplecticTransfer.Cong.one l, hV.2⟩))
    have hψ := hc _ huc (unitriangularElement_isUnitriangular _ _)
    rw [val_unitriangularElement] at hψ
    rw [← one_mul h, fψ_eq D hc hl SymplecticTransfer.UniT.one hk, hψ, Units.val_one, SymplecticTransfer.superdiagonalSum_one, AddChar.map_zero_eq_one,
      Circle.coe_one, hW1]
    ring
  · rw [hW1, ← hC]; exact Complex.ofReal_ne_zero.2 (inv_ne_zero hv0.ne')
  · rw [hW1, hCc]
    unfold kirillovInnerProduct
    have hF : (fun h : x.G r' => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val))) =
        fun h => C * C * (fψ D l h * conj (fψ D l h)) := by
      funext h; rw [hWf' h, map_mul, hCc]; ring
    rw [hF, kirillovSum_eq_measure_integralSupportPart_mul D l _ (C * C) (fun h => by rw [fψ_sq]; split_ifs <;> simp), hvol, ← hC]
    have hr : vol * (vol⁻¹ * vol⁻¹) = vol⁻¹ := by field_simp
    exact_mod_cast hr

end ArtinGaloisProofs.SpecialWhittakerExistence₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpecialWhittakerExistence.specEx_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpecialWhittakerExistence.SpecEx := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpecialWhittakerExistence.SpecEx
  intro x D r' σ hσ ψ' hψ'
  rcases hψ' with rfl | rfl
  · exact ArtinGaloisProofs.SpecialWhittakerExistence₂.special D r' σ hσ
  · have hset : {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → (D.ψ⁻¹) (a * b) = 1} =
        {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      ext b
      simp only [Set.mem_setOf_eq]
      exact forall_congr' fun a => imp_congr_right fun _ => by rw [AddChar.inv_apply', inv_eq_one]
    let D' : LocalCorrespondence.Ms x :=
      { D with ψ := D.ψ⁻¹
               cont := by
                 have e : ⇑(D.ψ⁻¹) = fun a => (D.ψ a)⁻¹ := funext fun a => AddChar.inv_apply' D.ψ a
                 rw [e]; exact D.cont.inv
               ne := inv_ne_one.2 D.ne
               self := by rw [hset]; exact D.self }
    obtain ⟨l₀, h⟩ := ArtinGaloisProofs.SpecialWhittakerExistence₂.special D' r' σ hσ
    exact ⟨l₀, fun l hl => h l hl⟩
