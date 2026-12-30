import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem one_lt_absNorm (v : AutomorphicTensorProduct.Pl k) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega
theorem absNorm_eq_absNorm_placeUnder_pow₂ (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (und h w).asIdeal ^ fd h w := by
  let _ := (incl h).toAlgebra
  have hl : w.asIdeal.LiesOver (und h w).asIdeal := ⟨by rw [placeUnder_eq_iff_comap₂.1 rfl]; rfl⟩
  have e := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (und h w).asIdeal (und h w).isPrime (und h w).ne_bot
  rw [fd, e, Nat.log_pow (one_lt_absNorm _)]
theorem fd_pos (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : 0 < fd h w := by
  have := absNorm_eq_absNorm_placeUnder_pow₂ h w
  rcases Nat.eq_zero_or_pos (fd h w) with e | e
  · rw [e, pow_zero] at this; exact absurd this (one_lt_absNorm w).ne'
  · exact e
theorem qv_eq_qv_placeUnder_pow_residueDegree (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : SymplecticTransfer.qv w = SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k) ^ fd h w := by
  simp only [SymplecticTransfer.qv]; rw [absNorm_eq_absNorm_placeUnder_pow₂ h w]; push_cast; rfl
theorem fd_trans (h : k ≤ k') (h' : k' ≤ k'') (w : AutomorphicTensorProduct.Pl k'') : fd (h.trans h') w = fd h (und h' w) * fd h' w := by
  have e1 := absNorm_eq_absNorm_placeUnder_pow₂ (h.trans h') w
  rw [absNorm_eq_absNorm_placeUnder_pow₂ h' w, absNorm_eq_absNorm_placeUnder_pow₂ h (und h' w), placeUnder_trans₂ h h' w, ← pow_mul] at e1
  exact (Nat.pow_right_injective (one_lt_absNorm _) e1).symm
def ptU (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : Pt := ⟨k, inferInstance, und h w, (ptV k' w).P, (ptV k' w).max, by
  rw [placeUnder_eq_iff_comap₂.1 rfl, show w.asIdeal = (ptV k' w).P.under (𝓞 k') from (ptV k' w).ov.symm, Ideal.under, Ideal.under,
    Ideal.comap_comap]; rfl⟩
theorem pointUnder_le (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : (ptU h w).IsLocalExtension (ptV k' w) := ⟨h, rfl⟩
section cN
variable {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
theorem characterCompNorm_apply (χ : Chr (ptV k v)) (b) : cN h w χ b = χ (LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h b) := rfl
theorem compNorm_mul₂ (χ χ' : Chr (ptV k v)) : cN h w (χ * χ') = cN h w χ * cN h w χ' := rfl
theorem characterCompNorm_one : cN h w (1 : Chr (ptV k v)) = 1 := rfl
theorem characterCompNorm_inv (χ : Chr (ptV k v)) : cN h w χ⁻¹ = (cN h w χ)⁻¹ := rfl
theorem characterCompNorm_pow (χ : Chr (ptV k v)) (n : ℕ) : cN h w (χ ^ n) = cN h w χ ^ n := by
  ext b; simp [characterCompNorm_apply]
theorem characterCompNorm_zpow (χ : Chr (ptV k v)) (n : ℤ) : cN h w (χ ^ n) = cN h w χ ^ n := by
  ext b; simp [characterCompNorm_apply]
theorem continuous_compNorm (hw : und h w = v) {χ : Chr (ptV k v)} (hχ : Continuous χ) : Continuous (cN h w χ) := by
  let _ := (incl h).toAlgebra
  have hm : w ∈ AutomorphicRepresentationsGL.placesOver₃ k' v := mem_placesOver₆.2 hw
  have hc : Continuous (Units.map (AutomorphicRepresentationsGL.nmL (K := k) (L := k') v w)) := Continuous.units_map _ (AutomorphicRepresentationsGL.continuous_localNorm hm)
  exact hχ.comp hc
theorem norm_characterCompNorm_eq_one {χ : Chr (ptV k v)} (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) : ∀ a, ‖(cN h w χ a : ℂ)‖ = 1 := fun _ => hχ _
theorem characterCompNorm_of_unramified (hw : und h w = v) {χ : Chr (ptV k v)} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := v) χ) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := w) (cN h w χ) := by
  subst hw; exact (LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (pointUnder_le h w) (c := χ) u).1
end cN
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem residueCard_eq_absNorm₇ (v : AutomorphicTensorProduct.Pl k) : (ptV k v).q = Ideal.absNorm v.asIdeal := by
  have := AutomorphicRepresentationsGL.Lc.q_eq (ptV k v); simp only [SymplecticTransfer.qv] at this; exact_mod_cast this.symm
theorem q_pt (x : Pt) : x.q = Ideal.absNorm x.v.asIdeal := by
  have := AutomorphicRepresentationsGL.Lc.q_eq x; simp only [SymplecticTransfer.qv] at this; exact_mod_cast this.symm
theorem inertiaDegree_eq_residueDegree (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : AutomorphicRepresentationsGL.relativeResidueDegree₂ k k' (ptV k' w).P = fd h w := by
  have e1 : GaloisComparison.qq k (ptV k' w).P = Ideal.absNorm (und h w).asIdeal := q_pt (ptU h w)
  have e2 : GaloisComparison.qq k' (ptV k' w).P = Ideal.absNorm w.asIdeal := residueCard_eq_absNorm₇ w
  rw [AutomorphicRepresentationsGL.relativeResidueDegree₂, e1, e2]; rfl
theorem valuation_localNorm {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und h w = v) (b : (ptV k' w).Kˣ) :
    E.F.od (LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h b) = fd h w * E.F.od b := by
  subst hw
  have e1 : ‖(b : (ptV k' w).K)‖ = SymplecticTransfer.qv w ^ (-E.F.od b) := SymplecticTransfer.norm_of_val w (E.F.valued_eq_exp_neg_ord₂ b)
  have e2 := LocalCoefficients.BaseChangeRankOne.norm_nmP_eq_qv_zpow (pointUnder_le h w) e1
  have e3 : ‖((LocalCoefficients.BaseChangeRankOne.nmP (ptU h w) (ptV k' w) h b : (ptU h w).Kˣ) : (ptU h w).K)‖ = SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k) ^
      (-E.F.od (LocalCoefficients.BaseChangeRankOne.nmP (ptU h w) (ptV k' w) h b)) := SymplecticTransfer.norm_of_val (und h w : AutomorphicTensorProduct.Pl k) (E.F.valued_eq_exp_neg_ord₂ _)
  rw [e3] at e2
  have e4 := (zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 e2
  have e5 : AutomorphicRepresentationsGL.relativeResidueDegree₂ (ptU h w).k (ptV k' w).k (ptU h w).P = fd h w := inertiaDegree_eq_residueDegree h w
  rw [e5] at e4
  show E.F.od (LocalCoefficients.BaseChangeRankOne.nmP (ptU h w) (ptV k' w) h b) = fd h w * E.F.od b
  linarith
theorem characterCompNorm_nu {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und h w = v) (z : ℂ) :
    cN h w (nu (ptV k v) z) = nu (ptV k' w) z := by
  subst hw
  ext b
  have e := valuation_localNorm (rfl : und h w = und h w) b
  rw [characterCompNorm_apply]
  simp only [nu, WeilDeligneTheory.E.coe_normQuasicharacter]
  rw [e, residueCard_eq_absNorm₇, residueCard_eq_absNorm₇, absNorm_eq_absNorm_placeUnder_pow₂ h w, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  congr 1; push_cast; ring
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem incl_refl : incl (le_refl k) = RingHom.id k := by ext; rfl
theorem placeUnder_refl₅ (w : AutomorphicTensorProduct.Pl k) : und (le_refl k) w = w := by
  rw [BaseChangeAndInduction.placeUnder_eq_iff_comap₂, incl_refl]
  rfl
theorem placesOver_refl₄ (v : AutomorphicTensorProduct.Pl k) : ov (le_refl k) v = {v} := by
  ext w; rw [BaseChangeAndInduction.mem_placesOver₆, placeUnder_refl₅, Finset.mem_singleton]
theorem fd_refl (v : AutomorphicTensorProduct.Pl k) : fd (le_refl k) v = 1 := by
  unfold fd; rw [placeUnder_refl₅]; simpa using Nat.log_pow (BaseChangeAndInduction.one_lt_absNorm v) 1
theorem localNorm_refl₂ {v : AutomorphicTensorProduct.Pl k} (b : (ptV k v).Kˣ) : LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k v) (le_refl k) b = b := by
  letI := (incl (le_refl k)).toAlgebra
  have hE : WeilDeligneTheory.F.Ex (K := k) (L := k) (algebraMap k k) (v := v) (w := v) (RingHom.id _) := ⟨continuous_id, fun a => rfl⟩
  have key := AutomorphicRepresentationsGL.localNorm_eq hE
  apply Units.ext
  simp only [LocalCoefficients.BaseChangeRankOne.nmP]
  erw [Units.coe_map, key]
  exact congrFun (congrArg DFunLike.coe (Algebra.norm_self _)) _
theorem characterCompNorm_refl {v : AutomorphicTensorProduct.Pl k} (χ : Chr (ptV k v)) : cN (le_refl k) v χ = χ := by
  ext b
  rw [BaseChangeAndInduction.characterCompNorm_apply, localNorm_refl₂]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
