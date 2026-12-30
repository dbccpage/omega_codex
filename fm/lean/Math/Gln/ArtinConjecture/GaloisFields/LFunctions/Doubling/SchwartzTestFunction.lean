import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SplitValueStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
set_option autoImplicit false
open MeasureTheory Matrix Complex Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ZetaGammaFactorProduct
open LocalCorrespondence
variable {x : LF} {n : ℕ}

theorem ker_open (χ : x.Kˣ →* ℂˣ) (hχ : Continuous χ) : IsOpen {z | χ z = 1} := by
  have hH : ((χ.ker : Subgroup _) : Set _) ∈ 𝓝 (1 : x.Kˣ) := by
    have hU : {z : x.Kˣ | ‖(χ z : ℂ) - 1‖ < 1 / 2} ∈ 𝓝 1 := by
      refine IsOpen.mem_nhds ?_ (by simp)
      exact isOpen_lt ((Units.continuous_val.comp hχ).sub continuous_const).norm continuous_const
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at hU
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hU
    rw [Valued.mem_nhds] at ht
    obtain ⟨γ, hγ⟩ := ht
    set R := (Valued.v (R := x.K)).restrict with hR
    have hm0 : (0 : _) < min γ.1 1 := lt_min (zero_lt_iff.2 γ.ne_zero) zero_lt_one
    let S : Set x.K := {y | R (y - 1) < min γ.1 1}
    have hS1 : ∀ y ∈ S, R y = 1 := fun y hy => by
      have h : R (y - 1) < R 1 := by rw [map_one]; exact hy.trans_le (min_le_right _ _)
      have := Valuation.map_add_eq_of_lt_right R h
      rwa [sub_add_cancel, map_one] at this
    have hSp : ∀ y ∈ S, ∀ j : ℕ, y ^ j ∈ S := fun y hy j => by
      induction j with
      | zero => show R (y ^ 0 - 1) < _; rw [pow_zero, sub_self, map_zero]; exact hm0
      | succ j ih =>
        show R (y ^ (j + 1) - 1) < _
        have e : y ^ (j + 1) - 1 = y * (y ^ j - 1) + (y - 1) := by ring
        rw [e]
        refine (Valuation.map_add R _ _).trans_lt (max_lt ?_ hy)
        rw [map_mul, hS1 y hy, one_mul]; exact ih
    have hSo : IsOpen S := (Valued.isOpen_ball x.K (min γ.1 1)).preimage
      (continuous_id.sub continuous_const)
    have hSt : S ⊆ t := fun y hy => hγ (by
      show R (y - ((1 : x.Kˣ) : x.K)) < γ.1
      rw [Units.val_one]; exact lt_of_lt_of_le hy (min_le_left _ _))
    refine Filter.mem_of_superset ((hSo.preimage Units.continuous_val).mem_nhds (by
      show R ((1 : x.K) - 1) < _; rw [sub_self, map_zero]; exact hm0)) fun z hz => ?_
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    refine Units.ext (ArtinGaloisProofs.e_loc3.no_small (R := ℂ) _ fun j => ?_)
    have hzj : z ^ j ∈ Units.val ⁻¹' t := by
      show ((z ^ j : x.Kˣ) : x.K) ∈ t
      rw [Units.val_pow_eq_pow_val]; exact hSt (hSp _ hz j)
    have := hts hzj
    simp only [Set.mem_ofPred_eq, map_pow, Units.val_pow_eq_pow_val] at this
    exact this.le
  exact Subgroup.isOpen_of_mem_nhds _ hH

theorem val_open : IsOpenEmbedding (Units.val : x.G n → Matrix (Fin n) (Fin n) x.K) := by
  have ho : IsOpen {M : Matrix (Fin n) (Fin n) x.K | M.det ≠ 0} :=
    isOpen_ne_fun (continuous_id.matrix_det) continuous_const
  let h : x.G n ≃ₜ {M : Matrix (Fin n) (Fin n) x.K // M.det ≠ 0} :=
    { toFun := fun g => ⟨g.val, g.det_ne_zero⟩
      invFun := fun m => GeneralLinearGroup.mkOfDetNeZero m.1 m.2
      left_inv := fun g => Units.ext rfl
      right_inv := fun m => rfl
      continuous_toFun := Units.continuous_val.subtype_mk _
      continuous_invFun := by
        refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
        have e : ∀ m : {M : Matrix (Fin n) (Fin n) x.K // M.det ≠ 0},
            (((GeneralLinearGroup.mkOfDetNeZero m.1 m.2)⁻¹ : x.G n) : Matrix (Fin n) (Fin n) x.K) =
              (m.1.det)⁻¹ • m.1.adjugate := fun m => by
          rw [Matrix.coe_units_inv]
          show (m.1)⁻¹ = _
          rw [Matrix.inv_def, Ring.inverse_eq_inv']
        simp only [e]
        exact ((continuous_subtype_val.matrix_det).inv₀ fun m => m.2).smul continuous_subtype_val.matrix_adjugate }
  exact ho.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem schwartz_levelTestFunction (χ : x.Kˣ →* ℂˣ) (hχ : Continuous χ) (z : x.Kˣ) (U : Subgroup (x.G n))
    (hU : IsOpen (U : Set (x.G n))) (hc : IsCompact (U : Set (x.G n))) : ArtinGalois.TDbl.IsMatrixSchwartz (ArtinGalois.TDbl.levelCosetTestFunction χ z U) := by
  let S : Set (Fin n → Fin n → x.K) := {l | ∃ k ∈ U, (k : Matrix (Fin n) (Fin n) x.K) = (z : x.K)⁻¹ • Matrix.of l}
  let T : Matrix (Fin n) (Fin n) x.K → (Fin n → Fin n → x.K) := fun M => Matrix.of.symm ((z : x.K) • M)
  have hS : S = T '' (Units.val '' (U : Set (x.G n))) := by
    ext l
    constructor
    · rintro ⟨k, hk, e⟩
      exact ⟨k.val, ⟨k, hk, rfl⟩, by simp [T, e]⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp [T]⟩
  have hS' : S = (fun l => (z : x.K)⁻¹ • Matrix.of l) ⁻¹' (Units.val '' (U : Set (x.G n))) := by
    ext l; exact Iff.rfl
  have hT : Continuous T := continuous_id.const_smul (z : x.K)
  have hSc : IsCompact S := hS ▸ (hc.image Units.continuous_val).image hT
  have hSo : IsOpen S := hS' ▸ (val_open.isOpenMap _ hU).preimage
    (show Continuous (fun l : Matrix (Fin n) (Fin n) x.K => (z : x.K)⁻¹ • l) from (continuous_id (X := Matrix (Fin n) (Fin n) x.K)).const_smul ((z : x.K)⁻¹))
  have h0 : ∀ l, l ∉ S → ArtinGalois.TDbl.levelCosetTestFunction χ z U l = 0 := fun l hl => if_neg hl
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun l => ?_, HasCompactSupport.intro hSc h0⟩
  by_cases hl : l ∈ S
  · have hd : (Matrix.of l).det ≠ 0 := by
      obtain ⟨k, _, e⟩ := hl
      intro h
      refine k.det_ne_zero ?_
      rw [e, Matrix.det_smul, h, mul_zero]
    let E : Set x.Kˣ := {u | χ u = χ (Units.mk0 _ hd)}
    have hE : IsOpen E := by
      have : E = ((Units.mk0 _ hd)⁻¹ * ·) ⁻¹' {u | χ u = 1} := by
        ext u; simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv, inv_mul_eq_one]; exact eq_comm
      exact this ▸ (ker_open χ hχ).preimage (continuous_const_mul _)
    have hEo : IsOpen (Units.val '' E) := IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ hE
    have hc' : Continuous fun l' : Fin n → Fin n → x.K => (Matrix.of l').det :=
      Continuous.matrix_det (A := fun l' : Fin n → Fin n → x.K => Matrix.of l') continuous_id
    filter_upwards [hSo.mem_nhds hl, (hEo.preimage hc').mem_nhds ⟨_, rfl, rfl⟩] with l' h1 h2
    obtain ⟨u, hu, eu⟩ := h2
    have eu' : (u : x.K) = (Matrix.of l').det := eu
    have hd' : (Matrix.of l').det ≠ 0 := eu' ▸ u.ne_zero
    have : Units.mk0 _ hd' = u := Units.ext eu.symm
    unfold ArtinGalois.TDbl.levelCosetTestFunction
    rw [if_pos (by exact h1), if_pos (by exact hl), dif_pos hd, dif_pos hd', this, show χ u = χ (Units.mk0 _ hd) from hu]
  · filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hl] with l' h1
    rw [h0 l' h1, h0 l hl]

end ArtinGaloisProofs.ZetaGammaFactorProduct
