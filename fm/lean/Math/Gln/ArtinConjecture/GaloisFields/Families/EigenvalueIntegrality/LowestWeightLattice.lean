import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.NormalizedDiagonalPreservesLattice
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.LatticeOperators
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.WeylDatumWeights
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.EmbeddingsAbovePlace
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam.Intg
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

lemma above_p {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ D.P w) : (B.p : 𝓞 D.K) ∈ w.asIdeal := by
  obtain ⟨v, hv, hwv⟩ := h
  unfold Datum.P at hv
  split at hv
  swap
  · exact hv.elim
  obtain ⟨u, huv, ⟨e, hue, he⟩, -⟩ := hv
  have he' : (B.p : 𝓞 B.E) ∈ e.asIdeal := (he _).2 (by simpa using ArtinGaloisProofs.EigenvalueIntegrality.norm_p_lt (p := B.p))
  have hu : (B.p : 𝓞 D.kF) ∈ u.asIdeal := by
    have := (mem_asIdeal_iff_incl_mem_of_liesOver (show B.E ≤ D.kF from le_sup_left) hue _).1 he'
    rwa [map_natCast] at this
  have hv' : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
    rw [mem_asIdeal_iff_incl_mem_of_liesOver (show D.F ≤ D.kF from le_sup_right) huv, map_natCast]
    exact hu
  have := (mem_asIdeal_iff_incl_mem_of_liesOver D.hFK hwv _).1 hv'
  rwa [map_natCast] at this

lemma res_inj : Function.Injective (Fac.res : Fac D → (D.K →+* Ql B.p)) := ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective

def facInd (w : PlP D) : {j : Fac D // j.1 = w} ≃ {ι : D.K →+* Ql B.p // Ind ι w.1} :=
  Equiv.ofBijective (fun j => ⟨j.1.res, by
    obtain ⟨⟨w', σ⟩, hj⟩ := j
    subst hj
    exact ind _⟩) ⟨fun a b h => Subtype.ext (res_inj (congrArg Subtype.val h)), fun ι => by
    obtain ⟨σ, hσ, he⟩ := emb_ext ι.1 ι.2
    exact ⟨⟨⟨w, σ, hσ⟩, rfl⟩, Subtype.ext he⟩⟩

def exi (D : Datum B) (i : ℕ) : ℤ :=
  ∑ r ∈ low (n := D.N) i, ((B.b : ℤ) - r.val - B.κ * ((B.b : ℤ) - r.val))

lemma sum_top_eq_neg_exponent (i : ℕ) : (∑ r ∈ Finset.univ.filter (fun r : Fin D.N => D.N ≤ r.val + i),
    ((B.b : ℤ) - r.val - B.κ * ((B.b : ℤ) - r.val))) = - exi D i := by
  rw [exi, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv Fin.revPerm (fun r => ?_) fun r _ => ?_
  · have := r.isLt
    simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
    omega
  · have h1 := r.isLt
    have hN : D.N = 2 * B.b + 1 := B.hp
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [Nat.cast_sub (by omega : r.val + 1 ≤ D.N)]
    push_cast
    rw [show (D.N : ℤ) = 2 * B.b + 1 by exact_mod_cast hN]
    ring

lemma two_mul_exponent {i : ℕ} (hi : i ≤ D.N) : 2 * exi D i = (1 - (B.κ : ℤ)) * ((i : ℤ) * ((D.N : ℤ) - i)) := by
  induction i with
  | zero => simp [exi, low]
  | succ k ih =>
    have hk : k < D.N := hi
    have e : low (n := D.N) (k + 1) = insert ⟨k, hk⟩ (low k) := by
      ext r; simp [low, Fin.ext_iff]; omega
    have hN : (D.N : ℤ) = 2 * B.b + 1 := by
      have : D.N = 2 * B.b + 1 := B.hp
      exact_mod_cast this
    rw [exi, e, Finset.sum_insert (by simp [low]), mul_add, ← exi, ih hk.le]
    push_cast
    rw [hN]
    ring

section fix_w
variable (w : PlP D) (π : w.1.adicCompletion D.K)

def tw (j : Fac D) : Ql B.p := tv w π j

def lowestWeightEigenvalueDiag (i : ℕ) : Ql B.p := ∏ᶠ j : Fac D, tw w π j ^ exi D i

lemma lat_fac (hπ : IsUnif π) (W0 : BasicWeightData D) (i : ℕ) (g : PadicGeneralLinearProduct D) (hne : ∀ w', w' ≠ w → g w' = 1)
    (hg : (g w).val = Matrix.diagonal fun r => if r.val < i then π else 1) (j : Fac D)
    (x : TensorPowerDetModel (Ql B.p) D.N W0.m) (hx : x ∈ W0.lat (Zbp B)) :
    (tw w π j ^ exi D i)⁻¹ • W0.ξ (embeddingFactorHom D j g) x ∈ W0.lat (Zbp B) := by
  by_cases h : j.1 = w
  swap
  · have h1 : embeddingFactorHom D j g = 1 := by
      by_cases hu : j.Up <;> simp [embeddingFactorHom, hu, hne j.1 h]
    simpa [h1, tw, tv, h] using hx
  obtain ⟨w', σ⟩ := j
  subst h
  have ht := uniformizerFactorValue_ne_zero hπ ⟨w', σ⟩
  have hO := tv_mem_Zbp_of_isUnif hπ ⟨w', σ⟩
  have hg1 : (g w').val.map σ.1 = BlockScalingMatrix i (σ.1 π) := by
    rw [hg, Matrix.diagonal_map (map_zero _)]
    simp [BlockScalingMatrix, apply_ite σ.1]
  by_cases hu : Fac.Up (⟨w', σ⟩ : Fac D)
  · refine smul_blockScaling_mem_lattice W0 i (Zbp B) ht hO _ ?_ x hx
    simp only [tw, embeddingFactorHom, if_pos hu, MonoidHom.comp_apply, tv_apply_self]
    exact hg1
  · have := smul_blockScaling_inv_mem_lattice W0 i (Zbp B) ht hO (embeddingFactorHom D ⟨w', σ⟩ g) ?_ x hx
    · rw [sum_top_eq_neg_exponent, _root_.zpow_neg] at this
      exact this
    simp only [embeddingFactorHom, if_neg hu, MonoidHom.comp_apply, tv_apply_self]
    change ((Matrix.GeneralLinearGroup.map σ.1 (g w'))⁻¹).valᵀ = _
    rw [Matrix.coe_units_inv]
    change ((g w').val.map σ.1)⁻¹ᵀ = _
    have h0 : σ.1 π ≠ 0 := by rwa [tv_apply_self] at ht
    rw [hg1, Matrix.inv_eq_left_inv (B := BlockScalingMatrix i (σ.1 π)⁻¹)]
    · simp [BlockScalingMatrix]
    · rw [BlockScalingMatrix, BlockScalingMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext r
      by_cases hr : r.val < i <;> simp [hr, h0]

lemma lowestWeightEigenvalueDiag_ne (hπ : IsUnif π) (i : ℕ) : lowestWeightEigenvalueDiag w π i ≠ 0 := by
  have : Fintype (Fac D) := Fintype.ofFinite _
  rw [lowestWeightEigenvalueDiag, finprod_eq_prod_of_fintype]
  exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (uniformizerFactorValue_ne_zero hπ j)

lemma T_lat (hπ : IsUnif π) (W0 : BasicWeightData D) (i : ℕ) (g : PadicGeneralLinearProduct D) (hne : ∀ w', w' ≠ w → g w' = 1)
    (hg : (g w).val = Matrix.diagonal fun r => if r.val < i then π else 1) (x : AmbientWeightTensorSpace (WFb W0))
    (hx : x ∈ WeylModuleLattice (Zbp B) (WFb W0)) :
    (lowestWeightEigenvalueDiag w π i)⁻¹ • WeylModulePadicRepresentation (WFb W0) g x ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
  have : Fintype (Fac D) := Fintype.ofFinite _
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨f, hf, rfl⟩
    refine Submodule.subset_span ⟨fun j => (tw w π j ^ exi D i)⁻¹ • W0.ξ (embeddingFactorHom D j g) (f j),
      fun j => lat_fac w π hπ W0 i g hne hg j (f j) (hf j), ?_⟩
    refine Eq.trans ?_ (MultilinearMap.map_smul_univ (PiTensorProduct.tprod (Ql B.p))
      (fun j : Fac D => (tw w π j ^ exi D i)⁻¹) (fun j : Fac D => W0.ξ (embeddingFactorHom D j g) (f j))).symm
    rw [Finset.prod_inv_distrib, lowestWeightEigenvalueDiag, finprod_eq_prod_of_fintype]
    simp only [WeylModulePadicRepresentation, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply]
    erw [PiTensorProduct.map_tprod]
    rfl
  · simp
  · intro y z _ _ hy hz
    rw [map_add, smul_add]
    exact add_mem hy hz
  · intro r y _ hy
    rw [Subring.smul_def, map_smul, smul_comm, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hy

lemma val_lowestWeightEigenvalueDiag (hπ : IsUnif π) (i : ℕ) (hi : i ≤ D.N) :
    let vpi : ℝ := 1 / (w.1.asIdeal.ramificationIdx ℤ : ℝ)
    let s : Fin D.N → ℝ := fun k => -vpi * ∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w.1}, ((basic D).a (rs D.hFK ι.1) k : ℝ)
    ArtinGalois.ParahoricJacquetModule.val B.iC ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) * (i * (D.N - i) / 2 : ℝ) + (∑ k : Fin D.N with k.val < i, s k)
      = ArtinGalois.ParahoricJacquetModule.val B.iC (B.iC (lowestWeightEigenvalueDiag w π i)) := by
  intro vpi s
  have : Fintype (Fac D) := Fintype.ofFinite _
  have hone : (1 : ℝ) < B.p := by exact_mod_cast B.fp.out.one_lt
  have hq : ArtinGalois.ParahoricJacquetModule.val B.iC ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) =
      (Nat.card {ι : D.K →+* Ql B.p // Ind ι w.1} : ℝ) * vpi := by
    rw [ArtinGalois.ParahoricJacquetModule.val, map_natCast, ← card_eq w.2, mul_one_div]
    rfl
  have hlog : ∀ j : Fac D, j.1 = w → Real.logb B.p ‖tw w π j‖ = -vpi := by
    intro j hj
    obtain ⟨w', σ⟩ := j
    subst hj
    obtain ⟨α, h1, h2, -⟩ := exists_alpha (p := B.p) w'.1
    have hα : ‖σ.1 π‖ = ‖Fac.res (⟨w', σ⟩ : Fac D) α‖ := norm_unif σ.1 σ.2 π hπ α h1 h2
    have := congrArg (Real.logb B.p) (ind_norm w'.2 h1 h2 _ (ind (⟨w', σ⟩ : Fac D)))
    rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one hone, ← hα] at this
    rw [tw, tv_apply_self]
    simp only [vpi]
    have he : (0 : ℝ) < w'.1.asIdeal.ramificationIdx ℤ := by exact_mod_cast Ideal.ramificationIdx_pos _ _
    field_simp
    linarith
  have hz : ∀ j : Fac D, j.1 ≠ w → Real.logb B.p ‖tw w π j‖ = 0 := fun j hj => by simp [tw, tv, hj]
  have hl : ArtinGalois.ParahoricJacquetModule.val B.iC (B.iC (lowestWeightEigenvalueDiag w π i)) = (Nat.card {ι : D.K →+* Ql B.p // Ind ι w.1} : ℝ) * vpi * exi D i := by
    rw [ArtinGalois.ParahoricJacquetModule.val, RingEquiv.symm_apply_apply, lowestWeightEigenvalueDiag, finprod_eq_prod_of_fintype, norm_prod,
      Real.logb_prod _ _ fun j _ => norm_ne_zero_iff.2 (zpow_ne_zero _ (show tw w π j ≠ 0 from uniformizerFactorValue_ne_zero hπ j))]
    rw [Finset.sum_congr rfl fun j _ => show Real.logb B.p ‖tw w π j ^ exi D i‖ = (exi D i : ℝ) * Real.logb B.p ‖tw w π j‖ by
      simp [Real.logb, Real.log_zpow, mul_div_assoc]]
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fac D => j.1 = w) Finset.univ)
      (fun j _ h => by rw [hz j (by simpa using h), mul_zero]),
      Finset.sum_congr rfl (fun j h => by rw [hlog j (Finset.mem_filter.1 h).2]), Finset.sum_const, nsmul_eq_mul,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (facInd w)]
    ring
  have ha : ∀ (τ : D.F →+* Ql B.p) (k : Fin D.N), ((basic D).a τ k : ℝ) = B.κ * ((B.b : ℝ) - k.val) := by
    intro τ k
    simp [basic, RegularWeightTuple.a]
    try ring
  have hS : (∑ k : Fin D.N with k.val < i, s k) =
      -vpi * (Nat.card {ι : D.K →+* Ql B.p // Ind ι w.1} : ℝ) * (B.κ * ∑ k ∈ low (n := D.N) i, ((B.b : ℝ) - k.val)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Finite {ι : D.K →+* Ql B.p // Ind ι w.1} := inferInstance
    have := Fintype.ofFinite {ι : D.K →+* Ql B.p // Ind ι w.1}
    simp only [s, ha, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Finset.card_univ]
    try ring
  have hsum : (exi D i : ℝ) = (1 - (B.κ : ℝ)) * ∑ k ∈ low (n := D.N) i, ((B.b : ℝ) - k.val) := by
    rw [exi, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have h2 : 2 * (exi D i : ℝ) = (1 - (B.κ : ℝ)) * ((i : ℝ) * ((D.N : ℝ) - i)) := by
    exact_mod_cast two_mul_exponent hi
  have hκ : (1 : ℝ) - B.κ ≠ 0 := by
    have : (2 : ℝ) ≤ B.κ := by exact_mod_cast B.hκ
    linarith
  have h3 : ∑ k ∈ low (n := D.N) i, ((B.b : ℝ) - k.val) = (i : ℝ) * ((D.N : ℝ) - i) / 2 := by
    rw [hsum, mul_left_comm] at h2
    have := mul_left_cancel₀ hκ h2
    linarith
  rw [hl, hS, hq, hsum, h3]
  ring

end fix_w
end ArtinGaloisProofs.EigenvalueIntegrality
