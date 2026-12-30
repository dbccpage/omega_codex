import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.InvertiblePart
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs ArtinGaloisProofs.f42
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ : LocalCorrespondence.Irr x (m + 1)}

theorem lp_inv_apply (a b : Fin (m + 1)) :
    ((lp m ϖ : GeneralLinearSucc x m)⁻¹).val a b = if a = b then (if a.val < m then ((ϖ⁻¹ : x.Kˣ) : x.K) else 1) else 0 := by
  show Matrix.diagonal (fun a : Fin (m + 1) => (((if a.val < m then ϖ else 1 : x.Kˣ))⁻¹ : x.Kˣ).val) a b = _
  rw [Matrix.diagonal_apply]
  by_cases h : a = b
  · rw [if_pos h, if_pos h]; split_ifs <;> simp
  · rw [if_neg h, if_neg h]

theorem lp_conj (g : GeneralLinearSucc x m) (a b : Fin (m + 1)) :
    ((lp m ϖ : GeneralLinearSucc x m)⁻¹ * g * lp m ϖ).val a b =
      (if a.val < m then ((ϖ⁻¹ : x.Kˣ) : x.K) else 1) * g.val a b * (if b.val < m then (ϖ : x.K) else 1) := by
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single b, Matrix.mul_apply, Finset.sum_eq_single a,
    lp_inv_apply, lp_apply, if_pos rfl, if_pos rfl]
  · intro j _ hj; rw [lp_inv_apply, if_neg (Ne.symm hj), zero_mul]
  · simp
  · intro j _ hj; rw [lp_apply, if_neg hj, mul_zero]
  · simp

theorem det_conj (g : GeneralLinearSucc x m) : ((lp m ϖ : GeneralLinearSucc x m)⁻¹ * g * lp m ϖ).val.det = g.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
    Units.mul_inv, Matrix.det_one, one_mul]

theorem congruence_condition_conj_diagonal (hu : RamanujanSelberg.Unif x.v ϖ) {g : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g) (h0 : ∀ a, a ≠ LastIndex₄ m → g.val a (LastIndex₄ m) = 0) :
    HasSmallLastRow m c ϖ ((lp m ϖ : GeneralLinearSucc x m)⁻¹ * g * lp m ϖ) := by
  have hle : Valued.v (ϖ : x.K) ≤ 1 := (Unif.lt_one hu).le
  obtain ⟨hi, hd⟩ := ArtinGaloisProofs.f42.mem_integralGL_iff_det_unit.1 hg.1
  refine ⟨ArtinGaloisProofs.f42.mem_integralGL_iff_det_unit.2 ⟨fun a b => ?_, by rw [det_conj]; exact hd⟩, fun a ha => ?_⟩
  · rw [lp_conj]
    by_cases ha : a = LastIndex₄ m
    · subst ha
      rw [if_neg (by simp), one_mul, map_mul]
      refine mul_le_one' (hi _ _) ?_
      split_ifs <;> simp [hle]
    · by_cases hb : b = LastIndex₄ m
      · subst hb; rw [h0 a ha]; simp
      · rw [if_pos (lt_iff.2 ha), if_pos (lt_iff.2 hb), mul_right_comm, Units.inv_mul, one_mul]
        exact hi a b
  · rw [lp_conj, if_neg (by simp), one_mul, map_mul, if_pos (lt_iff.2 ha)]
    exact (mul_le_of_le_one_right' hle).trans (hg.2 a ha)

theorem conj_last (g : GeneralLinearSucc x m) :
    ((lp m ϖ : GeneralLinearSucc x m)⁻¹ * g * lp m ϖ).val (LastIndex₄ m) (LastIndex₄ m) = g.val (LastIndex₄ m) (LastIndex₄ m) := by
  rw [lp_conj, if_neg (show ¬ (LastIndex₄ m).val < m by simp), one_mul, if_neg (show ¬ (LastIndex₄ m).val < m by simp), mul_one]

theorem uu_mul_val_apply (y : Fin m → x.K) (g : GeneralLinearSucc x m) (a b : Fin (m + 1)) :
    (uu y * g).val a b = g.val a b + (Fin.snoc y 0 : Fin (m + 1) → x.K) a * g.val (LastIndex₄ m) b := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [upperUnipotent_apply₂, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

section sum
variable (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (H : Subgroup (GeneralLinearSucc x m))
  (hH : ∀ g, g ∈ H ↔ HasSmallLastRow m c ϖ g ∧ χ (g.val (LastIndex₄ m) (LastIndex₄ m)) = 1)
include hχ hc hH

theorem unipotent_mem_level {u : GeneralLinearSucc x m} (hu : u ∈ NN x m) : u ∈ H := by
  obtain ⟨y, hy, rfl⟩ := mem_integralUnipotent_succ_iff.1 hu
  exact (hH _).2 ⟨JM_uu_of_valuation_le_one hy, by rw [uu_apply_last_last, map_one]⟩

theorem fix_H {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) {g : GeneralLinearSucc x m} (hg : g ∈ H) : σ.π g v = v := by
  rw [apply_eq_character_smul_of_mem_EJ hχ hc hv ((hH g).1 hg).1, ((hH g).1 hg).2, one_smul]

def Φz (u : ConjugateSubgroupQuotient (NN x m) (lp m ϖ : GeneralLinearSucc x m)) : GeneralLinearSucc x m ⧸ H :=
  (((Quotient.out u : NN x m) : GeneralLinearSucc x m) * lp m ϖ : GeneralLinearSucc x m)

theorem Φz_range : Set.range (Φz (ϖ := ϖ) H) = MulAction.orbit H ((lp m ϖ : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ H) := by
  ext δ
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨_, unipotent_mem_level hχ hc H hH (Quotient.out u : NN x m).2⟩, rfl⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨hJ, hchi⟩ := (hH k).1 hk
    have hl := HasSmallLastRow.last hχ.1 hc hJ
    have hl0 : k.val (LastIndex₄ m) (LastIndex₄ m) ≠ 0 := fun e => by simp [e] at hl
    let y : Fin m → x.K := fun a => k.val a.castSucc (LastIndex₄ m) / k.val (LastIndex₄ m) (LastIndex₄ m)
    have hy : ∀ a, Valued.v (y a) ≤ 1 := fun a => by
      show Valued.v (_ / _) ≤ 1
      rw [map_div₀, hl, div_one]; exact (ArtinGaloisProofs.f42.mem_integralGL_iff_det_unit.1 hJ.1).1 _ _
    have hyN : uu y ∈ NN x m := mem_integralUnipotent_succ_iff.2 ⟨y, hy, rfl⟩
    set g1 : GeneralLinearSucc x m := (uu y)⁻¹ * k with hg1
    have hg1H : g1 ∈ H := mul_mem (inv_mem (unipotent_mem_level hχ hc H hH hyN)) hk
    have h0 : ∀ a, a ≠ LastIndex₄ m → g1.val a (LastIndex₄ m) = 0 := fun a ha => by
      obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last ha
      rw [hg1, ← upperUnipotent_neg₃, uu_mul_val_apply, Fin.snoc_castSucc, Pi.neg_apply, neg_mul, div_mul_cancel₀ _ hl0, add_neg_cancel]
    have hz : (lp m ϖ : GeneralLinearSucc x m)⁻¹ * g1 * lp m ϖ ∈ H :=
      (hH _).2 ⟨congruence_condition_conj_diagonal hχ.1 ((hH _).1 hg1H).1 h0, by rw [conj_last]; exact ((hH _).1 hg1H).2⟩
    refine ⟨((⟨uu y, hyN⟩ : NN x m) : ConjugateSubgroupQuotient (NN x m) (lp m ϖ : GeneralLinearSucc x m)), ?_⟩
    show _ = ((k * lp m ϖ : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ H)
    obtain ⟨e, he⟩ := QuotientGroup.mk_out_eq_mul
      (((NN x m).map (MulAut.conj (lp m ϖ : GeneralLinearSucc x m)).toMonoidHom).subgroupOf (NN x m)) ⟨uu y, hyN⟩
    obtain ⟨nu, hnu, hne⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 e.2)
    have hne' : (lp m ϖ : GeneralLinearSucc x m) * nu * (lp m ϖ)⁻¹ = ((e : NN x m) : GeneralLinearSucc x m) := hne
    rw [Φz, he, QuotientGroup.eq]
    have : ((((⟨uu y, hyN⟩ : NN x m) * e : NN x m) : GeneralLinearSucc x m) * lp m ϖ)⁻¹ * (k * lp m ϖ) =
        nu⁻¹ * ((lp m ϖ : GeneralLinearSucc x m)⁻¹ * g1 * lp m ϖ) := by
      rw [Subgroup.coe_mul, ← hne', hg1]; group
    rw [this]
    exact mul_mem (inv_mem (unipotent_mem_level hχ hc H hH hnu)) hz

theorem Φz_inj : Function.Injective (Φz (ϖ := ϖ) H) := by
  intro u u' h
  rw [Φz, Φz, QuotientGroup.eq] at h
  rw [← QuotientGroup.out_eq' u, ← QuotientGroup.out_eq' u', QuotientGroup.eq, Subgroup.mem_subgroupOf,
    Subgroup.mem_map]
  set n : NN x m := (Quotient.out u)⁻¹ * Quotient.out u' with hn
  obtain ⟨y, hy, hny⟩ := mem_integralUnipotent_succ_iff.1 n.2
  refine ⟨(lp m ϖ : GeneralLinearSucc x m)⁻¹ * (n : GeneralLinearSucc x m) * lp m ϖ, ?_, ?_⟩
  · have hH' : (lp m ϖ : GeneralLinearSucc x m)⁻¹ * (n : GeneralLinearSucc x m) * lp m ϖ ∈ H := by
      convert h using 1
      rw [hn, Subgroup.coe_mul, Subgroup.coe_inv]; group
    have hi := (ArtinGaloisProofs.f42.mem_integralGL_iff_det_unit.1 ((hH _).1 hH').1.1).1
    refine mem_integralUnipotent_succ_iff.2 ⟨fun a => ((ϖ⁻¹ : x.Kˣ) : x.K) * y a, fun a => ?_, ?_⟩
    · have := hi a.castSucc (LastIndex₄ m)
      rw [lp_conj, if_pos (by simp), if_neg (by simp), mul_one, hny, upperUnipotent_apply₂, if_neg (Fin.castSucc_ne_last a),
        if_pos rfl, Fin.snoc_castSucc, zero_add] at this
      exact this
    · refine Units.ext (Matrix.ext fun a b => ?_)
      rw [lp_conj, hny, upperUnipotent_apply₂, upperUnipotent_apply₂]
      by_cases hb : b = LastIndex₄ m
      · subst hb
        rw [if_pos rfl, if_pos rfl, if_neg (show ¬ (LastIndex₄ m).val < m by simp), mul_one]
        by_cases ha : a = LastIndex₄ m
        · subst ha; simp
        · obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last ha
          rw [if_neg ha, if_pos (by simp), Fin.snoc_castSucc, Fin.snoc_castSucc]; simp
      · rw [if_neg hb, add_zero, if_pos (lt_iff.2 hb)]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, if_pos (lt_iff.2 hb), mul_one, Units.inv_mul]; simp [hb]
        · rw [if_neg hab, mul_zero, zero_mul]; simp [hab, hb]
  · show (lp m ϖ : GeneralLinearSucc x m) * ((lp m ϖ : GeneralLinearSucc x m)⁻¹ * (n : GeneralLinearSucc x m) * lp m ϖ) * (lp m ϖ)⁻¹ = _
    group

theorem orbit_sum_eq {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) :
    ∑ᶠ h ∈ MulAction.orbit H ((lp m ϖ : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ H), σ.π (Quotient.out h) v = centralBlockOperator σ m ϖ v := by
  rw [← Φz_range hχ hc H hH, finsum_mem_range (Φz_inj hχ hc H hH), centralBlockOperator, star_eq_cosetSum, ConjugateQuotientSum]
  refine finsum_congr fun u => ?_
  obtain ⟨s, hs, es⟩ := out_mk (U := H) (((Quotient.out u : NN x m) : GeneralLinearSucc x m) * lp m ϖ : GeneralLinearSucc x m)
  rw [Φz, es, map_mul, Module.End.mul_apply, fix_H hχ hc H hH hv hs]

end sum
end ArtinGaloisProofs.OrdinaryPartLine
