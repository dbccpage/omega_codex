import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GindikinKarpelevich.WeylElementValue
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

theorem sorted (hwall : St_wall) (n : ℕ) (d : Bool) : ∃ m, ∃ L : Fin m ≃ RadicalRoot d n, StrictMono fun j => wall (L j) := by
  let S := Finset.univ.image (wall : RadicalRoot d n → ℤ)
  have hinj := (hwall n d).1
  let iso := S.orderIsoOfFin rfl
  let eR : RadicalRoot d n ≃ S := Equiv.ofBijective (fun α => ⟨wall α, Finset.mem_image_of_mem _ (Finset.mem_univ α)⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨α, rfl⟩⟩
  have hw : ∀ j, wall ((iso.toEquiv.trans eR.symm) j) = (iso j : ℤ) := fun j =>
    congrArg Subtype.val (eR.apply_symm_apply (iso j))
  refine ⟨S.card, iso.toEquiv.trans eR.symm, fun a b h => ?_⟩
  show wall _ < wall _
  rw [hw, hw]; exact iso.strictMono h

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → GeneralLinearForms.ReductionTheory.St_mat → SpinorGroup.AllLeviEmbeddingProperties → SpinorGroup.AllWeylElementProperties → SpinorGroup.St_nn → SpinorGroup.St_act → SpinorGroup.St_wall →
    LocalHaarMeasureProperties → LocalSphericalDataStatement → St_ch0 → St_chain → St_shear → RootFactorProduct → GindikinKarpelevichBorel := by
  intro hq1 hpl _ hmt hwi hnn hact hwall hmu hkv hch0 hchain hsh hprd k _ _ v n d
  have hq : 2 ≤ q v := (hq1 k).1 v
  have hqp : 0 < q v := by linarith
  have hsq : (√(q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hqp).ne'
  refine ⟨q v ^ n.choose 2 * ∏ i : Fin n, √(q v) ^ (-(2 * (i.val : ℤ) + d.toNat)),
    mul_pos (pow_pos hqp _) (Finset.prod_pos fun i _ => zpow_pos (Real.sqrt_pos.mpr hqp) _), ?_⟩
  intro θ ε c z ω F hθ hε hz hB hS
  obtain ⟨m, L, hL⟩ := sorted hwall n d
  have hwpos : ∀ α : RadicalRoot d n, 0 < wall α := fun α => ((hwall n d).2.2.2.1 α).1
  have hcN0 : ∀ i, cN d 0 i = 0 := fun i =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun β _ h => (lt_asymm (hwpos β) h.1).elim)
  have hY : ∃ Y', Y' ≠ 0 ∧ IsSec d θ ε Y' ω F ∧
      ∀ i, z i * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n) * Y' = cχ d (q v) ε (fun i => z i * c) 0 i := by
    by_cases hc : c = 0
    · have hn0 : IsEmpty (Fin n) := ⟨fun i => (hz i).1 (by rw [hc, mul_zero])⟩
      refine ⟨1, one_ne_zero, fun a κ r h1 h2 => ?_, fun i => isEmptyElim i⟩
      have hd : GeneralLinearGroup.det a.2.2 = 1 :=
        Units.ext (by rw [GeneralLinearGroup.val_det_apply, Matrix.det_isEmpty, Units.val_one])
      rw [hS a κ r h1 h2, hd, Units.val_one, order_one_of_haar hmu, zpow_zero, zpow_zero]
    · refine ⟨c * ε * (√(q v) : ℂ) ^ (1 - (n : ℤ) - d.toNat),
        mul_ne_zero (mul_ne_zero hc hε) (zpow_ne_zero _ hsq), hS, fun i => ?_⟩
      have hexp : (2 * ((cN d 0 i : ℕ) : ℤ) + 2 * (i.val : ℤ) + 2 - 2 * n - d.toNat) =
          (2 * (i.val : ℤ) + 1 - n) + (1 - n - d.toNat) := by rw [hcN0 i]; push_cast; ring
      unfold cχ
      rw [hexp, zpow_add₀ hsq]; ring
  obtain ⟨Y', hY0, hSY, hχ⟩ := hY
  have hz0 : ∀ i, z i ≠ 0 := fun i => left_ne_zero_of_mul (hz i).1
  obtain ⟨hF1, hCh⟩ := hch0 k v n d θ ε Y' z ω F hε hY0 hz0 hB hSY
  have hχ' : (fun i => z i * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n) * Y') = cχ d (q v) ε (fun i => z i * c) 0 :=
    funext hχ
  rw [hχ'] at hCh
  obtain ⟨hint, hChT, hval⟩ := hchain k v n d θ m L 0 ε (fun i => z i * c) F hθ hL
    (fun α => ⟨fun _ => ⟨L.symm α, L.apply_symm_apply α⟩, fun _ => (hwpos α).le⟩) (fun α => (hwpos α).ne')
    (by positivity) hε hz hCh
  have hww : ∀ x : RadicalRoot d n → kv v, ww (kv v) n * nn x = nb x * ww (kv v) n := fun x => by unfold nb; group
  have hWG : ww (kv v) n ∈ SpinorNormaliser (kv v) n d := (hwi (kv v) n).mem d Finset.univ
  have htr := transport hmu hsh hact hnn L (ww (kv v) n) F
  unfold HasGindikinKarpelevichIntegral
  simp only [hww]
  refine ⟨htr.1.mpr (hint _ hWG), ?_⟩
  rw [htr.2]
  obtain ⟨t, ht⟩ : ∃ t : (kv v)ˣ, od t.val = θ := by
    rcases hθ with rfl | rfl
    · exact ⟨1, order_one_of_haar hmu⟩
    · obtain ⟨ϖ, hϖ⟩ := (hpl k 0 v).1
      exact ⟨ϖ, ((hmu k v).2.2.2.1 ϖ).2.2.2.1 hϖ⟩
  have hG := apply_weylElement_eq hmt hwi hkv hmu hChT t ht
  simp only [mul_one] at hG
  rw [hG, hval, hF1, mul_one, Equiv.prod_comp L (fun α => fac θ (q v) (fun i => z i * c) α)]
  have hχT : ∀ i, cχ d (q v) ε (fun i => z i * c) (2 * 3 ^ n + 1) i =
      (z i * c) * ε * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + d.toNat) := fun i => by
    unfold cχ; congr 1; congr 1; rw [(hwall n d).2.2.2.2 i]; ring
  simp only [hχT]
  rcases hθ with rfl | rfl
  · simp only [zero_mul, zpow_zero, neg_zero, Finset.prod_const_one, one_mul, if_true, mul_one]
    exact (hprd n d (q v) _ (by linarith) hz).1
  · have h2 := (hprd n d (q v) _ (by linarith) hz).2.1
    rw [Finset.prod_inv_distrib] at h2
    have hprod : ∏ i : Fin n, (z i * c * ε * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + d.toNat)) ^ (-1 : ℤ) =
        (∏ i, (z i * c))⁻¹ * (ε ^ n)⁻¹ * (∏ i : Fin n, (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + d.toNat))⁻¹ := by
      simp only [_root_.zpow_neg, zpow_one]
      rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_inv, mul_inv]
    have hεn : ε ^ n * (ε ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n hε)
    rw [hprod, if_neg one_ne_zero, one_mul, zpow_natCast]
    push_cast
    simp only [_root_.zpow_neg]
    rw [Finset.prod_inv_distrib]
    linear_combination ((∏ i, (z i * c))⁻¹ * (∏ i : Fin n, (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + d.toNat))⁻¹ *
      ∏ α : RadicalRoot d n, fac 1 (q v) (fun i => z i * c) α) * hεn + (∏ i : Fin n, (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + d.toNat))⁻¹ * h2

end GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector
