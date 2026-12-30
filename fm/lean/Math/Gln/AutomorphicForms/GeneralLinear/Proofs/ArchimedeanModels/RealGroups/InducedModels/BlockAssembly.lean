import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BlockMatrices

open Complex Matrix RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.InducedModelBlockAssembly
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → St_blk → St_asm := by
  intro chh blk 𝕜 _ l X _ _ R 𝒱 𝔑 z x ℓ' L τ hR hP hE hK
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := blk 𝕜 l
  obtain ⟨hmd, hpos, _⟩ := chh 𝕜
  obtain ⟨hlen, hne, hct, heq⟩ := hE
  have mpm : ∀ a b : 𝕜, a ≠ 0 → b ≠ 0 → ∀ s : ℂ, mp (a * b) s = mp a s * mp b s := by
    intro a b ha hb s
    unfold mp
    rw [hmd, Real.log_mul (hpos a ha).ne' (hpos b hb).ne']
    push_cast
    rw [mul_add, exp_add]
  have mpa : ∀ (a : 𝕜) (s s' : ℂ), mp a (s + s') = mp a s * mp a s' := by
    intro a s s'; unfold mp; rw [add_mul, exp_add]
  have mp0 : ∀ a : 𝕜, mp a 0 = 1 := by intro a; simp [mp]
  have mp1 : ∀ s : ℂ, mp (1 : 𝕜) s = 1 := by intro s; simp [mp, md]
  have mpp : ∀ (a : Fin l → 𝕜ˣ) (s : ℂ), mp (∏ j, (a j).val) s = ∏ j, mp (a j).val s := by
    intro a s
    have : ∀ S : Finset (Fin l), mp (∏ j ∈ S, (a j).val) s = ∏ j ∈ S, mp (a j).val s := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [mp1]
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, mpm _ _ (a j).ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (a i).ne_zero), ih]
    exact this Finset.univ
  have hA : ∀ w ∈ 𝒱, ∀ u, τ (R (hi u) w) = τ w := by
    intro w hw u
    have h0 := hK (R (hi u) w - w) (𝒱.sub_mem (hR.tr w hw _) hw) fun h => by
      obtain ⟨u', hu'⟩ := b3 h u
      rw [map_sub, map_sub, ← ContinuousLinearMap.mul_apply, ← map_mul, hu', map_mul, ContinuousLinearMap.mul_apply, hP.hi _ (hR.tr w hw _) u', sub_self]
    rwa [map_sub, sub_eq_zero] at h0
  have hB : ∀ w ∈ 𝒱, ∀ T : GL (Fin 1) 𝕜, τ (R (bl T 1) w) * mp (bl T (1 : GL (Fin l) 𝕜)).val.det z = ch x (dt T) * mp T.val.det ((l : ℂ) / 2) * τ w := by
    intro w hw T
    have h0 := hK (mp (bl T (1 : GL (Fin l) 𝕜)).val.det z • R (bl T 1) w - (ch x (dt T) * mp T.val.det ((l : ℂ) / 2)) • w)
      (𝒱.sub_mem (𝒱.smul_mem _ (hR.tr w hw _)) (𝒱.smul_mem _ hw)) fun h => by
      have h1 := hP.tor (R (bl 1 h) w) (hR.tr w hw _) T
      unfold TwistedWhittakerCoefficient at h1
      rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ← ContinuousLinearMap.mul_apply, ← map_mul, b4 T h, map_mul, ContinuousLinearMap.mul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm, h1, sub_self]
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h0
    rw [mul_comm, h0]
  refine ⟨by rw [List.length_cons, hlen, add_comm], hne, hct, fun v hv y t hy => ?_⟩
  obtain ⟨u, y', hy', rfl⟩ := b1 y hy
  set T0 : GL (Fin 1) 𝕜 := dg fun _ : Fin 1 => t i0 with hT0
  set t' : Fin l → 𝕜ˣ := fun j => t (lw j) with ht'
  have e : hi u * bl 1 y' * dg t = hi u * bl T0 1 * bl 1 (y' * dg t') := by
    rw [b2 t]
    have h1 : bl (1 : GL (Fin 1) 𝕜) (y' * dg t') = bl 1 y' * bl 1 (dg t') := blockOneEmbedding.map_mul y' (dg t')
    rw [h1, mul_assoc, mul_assoc, ← mul_assoc (bl 1 y'), b4 T0 y', mul_assoc]
  have hdet : (hi u * bl 1 y' * dg t).val.det = (t i0).val * ∏ j, (t' j).val := by
    rw [b5 (1 + l) _ t hy, Fin.prod_univ_add]
    simp [i0, lw, ht']
  have hdet' : (y' * dg t').val.det = ∏ j, (t' j).val := b5 l y' t' hy'
  have hD0 : (∏ j, (t' j).val) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t' i).ne_zero
  set w : X := R (bl 1 (y' * dg t')) v with hw
  have hwV : w ∈ 𝒱 := hR.tr v hv _
  have hBe := hB w hwV T0
  rw [b7, (b6 (t i0)).1, (b6 (t i0)).2, Units.val_one, Matrix.det_one, mul_one] at hBe
  have hCe := heq v hv y' t' hy'
  unfold TwistedWhittakerCoefficient at hCe
  rw [hdet', mpa] at hCe
  have hCe' : τ w * (mp (∏ j, (t' j).val) z * mp (∏ j, (t' j).val) (1 / 2)) = (∏ i : Fin l, ch (L.getD i 0) (t' i) * mp (t' i).val (((l : ℂ) - 1) / 2 - i.val)) * τ v := hCe
  have hMM : mp (∏ j, (t' j).val) (1 / 2) * mp (∏ j, (t' j).val) (-(1 / 2)) = 1 := by rw [← mpa, add_neg_cancel, mp0]
  have hL : TwistedWhittakerCoefficient R τ z v (hi u * bl 1 y' * dg t) = τ (R (bl T0 1) w) * (mp (t i0).val z * mp (∏ j, (t' j).val) z) := by
    unfold TwistedWhittakerCoefficient
    rw [hdet, mpm _ _ (t i0).ne_zero hD0, e, map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hA _ (hR.tr _ hwV _)]
  have hRr : (∏ i : Fin (1 + l), ch ((x :: L).getD i 0) (t i) * mp (t i).val ((((1 + l : ℕ) : ℂ) - 1) / 2 - i.val)) =
      ch x (t i0) * mp (t i0).val ((l : ℂ) / 2) * ((∏ i : Fin l, ch (L.getD i 0) (t' i) * mp (t' i).val (((l : ℂ) - 1) / 2 - i.val)) * mp (∏ j, (t' j).val) (-(1 / 2))) := by
    rw [Fin.prod_univ_add, mpp, ← Finset.prod_mul_distrib]
    congr 1
    · simp [i0]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : ((Fin.natAdd 1 j : Fin (1 + l)) : ℕ) = j.val + 1 := by simp [add_comm]
      rw [h1, List.getD_cons_succ, mul_assoc, ← mpa]
      congr 2
      push_cast; ring
  rw [hL, hRr]
  linear_combination (mp (∏ j, (t' j).val) z) * hBe + (ch x (t i0) * mp (t i0).val ((l : ℂ) / 2) * mp (∏ j, (t' j).val) (-(1 / 2))) * hCe' -
    (ch x (t i0) * mp (t i0).val ((l : ℂ) / 2) * τ w * mp (∏ j, (t' j).val) z) * hMM

end GeneralLinearForms.Proofs₂.InducedModelBlockAssembly
