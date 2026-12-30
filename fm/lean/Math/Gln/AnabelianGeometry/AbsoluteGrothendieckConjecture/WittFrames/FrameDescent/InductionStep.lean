import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.FrameDescent.BaseCase

namespace AbsoluteGrothendieck.WittFrames.FrameDescent₂
noncomputable section
open WittVector AbsoluteGrothendieck.WittFrames.IntegralWittVectors
variable {p : ℕ} [Fact p.Prime]

theorem exists_isWittFrame_lowCoeffs_succ (hK : WittFrameKeyStatement p) (h2 : AutomorphismMovesOffFiniteSet) {E : Type} [Field E] [IsAlgClosed E] {K : Type}
    [NormedField K] [CharP K p] (j : E →+* K) {h : ℕ}
    {μ : ℕ → WittVector p K} {ξ : WittVector p K} {g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)}
    (hB : Big K) (hR : ResOnto j) (S : Sys p μ ξ g gi)
    (hfix : ∀ i : K →+* K, Aut j i → ∀ l : ℕ, (gi l).map (WittVector.map i) = gi l) (ν : ℕ)
    (f : Matrix (Fin h) (Fin h) (WittVector p K)) (hf : Fr p gi f) (hr : MatrixEntriesInSubring (WittSubringOfLowCoeffs p j.range (ν + 1)) f) :
    ∃ f' : Matrix (Fin h) (Fin h) (WittVector p K), (Fr p gi f' ∧ MatrixEntriesInSubring (WittSubringOfLowCoeffs p j.range (ν + 2)) f') ∧
      f'.map (truncate (ν + 1)) = f.map (truncate (ν + 1)) := by
  haveI := hB.ultra
  haveI := hB.alg
  haveI : CharP E p := j.charP j.injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨fi, hfi⟩ := fr_inv hf
  have hfi' : fi * f = 1 := mul_eq_one_comm.1 hfi
  obtain ⟨-, k2⟩ := hK E K j h μ ξ g gi f fi hB hR S hfix hf hfi
  set c : WittVector p K →+* K := constantCoeff with hc
  set q : WittVector p K := (p : WittVector p K) ^ (ν + 1) with hq
  have hcq : c q = 0 := by
    have := ppow_mul_coeff_low (ν + 1) (1 : WittVector p K) 0 (Nat.succ_pos ν)
    rwa [mul_one] at this
  obtain ⟨e, he, het⟩ := lift_trunc hr
  obtain ⟨e₀, rfl⟩ := lift_range j he
  set e := e₀.map (WittVector.map j) with hedef
  obtain ⟨ei, hei⟩ := exists_inv e (by
    rw [det_coeff_zero_congr het]
    intro h0
    have := congrArg (fun x : WittVector p K => x.coeff 0) (congrArg Matrix.det hfi)
    simp only [Matrix.det_mul, mul_coeff_zero, h0, zero_mul, Matrix.det_one, one_coeff_zero] at this
    exact zero_ne_one this)
  have hei' : ei * e = 1 := mul_eq_one_comm.1 hei
  obtain ⟨Y, hY⟩ := exists_ppow_smul (M := ei * f) (N := 1) (ν := ν + 1)
    (by rw [← trunc_mul_left _ ei het, hei'])
  rw [← hq] at hY
  have hfe : f = e * (1 + q • Y) := by rw [← hY, ← Matrix.mul_assoc, hei, Matrix.one_mul]
  have hfic : (fi * e).map c = 1 := by
    rw [Matrix.map_mul, cc_of_trunc het, ← Matrix.map_mul, hfi', Matrix.map_one _ c.map_zero c.map_one]
  have hb : ∀ a b : Fin h, ∃ x : E, ‖c (Y a b) - j x‖ ≤ 1 := fun a b => by
    obtain ⟨T, hT⟩ := k2 (ν + 1) a b
    refine h2 E K j (c (Y a b)) (p ^ (ν + 1)) T hB hR (pow_pos hp _) fun i hi => ?_
    obtain ⟨t, ht, ht'⟩ := hT i hi
    refine ⟨t, ht, ?_⟩
    have hie : e.map (WittVector.map i) = e := Matrix.ext fun a b => by
      ext n
      simp only [hedef, Matrix.map_apply, map_coeff, hi.2]
    have hif : f.map (WittVector.map i) = e * (1 + q • Y.map (WittVector.map i)) := by
      rw [hfe, Matrix.map_mul, hie]
      congr 1
      ext1 a b
      simp only [hq, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
        map_pow, map_natCast, Matrix.one_apply, apply_ite (WittVector.map i), map_one, map_zero]
    have hd : fi * f.map (WittVector.map i) - 1 = q • ((fi * e) * (Y.map (WittVector.map i) - Y)) := by
      have h3 : f.map (WittVector.map i) - f = q • (e * (Y.map (WittVector.map i) - Y)) := by
        rw [hif]
        conv_lhs => rw [hfe]
        rw [← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_smul]
      rw [← hfi', ← Matrix.mul_sub, h3, Matrix.mul_smul, Matrix.mul_assoc]
    have h4 : (((fi * e) * (Y.map (WittVector.map i) - Y)) a b).coeff 0 = i (c (Y a b)) - c (Y a b) := by
      have : ((fi * e) * (Y.map (WittVector.map i) - Y)).map c = (Y.map (WittVector.map i) - Y).map c := by
        rw [Matrix.map_mul, hfic, Matrix.one_mul]
      refine (congrFun (congrFun this a) b).trans ?_
      rw [Matrix.map_apply, Matrix.sub_apply, map_sub]; rfl
    rw [hd, Matrix.smul_apply, smul_eq_mul, hq, ppow_mul_coeff_at, h4] at ht'
    exact ht'
  choose x hx using hb
  let Z : Matrix (Fin h) (Fin h) (WittVector p K) := Matrix.of fun a b => teichmuller p (j (x a b) - c (Y a b))
  have hZ : MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) Z := fun a b => teichmuller_mem_wittSubringOfCoeffs (by rw [mem_integers_iff_norm_le_one₄, norm_sub_rev]; exact hx a b)
  have hu : (1 + q • Z).map (truncate (ν + 1)) = (1 : Matrix (Fin h) (Fin h) (WittVector p K)).map (truncate (ν + 1)) :=
    trunc_add_ppow (ν + 1) 1 Z
  refine ⟨f * (1 + q • Z), ⟨fr_mul hf ((MatrixEntriesInSubring.one _).add (MatrixEntriesInSubring.smul (pow_mem (natCast_mem _ p) _) hZ)) ?_, ?_⟩, ?_⟩
  · rw [det_coeff_zero_congr hu, Matrix.det_one, one_coeff_zero, norm_one]
  · have h5 : f * (1 + q • Z) = e * (1 + q • (Y + Z + q • (Y * Z))) := by
      rw [hfe, Matrix.mul_assoc]
      congr 1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.smul_mul, smul_add]
      abel
    rw [h5]
    refine (he.mono (wittSubring_le_truncatedWittSubring _ _)).mul fun a b => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hq, add_pow_mul_mem_wittSubringOfLowCoeffs_iff (MatrixEntriesInSubring.one _ a b)]
    refine pow_mem (RingHom.mem_range.2 ⟨x a b, ?_⟩) _
    change _ = c (Y a b + Z a b + q * (Y * Z) a b)
    rw [map_add, map_add, map_mul, hcq, zero_mul, add_zero]
    change _ = c (Y a b) + (j (x a b) - c (Y a b))
    rw [add_sub_cancel]
  · rw [trunc_mul_left _ f hu, Matrix.mul_one]

theorem frameDescent_of_descentModP (p : ℕ) [Fact p.Prime] (hK : WittFrameKeyStatement p) (hD : DescentModP) (h2 : AutomorphismMovesOffFiniteSet) : FrameDescent p := by
  intro E _ _ K _ _ j h μ ξ g gi f hB hR S hfix hf
  haveI := hB.ultra
  obtain ⟨f₁, h1⟩ := exists_isWittFrame_lowCoeffs_one hK hD j hB hR S hfix hf
  obtain ⟨F, hF1, hF⟩ := exists_lim (fun ν M => Fr p gi M ∧ MatrixEntriesInSubring (WittSubringOfLowCoeffs p j.range ν) M) f₁ h1
    (fun ν M hM => exists_isWittFrame_lowCoeffs_succ hK h2 j hB hR S hfix ν M hM.1 hM.2)
  have hle : ∀ (T : Subring K) (ν : ℕ), WittSubringOfLowCoeffs p T (ν + 1) ≤ WittSubringOfLowCoeffs p T ν := fun T ν x hx =>
    mem_wittSubringOfLowCoeffs.2 fun n hn => mem_wittSubringOfLowCoeffs.1 hx n (Nat.lt_succ_of_lt hn)
  obtain ⟨e, rfl⟩ := lift_range j (M := F) (matrix_MS_SW_iff_forall_MS_SN.2 fun ν => by
    obtain ⟨M, hM, hMF⟩ := hF ν
    exact ((matrix_MS_SN_congr_of_truncate_eq hMF).2 hM.2).mono (hle _ ν))
  refine ⟨e, fun l => isIntegralWittMatrix_iff.2 (matrix_MS_SW_iff_forall_MS_SN.2 fun ν => ?_), h1.1.2.congr fun l => ?_⟩
  · obtain ⟨M, hM, hMF⟩ := hF ν
    exact ((matrix_MS_SN_congr_of_truncate_eq (trunc_mul_left _ (gi l) hMF)).2
      ((isIntegralWittMatrix_iff.1 (hM.1.1 l)).mono (wittSubring_le_truncatedWittSubring _ _))).mono (hle _ ν)
  · rw [det_coeff_zero_congr (ν := 0) (trunc_mul_left _ (gi l) hF1)]

end
end AbsoluteGrothendieck.WittFrames.FrameDescent₂
