import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.NewVectorWhittakerSupport
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction.S1
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open WeilDeligneDictionary.GenericNewVector (KOne IsIntegralGLFixed torusWhittakerCoeff)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m k : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ}
theorem fix_row {ρ : Representation ℂ (GG (m + 1) v) V} {y : V} (hm : 0 < m) {e : ℤ} (h : IsFixedVectorAtLevel ρ y e) (e0 : e ≤ 0)
    {g : GG (m + 1) v} (hg : g ∈ IntegralGLSubgroup v (Fin (m + 1))) {r : Fin m → Fv F v} {d : Fv F v}
    (R0 : eA _ _ ᵥ* g.val = sn r d) (c2 : ‖r‖ ≤ qv v ^ e) (c1 : ‖d - 1‖ ≤ qv v ^ e) (n1 : ‖d‖ = 1) : ρ g y = y := by
  let i : Fin m := ⟨0, hm⟩
  have q1 : qv v ^ e ≤ 1 := by simpa using residueCard_zpow_mono (v := v) e0
  have e1 : 1 + Pi.single i (d - 1) ⬝ᵥ Pi.single i (1 : Fv F v) = d := by simp
  have a : ‖(Pi.single i (d - 1) : Fin m → Fv F v)‖ ≤ qv v ^ e := by rwa [norm_single_local]
  have b : ‖(Pi.single i 1 : Fin m → Fv F v)‖ ≤ 1 := by rw [norm_single_local, norm_one]
  have t : ‖(1 + Pi.single i (d - 1) ⬝ᵥ Pi.single i (1 : Fv F v))⁻¹ • (r - Pi.single i (d - 1))‖ ≤ qv v ^ e := by
    rw [e1, norm_smul, norm_inv, n1, inv_one, one_mul, sub_eq_add_neg]; exact vadd_le c2 (by rwa [norm_neg])
  have k : BaseChangeAndInduction.S1.hh (Pi.single i (d - 1)) (Pi.single i 1) r ∈ IntegralGLSubgroup v _ := mul_mem (mul_mem
    (invTranspose_mem_integralGL (UU_mem_integralGL (by rw [norm_neg]; exact a.trans q1))) (UU_mem_integralGL b)) (invTranspose_mem_integralGL (UU_mem_integralGL (by rw [norm_neg]; exact t.trans q1)))
  have R := eA_vecMul_hh_eq_sn (c := Pi.single i (d - 1)) (e := Pi.single i 1) r (by rw [e1, ← norm_pos_iff, n1]; exact one_pos)
  have f := h.hh a b t
  rw [e1] at R
  generalize BaseChangeAndInduction.S1.hh (Pi.single i (d - 1)) (Pi.single i 1) r = w at k R f
  have := h.P (mul_mem hg (inv_mem k)) (by
    rw [Units.val_mul, ← vecMul_vecMul, R0, ← R, vecMul_vecMul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, vecMul_one])
  nth_rw 1 [← f] at this
  rwa [← pi_mul, inv_mul_cancel_right] at this
theorem vecMul_eq_last_row (g : GG (m + 1) v) : eA _ _ ᵥ* g.val =
    sn (fun j : Fin m => g.val (Fin.last m) j.castSucc) (g.val (Fin.last m) (Fin.last m)) := funext fun j => by
  rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂]; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
theorem row_unit {g : GG (m + 1) v} (hg : g ∈ IntegralGLSubgroup v (Fin (m + 1))) : ∃ b, ‖g.val (Fin.last m) b‖ = 1 := by
  have I := mem_integralGLSubgroup.1 hg
  have e : ∑ b, g.val (Fin.last m) b * (g⁻¹).val b (Fin.last m) = 1 := by
    have a : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have := congrFun (congrFun a (Fin.last m)) (Fin.last m)
    rwa [Matrix.mul_apply, one_apply_eq] at this
  obtain ⟨b, -, hb⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ
    (fun b => g.val (Fin.last m) b * (g⁻¹).val b (Fin.last m))
  rw [e, norm_one, norm_mul] at hb
  refine ⟨b, le_antisymm (I.1 _ _) ?_⟩
  have := I.2 b (Fin.last m)
  nlinarith [norm_nonneg (g.val (Fin.last m) b), norm_nonneg ((g⁻¹).val b (Fin.last m))]
theorem fix_one {ρ : Representation ℂ (GG (m + 1) v) V} {y : V} (hm : 0 < m) {l : ℕ} (h : IsFixedVectorAtLevel ρ y (-(l : ℤ)))
    {g : GG (m + 1) v} (hg : g ∈ KOne v (m + 1) l) : ρ g y = y := by
  have I := (mem_integralGLSubgroup.1 hg.1).1
  have c : ∀ b, ‖g.val (Fin.last m) b - (1 : Matrix _ _ (Fv F v)) (Fin.last m) b‖ ≤ qv v ^ (-(l : ℤ)) :=
    fun b => hg.2 _ b (by simp)
  set d := g.val (Fin.last m) (Fin.last m) with hd
  set r := fun j : Fin m => g.val (Fin.last m) j.castSucc with hr
  have R0 : eA _ _ ᵥ* g.val = sn r d := vecMul_eq_last_row g
  have c1 : ‖d - 1‖ ≤ qv v ^ (-(l : ℤ)) := by simpa using c (Fin.last m)
  have c2 : ‖r‖ ≤ qv v ^ (-(l : ℤ)) := (pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).2 fun j => by
    simpa [one_apply_ne (Fin.castSucc_lt_last j).ne'] using c j.castSucc
  have e0 : -(l : ℤ) ≤ 0 := by omega
  by_cases n1 : ‖d‖ = 1
  · exact fix_row hm h e0 hg.1 R0 c2 c1 n1
  obtain rfl | l0 := l.eq_zero_or_pos
  · obtain ⟨j, hj⟩ : ∃ j, ‖r j‖ = 1 := by
      obtain ⟨b, hb⟩ := row_unit hg.1
      induction b using Fin.lastCases with
      | last => exact absurd hb n1
      | cast j => exact ⟨j, hb⟩
    have nd : ‖d + r j‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hj]; exact n1), hj]
      exact max_eq_right (I _ _)
    let u : Fin m → Fv F v := Pi.single j 1
    have hu : ‖u‖ ≤ 1 := by rw [norm_single_local, norm_one]
    have := fix_row hm h e0 (mul_mem hg.1 (UU_mem_integralGL hu)) (r := r) (d := d + r j) (by
      rw [Units.val_mul, ← vecMul_vecMul, R0, vecMul_lastColumnUnipotent]; simp [u]) c2 (by
      rw [sub_eq_add_neg, show qv v ^ (-((0 : ℕ) : ℤ)) = 1 by simp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nd.le ?_)
      simp) nd
    rwa [pi_mul, h.U u hu] at this
  · have q1 : qv v ^ (-(l : ℤ)) < 1 := zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by omega)
    refine absurd ?_ n1
    rw [← add_sub_cancel 1 d, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (c1.trans_lt q1).ne'),
      norm_one, max_eq_left (c1.trans_lt q1).le]
theorem dot_last (w : Fin (k + 1) → Fv F v) : w ⬝ᵥ eA (k + 1) (Fv F v) = w (Fin.last k) := by
  rw [show eA (k + 1) (Fv F v) = Pi.single (Fin.last k) 1 from funext fun i => by
    simp [eA, Pi.single_apply, Fin.ext_iff], dotProduct_single, mul_one]
theorem supp_of {ρ : Representation ℂ (GG (k + 1 + 1) v) V} {y : V} (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) (h : Unram v ψ) {R : ℤ}
    (hy : ∀ u, ‖u‖ ≤ qv v ^ (-R) → ρ (xk (k + 1).lt_succ_self u) y = y) (μ : Fin (k + 1) → ℤ)
    (z : Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ)) ≠ 0) : -R ≤ μ (Fin.last k) := by
  by_contra! b
  obtain ⟨a, a1, a2⟩ := h.2
  let u : Fin (k + 1) → Fv F v := Pi.single (Fin.last k) (a * (unif v ^ (-μ (Fin.last k))).val)
  have nu : ‖u‖ ≤ qv v ^ (-R) := by
    rw [norm_single_local, norm_mul, norm_unif_zpow, neg_neg]
    refine (mul_le_mul_of_nonneg_right a1 (residueCard_zpow_pos _).le).trans ?_
    nth_rw 1 [← zpow_one (qv v)]
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact residueCard_zpow_mono (by omega)
  have e : Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ)) = (ψ a : ℂ) * Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ)) := by
    nth_rw 1 [← hy u nu]
    rw [Wf, ← pi_mul, embed_mul_columnUnipotent, ← Wf, S.uni (uniT_xk _ _), supA_xk_eq_dotProduct, dot_last]
    congr 3
    rw [tμ, diagonalGL_val, mulVec_diagonal]
    simp [u]
    rw [mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero _)), mul_one]
  exact a2 (Circle.coe_eq_one.1 ((mul_eq_right₀ z).1 e.symm))
theorem K_row {g : GG (m + 1) v} {l : ℕ} (hg : g ∈ IntegralGLSubgroup v (Fin (m + 1))) {r : Fin m → Fv F v} {d : Fv F v}
    (R0 : eA _ _ ᵥ* g.val = sn r d) (c2 : ‖r‖ ≤ qv v ^ (-(l : ℤ))) (c1 : ‖d - 1‖ ≤ qv v ^ (-(l : ℤ))) : g ∈ KOne v (m + 1) l :=
  ⟨hg, fun a b e => by
    obtain rfl : a = Fin.last m := Fin.ext (by simp; omega)
    have := congrFun R0 b
    rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂] at this
    rw [this]
    induction b using Fin.lastCases with
    | last => simpa using c1
    | cast j => simpa [one_apply_ne (Fin.castSucc_lt_last j).ne'] using (norm_le_pi_norm r j).trans c2⟩
theorem l_one (l : ℕ) : qv v ^ (-(l : ℤ)) ≤ 1 := by simpa using residueCard_zpow_mono (v := v) (show -(l : ℤ) ≤ 0 by omega)
theorem z_le (l : ℕ) : ‖(0 : Fin m → Fv F v)‖ ≤ qv v ^ (-(l : ℤ)) := by simpa using (zpow_pos (residueCard_pos₃ v) (-(l : ℤ))).le
theorem o_le (l : ℕ) : ‖(1 : Fv F v) - 1‖ ≤ qv v ^ (-(l : ℤ)) := by simpa using (zpow_pos (residueCard_pos₃ v) (-(l : ℤ))).le
theorem unipotent_mem_mirabolicCongruenceSubgroup {l : ℕ} {u : Fin m → Fv F v} (hu : ‖u‖ ≤ 1) : LastColumnUnipotent₄ u ∈ KOne v (m + 1) l :=
  K_row (UU_mem_integralGL hu) (by rw [eA_vecMul_xk, eA_succ_eq_sn]) (z_le l) (o_le l)
theorem emb_one {l : ℕ} {κ : GG m v} (hk : κ ∈ IntegralGLSubgroup v (Fin m)) : emb m.le_succ κ ∈ KOne v (m + 1) l :=
  K_row (emb_K _ hk) (by rw [eA_vecMul_emb, eA_succ_eq_sn]) (z_le l) (o_le l)
theorem L_one {l : ℕ} {u : Fin m → Fv F v} (hu : ‖u‖ ≤ qv v ^ (-(l : ℤ))) : invTranspose (LastColumnUnipotent₄ u) ∈ KOne v (m + 1) l := by
  have e : invTranspose (LastColumnUnipotent₄ u) = invTranspose (LastColumnUnipotent₄ (-(-u))) := by rw [neg_neg]
  refine K_row (r := 0 + (1 : Fv F v) • (-u)) (d := 1) (invTranspose_mem_integralGL (UU_mem_integralGL (hu.trans (l_one l)))) ?_ ?_ (o_le l)
  · rw [eA_succ_eq_sn, e, vecMul_invTranspose_lastColumnUnipotent]
  · simpa using hu
theorem unr_inv (h : Unram v ψ) : Unram v ψ⁻¹ := ⟨fun x hx => by rw [AddChar.inv_apply', h.1 x hx, inv_one],
  let ⟨x, a, b⟩ := h.2; ⟨x, a, by rwa [AddChar.inv_apply', inv_ne_one]⟩⟩
theorem wf_K {ρ : Representation ℂ (GG (k + 1 + 1) v) V} {y : V} (yK : IsIntegralGLFixed ρ y) (μ : Fin (k + 1) → ℤ) {κ}
    (a : κ ∈ IntegralGLSubgroup v (Fin (k + 1))) : Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ * κ)) = Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ)) := by
  rw [Wf, map_mul, pi_mul, yK κ a]; rfl
theorem coef_ne {ρ : Representation ℂ (GG (k + 1 + 1) v) V} {y : V} {μ : Fin (k + 1) → ℤ}
    (z : Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ)) ≠ 0) : torusWhittakerCoeff ρ Λ y μ ≠ 0 :=
  mul_ne_zero (by simp [(Sph.δnh_pos (v := v) (n := k + 1) μ).ne']) z
end
end WeilDeligneDictionary.NewVectorWhittakerSupport
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction.S1 WeilDeligneDictionary.NewVectorWhittakerSupport
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
theorem grp : Grp := fun x k V _ _ π ψ Λ y l S h => by
  refine ⟨fun H => ⟨fun κ a => H _ (emb_one a), fun μ c => ?_, fun μ c => ?_⟩, fun ⟨yK, s1, s2⟩ g hg => ?_⟩
  · simpa using supp_of S h (R := 0) (fun u hu => H _ (unipotent_mem_mirabolicCongruenceSubgroup (by simpa using hu))) μ (right_ne_zero_of_mul c)
  · exact supp_of S.tilde_whittakerData (unr_inv h) (R := l) (fun u hu => H _ (L_one hu)) μ (right_ne_zero_of_mul c)
  have tK : IsIntegralGLFixed (tρ π) y := fun κ a => by rw [tρ_app, inverseTranspose_embed, yK _ (invTranspose_mem_integralGL a)]
  have X : IsFixedVectorAtLevel π y (-(l : ℤ)) := ⟨yK,
    fun u hu => fix_x S (unr_cond h) (R := 0) (fun μ κ a z => by
      simpa using s1 μ (coef_ne (by rwa [wf_K yK μ a] at z))) (by simpa using hu),
    fun u hu => fix_x S.tilde_whittakerData (cond_inv (unr_cond h)) (R := l) (fun μ κ a z =>
      s2 μ (coef_ne (by rwa [wf_K tK μ a] at z))) (by simpa using hu)⟩
  exact fix_one k.succ_pos X hg
end WeilDeligneDictionary.GenericNewVector
