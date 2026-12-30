import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.UnitEntry
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.EqualRankContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → ForcedZeros.St_zFc := by
  intro hb hC hpsi hm h1 h2 k _ _ _ m n l d α α' ϑ Mb η' B φ' h2n hl hd hO2 hV hShp hray hMbMd hLb hψ hle hMb1
  obtain ⟨U, hU, ⟨b₁, η₁, hη₁U, hb₁Q, hb₁K, hb₁η₁⟩, hϑ⟩ := hShp
  have hm0 := hd.pos
  have hn0 : 0 < n := by omega
  have hl1 : 1 ≤ l := by omega
  have hlm : l ≤ m := by omega
  have Mt := hm (d.v.adicCompletion k) n
  have Mt' := hm (d.v.adicCompletion k) m
  have hq1 : 1 < q d.v := by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm d.v
  set z₀ : ℂ := α * α' / (√(q d.v) ^ (n - 1) * √(q d.v) ^ (m - 1)) with hz₀
  have hK2 := fun x j hG => K2 hb hC hpsi hm h1 h2 l d α α' ϑ Mb φ' U hd hO2.mem.1.1.1 hV hU
    (fun g hg b η hη hb' hgb j hj => ((hϑ g hg).2 b η hη hb' hgb).2 j hj) hray hLb hψ hle x j hG
  have hvSv : d.v ∈ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := by simp [GivenVectorRankinSelbergData.PlacesWithChosenPlace]
  have ht'v : gv d.v (dg d.t' : G k n) = 1 := TestFunctionSupport.localComponent_diagonalGL_eq_one hm d.v d.t' fun i => (hd.base i).2.1 d.v hvSv
  have htv : gv d.v (dg d.t : G k m) = 1 := TestFunctionSupport.localComponent_diagonalGL_eq_one hm d.v d.t fun i => (hd.base _).2.1 d.v hvSv
  have hW0 : co 1 0 d.φ (dg d.t') * co (-1) 0 φ' (dg d.t) ≠ 0 := mul_ne_zero hd.w0 hO2.w0
  have huq : ∀ x j j', Good d.v d.h l U d.Mv x j → Good d.v d.h l U d.Mv x j' → z₀ ^ j = z₀ ^ j' := fun x j j' a1 a2 => by
    have e1 := (hK2 x j a1).1 d.φ hd.phi.1 _ _ ht'v htv
    have e2 := (hK2 x j' a2).1 d.φ hd.phi.1 _ _ ht'v htv
    exact mul_right_cancel₀ hW0 (e1.symm.trans e2)
  let C₀ : GL (Fin m) (d.v.adicCompletion k) → ℂ := fun x => if hx : ∃ j, Good d.v d.h l U d.Mv x j then z₀ ^ hx.choose else 0
  have hC1 : ∀ x j, Good d.v d.h l U d.Mv x j → C₀ x = z₀ ^ j := fun x j hG => by
    have hx : ∃ j, Good d.v d.h l U d.Mv x j := ⟨j, hG⟩
    show (if hx : ∃ j, Good d.v d.h l U d.Mv x j then z₀ ^ hx.choose else 0) = _
    rw [dif_pos hx]; exact huq x _ _ hx.choose_spec hG
  have hC0 : ∀ x, (¬ ∃ j, Good d.v d.h l U d.Mv x j) → C₀ x = 0 := fun x hx => dif_neg hx
  have hMv1 : ‖pv d.v d.Mv.val‖ < 1 := lt_of_le_of_lt hle hMb1
  have decP : ∀ x, d.LastRowCongruence₂ x → ∃ g ρ, IsUnipotentFromRow l g ∧ InPrincipalCongruenceSubgroup₂ d.v d.Mv ρ ∧ up d.h x = g * ρ := by
    intro x hx
    rcases hl with ⟨hmn, hl'⟩ | ⟨hmn, hl'⟩
    · obtain ⟨ρ, hρ, hq⟩ := exists_mirabolic_mul_congruence_of_lastRow hb hC hm hm0 d.v d.Mv hd.mdv hMv1 x (hx hmn)
      refine ⟨up d.h (x * ρ⁻¹), up d.h ρ, ?_, congruenceSubgroup_upperLeftEmbedding (hC k n) (hC k m) d.v Mt d.h hρ, by rw [← map_mul, inv_mul_cancel_right]⟩
      have : l = m - 1 := by omega
      rw [this]; exact ((Mt.up m d.h _).2.1 (m - 1) (Nat.sub_le _ _)).2 hq
    · refine ⟨up d.h x, 1, ?_, congruenceSubgroup_one _ _, (mul_one _).symm⟩
      rw [hl']; exact ((Mt.up m d.h x).2.1 m le_rfl).2 (Mt'.z0 x).2.2.2.2.1
  have goodPv : ∀ x j, Good d.v d.h l U d.Mv x j → d.LastRowCongruence₂ x := by
    intro x j ⟨b, η, ρ, _, _, hρ, hQl, he, _⟩ hmn i
    have hl' : l = n - 1 := by omega
    have e1 : lastRow₄ (up d.h x) = lastRow₄ ρ := by
      rw [he, Mt.lrow, ((Mt.z0 _).2.2.2.2.2.1 hn0).1 (hl' ▸ hQl), ← Mt.lrow, one_mul]
    have e2 : ∀ (g : GL (Fin m) (d.v.adicCompletion k)) (i : Fin m), lastRow₄ g i = lastRow₄ (up d.h g) (Fin.castLE d.h i) := fun g i => by
      rw [TestFunctionSupport.lastRow_eq_val_last_index hm0, TestFunctionSupport.lastRow_eq_val_last_index hn0, (Mt.up m d.h g).2.2.2.2, dif_pos ⟨by show n - 1 < m; omega, i.2⟩]
      have e9 : m - 1 = n - 1 := by omega
      simp only [e9, Fin.val_castLE, Fin.eta]
    rw [e2 x, e2 1, e1, map_one, TestFunctionSupport.lastRow_eq_val_last_index hn0, TestFunctionSupport.lastRow_eq_val_last_index hn0]
    exact hρ.2 _ _
  have b00 : ∀ b : GL (Fin n) (d.v.adicCompletion k), IsUnipotentFromRow 1 b → ∀ i : Fin n, i.val = 0 → b.val i i ≠ 0 := fun b hb' i hi h0 => by
    have h3 : (b⁻¹).val i i * b.val i i = 1 := by rw [← e00 _ b hb' i hi, inv_mul_cancel, Units.val_one, one_apply_eq]
    rw [h0, mul_zero] at h3; exact zero_ne_one h3
  have hFc : d.IntegrandFactorsAtPlace (co (-1) 0 φ') C₀ := by
    intro w hw z y x hz hy
    by_cases hP : d.LastRowCongruence₂ x
    · rw [if_pos hP]
      by_cases hG : ∃ j, Good d.v d.h l U d.Mv x j
      · obtain ⟨j, hj⟩ := hG
        rw [hC1 x j hj]; exact (hK2 x j hj).1 w hw z y hz hy
      · rw [hC0 x hG, zero_mul]
        obtain ⟨g, ρ, hQ, hρ, he⟩ := decP x hP
        have hz0 : ϑ g = 0 := by
          by_cases hdec : ∃ b, ∃ η ∈ U, IsUnipotentFromRow 1 b ∧ g = b * η
          · obtain ⟨b, η, hη, hb', hgb⟩ := hdec
            have hne := b00 b hb' ⟨0, hn0⟩ rfl
            have hv0 : Valued.v (b.val ⟨0, hn0⟩ ⟨0, hn0⟩) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
            have hex := WithZero.exp_log hv0
            by_cases hpos : 0 < WithZero.log (Valued.v (b.val ⟨0, hn0⟩ ⟨0, hn0⟩))
            · refine ((hϑ g hQ).2 b η hη hb' hgb).1 fun i hi => ?_
              have : i = ⟨0, hn0⟩ := Fin.ext hi
              rw [this, ← hex, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 hpos
            · exfalso
              refine hG ⟨(-(WithZero.log (Valued.v (b.val ⟨0, hn0⟩ ⟨0, hn0⟩)))).toNat, b, η, ρ, hb', hη, hρ, hgb ▸ hQ, by rw [he, hgb], fun i hi => ?_⟩
              have : i = ⟨0, hn0⟩ := Fin.ext hi
              rw [this, Int.toNat_of_nonneg (by omega), neg_neg, hex]
          · exact (hϑ g hQ).1 fun b η hη hb' hgb => hdec ⟨b, η, hη, hb', hgb⟩
        rw [he, map_mul, ← mul_assoc, whittakerCoeff_mul_congruenceSubgroup h1 (hC k n) 1 w (hd.mem w hw).2.2 hρ, hV w hw g z hQ hz, hz0, zero_mul, zero_mul]
    · rw [if_neg hP, hC0 x fun ⟨j, hj⟩ => hP (goodPv x j hj), zero_mul]
  have hiff : ∀ (x x' : GL (Fin m) (d.v.adicCompletion k)), (∀ j, Good d.v d.h l U d.Mv x j → Good d.v d.h l U d.Mv x' j) →
      (∀ j, Good d.v d.h l U d.Mv x' j → Good d.v d.h l U d.Mv x j) → C₀ x' = C₀ x := fun x x' a1 a2 => by
    by_cases hG : ∃ j, Good d.v d.h l U d.Mv x j
    · obtain ⟨j, hj⟩ := hG
      rw [hC1 x j hj, hC1 x' j (a1 j hj)]
    · rw [hC0 x hG, hC0 x' fun ⟨j, hj⟩ => hG ⟨j, a2 j hj⟩]
  have hj0 : ∀ κ ∈ KO d.v m, ∀ j, Good d.v d.h l U d.Mv κ j → j = 0 := by
    intro κ hκ j ⟨b, η, ρ, hb', hη, hρ, _, he, hval⟩
    have a1 := norm_first_entry_eq_one (hb k) (hC k n) (hC k m) Mt Mb hU hκ b η ρ hb' hη hρ he ⟨0, hn0⟩ rfl
    rw [(((hb k).nrm d.v _).2.1 j).1 (hval ⟨0, hn0⟩ rfl)] at a1
    have := zpow_right_injective₀ (by linarith : 0 < q d.v) hq1.ne' (a1.trans (zpow_zero _).symm)
    omega
  refine ⟨C₀, hFc, ⟨fun y x hy => ?_, ⟨d.Mv, fun x y hy => ?_⟩, ⟨‖d.φ‖ * ‖φ'‖ / ‖co 1 0 d.φ (dg d.t') * co (-1) 0 φ' (dg d.t)‖, fun x => ?_⟩, fun x hx => ?_, fun t j κ hκ ht => ?_, fun κ hκ => ?_, ?_⟩⟩
  · refine hiff x (y * x) (fun j hj => good_unipotent_mul Mt hlm hm0 hy hj) fun j hj => ?_
    have hyi : Uni y⁻¹ := (Mt'.z0 _).1.2 ((Mt'.qs 0).2.2 y ((Mt'.z0 y).1.1 hy))
    have := good_unipotent_mul Mt hlm hm0 hyi hj
    rwa [inv_mul_cancel_left] at this
  · refine hiff x (x * y) (fun j hj => good_mul_congruenceSubgroup (hC k n) (hC k m) Mt hy hj) fun j hj => ?_
    have := good_mul_congruenceSubgroup (hC k n) (hC k m) Mt (congruenceSubgroup_inv (hC k m) hy) hj
    rwa [mul_inv_cancel_right] at this
  · have hpos : 0 < ‖co 1 0 d.φ (dg d.t') * co (-1) 0 φ' (dg d.t)‖ := norm_pos_iff.2 hW0
    by_cases hG : ∃ j, Good d.v d.h l U d.Mv x j
    · obtain ⟨j, hj⟩ := hG
      have e1 := (hK2 x j hj).1 d.φ hd.phi.1 _ _ ht'v htv
      rw [hC1 x j hj, le_div_iff₀ hpos, ← norm_mul, ← e1, norm_mul]
      exact mul_le_mul (PairIntegralEqualRank.co_bd h1 _ _ _ _) (PairIntegralEqualRank.co_bd h1 _ _ _ _) (norm_nonneg _) (norm_nonneg _)
    · rw [hC0 x hG, norm_zero]; positivity
  · have hG : ∃ j, Good d.v d.h l U d.Mv x j := by
      by_contra h; exact hx (hC0 x h)
    obtain ⟨j, hj⟩ := hG
    obtain ⟨b', κ', hQ, hK, hxe, hval⟩ := (hK2 x j hj).2
    have hne : b'.val ⟨0, hm0⟩ ⟨0, hm0⟩ ≠ 0 := by
      intro h0
      have := hval ⟨0, hm0⟩ rfl
      rw [h0, map_zero] at this
      exact WithZero.exp_ne_zero this.symm
    refine ⟨b' * (blockScalarDiagonal 1 (Units.mk0 _ hne))⁻¹, Units.mk0 _ hne, κ', hK.1, unipotent_mul_partialScalar_inv b' hQ _ fun i hi => ?_, ?_, by rw [inv_mul_cancel_right]; exact hxe⟩
    · have : i = ⟨0, hm0⟩ := Fin.ext hi
      rw [this]; rfl
    · rw [Units.val_mk0, hval ⟨0, hm0⟩ rfl, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by omega)
  · by_cases hG : ∃ j', Good d.v d.h l U d.Mv κ j'
    · obtain ⟨j', hj'⟩ := hG
      rw [hC1 κ j' hj', hC1 _ _ (good_partialScalar_mul Mt hl1 hm0 t ht hj'), pow_add]
    · rw [hC0 κ hG, mul_zero]
      refine hC0 _ fun ⟨j'', b, η, ρ, hb', hη, hρ, hQl, he, hval⟩ => ?_
      have hti : IsUnipotentFromRow 1 ((blockScalarDiagonal 1 t)⁻¹ * b : GL (Fin n) (d.v.adicCompletion k)) := (Mt.qs 1).2.1 _ _ ((Mt.qs 1).2.2 _ (qs_dia_one t 1 le_rfl)) hb'
      have he' : up d.h κ = (blockScalarDiagonal 1 t)⁻¹ * b * η * ρ := by
        have : up d.h κ = (blockScalarDiagonal 1 t)⁻¹ * up d.h (blockScalarDiagonal 1 t * κ) := by rw [map_mul, upperLeftEmbedding_partialScalar_one Mt d.h hm0, inv_mul_cancel_left]
        rw [this, he]; group
      have a1 := norm_first_entry_eq_one (hb k) (hC k n) (hC k m) Mt Mb hU hκ _ η ρ hti hη hρ he' ⟨0, hn0⟩ rfl
      refine hG ⟨0, _, η, ρ, hti, hη, hρ, ?_, he', fun i hi => ?_⟩
      · rw [mul_assoc]; exact (Mt.qs l).2.1 _ _ ((Mt.qs l).2.2 _ (qs_dia_one t l hl1)) hQl
      · have : i = ⟨0, hn0⟩ := Fin.ext hi
        rw [this]
        exact (((hb k).nrm d.v _).2.1 0).2 (by rw [a1]; simp)
  · by_cases hG : ∃ j, Good d.v d.h l U d.Mv κ j
    · obtain ⟨j, hj⟩ := hG
      exact ⟨1, zero_le_one, by rw [hC1 κ j hj, hj0 κ hκ j hj]; simp⟩
    · exact ⟨0, le_rfl, by rw [hC0 κ hG]; simp⟩
  · have hG : Good d.v d.h l U d.Mv 1 0 := by
      refine ⟨b₁, η₁, 1, hb₁Q, hη₁U, congruenceSubgroup_one _ _, by rw [hb₁η₁]; exact (Mt.qs l).1, by rw [hb₁η₁, map_one, mul_one], fun i hi => ?_⟩
      have a1 := hb₁K.2 i i
      rw [Matrix.sub_apply, one_apply_eq] at a1
      have a2 : ‖b₁.val i i‖ = 1 := by
        have e : b₁.val i i = 1 + (b₁.val i i - 1) := by ring
        rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (lt_of_le_of_lt a1 hMb1).ne'), norm_one]
        exact max_eq_left (lt_of_le_of_lt a1 hMb1).le
      exact (((hb k).nrm d.v _).2.1 0).2 (by rw [a2]; simp)
    rw [hC1 1 0 hG, pow_zero]

end GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
