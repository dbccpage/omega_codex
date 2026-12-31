import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.WeightOneCuspForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.BranchOverCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.TwoIndependentForms

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_multiplier_ne_zero_of_cyc_ne_atEveryPrime (h : InAtEveryPrime p) (hK : KeyBranchClassStatementAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (hFL : FiniteSetInFiniteExtension p) (hPw : PadicPowersAtEveryPrime p)
    (hC : CentraliserPropertiesAtEveryPrime p) (c0 : Fin X.n) (hn : 2 ≤ X.n) (hc0 : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (T : PreAtEveryPrime A)
    (hT : T.Tower) {O : Place (Qb p) T.KK} {c : Fin X.n} {t d : X.F} (hd : d ≠ 1) (hm : T.MapsPlaceTo₃ d O O)
    (hI : d ∈ Cyc (t * X.x c * t⁻¹)) (hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)) :
    ∃ (V : Subgroup X.F) (la : ℤ_[p]), IsOpen (V : Set X.F) ∧ T.Lam V la ∧ la ≠ 0 := by
  classical
  have hg := h.gal
  have ho := h.om
  obtain ⟨V0, hV0, htwo⟩ := exists_two_independent_forms_small_levels_atEveryPrime hg ho T hT
  obtain ⟨M, n, G, E, hfull, hMV0, hkey⟩ := hK X A c0 c t V0 hn hc0 hne hV0
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  have : FiniteDimensional (RatFunc (Qb p)) (T.M M.V) := (hg X A T.toPre0AtEveryPrime M.V hV).1
  have h2 : TwoAtEveryPrime T.toPre0AtEveryPrime V0 := htwo V0 hV0 le_rfl
  have h2V : TwoAtEveryPrime T.toPre0AtEveryPrime M.V := htwo M.V hV hMV0
  obtain ⟨B, hh, hov⟩ := (h.lam X A T M.V hV).1 c t
  obtain ⟨la, hla, -⟩ := (h.lam X A T M.V hV).2.1
  refine ⟨M.V, la, hV, hla, ?_⟩
  have hsumla := hla c t B hh hov
  obtain ⟨ν00, hgen00, hν00, -, -, hν00I⟩ := exists_canonical_generator_at_branch_place_atEveryPrime hg hC T hV hd hm hI
  obtain ⟨O0, hO0B, -⟩ := hov.2.2 O ν00 1 M.V.one_mem hgen00 hν00 (by simpa using hν00I)
  have hpts : ∀ O' ∈ B, ∃ (ν v : X.F), v ∈ M.V ∧ T.Gen M.V O' ν ∧ ν ≠ 1 ∧
      IsPadicPower₃ p (v * (t * X.x c * t⁻¹) * v⁻¹) (hh O') ν ∧
      ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
        (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G (io i) (q i) ∧
          G.hy (fun δ => M.ab (q i δ)) = E i) ∧
        ∀ a, O'.1.valuation a < 1 ↔ Tendsto (fun i => ‖io i a‖) (hyperfilter ℕ) (𝓝 0) := by
    intro O' hO'
    obtain ⟨ν, v, hv, hgen, hν1, hpw⟩ := hov.1 O' hO'
    have hcyc : ν ∈ Cyc (v * (t * X.x c * t⁻¹) * v⁻¹) := ((hPw X _ ν).1).mpr ⟨hh O', hpw⟩
    have hmv : T.MapsPlaceTo₃ ν O' O' := ((hgen.1 ν).mp (self_cyc ν)).2
    exact ⟨ν, v, hv, hgen, hν1, hpw, hkey T h2 O' v ν hv hν1 hmv hcyc⟩
  have : Nonempty (T.KK →+* G.CC) := by
    obtain ⟨-, -, -, -, -, -, io0, -, -, -⟩ := hpts O0 hO0B
    exact ⟨io0 0⟩
  choose! νf vf hvf hgenf hνf hpwf iof qf hevf hlimf using hpts
  obtain ⟨τ, hτKY, hτ0, hτO0⟩ := exists_function_zero_at_place_atEveryPrime h T hV h2V O0
  obtain ⟨Dx, hDx1, hDxM⟩ := (ho X A T M.V hV).2
  have hdτ : Dx τ ≠ 0 := by
    obtain ⟨b0, hb0⟩ := exists_place_below₃_atEveryPrime hg T.toPre0AtEveryPrime hV O0
    have hv0 : b0.1.valuation τ < 1 := (valuation_lt_one_iff_of_comap_eq₃_atEveryPrime T.toPre0AtEveryPrime hb0 τ).mpr hτO0
    have hdx : dx (Qb p) (T.M M.V) τ ≠ 0 := fun h0 =>
      not_valuation_lt_one_of_isAlgebraic b0 hτ0 (isAlgebraic_of_dx_eq_zero h0) hv0
    rw [hDxM τ]
    exact_mod_cast hdx
  obtain ⟨e, w, he, hw, hyeV, hwy⟩ := exists_weight_one_form_cusp_pow_eq_one_atEveryPrime (A := A) h hn hV c t
  obtain ⟨gw, hgw⟩ := exists_characterDifferential_atEveryPrime hg ho T hV hw
  have hgwM := characterDifferential_mem_atEveryPrime hg ho T hV hw hgw
  set gM : T.M M.V := ⟨gw, hgwM⟩
  have hag : ∀ O' ∈ B, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ T.CoverFunctionField M.V, iof O' i a = iof O0 i a := by
    intro O' hO'
    filter_upwards [hevf O0 hO0B, hevf O' hO'] with i h1 h2
    exact embeddings_agree_of_form_eq_atEveryPrime h hSp hFL T hfull G h2.1 h1.1 (h2.2.trans h1.2.symm)
  have hplace : ∀ O' ∈ B, ∃ (nn : ℕ) (r : Qb p), 0 < nn ∧ algebraMap (Qb p) ℂ_[p] r = w (νf O') ∧
      O'.1.valuation ((gM : T.KK) / Dx τ * τ - algebraMap (Qb p) T.KK (r / nn)) < 1 := by
    intro O' hO'
    have hτO' : O'.1.valuation (τ : T.KK) < 1 := by
      rw [hlimf O' hO']
      refine ((hlimf O0 hO0B τ).mp hτO0).congr' ?_
      filter_upwards [hag O' hO'] with i hi
      rw [hi τ hτKY]
    exact exists_value_at_branch_place_atEveryPrime h T hV (hgenf O' hO') hw (g := gM) hgw hτ0 hτO' Dx hDxM
  choose! nf rf hnf hrf hvf2 using hplace
  have hγ : ∀ O' ∈ B, rf O' / nf O' = rf O0 / nf O0 := by
    intro O' hO'
    have hOv : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime G (iof O' i) ∧ IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime G (iof O0 i) := by
      filter_upwards [hevf O' hO', hevf O0 hO0B] with i a b
      exact ⟨a.1.1, b.1.1⟩
    have heq : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
        iof O' i ((gM : T.KK) / Dx τ * τ) = iof O0 i ((gM : T.KK) / Dx τ * τ) := by
      filter_upwards [hevf O0 hO0B, hevf O' hO', hag O' hO'] with i h1 h2 h3
      have hτi := h3 τ hτKY
      have := pullback_div_dx_eq_of_same_class_atEveryPrime h hSp hFL M hfull G T (iof O' i) (iof O0 i) (qf O' i) (qf O0 i) h2.1 h1.1
        (h2.2.trans h1.2.symm) Dx hDx1 hτi hdτ hw (g := (gM : T.KK)) hgw
      rw [map_mul, map_mul, this, hτi]
    exact value_eq_of_limit_places_atEveryPrime T.toPre0AtEveryPrime G (iof O') (iof O0) hOv (hlimf O' hO') (hlimf O0 hO0B) _ _ _ heq
      (hvf2 O' hO') (hvf2 O0 hO0B)
  have hpow : ∀ O' ∈ B, (e : ℂ_[p]) * w (νf O') = GaussFieldAbelConverse.zc p (hh O') := by
    intro O' hO'
    have hνV : νf O' ∈ M.V := (((hgenf O' hO').1 (νf O')).mp (self_cyc _)).1
    have hyv : (vf O' * (t * X.x c * t⁻¹) * (vf O')⁻¹) ^ e =
        vf O' * (t * X.x c * t⁻¹) ^ e * (vf O')⁻¹ := conj_pow
    have hyvV : (vf O' * (t * X.x c * t⁻¹) * (vf O')⁻¹) ^ e ∈ M.V := by
      rw [hyv]
      exact M.V.mul_mem (M.V.mul_mem (hvf O' hO') hyeV) (M.V.inv_mem (hvf O' hO'))
    have := (hPw X _ (νf O')).2.2 (hh O') M.V w (hpwf O' hO') hV hw.1 hw.2.1 e hyvV hνV
    rw [this, hyv, weightOne_apply_conj_atEveryPrime hw (hvf O' hO') hyeV, hwy, mul_one]
  intro hla0
  rw [hla0, mul_zero] at hsumla
  have hs : ∑ O' ∈ B, GaussFieldAbelConverse.zc p (hh O') = 0 := by rw [← map_sum, hsumla, map_zero]
  have hs2 : ∑ O' ∈ B, GaussFieldAbelConverse.zc p (hh O') =
      (e : ℂ_[p]) * algebraMap (Qb p) ℂ_[p] (rf O0 / nf O0) * ((∑ O' ∈ B, nf O' : ℕ) : ℂ_[p]) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun O' hO' => ?_
    have hn0 : (nf O' : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hnf O' hO').ne'
    rw [← hpow O' hO', ← hrf O' hO', ← hγ O' hO', map_div₀, map_natCast]
    field_simp
  rw [hs] at hs2
  have hsumpos : 0 < ∑ O' ∈ B, nf O' :=
    lt_of_lt_of_le (hnf O0 hO0B) (Finset.single_le_sum (f := nf) (fun _ _ => Nat.zero_le _) hO0B)
  have hγ0 : algebraMap (Qb p) ℂ_[p] (rf O0 / nf O0) = 0 := by
    rcases mul_eq_zero.mp hs2.symm with h1 | h1
    · rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 (Nat.cast_ne_zero.mpr he.ne')
      · exact h3
    · exact absurd h1 (Nat.cast_ne_zero.mpr hsumpos.ne')
  have hz : GaussFieldAbelConverse.zc p (hh O0) = 0 := by
    rw [← hpow O0 hO0B, ← hrf O0 hO0B]
    have hn0 : (nf O0 : Qb p) ≠ 0 := Nat.cast_ne_zero.mpr (hnf O0 hO0B).ne'
    rw [show rf O0 = rf O0 / nf O0 * nf O0 by field_simp, map_mul, hγ0, zero_mul, mul_zero]
  have hh0 : hh O0 = 0 := padicInt_coe_injective (hz.trans (map_zero _).symm)
  exact hνf O0 hO0B ((hPw X _ (νf O0)).2.1 (hh0 ▸ hpwf O0 hO0B))

end

end AbsoluteGrothendieck.TowerFormsPoints.S8
