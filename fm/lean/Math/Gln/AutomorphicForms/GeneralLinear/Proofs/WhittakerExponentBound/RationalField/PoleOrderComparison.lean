import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticPoleOrdersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem absNorm_eq_absNorm_under_pow_inertiaDeg (hup : NumberFieldPlaces.St_up) (w' : Pl K) : Ideal.absNorm w'.asIdeal = Ideal.absNorm (w'.under (𝓞 k)).asIdeal ^ w'.asIdeal.inertiaDeg (𝓞 k) := by
  have := ((hup k K).2.2 w').2
  unfold q at this
  exact_mod_cast this

theorem dc_eq_resC_dc (hup : NumberFieldPlaces.St_up) {N : ℕ} (χ : DirichletCharacter ℂ N) : (DeepCharacters.dc χ : Pl K → ℂ) = characterBaseChange K (DeepCharacters.dc χ : Pl k → ℂ) := by
  funext w'
  unfold DeepCharacters.dc characterBaseChange
  rw [absNorm_eq_absNorm_under_pow_inertiaDeg (k := k) hup w', Nat.cast_pow, map_pow]

theorem iv_res_eq_res_iv (β : Sys k) : iv (res K β) = res K (iv β) := by
  funext w'
  unfold iv res
  simp only [Multiset.map_map, Function.comp_def, inv_pow]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → GammaMultiplicativity.St_core → WhittakerExponentBound.GodementJacquetTwistsIsobaric → WhittakerExponentBound.CharacterValuesInfinite → WhittakerExponentBound.QuadraticLiftEulerProductDescent → WhittakerExponentBound.QuadraticLiftPoleOrders := by
  intro hq hup hcore hgY hzinf hLK k K _ _ _ _ _ _ _ _ _ v w p δ' M T T' f f' Y β κ o o₁ o' hPK hT hT' hcop hvT hwT' hOver hQL hPf hproperBaseChange hYS ho ho₁ ho' z hz
  obtain ⟨PK_, QK_, AK, BK, jK, hPK0, hQK0, hformK, hK⟩ := hgY K w M T' Y (res K β) o' hT' hwT' hYS ho'
  let Yk : RealIsobaricSum k := ⟨2, ![f, f'], fun _ => 0⟩
  have hYk : ∀ u ∉ insert v T, Yk.HasIsobaricSatakeParameters u (dbl β κ u) := fun u hu => by
    refine ⟨![β u, tw β κ u], fun i => ?_, ?_⟩
    · fin_cases i
      · exact hPf u hu
      · exact hproperBaseChange u hu
    · rw [Fin.sum_univ_two]
      simp [dbl, Yk]
  have hok : ∀ i, HasRationalZetaIntegral v (Yk.f i) ((![o, o₁] : Fin 2 → ℂ → ℤ) i) := fun i => by
    fin_cases i
    · exact ho
    · exact ho₁
  obtain ⟨Pk, Qk, Ak, Bk, jk, hPk0, hQk0, hformk, hk⟩ := hgY k v M T Yk (dbl β κ) _ hT hvT hYk hok
  have hqq : q w = q v := by unfold q; rw [hPK.nw, hPK.nv]
  have hqs : ∀ s, qs w s = qs v s := fun s => by unfold qs; rw [hqq]
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  obtain ⟨hZinf, hZn⟩ := hzinf M p (max jK jk) hT.1 hPK.pr.two_le hcop
  have hκ : ∀ u ∉ insert v T, (κ u)⁻¹ = κ u := fun u hu => by
    rcases hQL u hu with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
  have hroot := hcore (q v) (Pk * QK_) (Qk * PK_) 1 1 Ak AK (fun s => Bk (1 - s)) (fun s => BK (1 - s)) _ hq1 (mul_ne_zero hPk0 hQK0) (mul_ne_zero hQk0 hPK0)
    one_ne_zero one_ne_zero hZinf (fun ζ ⟨j, _, χ, _, hζ⟩ => by rw [hζ]; exact hZn j χ) (fun ζ ⟨j, hj, χ, hχ, hζ⟩ => by
      obtain ⟨ZK, cK, bK, σK, hdK, hK0, hcK, hGK⟩ := hK j ((le_max_left _ _).trans hj) χ hχ
      obtain ⟨Zk, ck, bk, σk, hdk, hk0, hck, hGk⟩ := hk j ((le_max_right _ _).trans hj) χ hχ
      have hζw : DeepCharacters.dc χ w = ζ := by unfold DeepCharacters.dc; rw [hPK.nw, hζ]
      have hζv : DeepCharacters.dc χ v = ζ := by unfold DeepCharacters.dc; rw [hPK.nv, hζ]
      rw [hζw] at hGK
      rw [hζv] at hGk
      have hboth : ∀ s : ℂ, max σK σk < s.re → ∃ L L' : ℂ, QK_.eval (ζ * qs v s) * ZK s = PK_.eval (ζ * qs v s) * AK s * L ∧ ZK (1 - s) = cK * exp (bK * s) * BK s * L' ∧
          Qk.eval (ζ * qs v s) * Zk s = Pk.eval (ζ * qs v s) * Ak s * L ∧ Zk (1 - s) = ck * exp (bk * s) * Bk s * L' := by
        intro s hs
        obtain ⟨L, L', h1, h2, h3, h4⟩ := hGK s (lt_of_le_of_lt (le_max_left _ _) hs)
        obtain ⟨L₂, L₂', g1, g2, g3, g4⟩ := hGk s (lt_of_le_of_lt (le_max_right _ _) hs)
        rw [hqs] at h3
        rw [dc_eq_resC_dc (k := k) hup χ] at h1
        have e1 := (hLK k K κ _ _ β _ s L hQL hOver h1).unique g1
        have h2' : LR (insert w T') (res K (iv β)) (characterBaseChange K fun u : Pl k => (DeepCharacters.dc χ u)⁻¹) s L' := by
          rw [← iv_res_eq_res_iv]
          have : (characterBaseChange K fun u : Pl k => (DeepCharacters.dc χ u)⁻¹) = fun u : Pl K => (DeepCharacters.dc χ u)⁻¹ := by
            funext w'
            have e0 := congrFun (dc_eq_resC_dc (k := k) (K := K) hup χ) w'
            rw [e0]; unfold characterBaseChange; rw [inv_pow]
          rw [this]; exact h2
        have h5 := hLK k K κ _ _ (iv β) _ s L' hQL hOver h2'
        have h6 : LR (insert v T) (iv (dbl β κ)) (fun u => (DeepCharacters.dc χ u)⁻¹) s L' := by
          unfold LR at h5 ⊢
          convert h5 using 4 with u
          unfold iv dbl SatakeSystemBackground.tw
          simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, mul_inv, hκ u.1 u.2]
        have e2 := h6.unique g2
        exact ⟨L, L', h3, h4, by rw [e1]; exact g3, by rw [e2]; exact g4⟩
      refine ⟨max σK σk, fun _ => 1, ZK, ZK, Zk, fun _ => 1, 1, 1, cK / ck * exp (bK - bk), cK / ck * exp (bK - bk), 0, 0, -(bK - bk), -(bK - bk), hdK, hdK, hdk,
        differentiable_const _, differentiable_const _, hK0, hK0, hk0, one_ne_zero, one_ne_zero, mul_ne_zero (div_ne_zero hcK hck) (exp_ne_zero _),
        mul_ne_zero (div_ne_zero hcK hck) (exp_ne_zero _), fun s hs => ?_, fun s hs => ?_⟩
      · obtain ⟨L, L', a1, _, a3, _⟩ := hboth s hs
        have hX : (q v : ℂ) ^ (-s) = qs v s := rfl
        rw [hX]
        simp only [Polynomial.eval_mul, zero_mul, Complex.exp_zero, one_mul, mul_one]
        refine ⟨by linear_combination (Pk.eval (ζ * qs v s) * Ak s) * a1 - (PK_.eval (ζ * qs v s) * AK s) * a3,
          by linear_combination (Pk.eval (ζ * qs v s) * Ak s) * a1 - (PK_.eval (ζ * qs v s) * AK s) * a3, fun _ hU hQ hA => ?_⟩
        rw [hA, mul_zero, zero_mul] at a3
        rcases mul_eq_zero.1 a3 with h | h
        · exact hQ (by rw [h, zero_mul])
        · exact hU h
      · have hs' : max σK σk < (1 - s).re := by
          simp only [Complex.sub_re, Complex.one_re]; linarith
        obtain ⟨L, L', _, a2, _, a4⟩ := hboth (1 - s) hs'
        rw [sub_sub_cancel] at a2 a4
        simp only [Polynomial.eval_one, mul_one]
        have hexp : cK / ck * exp (bK - bk) * exp (-(bK - bk) * s) * (ck * exp (bk * (1 - s))) = cK * exp (bK * (1 - s)) := by
          have : exp (bK - bk) * exp (-(bK - bk) * s) * exp (bk * (1 - s)) = exp (bK * (1 - s)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
          calc _ = cK / ck * ck * (exp (bK - bk) * exp (-(bK - bk) * s) * exp (bk * (1 - s))) := by ring
            _ = _ := by rw [this, div_mul_cancel₀ _ hck]
        have hmain : ZK s * Bk (1 - s) = cK / ck * exp (bK - bk) * exp (-(bK - bk) * s) * Zk s * BK (1 - s) := by
          rw [a2, a4]
          linear_combination (-(Bk (1 - s) * BK (1 - s) * L')) * hexp
        refine ⟨hmain, hmain, fun hU hB => ?_⟩
        rw [hB, mul_zero, zero_mul] at a4
        exact hU a4)
  have hz' : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hr := hroot z⁻¹ hz'
  rw [one_mul, one_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hPk0 hQK0), Polynomial.rootMultiplicity_mul (mul_ne_zero hQk0 hPK0)] at hr
  have e1 := hformK z hz
  have e2 := hformk z hz
  rw [Fin.sum_univ_two] at e2
  simp only [Yk, Real.rpow_zero, Complex.ofReal_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at e2
  rw [e1]
  have e3 : o z + o₁ z = (Qk.rootMultiplicity z⁻¹ : ℤ) - Pk.rootMultiplicity z⁻¹ := e2
  rw [e3]
  omega

end GeneralLinearForms.Proofs₂.QuadraticPoleOrdersProof
