import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.TraceStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.ResidueConstants

noncomputable section
namespace PadicSections
namespace G
namespace PlaceExtensionTrace
open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields TraceFromExtensionResidue

private theorem ext_nonunit {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (x : V) :
    ¬ IsUnit x ↔ V.valuation (x : Ω) < 1 := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, V.valuation_lt_one_iff]

theorem ext_holds : ValuationSubringExtends₂ := by
  intro A B _ _ f w
  set f' : w →+* B := f.comp w.subtype
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing f'
  have hsmall : ∀ z : A, ∀ hz : z ∈ w, (w.valuation z < 1 ↔ W.valuation (f z) < 1) := by
    intro z hz
    have e1 := ext_nonunit w ⟨z, hz⟩
    have e2 := ext_nonunit W (f'.codRestrict W.toSubring hW ⟨z, hz⟩)
    rw [← e1]
    have e3 : ((f'.codRestrict W.toSubring hW ⟨z, hz⟩ : W) : B) = f z := rfl
    rw [e3] at e2
    rw [← e2, not_iff_not]
    constructor
    · intro h; exact h.map _
    · intro h; exact hloc.map_nonunit _ h
  refine ⟨W, ?_⟩
  ext z
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hzW => ?_, fun hz => hW ⟨z, hz⟩⟩
  by_contra hz
  have hzi : z⁻¹ ∈ w := (w.mem_or_inv_mem z).resolve_left hz
  have hz0 : z ≠ 0 := by rintro rfl; exact hz w.zero_mem
  have hlt : w.valuation z⁻¹ < 1 := by
    rw [map_inv₀]
    have : 1 < w.valuation z := by
      rw [← not_le, w.valuation_le_one_iff]; exact hz
    exact inv_lt_one_of_one_lt₀ this
  have h2 := (hsmall z⁻¹ hzi).mp hlt
  have h3 := (W.valuation_le_one_iff _).mpr hzW
  rw [map_inv₀, map_inv₀] at h2
  have h4 : W.valuation (f z) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero f).mpr hz0
  exact absurd h3 (not_le.mpr (by
    have h5 := (inv_lt_one_iff₀).mp h2
    rcases h5 with h5 | h5
    · exact absurd h5 (not_le.mpr (zero_lt_iff.mpr h4))
    · exact h5))

theorem div_holds : ResidueDegreeOfPowCongruence := by
  intro ka K _ _ _ _ w j hw hj hyp
  classical
  haveI := Fintype.ofFinite ka
  have hq1 : 1 < Nat.card ka := Finite.one_lt_card
  have hmem : ∀ c : ka, algebraMap ka K c ∈ HE.below w := fun c =>
    PlaceBelowFiniteField.mem_of_pow_eq_self _ _ (Nat.card ka) hq1
      (by rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card])
  let f0 : ka →+* HE.below w := (algebraMap ka K).codRestrict (HE.below w).toSubring hmem
  letI : Algebra ka (IsLocalRing.ResidueField (HE.below w)) :=
    ((IsLocalRing.residue (HE.below w)).comp f0).toAlgebra
  have hpowF : ∀ z : IsLocalRing.ResidueField (HE.below w), z ^ (Nat.card ka ^ j) = z := by
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    have h1 := hyp y y.2
    have h2 := (comap_valuation_lt_one_iff₁₂ (algebraMap K (HE.Cl K)) w ((y : K) ^ (Nat.card ka ^ j) - y)).2
      (by rw [map_sub, map_pow]; exact h1)
    have e : (((y ^ (Nat.card ka ^ j) - y : HE.below w)) : K) = (y : K) ^ (Nat.card ka ^ j) - y := by
      push_cast; rfl
    rw [e]
    exact h2
  have hN : 1 < Nat.card ka ^ j := Nat.one_lt_pow (by omega) hq1
  have hfinF : Finite (IsLocalRing.ResidueField (HE.below w)) := by
    have hp0 : (Polynomial.X ^ (Nat.card ka ^ j) - Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (HE.below w))) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ hN
    refine Set.finite_univ_iff.mp
      ((Polynomial.roots (Polynomial.X ^ (Nat.card ka ^ j) - Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (HE.below w)))).toFinset.finite_toSet.subset ?_)
    intro z _
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hpowF z, sub_self]
  haveI := Fintype.ofFinite (IsLocalRing.ResidueField (HE.below w))
  have hcardF : Nat.card (IsLocalRing.ResidueField (HE.below w)) =
      Nat.card ka ^ Module.finrank ka (IsLocalRing.ResidueField (HE.below w)) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ka), Nat.card_eq_fintype_card]
  have hdeg : EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w) =
      Module.finrank ka (IsLocalRing.ResidueField (HE.below w)) := by
    unfold EigenvalueRatioUnit.placeDegreeLog
    rw [hcardF]
    exact Nat.log_pow hq1 _
  refine ⟨by rw [hdeg]; exact hcardF, ?_⟩
  rw [hdeg]
  set r := Module.finrank ka (IsLocalRing.ResidueField (HE.below w))
  have hunits : ∀ u : (IsLocalRing.ResidueField (HE.below w))ˣ, u ^ (Nat.card ka ^ j - 1) = 1 := by
    intro u
    ext
    push_cast
    have hu := hpowF (u : IsLocalRing.ResidueField (HE.below w))
    have hu0 : (u : IsLocalRing.ResidueField (HE.below w)) ≠ 0 := u.ne_zero
    apply mul_left_cancel₀ hu0
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hu, mul_one]
  have hd := (FiniteField.forall_pow_eq_one_iff (IsLocalRing.ResidueField (HE.below w))
    (Nat.card ka ^ j - 1)).1 hunits
  rw [← Nat.card_eq_fintype_card, hcardF] at hd
  have hg := Nat.pow_sub_one_gcd_pow_sub_one (Nat.card ka) r j
  rw [Nat.gcd_eq_left hd] at hg
  have h1 : 1 ≤ Nat.card ka ^ r := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ Nat.card ka ^ (Nat.gcd r j) := Nat.one_le_pow _ _ (by omega)
  have h3 : Nat.card ka ^ r = Nat.card ka ^ (Nat.gcd r j) := by omega
  have h4 : r = Nat.gcd r j := Nat.pow_right_injective hq1 h3
  rw [h4]
  exact Nat.gcd_dvd_right r j

theorem geometricTower_trace_holds : PadicSections.G.GeometricTowerFields.TracesAtFixedPlaces := by
  have hE : ValuationSubringExtends₂ := ext_holds
  have hD : ResidueDegreeOfPowCongruence := div_holds
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hFF n R hRc hRi hR2 S hSf hStop hS3 hUr O _ _ _ _ _ ι hι hιs ph0 ph hPh hFr ρ Φ hRes hKer hCmp hΦ j hj W g x hxS hfix hlies hkeeps
  obtain ⟨σ, hσ⟩ := hRes g
  have hpow : ∀ m (t : TT p K l S), (((ph ^ m) t : TT p K l S) : HE.Cl K) = (ph0 ^ m) (t : HE.Cl K) := by
    intro m
    induction m with
    | zero => intro t; rfl
    | succ m ih =>
      intro t
      show (((ph ^ m) (ph t) : TT p K l S) : HE.Cl K) = (ph0 ^ m) (ph0 (t : HE.Cl K))
      rw [ih, hPh]
  set h : HE.GK K := σ * ph0 ^ j with hhdef
  have hh : ∀ t : TT p K l S, h (t : HE.Cl K) = ((g ((ph ^ j) t) : TT p K l S) : HE.Cl K) := by
    intro t
    show σ ((ph0 ^ j) (t : HE.Cl K)) = _
    rw [← hpow j t, ← hσ]
  obtain ⟨w0, hw0⟩ := hE (TT p K l S) (HE.Cl K) (algebraMap (TT p K l S) (HE.Cl K)) W.1
  have hmem : ∀ t : TT p K l S, (t : HE.Cl K) ∈ w0 ↔ t ∈ W.1 := fun t => by
    rw [← hw0]; rfl
  set T' : IntermediateField K (HE.Cl K) := (TT p K l S).restrictScalars K with hT'
  have hc : (HE.act h w0).comap T'.val.toRingHom = w0.comap T'.val.toRingHom := by
    ext t
    simp only [ValuationSubring.mem_comap, HE.act]
    let u : TT p K l S := ⟨t.1, t.2⟩
    let u' : TT p K l S := (ph ^ j).symm (g.symm u)
    have e : h (u' : HE.Cl K) = (u : HE.Cl K) := by
      rw [hh]; simp [u']
    have e2 : h.symm (u : HE.Cl K) = u' := by rw [← e]; simp
    change h.symm (u : HE.Cl K) ∈ w0 ↔ (u : HE.Cl K) ∈ w0
    rw [e2, hmem, hmem, ← hkeeps u']
    simp [u']
  obtain ⟨τ, hτT, hτ⟩ := valuationSubringsConjugate_holds K T' (HE.act h w0) w0 hc
  set h' : HE.GK K := τ * h with hh'def
  have hk' : ∀ a, h' a ∈ w0 ↔ a ∈ w0 := by
    intro a
    conv_lhs => rw [← hτ]
    show h.symm (τ.symm (τ (h a))) ∈ w0 ↔ _
    simp
  have hτ1 : R τ = 1 := hKer τ (fun t => hτT t t.2)
  have hRh : R h' = R h := by rw [hh'def, map_mul, hτ1, one_mul]

  have hσinv : IsRestrictionToTower σ⁻¹ g⁻¹ := by
    intro t
    have e := hσ (g⁻¹ t)
    rw [show g (g⁻¹ t) = t from AlgEquiv.apply_symm_apply g t] at e
    rw [e]
    show _ = σ.symm (σ _)
    rw [AlgEquiv.symm_apply_apply]
  have hA : Cmp ι ((R h⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E)
      (⇑(Φ ^ j).symm ∘ ⇑(ρ g⁻¹)) := by
    have c1 := cmp_symm ι (R ph0 ^ j) (Φ ^ j) (cmp_pow ι (R ph0) Φ hΦ j)
    have c3 := cmp_comp ι c1 (hCmp g⁻¹ σ⁻¹ hσinv)
    rw [← Units.val_mul] at c3
    have e : (R ph0 ^ j)⁻¹ * R σ⁻¹ = R h⁻¹ := by
      rw [hhdef, mul_inv_rev, map_mul, map_inv, map_inv, map_pow]
    rw [e] at c3
    exact c3
  have eL : dualRep ρ g ∘ₗ ((Φ ^ j).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap =
      (((Φ ^ j).symm : (Fin n → O) →ₗ[O] (Fin n → O)) ∘ₗ ρ g⁻¹).dualMap := rfl
  rw [eL, trace_dual, cmp_trace ι _ _ hA]
  have hRinv : R h⁻¹ = R h'⁻¹ := by rw [map_inv, map_inv, hRh]
  rw [hRinv]
  have hs : HE.below w0 = piK p K x := by
    ext y
    simp only [HE.below, piK, ValuationSubring.mem_comap]
    rw [← hlies]
    simp only [ValuationSubring.mem_comap]
    rw [← hmem]
    rfl
  have hw0top : w0 ≠ ⊤ := by
    intro e
    apply W.2.1
    rw [← hw0, e]
    ext y
    simp
  have hsS : HE.below w0 ∉ S := by rw [hs]; exact hxS
  obtain ⟨w1, hyp507, hw1b, F1, hF1⟩ :=
    frobenius_element_exists p hp ka K hFF (HE.below w0) (PlaceBelowFiniteField.below_ne_top w0 hw0top)
  have hfin : Finite (IsLocalRing.ResidueField (HE.below w0)) := by
    have := PlaceBelowFiniteField.card_ne_zero_of_frob w1 F1 hF1
    rw [hw1b] at this
    exact Nat.finite_of_card_ne_zero this
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨f, hfpos, hq⟩ : ∃ f : ℕ, 1 ≤ f ∧ Nat.card ka = p ^ f := by
    haveI := Fintype.ofFinite ka
    obtain ⟨m, -, hm⟩ := FiniteField.card ka p
    exact ⟨m, m.pos, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hconst : ∀ c ∈ HE.kSet (K := K) p, h' c = c ^ (Nat.card ka ^ j) := by
    intro c hc
    let ck : kk p K := ⟨c, Subfield.subset_closure hc⟩
    let tc : TT p K l S := algebraMap (LL p K) (TT p K l S) (algebraMap (kk p K) (LL p K) ck)
    have htc : (tc : HE.Cl K) = c := rfl
    have e1 : h c = ((tc ^ (Nat.card ka ^ j) : TT p K l S) : HE.Cl K) := by
      rw [← htc, hh, (FrobeniusPowerCocycle.powFrob hFr j hj).2.2.2.1 ck, map_pow]
      congr 2
      exact g.commutes _
    rw [hh'def, AlgEquiv.mul_apply, e1,
      hτT _ (IntermediateField.mem_restrictScalars K |>.mpr (tc ^ (Nat.card ka ^ j)).2)]
    push_cast
    rfl
  have hcomap : w0.comap (h' : HE.Cl K →+* HE.Cl K) = w0 := by
    ext b
    simp only [ValuationSubring.mem_comap]
    exact hk' b
  have hsmall : ∀ b, w0.valuation b < 1 → w0.valuation (h' b) < 1 := by
    intro b hb
    have := (comap_valuation_lt_one_iff₁₂ (h' : HE.Cl K →+* HE.Cl K) w0 b).1
    rw [hcomap] at this
    exact this hb
  have hres : ∀ a ∈ w0, w0.valuation (h' a - a ^ (Nat.card ka ^ j)) < 1 := by
    intro a ha
    obtain ⟨c, hc, hac⟩ := ResidueCongruentConstant.res_const hp hFF w0 hw0top a ha
    have e : h' a - a ^ (Nat.card ka ^ j) = h' (a - c) + -((a - c) ^ (Nat.card ka ^ j)) := by
      rw [map_sub, hconst c hc, hq, ← pow_mul, sub_pow_char_pow]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (hsmall _ hac) ?_
    rw [Valuation.map_neg, map_pow]
    exact pow_lt_one₀ zero_le hac (pow_ne_zero _ (by rw [hq]; exact pow_ne_zero _ hp.ne_zero))
  obtain ⟨hcard, hdvd⟩ := hD ka K w0 j hw0top hj (fun y hy => by
    have := hres _ hy
    rw [AlgEquiv.commutes] at this
    rw [Valuation.map_sub_swap]
    exact this)

  rw [← hs]
  have hd1 : 1 ≤ placeDegreeLog (Nat.card ka) (HE.below w0) := by
    have := PlaceBelowFiniteField.one_le_residueDegree_below (ka := ka) w1 F1 hF1
    rwa [hw1b] at this
  obtain ⟨m, hm⟩ := hdvd
  set d := placeDegreeLog (Nat.card ka) (HE.below w0) with hddef
  rw [hm, Nat.mul_div_cancel_left m (by omega)]
  have hres' : ∀ a ∈ w0, w0.valuation (h' a - a ^ (p ^ (f * (d * m)))) < 1 := by
    intro a ha
    have := hres a ha
    rwa [hq, hm, ← pow_mul] at this
  have key : ∀ w' : ValuationSubring (HE.Cl K), HE.below w' = HE.below w0 → ∀ F' : HE.GK K,
      HE.FrobAt F' w' →
      (((R F'⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) ^ m).trace =
        ((R h'⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E).trace := by
    intro w' hw' F' hF'
    obtain ⟨σ1, hσ1⟩ := InfinitelyManyPlacesLemmas.conj w0 w' hw'.symm
    have hF : HE.FrobAt (σ1⁻¹ * F' * σ1) w0 := frobAt_conj_of_frobAt_act σ1 F' w0 (by rw [hσ1]; exact hF')
    set F := σ1⁻¹ * F' * σ1 with hFdef
    have hFr' : HE.Fr p F w0 (f * d) := by
      refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hF.1, fun a ha => ?_⟩
      have := hF.2 a ha
      rwa [hcard, hq, ← pow_mul] at this
    have hFm := InertialPairKummerValue.fr_pow w0 F hFr' m
    have hFm' : ∀ a ∈ w0, w0.valuation ((F ^ m) a - a ^ (p ^ (f * (d * m)))) < 1 := by
      intro a ha
      have := hFm a ha
      rwa [← mul_assoc]
    have hin := inertAt_mul_inv_of_valuation_sub_pow_lt_one hk' (InertialPairKummerValue.keep_pow w0 F hF.1 m) _ hres' hFm'
    have h1 : R (h' * (F ^ m)⁻¹) = 1 := hUr w0 hw0top hsS _ hin
    have h2 : R h' = R (F ^ m) := by
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    have e : (σ1⁻¹ * F' * σ1) ^ m = σ1⁻¹ * F' ^ m * σ1 := by
      simpa using (conj_pow (a := σ1⁻¹) (b := F') (i := m))
    have hconjR : R (F ^ m)⁻¹ = (R σ1)⁻¹ * (R F'⁻¹) ^ m * R σ1 := by
      rw [hFdef, e]
      simp only [mul_inv_rev, inv_inv, map_mul, map_inv, map_pow, inv_pow, mul_assoc]
    have h3 : R h'⁻¹ = R (F ^ m)⁻¹ := by rw [map_inv, map_inv, h2]
    rw [h3, hconjR, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm,
      ← mul_assoc, Units.mul_inv, one_mul, Units.val_pow_eq_pow_val]
  have hex : ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w = HE.below w0 ∧ ∃ g, HE.FrobAt g w :=
    ⟨w1, hyp507, hw1b, F1, hF1⟩
  unfold EigenvalueRatioUnit.trF
  rw [dif_pos hex]
  exact (key _ (Classical.choose_spec hex).2.1 _
    (Classical.choose_spec (Classical.choose_spec hex).2.2)).symm

end PlaceExtensionTrace
end G
end PadicSections
