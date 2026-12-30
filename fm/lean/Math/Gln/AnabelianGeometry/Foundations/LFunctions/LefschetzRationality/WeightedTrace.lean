import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.InverseTraceAndDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Trace
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.InertiaKernel.TrivialOnInertia

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula GeometricTowerFields TraceFromExtensionResidue

theorem weightedTraceAtFixedPlace_holds : WeightedTraceAtFixedPlace := by
  intro l p _ hp hlp ka K _ _ _ _ _ hFF pi hpi E _ _ _ _ _ j W hG hDg s hs1 hs2 hs3 f ch et hf3 hH hGal
    L' _ SL O _ ι ρ act Ψ U Γ _ _ lift σΓ ph0 hS m hm bel hbel Wp gx hWg γ x hxS hfix
  obtain ⟨hkL, hSL, -, -, -, -, hAlg, -, -, -, -, -, -, hact, hCρ, hCΨ, -, -, -, hetU, -, hU,
    -, -, -, -, -, -, hFr⟩ := hS
  obtain ⟨hlies, hkeeps⟩ := hWg γ x hxS hfix
  set sg : HE.GK K := lift γ * ph0 ^ m with hsg
  set g := gx γ x with hgdef
  set Wpl := Wp γ x with hWpldef
  have : IsAlgClosure L' (HE.Cl K) := ⟨inferInstance, hAlg⟩
  have : Normal L' (HE.Cl K) := IsAlgClosure.normal _ _
  let σ' : HE.Cl K ≃ₐ[L'] HE.Cl K := g.liftNormal (HE.Cl K)
  set σ : HE.GK K := σ'.restrictScalars K with hσdef
  have hσ : ∀ t : (twT (kk p K) L' (HE.Cl K) l SL), ((g t : (twT (kk p K) L' (HE.Cl K) l SL)) : HE.Cl K) = σ (t : HE.Cl K) := fun t =>
    (AlgEquiv.liftNormal_commutes g (HE.Cl K) t).symm
  set h : HE.GK K := σ * sg with hhdef
  have hh : ∀ t : (twT (kk p K) L' (HE.Cl K) l SL), h (t : HE.Cl K) = ((g (act sg t) : (twT (kk p K) L' (HE.Cl K) l SL)) : HE.Cl K) := by
    intro t
    show σ (sg (t : HE.Cl K)) = _
    rw [← hact sg t, ← hσ]
  obtain ⟨w0, hw0⟩ := PlaceExtensionTrace.ext_holds (twT (kk p K) L' (HE.Cl K) l SL) (HE.Cl K) (algebraMap (twT (kk p K) L' (HE.Cl K) l SL) (HE.Cl K)) Wpl.1
  have hmem : ∀ t : (twT (kk p K) L' (HE.Cl K) l SL), (t : HE.Cl K) ∈ w0 ↔ t ∈ Wpl.1 := fun t => by
    rw [← hw0]; rfl
  set T' : IntermediateField K (HE.Cl K) := (twT (kk p K) L' (HE.Cl K) l SL).restrictScalars K with hT'
  have hc : (HE.act h w0).comap T'.val.toRingHom = w0.comap T'.val.toRingHom := by
    ext t
    simp only [ValuationSubring.mem_comap, HE.act]
    let u : (twT (kk p K) L' (HE.Cl K) l SL) := ⟨t.1, t.2⟩
    let u' : (twT (kk p K) L' (HE.Cl K) l SL) := (act sg).symm (g.symm u)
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
  have hτσ : ∀ t : (twT (kk p K) L' (HE.Cl K) l SL), ((g t : (twT (kk p K) L' (HE.Cl K) l SL)) : HE.Cl K) = (τ * σ) (t : HE.Cl K) := by
    intro t
    rw [AlgEquiv.mul_apply, ← hσ t]
    exact (hτT _ (IntermediateField.mem_restrictScalars K |>.mpr (g t).2)).symm
  have hτσi : ∀ t : (twT (kk p K) L' (HE.Cl K) l SL), ((g⁻¹ t : (twT (kk p K) L' (HE.Cl K) l SL)) : HE.Cl K) = (τ * σ)⁻¹ (t : HE.Cl K) := by
    intro t
    have e := hτσ (g⁻¹ t)
    rw [show g (g⁻¹ t) = t from AlgEquiv.apply_symm_apply g t] at e
    rw [e]
    show _ = (τ * σ).symm ((τ * σ) _)
    rw [AlgEquiv.symm_apply_apply]
  have hh'e : h' = (τ * σ) * sg := by rw [hh'def, hhdef, mul_assoc]
  have hτσU : τ * σ ∈ U := by
    apply hU
    · refine ⟨Subgroup.mem_top _, fun c hc => ?_⟩
      let ck : kk p K := ⟨c, Subfield.subset_closure hc⟩
      let tc : (twT (kk p K) L' (HE.Cl K) l SL) := algebraMap L' (twT (kk p K) L' (HE.Cl K) l SL) (algebraMap (kk p K) L' ck)
      have htc : (tc : HE.Cl K) = c := hkL ck
      rw [← htc, ← hτσ tc]
      congr 1
      exact g.commutes _
    · intro y
      let ty : (twT (kk p K) L' (HE.Cl K) l SL) := algebraMap L' (twT (kk p K) L' (HE.Cl K) l SL) y
      have hty : (ty : HE.Cl K) = (y : HE.Cl K) := rfl
      rw [← hty, ← hτσ ty]
      congr 1
      exact g.commutes _
  have het1 : (et h' : EllAdicAlgClosure l) = (et sg : EllAdicAlgClosure l) := by
    rw [hh'e, map_mul, hetU _ hτσU, one_mul]
  have hA : Cmp ι (normalizedRepMatrix j W s h'⁻¹)
      (⇑(Ψ sg).symm ∘ ⇑(ρ g⁻¹)) := by
    have c1 := cmp_symm ι (NormalizedRepGLHom j W s sg) (Ψ sg) (hCΨ sg)
    have c2 := cmp_comp ι c1 (hCρ g⁻¹ (τ * σ)⁻¹ hτσi)
    have e : ((NormalizedRepGLHom j W s sg)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)).1 *
        normalizedRepMatrix j W s (τ * σ)⁻¹ = normalizedRepMatrix j W s h'⁻¹ := by
      rw [← normalizedRepGLHom_val, ← normalizedRepGLHom_val, ← map_inv, ← Units.val_mul, ← map_mul, hh'e, mul_inv_rev (τ * σ) sg]
    rw [e] at c2
    exact c2
  have eL : dualRep ρ g ∘ₗ ((Ψ sg).symm : (Fin 2 → O) →ₗ[O] (Fin 2 → O)).dualMap =
      (((Ψ sg).symm : (Fin 2 → O) →ₗ[O] (Fin 2 → O)) ∘ₗ ρ g⁻¹).dualMap := rfl
  rw [eL, trace_dual, cmp_trace ι _ _ hA, ← het1]
  have hs : HE.below w0 = (bel x).1 := by
    rw [hbel x]
    ext y
    simp only [HE.below, ValuationSubring.mem_comap]
    rw [← hlies]
    simp only [ValuationSubring.mem_comap]
    rw [← hmem]
    rfl
  have hw0top : w0 ≠ ⊤ := by
    intro e
    apply Wpl.2.1
    rw [← hw0, e]
    ext y
    simp
  have hnf : ∀ y ∈ f, HE.below w0 ≠ y.1 := by
    intro y hy e
    apply hxS
    rw [hSL]
    exact ⟨y, hy, by rw [← hbel x, ← hs, e]⟩
  have hvf : bel x ∉ f := fun hb => hnf _ hb hs
  obtain ⟨w1, hyp507, hw1b, F1, hF1⟩ :=
    frobenius_element_exists p hp ka K hFF (HE.below w0) (PlaceBelowFiniteField.below_ne_top w0 hw0top)
  have hfin : Finite (IsLocalRing.ResidueField (HE.below w0)) := by
    have := PlaceBelowFiniteField.card_ne_zero_of_frob w1 F1 hF1
    rw [hw1b] at this
    exact Nat.finite_of_card_ne_zero this
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨fq, hfpos, hq⟩ : ∃ fq : ℕ, 1 ≤ fq ∧ Nat.card ka = p ^ fq := by
    haveI := Fintype.ofFinite ka
    obtain ⟨n, -, hn⟩ := FiniteField.card ka p
    exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩
  have hconst : ∀ c ∈ HE.kSet (K := K) p, h' c = c ^ (Nat.card ka ^ m) := by
    intro c hc
    let ck : kk p K := ⟨c, Subfield.subset_closure hc⟩
    let tc : (twT (kk p K) L' (HE.Cl K) l SL) := algebraMap L' (twT (kk p K) L' (HE.Cl K) l SL) (algebraMap (kk p K) L' ck)
    have htc : (tc : HE.Cl K) = c := hkL ck
    have e1 : h c = ((tc ^ (Nat.card ka ^ m) : (twT (kk p K) L' (HE.Cl K) l SL)) : HE.Cl K) := by
      rw [← htc, hh, (hFr m hm γ).2.2.2.1 ck, map_pow]
      congr 2
      exact g.commutes _
    rw [hh'def, AlgEquiv.mul_apply, e1,
      hτT _ (IntermediateField.mem_restrictScalars K |>.mpr (tc ^ (Nat.card ka ^ m)).2)]
    push_cast
    rw [htc]
  have hcomap : w0.comap (h' : HE.Cl K →+* HE.Cl K) = w0 := by
    ext b
    simp only [ValuationSubring.mem_comap]
    exact hk' b
  have hsmall : ∀ b, w0.valuation b < 1 → w0.valuation (h' b) < 1 := by
    intro b hb
    have := (comap_valuation_lt_one_iff₁₂ (h' : HE.Cl K →+* HE.Cl K) w0 b).1
    rw [hcomap] at this
    exact this hb
  have hres : ∀ a ∈ w0, w0.valuation (h' a - a ^ (Nat.card ka ^ m)) < 1 := by
    intro a ha
    obtain ⟨c, hc, hac⟩ := ResidueCongruentConstant.res_const hp hFF w0 hw0top a ha
    have e : h' a - a ^ (Nat.card ka ^ m) = h' (a - c) + -((a - c) ^ (Nat.card ka ^ m)) := by
      rw [map_sub, hconst c hc, hq, ← pow_mul, sub_pow_char_pow]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (hsmall _ hac) ?_
    rw [Valuation.map_neg, map_pow]
    exact pow_lt_one₀ zero_le hac (pow_ne_zero _ (by rw [hq]; exact pow_ne_zero _ hp.ne_zero))
  obtain ⟨hcard, hdvd⟩ := PlaceExtensionTrace.div_holds ka K w0 m hw0top hm (fun y hy => by
    have := hres _ hy
    rw [AlgEquiv.commutes] at this
    rw [Valuation.map_sub_swap]
    exact this)
  have hd1 : 1 ≤ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w0) := by
    have := PlaceBelowFiniteField.one_le_residueDegree_below (ka := ka) w1 F1 hF1
    rwa [hw1b] at this
  obtain ⟨k, hk⟩ := hdvd
  set d := EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w0) with hddef
  have hdeg : (bel x).deg = d := by
    rw [place_deg_eq_residueDegree_of_finite (bel x) (by rw [← hs]; exact hfin), ← hs]
  have hmk : m / (bel x).deg = k := by rw [hdeg, hk, Nat.mul_div_cancel_left k (by omega)]
  rw [hmk]
  have hres' : ∀ a ∈ w0, w0.valuation (h' a - a ^ (p ^ (fq * (d * k)))) < 1 := by
    intro a ha
    have := hres a ha
    rwa [hq, hk, ← pow_mul] at this
  have hex : ∃ g0, IsFrobeniusOverPlace (bel x) g0 := ⟨F1, w1, by rw [hw1b, hs], hF1⟩
  have hIsFrobeniusOverPlace : IsFrobeniusOverPlace (bel x) (frX (bel x)) := Classical.epsilon_spec hex
  obtain ⟨w', hw', hF'⟩ := hIsFrobeniusOverPlace
  set F' := frX (bel x) with hF'def
  obtain ⟨σ1, hσ1⟩ := InfinitelyManyPlacesLemmas.conj w0 w' (hs.trans hw'.symm)
  have hF : HE.FrobAt (σ1⁻¹ * F' * σ1) w0 := frobAt_conj_of_frobAt_act σ1 F' w0 (by rw [hσ1]; exact hF')
  set F := σ1⁻¹ * F' * σ1 with hFdef
  have hFr' : HE.Fr p F w0 (fq * d) := by
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hF.1, fun a ha => ?_⟩
    have := hF.2 a ha
    rwa [hcard, hq, ← pow_mul] at this
  have hFm := InertialPairKummerValue.fr_pow w0 F hFr' k
  have hFm' : ∀ a ∈ w0, w0.valuation ((F ^ k) a - a ^ (p ^ (fq * (d * k)))) < 1 := by
    intro a ha
    have := hFm a ha
    rwa [← mul_assoc]
  have hin := inertAt_mul_inv_of_valuation_sub_pow_lt_one hk' (InertialPairKummerValue.keep_pow w0 F hF.1 k) _ hres' hFm'
  have hW0 : normalizedRepMatrix j W s (h' * (F ^ k)⁻¹) = 1 :=
    normalizedRepTrivialOnInertia_holds l K E j W hG s hs1 hs2 hs3 w0 hw0top _ hin
  have het0 : et (h' * (F ^ k)⁻¹) = 1 := hGal.2.1 w0 hw0top hnf _ hin
  have u1 : NormalizedRepGLHom j W s (h' * (F ^ k)⁻¹) = 1 := Units.ext (by rw [normalizedRepGLHom_val, hW0]; rfl)
  rw [map_mul, map_inv, mul_inv_eq_one] at u1
  have eF : F ^ k = σ1⁻¹ * F' ^ k * σ1 := by
    simpa using (conj_pow (a := σ1⁻¹) (b := F') (i := k))
  have htr : (normalizedRepMatrix j W s h'⁻¹).trace = y0 j W s (F' ^ k) := by
    rw [← trace_normalizedRepMatrix_inv j W s hs2 (F' ^ k), ← normalizedRepGLHom_val, ← normalizedRepGLHom_val, map_inv, u1, eF,
      map_mul, map_mul, map_inv, map_inv, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc,
      Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  have e1 : et h' = et (F ^ k) := by
    rw [map_mul, map_inv, mul_inv_eq_one] at het0
    exact het0
  have e2 : et F = et F' := by
    rw [hFdef, map_mul, map_mul, map_inv, mul_comm (et σ1)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have e3 : et F' = ch (piE pi (Finsupp.single (bel x) 1)) := hGal.2.2 (bel x) hvf F' ⟨w', hw', hF'⟩
  rw [htr, e1, map_pow, e2, e3, Units.val_pow_eq_pow_val]

end FunctionFieldLFunctionRoots
end G
end PadicSections
