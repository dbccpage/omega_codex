import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidue
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusElement
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section
namespace PadicSections
namespace G
namespace TraceFromExtensionResidue
open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

def ValuationSubringExtends₂ : Prop :=
  ∀ (A B : Type) [Field A] [Field B] (f : A →+* B) (V : ValuationSubring A),
    ∃ W : ValuationSubring B, W.comap f = V

def IntegralCongruentConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (w : ValuationSubring (HE.Cl K)),
    w ≠ ⊤ → Finite (IsLocalRing.ResidueField (HE.below w)) →
    ∀ a ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (a - c) < 1

def ResidueDegreeOfPowCongruence : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (w : ValuationSubring (HE.Cl K))
    (j : ℕ), w ≠ ⊤ → 1 ≤ j →
    (∀ y : K, algebraMap K (HE.Cl K) y ∈ w →
      w.valuation (algebraMap K (HE.Cl K) y ^ (Nat.card ka ^ j) - algebraMap K (HE.Cl K) y) < 1) →
    Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card ka ^ placeDegreeLog (Nat.card ka) (HE.below w) ∧
      placeDegreeLog (Nat.card ka) (HE.below w) ∣ j

section LA
variable {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ}

theorem cmp_comp {M1 M2 : Matrix (Fin n) (Fin n) E} {f1 f2 : (Fin n → O) → (Fin n → O)}
    (h1 : Cmp ι M1 f1) (h2 : Cmp ι M2 f2) : Cmp ι (M1 * M2) (f1 ∘ f2) := by
  intro v
  simp only [Function.comp]
  rw [h1, h2, Matrix.mulVec_mulVec]

theorem cmp_pow (U : Matrix.GeneralLinearGroup (Fin n) E) (f : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (h : Cmp ι (U : Matrix (Fin n) (Fin n) E) f) :
    ∀ m : ℕ, Cmp ι ((U ^ m : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) ⇑(f ^ m)
  | 0 => by intro v; simp
  | m + 1 => by
    have := cmp_comp ι (cmp_pow U f h m) h
    rw [pow_succ, Units.val_mul]
    intro v
    exact this v

theorem cmp_symm (U : Matrix.GeneralLinearGroup (Fin n) E) (f : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (h : Cmp ι (U : Matrix (Fin n) (Fin n) E) f) :
    Cmp ι ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) ⇑f.symm := by
  intro v
  have e := h (f.symm v)
  rw [f.apply_symm_apply] at e
  rw [e, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem cmp_trace (M : Matrix (Fin n) (Fin n) E) (f : (Fin n → O) →ₗ[O] (Fin n → O))
    (h : Cmp ι M f) : ι (LinearMap.trace O _ f) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace O (Pi.basisFun O (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix'_apply]
  have e : ι (f (Pi.single i (1 : O)) i) = (M.mulVec fun k => ι ((Pi.single i (1 : O) : Fin n → O) k)) i :=
    congrFun (h (Pi.single i (1 : O))) i
  rw [e]
  have hs : (fun k => ι ((Pi.single i (1 : O) : Fin n → O) k)) = Pi.single i (1 : E) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [hs, Matrix.mulVec_single_one]
  rfl

theorem trace_dual (f : (Fin n → O) →ₗ[O] (Fin n → O)) :
    LinearMap.trace O (Module.Dual O (Fin n → O)) f.dualMap = LinearMap.trace O _ f :=
  LinearMap.trace_transpose' f

end LA

theorem of (hE : ValuationSubringExtends₂) (hRP : IntegralCongruentConstant) (hD : ResidueDegreeOfPowCongruence) : PadicSections.G.GeometricTowerFields.TracesAtFixedPlaces := by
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
    obtain ⟨c, hc, hac⟩ := hRP p K w0 hw0top hfin a ha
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

end TraceFromExtensionResidue
end G
end PadicSections
