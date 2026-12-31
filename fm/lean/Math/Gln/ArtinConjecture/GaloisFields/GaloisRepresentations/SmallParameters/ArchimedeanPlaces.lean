import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanGammaOrders

lemma det {α : Type} (P Q : Multiset α) (μ : α → α) (v : α → ℝ) (hμ : Function.Injective μ)
    (hP : P.map μ = P) (hQ : Q.map μ = Q)
    (h : ∀ c ∈ P + Q, v (μ c) < v c ∨ ∃ g : α → ℕ, (P.map g).sum = (Q.map g).sum ∧ g c ≠ 0 ∧
      ∀ x ∈ P + Q, g x ≠ 0 → x = c ∨ v x < v c ∨ v (μ x) < v c) : P = Q := by
  have hPc : ∀ x, P.count (μ x) = P.count x := fun x => by
    conv_lhs => rw [← hP]
    exact Multiset.count_map_eq_count' μ P hμ x
  have hQc : ∀ x, Q.count (μ x) = Q.count x := fun x => by
    conv_lhs => rw [← hQ]
    exact Multiset.count_map_eq_count' μ Q hμ x
  set S := (P + Q).toFinset
  have key : ∀ n : ℕ, ∀ c, (S.filter fun y => v y < v c).card = n → P.count c = Q.count c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hn
      by_cases hc : c ∈ P + Q
      swap
      · simp only [Multiset.mem_add, not_or] at hc
        rw [Multiset.count_eq_zero.2 hc.1, Multiset.count_eq_zero.2 hc.2]
      have low : ∀ x, v x < v c → P.count x = Q.count x := by
        intro x hx
        by_cases hxS : x ∈ S
        · refine ih _ ?_ x rfl
          rw [← hn]
          refine Finset.card_lt_card ⟨fun y hy => ?_, fun hh => ?_⟩
          · simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.trans hx⟩
          · have := hh (Finset.mem_filter.2 ⟨hxS, hx⟩)
            simp at this
        · simp only [S, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hxS
          rw [Multiset.count_eq_zero.2 hxS.1, Multiset.count_eq_zero.2 hxS.2]
      rcases h c hc with h1 | ⟨g, hg, hgc, hgx⟩
      · rw [← hPc c, ← hQc c]
        exact low _ h1
      have e : ∀ R : Multiset α, R ≤ P + Q → (R.map g).sum = ∑ x ∈ S, R.count x * g x := by
        intro R hR
        rw [Finset.sum_multiset_map_count]
        refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => ?_)
        · simp only [S, Multiset.mem_toFinset] at hx ⊢
          exact Multiset.mem_of_le hR hx
        · simp only [Multiset.mem_toFinset] at hx
          simp [Multiset.count_eq_zero.2 hx]
      rw [e P (Multiset.le_add_right _ _), e Q (Multiset.le_add_left _ _)] at hg
      have hcS : c ∈ S := by simpa [S] using hc
      rw [← Finset.add_sum_erase _ _ hcS, ← Finset.add_sum_erase _ _ hcS] at hg
      have hr : ∑ x ∈ S.erase c, P.count x * g x = ∑ x ∈ S.erase c, Q.count x * g x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx
        by_cases h0 : g x = 0
        · simp [h0]
        rcases hgx x (Multiset.mem_toFinset.1 hxS) h0 with h2 | h2 | h2
        · exact absurd h2 hne
        · rw [low x h2]
        · rw [← hPc x, ← hQc x, low _ h2]
      rw [hr] at hg
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hgc) (Nat.add_right_cancel hg)
  ext c
  exact key _ c rfl

lemma ord_prod {α : Type} (f : α → ℂ → ℂ) (s : ℂ) (hf : ∀ a, AnalyticAt ℂ (f a) s)
    (hn : ∀ a, analyticOrderAt (f a) s ≠ ⊤) (P : Multiset α) :
    analyticOrderAt (fun z => (P.map fun a => f a z).prod) s =
      (((P.map fun a => analyticOrderNatAt (f a) s).sum : ℕ) : ℕ∞) := by
  suffices H : AnalyticAt ℂ (fun z => (P.map fun a => f a z).prod) s ∧
      analyticOrderAt (fun z => (P.map fun a => f a z).prod) s =
        (((P.map fun a => analyticOrderNatAt (f a) s).sum : ℕ) : ℕ∞) from H.2
  induction P using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, Nat.cast_zero]
    exact ⟨analyticAt_const, analyticOrderAt_eq_zero.2 (.inr one_ne_zero)⟩
  | cons a P ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨(hf a).mul ih.1, ?_⟩
    rw [show (fun z => f a z * (P.map fun a => f a z).prod) = f a * fun z => (P.map fun a => f a z).prod from rfl,
      analyticOrderAt_mul (hf a) ih.1, ih.2, ← Nat.cast_analyticOrderNatAt (hn a), Nat.cast_add]

lemma analyticOrderAt_ne_top_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) (s : ℂ) :
    analyticOrderAt f s ≠ ⊤ := by
  have h : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  refine h.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ z) (Set.mem_univ s) ?_
  rw [analyticOrderAt_eq_zero.2 (.inr hz)]
  simp

lemma ord_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) (s : ℂ) :
    analyticOrderNatAt f s ≠ 0 ↔ f s = 0 := by
  refine ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero, fun h0 hc => ?_⟩
  have h1 := Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_ne_zero hf hz s)
  rw [hc, Nat.cast_zero] at h1
  exact analyticOrderAt_ne_zero.2 ⟨hf.analyticAt s, h0⟩ h1.symm

lemma gammaC_zero {s : ℂ} : (Gammaℂ s)⁻¹ = 0 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
  rw [inv_eq_zero, Gammaℂ_def, mul_eq_zero, Gamma_eq_zero_iff]
  simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero]

lemma gammaR_zero {s : ℂ} : (Gammaℝ s)⁻¹ = 0 ↔ ∃ n : ℕ, s = -(2 * (n : ℂ)) := by
  rw [inv_eq_zero, Gammaℝ_eq_zero_iff]

def fC (k : ℤ) (t : ℝ) (c : ℤ × ℂ) (s : ℂ) : ℂ :=
  (Gammaℂ (s + (c.2 + t * I) + ((c.1 + k).natAbs : ℂ) / 2))⁻¹

lemma differentiable_fC (k : ℤ) (t : ℝ) (c : ℤ × ℂ) : Differentiable ℂ (fC k t c) :=
  differentiable_Gammaℂ_inv.comp ((differentiable_id.add_const _).add_const _)

lemma exists_fC_ne_zero (k : ℤ) (t : ℝ) (c : ℤ × ℂ) : ∃ z, fC k t c z ≠ 0 :=
  ⟨1 - (c.2 + t * I) - ((c.1 + k).natAbs : ℂ) / 2, by
    rw [fC, show 1 - (c.2 + t * I) - ((c.1 + k).natAbs : ℂ) / 2 + (c.2 + t * I) + ((c.1 + k).natAbs : ℂ) / 2 = 1 by ring]
    simp [Gammaℂ_one, Real.pi_ne_zero]⟩

lemma invLFactorComplex_tw (P : ArtinGalois.Par.ComplexParameter₅) (k : ℤ) (t : ℝ) :
    ArtinGalois.Par.invLFactorComplex (ArtinGalois.Par.tensorComplex P {(k, t * I)}) = fun s => (P.map fun c => fC k t c s).prod := by
  funext s
  simp [ArtinGalois.Par.invLFactorComplex, ArtinGalois.Par.tensorComplex, Multiset.bind_singleton, Multiset.map_map, fC]

lemma sum_analyticOrder_complex_eq {P Q : ArtinGalois.Par.ComplexParameter₅} {k : ℤ} {t : ℝ} {s : ℂ}
    (h : analyticOrderAt (ArtinGalois.Par.invLFactorComplex (ArtinGalois.Par.tensorComplex P {(k, t * I)})) s =
      analyticOrderAt (ArtinGalois.Par.invLFactorComplex (ArtinGalois.Par.tensorComplex Q {(k, t * I)})) s) :
    (P.map fun c => analyticOrderNatAt (fC k t c) s).sum = (Q.map fun c => analyticOrderNatAt (fC k t c) s).sum := by
  rw [invLFactorComplex_tw, invLFactorComplex_tw] at h
  have hf : ∀ c, AnalyticAt ℂ (fC k t c) s := fun c => (differentiable_fC k t c).analyticAt s
  have hn : ∀ c, analyticOrderAt (fC k t c) s ≠ ⊤ := fun c => by
    obtain ⟨z, hz⟩ := exists_fC_ne_zero k t c
    exact analyticOrderAt_ne_top_of_ne_zero (differentiable_fC k t c) hz s
  rw [ord_prod _ _ hf hn, ord_prod _ _ hf hn] at h
  exact_mod_cast h

lemma analyticOrder_complex_ne_zero_iff (k : ℤ) (t : ℝ) (c : ℤ × ℂ) (s : ℂ) :
    analyticOrderNatAt (fC k t c) s ≠ 0 ↔ ∃ n : ℕ, s + (c.2 + t * I) + ((c.1 + k).natAbs : ℂ) / 2 = -(n : ℂ) := by
  obtain ⟨z, hz⟩ := exists_fC_ne_zero k t c
  rw [ord_iff (differentiable_fC k t c) hz, fC, gammaC_zero]

theorem complex_eq_of_analyticOrder_eq (P Q : ArtinGalois.Par.ComplexParameter₅) (hP : ArtinGalois.Par.SmallC P) (hQ : ArtinGalois.Par.SmallC Q)
    (h : ∀ (k : ℤ) (t : ℝ) (s : ℂ), analyticOrderAt (ArtinGalois.Par.invLFactorComplex (ArtinGalois.Par.tensorComplex P {(k, t * I)})) s =
      analyticOrderAt (ArtinGalois.Par.invLFactorComplex (ArtinGalois.Par.tensorComplex Q {(k, t * I)})) s) : P = Q := by
  refine det P Q (fun c => (c.1, -star c.2)) (fun c => c.2.re)
    (Function.Involutive.injective fun a => by simp) hP.2 hQ.2 fun c hc => ?_
  have small : ∀ x ∈ P + Q, |x.2.re| < 1 / 2 := fun x hx => by
    rcases Multiset.mem_add.1 hx with hx | hx
    exacts [hP.1 x hx, hQ.1 x hx]
  by_cases hpos : 0 < c.2.re
  · left
    simp
    linarith
  right
  refine ⟨fun x => analyticOrderNatAt (fC (-c.1) (-c.2.im) x) (-(c.2.re : ℂ)), sum_analyticOrder_complex_eq (h _ _ _), ?_, fun x hx hx0 => ?_⟩
  · rw [analyticOrder_complex_ne_zero_iff]
    exact ⟨0, by apply Complex.ext <;> simp⟩
  · obtain ⟨n, hn⟩ := (analyticOrder_complex_ne_zero_iff _ _ _ _).1 hx0
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp only [add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      div_ofNat_re, div_ofNat_im, natCast_re, natCast_im] at hre him
    have hx' := abs_lt.1 (small x hx)
    have hc' := abs_lt.1 (small c hc)
    have hk : (x.1 + -c.1).natAbs = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ ((x.1 + -c.1).natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [hk, Nat.cast_zero] at hre
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      linarith
    subst hn0
    left
    refine Prod.ext (by omega) (Complex.ext ?_ ?_)
    · simp at hre; linarith
    · linarith

def tw (e : Bool) (t : ℝ) : SymmetricPowerDeduction.RI → SymmetricPowerDeduction.RI :=
  Sum.map (fun a => (xor a.1 e, a.2 + t)) (fun a => (a.1, a.2 + t))

def fR (e : Bool) (t : ℝ) (c : SymmetricPowerDeduction.RI × ℝ) (s : ℂ) : ℂ := SymmetricPowerDeduction.RI.RealWeilLFactorInv (tw e t c.1) (s + c.2)

lemma fR_diff (e : Bool) (t : ℝ) (c : SymmetricPowerDeduction.RI × ℝ) : Differentiable ℂ (fR e t c) := by
  obtain ⟨b | b, x⟩ := c
  · exact differentiable_Gammaℝ_inv.comp (((differentiable_id.add_const _).add_const _).add_const _)
  · exact differentiable_Gammaℂ_inv.comp (((differentiable_id.add_const _).add_const _).add_const _)

lemma fR_ne (e : Bool) (t : ℝ) (c : SymmetricPowerDeduction.RI × ℝ) : ∃ z, fR e t c z ≠ 0 := by
  obtain ⟨b | b, x⟩ := c
  · refine ⟨1 - x - (b.2 + t : ℝ) * I - (xor b.1 e).toNat, ?_⟩
    simp only [fR, tw, Sum.map_inl, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
    ring_nf
    simp [Gammaℝ_one]
  · refine ⟨1 - x - (b.2 + t : ℝ) * I - ((b.1 : ℕ) : ℂ) / 2, ?_⟩
    simp only [fR, tw, Sum.map_inr, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
    ring_nf
    simp [Gammaℂ_one, Real.pi_ne_zero]

lemma invLFactorReal_tw (P : ArtinGalois.Par.RealParameter₄) (e : Bool) (t : ℝ) :
    ArtinGalois.Par.invLFactorReal (ArtinGalois.Par.tensorReal P {(.inl (e, t), 0)}) = fun s => (P.map fun c => fR e t c s).prod := by
  have h1 : ArtinGalois.Par.tensorReal P {(.inl (e, t), 0)} = P.map fun c => (tw e t c.1, c.2) := by
    rw [← Multiset.bind_singleton]
    unfold ArtinGalois.Par.tensorReal SymmetricPowerDeduction.Loc.tenP
    refine Multiset.bind_congr fun c _ => ?_
    obtain ⟨b | b, x⟩ := c <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, tw]
  funext s
  rw [h1]
  simp only [ArtinGalois.Par.invLFactorReal, SymmetricPowerDeduction.Loc.ParameterLFactorInv]
  exact congrArg Multiset.prod (Multiset.map_map _ _ _)

lemma sum_analyticOrder_real_eq {P Q : ArtinGalois.Par.RealParameter₄} {e : Bool} {t : ℝ} {s : ℂ}
    (h : analyticOrderAt (ArtinGalois.Par.invLFactorReal (ArtinGalois.Par.tensorReal P {(.inl (e, t), 0)})) s =
      analyticOrderAt (ArtinGalois.Par.invLFactorReal (ArtinGalois.Par.tensorReal Q {(.inl (e, t), 0)})) s) :
    (P.map fun c => analyticOrderNatAt (fR e t c) s).sum = (Q.map fun c => analyticOrderNatAt (fR e t c) s).sum := by
  rw [invLFactorReal_tw, invLFactorReal_tw] at h
  have hf : ∀ c, AnalyticAt ℂ (fR e t c) s := fun c => (fR_diff e t c).analyticAt s
  have hn : ∀ c, analyticOrderAt (fR e t c) s ≠ ⊤ := fun c => by
    obtain ⟨z, hz⟩ := fR_ne e t c
    exact analyticOrderAt_ne_top_of_ne_zero (fR_diff e t c) hz s
  rw [ord_prod _ _ hf hn, ord_prod _ _ hf hn] at h
  exact_mod_cast h

lemma fR_zero (e : Bool) (t : ℝ) (c : SymmetricPowerDeduction.RI × ℝ) (s : ℂ) :
    analyticOrderNatAt (fR e t c) s ≠ 0 ↔ Sum.elim
      (fun b : Bool × ℝ => ∃ n : ℕ, s + c.2 + (b.2 + t : ℝ) * I + (xor b.1 e).toNat = -(2 * (n : ℂ)))
      (fun b : ℕ+ × ℝ => ∃ n : ℕ, s + c.2 + (b.2 + t : ℝ) * I + ((b.1 : ℕ) : ℂ) / 2 = -(n : ℂ)) c.1 := by
  obtain ⟨z, hz⟩ := fR_ne e t c
  rw [ord_iff (fR_diff e t c) hz]
  obtain ⟨b | b, x⟩ := c
  · exact gammaR_zero
  · exact gammaC_zero

def vR (c : SymmetricPowerDeduction.RI × ℝ) : ℝ := Sum.elim (fun _ => c.2 - 10) (fun b => c.2 + ((b.1 : ℕ) : ℝ) / 2) c.1

theorem real_eq_of_analyticOrder_eq (P Q : ArtinGalois.Par.RealParameter₄) (hP : ArtinGalois.Par.SmallR P) (hQ : ArtinGalois.Par.SmallR Q)
    (h : ∀ (e : Bool) (t : ℝ) (s : ℂ), analyticOrderAt (ArtinGalois.Par.invLFactorReal (ArtinGalois.Par.tensorReal P {(.inl (e, t), 0)})) s =
      analyticOrderAt (ArtinGalois.Par.invLFactorReal (ArtinGalois.Par.tensorReal Q {(.inl (e, t), 0)})) s) : P = Q := by
  refine det P Q (fun c => (c.1, -c.2)) vR ?_ hP.2 hQ.2 fun c hc => ?_
  · intro a b hab
    simpa [Prod.ext_iff] using hab
  have small : ∀ x ∈ P + Q, |x.2| < 1 / 2 := fun x hx => by
    rcases Multiset.mem_add.1 hx with hx | hx
    exacts [hP.1 x hx, hQ.1 x hx]
  obtain ⟨l, r⟩ := c
  by_cases hpos : 0 < r
  · left
    rcases l with b | b <;> simp only [vR, Sum.elim_inl, Sum.elim_inr] <;> linarith
  right
  have hc' := abs_lt.1 (small _ hc)
  rcases l with ⟨b, u⟩ | ⟨k, u⟩
  · refine ⟨fun x => analyticOrderNatAt (fR b (-u) x) (-(r : ℂ)), sum_analyticOrder_real_eq (h _ _ _), ?_, fun x hx hx0 => ?_⟩
    · rw [fR_zero]
      exact ⟨0, by simp⟩
    obtain ⟨l', r'⟩ := x
    have hx' := abs_lt.1 (small _ hx)
    have hz := (fR_zero _ _ _ _).1 hx0
    left
    rcases l' with ⟨b', u'⟩ | ⟨k', u'⟩ <;> obtain ⟨n, hn⟩ := hz <;>
      have hre := congrArg Complex.re hn <;> have him := congrArg Complex.im hn <;>
      simp at hre him
    · have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hu : u' = u := by linarith
      subst hu
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
        have h3 : (0 : ℝ) ≤ ((xor b' b).toNat : ℝ) := Nat.cast_nonneg _
        linarith
      subst hn0
      cases b <;> cases b' <;> simp at hre ⊢ <;> linarith
    · have h1 : (1 : ℝ) ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast k'.2
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · refine ⟨fun x => analyticOrderNatAt (fR false (-u) x) (-((r + ((k : ℕ) : ℝ) / 2 : ℝ) : ℂ)), sum_analyticOrder_real_eq (h _ _ _), ?_,
      fun x hx hx0 => ?_⟩
    · rw [fR_zero]
      exact ⟨0, by push_cast; simp⟩
    obtain ⟨l', r'⟩ := x
    have hx' := abs_lt.1 (small _ hx)
    have hk1 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.2
    rcases l' with ⟨b', u'⟩ | ⟨k', u'⟩
    · right; left
      simp only [vR, Sum.elim_inl, Sum.elim_inr]
      linarith
    obtain ⟨n, hn⟩ := (fR_zero _ _ _ _).1 hx0
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp at hre him
    by_cases hn0 : n = 0
    swap
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
      right; left
      simp only [vR, Sum.elim_inr]
      linarith
    subst hn0
    simp at hre
    by_cases hp' : 0 < r'
    · right; right
      simp only [vR, Sum.elim_inr]
      linarith
    left
    have h3 : ((k' : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith
    have h4 : ((k : ℕ) : ℝ) < (k' : ℕ) + 1 := by linarith
    have h3' : (k' : ℕ) < (k : ℕ) + 1 := by exact_mod_cast h3
    have h4' : (k : ℕ) < (k' : ℕ) + 1 := by exact_mod_cast h4
    have hkk : k' = k := PNat.coe_injective (by omega)
    subst hkk
    have hu : u' = u := by linarith
    have hr : r' = r := by linarith
    rw [hu, hr]

end ArtinGaloisProofs.ArchimedeanGammaOrders

theorem ArtinGalois.E.polesDetermineSmallParameter_holds : ArtinGalois.E.PolesDetermineSmallParameter := ⟨ArtinGaloisProofs.ArchimedeanGammaOrders.real_eq_of_analyticOrder_eq, ArtinGaloisProofs.ArchimedeanGammaOrders.complex_eq_of_analyticOrder_eq⟩
