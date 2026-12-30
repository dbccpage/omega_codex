import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MvPowerSeries
namespace ArtinAllFieldsProofs.YThin1
variable {σ : Type} {V : Type} [CommRing V]

abbrev Ser (σ V : Type) : Type := MvPowerSeries (Option σ) V

def Good (g : σ → Ser σ V) : Prop := ∀ q, constantCoeff (g q) = 0
def ext' (g : σ → Ser σ V) (o : Option σ) : Ser σ V := o.elim (X none) g
def sb (g : σ → Ser σ V) (H : Ser σ V) : Ser σ V := subst (ext' g) H
def ShiftedVariables : σ → Ser σ V := fun q => X (some q)
def IsExtraVariableSeries (c : Ser σ V) : Prop := constantCoeff c = 0 ∧ ∀ g, Good g → sb g c = c

theorem good_shiftedVariables : Good (ShiftedVariables : σ → Ser σ V) := fun _ => constantCoeff_X _

variable [Finite σ]
set_option linter.unusedSectionVars false
theorem Good.hasSubst {g : σ → Ser σ V} (h : Good g) : HasSubst (ext' g) :=
  hasSubst_of_constantCoeff_zero fun o => match o with
    | none => constantCoeff_X _
    | some q => h q

def substitutionHom {g : σ → Ser σ V} (h : Good g) : Ser σ V →ₐ[V] Ser σ V := substAlgHom h.hasSubst
theorem substitutionHom_apply {g : σ → Ser σ V} (h : Good g) (H : Ser σ V) : substitutionHom h H = sb g H := substAlgHom_apply _ _
theorem seriesSubst_X {g : σ → Ser σ V} (h : Good g) (q : σ) : sb g (X (some q)) = g q := subst_X h.hasSubst _
theorem substitution_Xs_apply {g : σ → Ser σ V} (h : Good g) (q : σ) : sb g (ShiftedVariables q) = g q := subst_X h.hasSubst _
theorem substitution_X_none {g : σ → Ser σ V} (h : Good g) : sb g (X none) = X none := subst_X h.hasSubst _
theorem seriesSubst_zero {g : σ → Ser σ V} (h : Good g) : sb g 0 = 0 := by rw [← substitutionHom_apply h, map_zero]
theorem seriesSubst_mul {g : σ → Ser σ V} (h : Good g) (a b : Ser σ V) : sb g (a * b) = sb g a * sb g b := subst_mul h.hasSubst a b
theorem seriesSubst_sub {g : σ → Ser σ V} (h : Good g) (a b : Ser σ V) : sb g (a - b) = sb g a - sb g b := subst_sub h.hasSubst a b
theorem seriesSubst_add {g : σ → Ser σ V} (h : Good g) (a b : Ser σ V) : sb g (a + b) = sb g a + sb g b := subst_add h.hasSubst a b
theorem substitution_id (H : Ser σ V) : sb ShiftedVariables H = H := by
  have : ext' (ShiftedVariables : σ → Ser σ V) = X := funext fun o => match o with
    | none => rfl
    | some _ => rfl
  rw [sb, this, subst_self, id]
theorem sb_comp₂ {g h : σ → Ser σ V} (hg : Good g) (hh : Good h) (H : Ser σ V) :
    sb h (sb g H) = sb (fun q => sb h (g q)) H := by
  unfold sb
  rw [subst_comp_subst_apply hg.hasSubst hh.hasSubst]
  exact congrArg (fun a => subst a H) (funext fun o => match o with
    | none => subst_X hh.hasSubst _
    | some _ => rfl)
theorem constantCoeff_sb_eq_zero {g : σ → Ser σ V} (h : Good g) {H : Ser σ V} (hH : constantCoeff H = 0) :
    constantCoeff (sb g H) = 0 :=
  constantCoeff_subst_eq_zero h.hasSubst (fun o => match o with
    | none => constantCoeff_X _
    | some q => h q) hH

theorem isExtraVariableSeries_zero : IsExtraVariableSeries (0 : Ser σ V) := ⟨map_zero _, fun _ h => seriesSubst_zero h⟩
theorem IsExtraVariableSeries.good_update [DecidableEq σ] {c : Ser σ V} (h : IsExtraVariableSeries c) (q : σ) : Good (Function.update ShiftedVariables q c) := fun x => by
  by_cases e : x = q
  · subst e; rw [Function.update_self]; exact h.1
  · rw [Function.update_of_ne e]; exact constantCoeff_X _

theorem X_dvd_of_sb_update_eq_zero [DecidableEq σ] {q : σ} {H : Ser σ V} (h : sb (Function.update ShiftedVariables q 0) H = 0) : X (some q) ∣ H := by
  rw [X_dvd_iff]
  intro m hm
  have e : ext' (Function.update (ShiftedVariables : σ → Ser σ V) q 0) = (fun o => if o = some q then (0:V) else 1) • X := by
    funext o
    match o with
    | none => simp [ext', Pi.smul_apply']
    | some x =>
      by_cases e : x = q
      · subst e; simp [ext']
      · simp [ext', ShiftedVariables, e]
  rw [sb, e, ← rescale_eq_subst] at h
  have := congrArg (coeff m) h
  rw [coeff_rescale, map_zero] at this
  rw [Finsupp.prod, Finset.prod_eq_one fun o ho => ?_, one_mul] at this
  · exact this
  · rw [if_neg fun (e : o = some q) => Finsupp.mem_support_iff.1 ho (e ▸ hm), one_pow]

variable [IsDomain V]

theorem eq_zero_of_roots [DecidableEq σ] (q : σ) (S : Set (Ser σ V)) (hS : S.Infinite) (hK : ∀ c ∈ S, IsExtraVariableSeries c) (H : Ser σ V)
    (h : ∀ c ∈ S, sb (Function.update ShiftedVariables q c) H = 0) : H = 0 := by
  suffices key : ∀ (N : ℕ) (S : Set (Ser σ V)) (H : Ser σ V), S.Infinite → (∀ c ∈ S, IsExtraVariableSeries c) →
      (∀ c ∈ S, sb (Function.update ShiftedVariables q c) H = 0) → (N : ℕ∞) ≤ H.order by
    rw [← order_eq_top_iff]
    exact ENat.eq_top_iff_forall_ge.2 fun N => key N S H hS hK h
  clear! S H
  intro N
  induction N with
  | zero => exact fun _ _ _ _ _ => zero_le
  | succ N ih =>
    intro S H hS hK h
    obtain ⟨c, hc⟩ := hS.nonempty
    have kc := hK c hc
    let gp : σ → Ser σ V := Function.update ShiftedVariables q (X (some q) + c)
    let gm : σ → Ser σ V := Function.update ShiftedVariables q (X (some q) - c)
    have hgp : Good gp := fun x => by
      by_cases e : x = q
      · subst e; simp [gp, kc.1]
      · simp [gp, e, ShiftedVariables]
    have hgm : Good gm := fun x => by
      by_cases e : x = q
      · subst e; simp [gm, kc.1]
      · simp [gm, e, ShiftedVariables]
    have h0 := (isExtraVariableSeries_zero (σ := σ) (V := V)).good_update q
    obtain ⟨K, e⟩ : X (some q) ∣ sb gp H := by
      refine X_dvd_of_sb_update_eq_zero ?_
      rw [sb_comp₂ hgp h0]
      refine Eq.trans ?_ (h c hc)
      congr 1
      funext x
      by_cases e : x = q
      · subst e; simp [gp, seriesSubst_add h0, seriesSubst_X h0, kc.2 _ h0]
      · simp [gp, e, substitution_Xs_apply h0]
    have eH : H = (X (some q) - c) * sb gm K := by
      have : sb gm (sb gp H) = H := by
        rw [sb_comp₂ hgp hgm]
        conv_rhs => rw [← substitution_id H]
        congr 1
        funext x
        by_cases e : x = q
        · subst e; simp [gp, gm, seriesSubst_add hgm, seriesSubst_X hgm, kc.2 _ hgm, ShiftedVariables]
        · simp [gp, gm, e, substitution_Xs_apply hgm]
      rw [← this, e, seriesSubst_mul hgm, seriesSubst_X hgm]
      simp [gm]
    have h1 : (1 : ℕ∞) ≤ (X (some q) - c : Ser σ V).order :=
      one_le_order_iff_constCoeff_eq_zero.2 (by simp [kc.1])
    have h2 := ih (S \ {c}) (sb gm K) (hS.sdiff (Set.finite_singleton c)) (fun x hx => hK x hx.1) fun x hx => by
      have hx0 := (hK x hx.1).good_update q
      have := h x hx.1
      rw [eH, seriesSubst_mul hx0, seriesSubst_sub hx0, seriesSubst_X hx0, Function.update_self, kc.2 _ hx0, mul_eq_zero] at this
      exact this.resolve_left (sub_ne_zero.2 hx.2)
    rw [eH, Nat.cast_succ, add_comm]
    exact (add_le_add h1 h2).trans (le_order_mul)

theorem eq_zero_of_prod [DecidableEq σ] (Q : Finset σ) (S : σ → Set (Ser σ V))
    (hS : ∀ q ∈ Q, (S q).Infinite ∧ ∀ c ∈ S q, IsExtraVariableSeries c) (H : Ser σ V)
    (h : ∀ c : σ → Ser σ V, (∀ q ∈ Q, c q ∈ S q) → sb (fun q => if q ∈ Q then c q else ShiftedVariables q) H = 0) : H = 0 := by
  induction Q using Finset.induction_on generalizing H with
  | empty => simpa [substitution_id] using h (fun _ => 0) (by simp)
  | insert j Q hj ih =>
    refine eq_zero_of_roots j _ (hS j (Finset.mem_insert_self _ _)).1 (hS j (Finset.mem_insert_self _ _)).2 H fun s hs => ?_
    have ks := (hS j (Finset.mem_insert_self _ _)).2 s hs
    refine ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) _ fun c hc => ?_
    have hg : Good fun q => if q ∈ Q then c q else ShiftedVariables q := fun q => by
      dsimp only
      split_ifs with e
      · exact ((hS q (Finset.mem_insert_of_mem e)).2 _ (hc q e)).1
      · exact good_shiftedVariables q
    rw [sb_comp₂ (ks.good_update j) hg]
    refine Eq.trans ?_ (h (Function.update c j s) fun q hq => ?_)
    · congr 1
      funext q
      by_cases e : q = j
      · subst e; simp [ks.2 _ hg]
      · simp [e, substitution_Xs_apply hg]
    · by_cases e : q = j
      · subst e; simpa using hs
      · simpa [e] using hc q (Finset.mem_of_mem_insert_of_ne hq e)

theorem dense (P : σ → Prop) [DecidablePred P] (η : σ → Ser σ V) (hη : ∀ q, IsExtraVariableSeries (η q))
    {W : Type} (val : W → (σ → Ser σ V) → σ → Ser σ V)
    (hval : ∀ w y, Good y → Good (val w y))
    (hnat : ∀ w (φ : Ser σ V →+* Ser σ V) y q, φ (val w y q) = val w (fun x => φ (y x)) q)
    (hdep : ∀ w y y' q, (∀ x, ¬ P x → y x = y' x) → val w y q = val w y' q)
    (S : σ → Set (Ser σ V)) (hS : ∀ q, P q → (S q).Infinite ∧ ∀ c ∈ S q, IsExtraVariableSeries c)
    (hit : ∀ c : σ → Ser σ V, (∀ q, P q → c q ∈ S q) → ∃ w, ∀ q, P q → val w η q = c q)
    (a : MvPowerSeries σ V)
    (h : ∀ w, subst (fun q => if P q then val w (fun x => η x + ShiftedVariables x) q else η q + ShiftedVariables q) a = 0) : a = 0 := by
  classical
  have := Fintype.ofFinite σ
  let y : Finset σ → σ → Ser σ V := fun Z x => η x + if x ∈ Z then ShiftedVariables x else 0
  let g : Finset σ → W → σ → Ser σ V := fun Z w q => if P q then val w (y Z) q else ShiftedVariables q
  have hy : ∀ Z, Good (y Z) := fun Z x => by simp only [y]; split_ifs <;> simp [(hη x).1, ShiftedVariables]
  have hg : ∀ Z w, Good (g Z w) := fun Z w q => by
    simp only [g]; split_ifs
    · exact hval w _ (hy Z) q
    · exact good_shiftedVariables q
  have free : ∀ Z : Finset σ, (∀ x ∈ Z, ¬ P x) → ∀ H, (∀ w, sb (g Z w) H = 0) → H = 0 := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      intro _ H hH
      refine eq_zero_of_prod (Finset.univ.filter P) S (fun q hq => hS q (Finset.mem_filter.1 hq).2) H fun c hc => ?_
      obtain ⟨w, hw⟩ := hit c fun q hq => hc q (by simp [hq])
      refine Eq.trans ?_ (hH w)
      congr 1
      funext q
      by_cases e : P q
      · simp [g, y, e, ← hw q e]
      · simp [g, e]
    | insert j Z hj ih =>
      intro hZ H hH
      have hjP := hZ j (Finset.mem_insert_self _ _)
      have h0 := (isExtraVariableSeries_zero (σ := σ) (V := V)).good_update j
      have step : ∀ H, (∀ w, sb (g (insert j Z) w) H = 0) → X (some j) ∣ H := fun H hH => X_dvd_of_sb_update_eq_zero <|
        ih (fun x hx => hZ x (Finset.mem_insert_of_mem hx)) _ fun w => by
          rw [sb_comp₂ h0 (hg Z w)]
          have := congrArg (sb (Function.update ShiftedVariables j 0)) (hH w)
          rw [seriesSubst_zero h0, sb_comp₂ (hg _ w) h0] at this
          refine Eq.trans ?_ this
          congr 1
          funext q
          by_cases e : q = j
          · subst e; rw [Function.update_self, seriesSubst_zero (hg Z w)]; simp [g, hjP, substitution_Xs_apply h0]
          · by_cases eP : P q
            · rw [Function.update_of_ne e, substitution_Xs_apply (hg Z w)]
              simp only [g, if_pos eP]
              rw [← substitutionHom_apply h0]
              refine Eq.trans ?_ (hnat w (substitutionHom h0).toRingHom _ q).symm
              refine congrArg (fun yy => val w yy q) (funext fun x => ?_)
              simp only [y, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, substitutionHom_apply]
              rw [(hη x).2 _ h0]
              by_cases ex : x = j
              · subst ex; simp [hj, substitution_Xs_apply h0]
              · by_cases exZ : x ∈ Z <;> simp [ex, exZ, substitution_Xs_apply h0, seriesSubst_zero h0]
            · rw [Function.update_of_ne e, substitution_Xs_apply (hg Z w)]; simp [g, e, eP, substitution_Xs_apply h0]
      suffices key : ∀ (N : ℕ) (H : Ser σ V), (∀ w, sb (g (insert j Z) w) H = 0) → (N : ℕ∞) ≤ H.order by
        rw [← order_eq_top_iff]
        exact ENat.eq_top_iff_forall_ge.2 fun N => key N H hH
      intro N
      induction N with
      | zero => exact fun _ _ => zero_le
      | succ N ihN =>
        intro H hH
        obtain ⟨K, rfl⟩ := step H hH
        have hK := ihN K fun w => by
          have := hH w
          rw [seriesSubst_mul (hg _ w), seriesSubst_X (hg _ w), mul_eq_zero] at this
          refine this.resolve_left ?_
          simp only [g, if_neg hjP, ShiftedVariables]
          intro e
          have := congrArg (coeff (Finsupp.single (some j) 1)) e
          simp [coeff_X] at this
        rw [Nat.cast_succ, add_comm]
        exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _)) hK).trans (le_order_mul)
  let e : σ → Ser σ V := fun q => if P q then ShiftedVariables q else η q + ShiftedVariables q
  have he : ∀ q, constantCoeff (e q) = 0 := fun q => by simp only [e]; split_ifs <;> simp [(hη q).1, ShiftedVariables]
  have hsub := hasSubst_of_constantCoeff_zero he
  have z : subst e a = 0 := by
    refine free (Finset.univ.filter fun x => ¬ P x) (by simp) _ fun w => ?_
    refine Eq.trans ?_ (h w)
    unfold sb
    rw [subst_comp_subst_apply hsub (hg _ w).hasSubst]
    refine congrArg (fun b => subst b a) (funext fun q => ?_)
    change sb (g _ w) (e q) = _
    by_cases eP : P q
    · simp only [e, if_pos eP, substitution_Xs_apply (hg _ w)]
      simp only [g, if_pos eP]
      exact hdep w _ _ q fun x hx => by simp [y, hx]
    · simp only [e, if_neg eP, seriesSubst_add (hg _ w), (hη q).2 _ (hg _ w), substitution_Xs_apply (hg _ w)]
      simp [g, eP]
  let r : Option σ → MvPowerSeries σ V := fun o => o.elim 0 X
  have hr : ∀ o, constantCoeff (r o) = 0 := fun o => by cases o <;> simp [r]
  have hr' := hasSubst_of_constantCoeff_zero hr
  have h0 : ∀ x, subst r (η x) = 0 := fun x => by
    have h1 : Good (fun _ : σ => (0 : Ser σ V)) := fun _ => map_zero _
    rw [← (hη x).2 _ h1, sb, subst_comp_subst_apply h1.hasSubst hr']
    have : (fun o => subst r (ext' (fun _ : σ => (0 : Ser σ V)) o)) = (0 : Option σ → MvPowerSeries σ V) := by
      funext o
      cases o
      · exact (subst_X hr' _).trans rfl
      · show subst r 0 = 0
        rw [← substAlgHom_apply hr', map_zero]
    rw [this, subst_zero_of_constantCoeff_zero (hη x).1]
  have := congrArg (subst r) z
  rw [subst_comp_subst_apply hsub hr', ← substAlgHom_apply hr' 0, map_zero] at this
  refine Eq.trans ?_ this
  have hid : (fun q => subst r (e q)) = X := funext fun q => by
    by_cases eP : P q
    · simp only [e, if_pos eP, ShiftedVariables, subst_X hr']; rfl
    · simp only [e, if_neg eP, subst_add hr', h0, zero_add, ShiftedVariables, subst_X hr']; rfl
  rw [hid, subst_self, id]

end ArtinAllFieldsProofs.YThin1
