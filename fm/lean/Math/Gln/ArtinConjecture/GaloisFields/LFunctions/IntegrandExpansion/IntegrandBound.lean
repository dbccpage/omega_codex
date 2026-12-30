import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.PermutationInvariance
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {legs : List (B.P → ℂ)} {a₀ : B.P → ℂ} {L M₀ : ℝ}
  {Y : Type} {V : Set Y} {P : (Y → ℂ) → Prop} {L' : List (ParametricGroupFunctions B Y)}

theorem in_inl {π : B.Form} {s : ℂ} {x : ℝ} (h : W.Pool c i π) (hs : |s.re| ≤ x) : FactorConvergenceClaims.MembersInStrip W c i x (Sum.inl π, s) := by
  simp [FactorConvergenceClaims.MembersInStrip, kindPointMembers, h, hs]

theorem pfG_inl (γ : ℂ) (π π' : B.Form) (s s' : ℂ) :
    pfG W γ (Sum.inl π, s) (Sum.inl π', s') = W.pf γ (π, s) (π', s') := by
  simp [pfG, kindPointMembers]

def entries (L' : List (ParametricGroupFunctions B Y)) : List ((Y → ℂ) × B.Form × (Y → ℂ)) := L'.flatMap fun g => g.2.map fun a => (g.1, a)

theorem flat_map_evg (L' : List (ParametricGroupFunctions B Y)) (y : Y) :
    flat (L'.map (evalParametricGroup y)) = (entries L').map fun e => (e.1 y, (e.2.1, e.2.2 y)) := by
  induction L' with
  | nil => simp [flat, entries]
  | cons g L' ih =>
    simp only [flat, entries, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    simp [evalParametricGroup, ev, Function.comp_def]

theorem rkG_map_evg (L' : List (ParametricGroupFunctions B Y)) (y : Y) :
    rkG (L'.map (evalParametricGroup y)) = ((entries L').map fun e => B.rank e.2.1).sum := by
  induction L' with
  | nil => simp [rkG, entries]
  | cons g L' ih =>
    simp only [rkG, entries, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    simp [evalParametricGroup, ev, rkL, Function.comp_def]

theorem entries_mem (hG : IsAdmissibleGroupList W c i P V L') {e : (Y → ℂ) × B.Form × (Y → ℂ)} (he : e ∈ entries L') :
    P e.1 ∧ P e.2.2 ∧ W.Pool c i e.2.1 ∧
      ∀ y ∈ V, 0 ≤ (e.1 y).re ∧ W.ι i / 2 < (e.2.2 y).re ∧ (e.2.2 y).re < 2 * W.ι i := by
  obtain ⟨g, hg, hge⟩ := List.mem_flatMap.1 he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hge
  obtain ⟨h1, h2, h3⟩ := hG.1 g hg
  obtain ⟨hp, hs, hr⟩ := h3 a ha
  exact ⟨h1, hs, hp, fun y hy => ⟨h2 y hy, hr y hy⟩⟩

theorem entries_len (X : Ctx W c i legs a₀ L M₀) (hG : IsAdmissibleGroupList W c i P V L') :
    (entries L').length ≤ ((entries L').map fun e => B.rank e.2.1).sum := by
  have h := List.length_le_sum_of_one_le ((entries L').map fun e => B.rank e.2.1) fun n hn => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
    exact X.rank _ (entries_mem hG he).2.2.1
  simpa using h

section
variable (X : Ctx W c i legs a₀ L M₀) (hR : Reg W c i V P)
include X hR

theorem P_chg {fα fs : Y → ℂ} (hα : P fα) (hs : P fs) (π : B.Form) (p : B.P) :
    P fun y => sh (W.chg (π, fs y)) (fα y) p := by
  refine hR.comp (fun v => sh (W.chg (π, v.2.1)) v.1 p) Set.univ ?_ fα fs fs hα hs hs fun _ _ => trivial
  refine Differentiable.differentiableOn ?_
  have hp : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (X.nm0 p).1
  simp only [sh, TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, Pi.sub_apply]
  fun_prop (disch := first | exact Or.inl hp | exact hp | assumption)

theorem pred_pr_shift_chg {a : B.P → ℂ} (ha : a ∈ a₀ :: legs) {fα fs : Y → ℂ} (hα : P fα) (hs : P fs) (π : B.Form) :
    P fun y => pr a (sh (W.chg (π, fs y)) (fα y)) := by
  simp only [pr_eq_sum_toFinset_support (X.fin a ha)]
  exact pred_finset_sum_of_reg hR _ _ fun p _ => hR.mul _ _ (hR.const (a p)) (P_chg X hR hα hs π _)

theorem pairFactor_regular_and_bounded {fα fβ fs ft : Y → ℂ} (hα : P fα) (hβ : P fβ) (hs : P fs) (ht : P ft) {π π' : B.Form}
    (hπ : W.Pool c i π) (hπ' : W.Pool c i π')
    (hy : ∀ y ∈ V, W.ι i / 2 < (fs y).re ∧ (fs y).re < 2 * W.ι i ∧ W.ι i / 2 < (ft y).re ∧ (ft y).re < 2 * W.ι i ∧
      4 * W.ι i ≤ (fα y).re + (fβ y).re)
    (hsm : (∀ y ∈ V, (fs y).re < 5 / 4 * W.ι i) ∨ ∀ y ∈ V, (ft y).re < 5 / 4 * W.ι i) :
    (P fun y => W.pf (fα y + fβ y) (π, fs y) (π', ft y)) ∧ ∀ y ∈ V, ‖W.pf (fα y + fβ y) (π, fs y) (π', ft y)‖ ≤ L := by
  have := X.ι0
  simp only [← pfG_inl]
  refine ⟨hR.comp (fun v => pfG W v.1 (Sum.inl π, v.2.1) (Sum.inl π', v.2.2)) _ (X.pfD _ _) _ fs ft
    (hR.add _ _ hα hβ) hs ht fun y hyV => ?_, fun y hyV => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hy y hyV
    simp only [kindPointMembers, Set.mem_ofPred_eq, List.mem_singleton, forall_eq]
    refine ⟨hπ, hπ', ?_⟩
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), add_re]
    rcases hsm with h | h <;> linarith [h y hyV]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hy y hyV
    rcases hsm with h | h
    · refine X.pair _ _ _ (5 / 4 * W.ι i) (2 * W.ι i) (in_inl hπ ?_) (in_inl hπ' ?_) ?_
      · rw [abs_of_pos (by linarith)]; exact (h y hyV).le
      · rw [abs_of_pos (by linarith)]; exact h4.le
      · rw [add_re]; linarith
    · refine X.pair _ _ _ (2 * W.ι i) (5 / 4 * W.ι i) (in_inl hπ ?_) (in_inl hπ' ?_) ?_
      · rw [abs_of_pos (by linarith)]; exact h2.le
      · rw [abs_of_pos (by linarith)]; exact (h y hyV).le
      · rw [add_re]; linarith

theorem pred_cross_and_norm_le : ∀ {L' : List (ParametricGroupFunctions B Y)}, IsAdmissibleGroupList W c i P V L' →
    (P fun y => cross W (L'.map (evalParametricGroup y))) ∧
      ∀ y ∈ V, ‖cross W (L'.map (evalParametricGroup y))‖ ≤ L ^ ((entries L').length * (entries L').length) := by
  intro L' hG
  induction L' with
  | nil => exact ⟨by simpa [cross] using hR.const 1, fun y _ => by simp [cross, entries]⟩
  | cons g L' ih =>
    obtain ⟨hp, hb⟩ := ih ⟨fun x hx => hG.1 x (by simp [hx]), (List.pairwise_cons.1 hG.2).2⟩
    have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans X.L1
    have one : ∀ g' ∈ L', ∀ a ∈ g.2, ∀ a' ∈ g'.2,
        (P fun y => W.pf (g.1 y + g'.1 y) (a.1, a.2 y) (a'.1, a'.2 y)) ∧
          ∀ y ∈ V, ‖W.pf (g.1 y + g'.1 y) (a.1, a.2 y) (a'.1, a'.2 y)‖ ≤ L := by
      intro g' hg' a ha a' ha'
      obtain ⟨hα, _, hga⟩ := hG.1 g (by simp)
      obtain ⟨hβ, _, hga'⟩ := hG.1 g' (by simp [hg'])
      obtain ⟨hsm, h4⟩ := (List.pairwise_cons.1 hG.2).1 g' hg'
      obtain ⟨hπ, hs, hsy⟩ := hga a ha
      obtain ⟨hπ', ht, hty⟩ := hga' a' ha'
      exact pairFactor_regular_and_bounded X hR hα hβ hs ht hπ hπ'
        (fun y hy => ⟨(hsy y hy).1, (hsy y hy).2, (hty y hy).1, (hty y hy).2, h4 y hy⟩)
        (hsm.imp (fun h y hy => h a ha y hy) fun h y hy => h a' ha' y hy)
    simp only [List.map_cons, cross, evalParametricGroup, ev, List.map_map, Function.comp_def] at hp hb ⊢
    refine ⟨hR.mul _ _ (P_prod hR L' _ fun g' hg' => P_prod hR g.2 _ fun a ha => P_prod hR g'.2 _ fun a' ha' =>
      (one g' hg' a ha a' ha').1) hp, fun y hy => ?_⟩
    rw [norm_mul]
    refine (mul_le_mul (norm_prod_le_pow L' _ (fun g' => g.2.length * g'.2.length) (fun g' hg' => ?_) hL0) (hb y hy)
      (norm_nonneg _) (by positivity)).trans ?_
    · refine (norm_prod_le_pow g.2 _ (fun _ => g'.2.length) (fun a ha => ?_) hL0).trans (le_of_eq (by simp))
      refine (norm_prod_le_pow g'.2 _ (fun _ => 1) (fun a' ha' => ?_) hL0).trans (le_of_eq (by simp))
      simpa using (one g' hg' a ha a' ha').2 y hy
    · rw [← pow_add]
      refine pow_le_pow_right₀ X.L1 ?_
      have e : (L'.map fun g' => g.2.length * g'.2.length).sum = g.2.length * (entries L').length := by
        simp [entries, List.sum_map_mul_left, List.length_flatMap]
      have e' : (entries (g :: L')).length = g.2.length + (entries L').length := by simp [entries]
      rw [e, e']
      nlinarith

theorem pred_integrand_and_norm_le {la lo : List (B.P → ℂ)} (hla : ∀ a ∈ la, a ∈ legs) (hlo : ∀ a ∈ lo, a ∈ legs)
    {L' : List (ParametricGroupFunctions B Y)} (hG : IsAdmissibleGroupList W c i P V L') (hr : ((entries L').map fun e => B.rank e.2.1).sum ≤ c.R) :
    (P fun y => integrand W i a₀ la lo (L'.map (evalParametricGroup y))) ∧ ∀ y ∈ V, ‖integrand W i a₀ la lo (L'.map (evalParametricGroup y))‖ ≤
      L ^ (c.R * c.R + c.R + 1) * (((c.R : ℝ) + 1) * L) ^ (la.length + lo.length) := by
  have hι := X.ι0
  have hL := X.L1
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hL
  have hm : (entries L').length ≤ c.R := (entries_len X hG).trans hr
  have hB1 : 1 ≤ ((c.R : ℝ) + 1) * L := by nlinarith [(Nat.cast_nonneg c.R : (0 : ℝ) ≤ c.R)]
  have hJ : ∀ y, TotalGroupData W (L'.map (evalParametricGroup y)) =
      ((entries L').map fun e => sh (W.chg (e.2.1, e.2.2 y)) (e.1 y)).sum := fun y => by
    rw [totalGroupData_flat, flat_map_evg]; simp [Function.comp_def]
  obtain ⟨hcp, hcb⟩ := pred_cross_and_norm_le X hR hG
  have hpr : ∀ a ∈ a₀ :: legs, ∀ e ∈ entries L',
      (P fun y => pr a (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y))) ∧
      ∀ y ∈ V, ‖pr a (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y))‖ ≤ L ∧
        ‖D a (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y))‖ ≤ L := by
    intro a ha e he
    obtain ⟨hα, hs, hπ, hy⟩ := entries_mem hG he
    refine ⟨pred_pr_shift_chg X hR ha hα hs _, fun y hyV => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hy y hyV
    have h := X.leg a ha (e.1 y) (Sum.inl e.2.1, e.2.2 y) (in_inl hπ (by rw [abs_of_pos (by linarith)]; exact h2.le)) h0
    rw [chG_inl (e.2.1, e.2.2 y)] at h
    refine ⟨h.1, le_of_eq_of_le ?_ h.2⟩
    simp only [src, chG_inl (e.2.1, e.2.2 y), D]
    congr 2
    refine tsum_congr fun p => ?_
    simp only [sh, (X.nm0 p).2]
    ring
  have hsum : ∀ a ∈ a₀ :: legs, ∀ y, pr a (TotalGroupData W (L'.map (evalParametricGroup y))) =
      ((entries L').map fun e => pr a (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y))).sum := fun a ha y => by
    rw [hJ, pr_list_sum₂ (X.fin a ha)]
  have hD : (P fun y => D a₀ (TotalGroupData W (L'.map (evalParametricGroup y)))) ∧ ∀ y ∈ V, ‖D a₀ (TotalGroupData W (L'.map (evalParametricGroup y)))‖ ≤ L ^ c.R := by
    have e : ∀ y, D a₀ (TotalGroupData W (L'.map (evalParametricGroup y))) =
        ((entries L').map fun e => D a₀ (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y))).prod := fun y => by
      rw [D, hsum a₀ (by simp), Complex.exp_list_sum]; simp [D, Function.comp_def]
    simp only [e]
    refine ⟨P_prod hR _ _ fun e he => ?_, fun y hy => ?_⟩
    · exact hR.comp (fun v => exp v.1) Set.univ (by fun_prop) _ _ _ (hpr a₀ (by simp) e he).1 (hR.const 0) (hR.const 0)
        fun _ _ => trivial
    · refine (norm_prod_le_pow _ _ (fun _ => 1) (fun e he => ?_) hL0).trans (pow_le_pow_right₀ hL (by simpa using hm))
      simpa using ((hpr a₀ (by simp) e he).2 y hy).2
  have hball : ∀ y ∈ V, ∀ p, ‖(a₀ + TotalGroupData W (L'.map (evalParametricGroup y))) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro y hy
    have e : TotalGroupData W (L'.map (evalParametricGroup y)) = ∑ k : Fin (entries L').length,
        sh (chG W (Sum.inl (entries L')[k].2.1, (entries L')[k].2.2 y)) ((entries L')[k].1 y) := by
      rw [hJ, ← Fin.sum_univ_fun_getElem]
      exact Finset.sum_congr rfl fun k _ => by rw [chG_inl ((entries L')[k].2.1, (entries L')[k].2.2 y)]; rfl
    rw [e]
    refine X.ball _ _ _ hm fun k => ?_
    obtain ⟨_, _, hπ, hy'⟩ := entries_mem hG (List.getElem_mem k.2)
    obtain ⟨h0, h1, h2⟩ := hy' y hy
    simp only [Fin.getElem_fin]
    exact ⟨in_inl hπ (by rw [abs_of_pos (by linarith)]; exact h2.le), h0⟩
  have hM : (P fun y => W.placewiseMean i 1 (a₀ + TotalGroupData W (L'.map (evalParametricGroup y)))) ∧
      ∀ y ∈ V, ‖W.placewiseMean i 1 (a₀ + TotalGroupData W (L'.map (evalParametricGroup y)))‖ ≤ L := by
    refine ⟨hR.mean _ M₀ (fun p => ?_) hball, fun y hy => X.meanB _ (hball y hy)⟩
    simp only [Pi.add_apply, hJ, Pi.list_sum_apply, List.map_map, Function.comp_def]
    exact hR.add _ _ (hR.const _) (P_sum hR _ _ fun e he =>
      P_chg X hR (entries_mem hG he).1 (entries_mem hG he).2.1 _ p)
  have hlo' : ∀ a ∈ lo, (P fun y => pr a (TotalGroupData W (L'.map (evalParametricGroup y)))) ∧
      ∀ y ∈ V, ‖pr a (TotalGroupData W (L'.map (evalParametricGroup y)))‖ ≤ ((c.R : ℝ) + 1) * L := by
    intro a ha
    have ha' : a ∈ a₀ :: legs := by simp [hlo a ha]
    simp only [hsum a ha']
    refine ⟨P_sum hR _ _ fun e he => (hpr a ha' e he).1, fun y hy => ?_⟩
    refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
    refine (List.sum_le_card_nsmul _ L fun x hx => ?_).trans ?_
    · simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact ((hpr a ha' e he).2 y hy).1
    · simp only [List.length_map, nsmul_eq_mul]
      have : ((entries L').length : ℝ) ≤ c.R := Nat.cast_le.2 hm
      nlinarith
  have hla' : ∀ x ∈ la.zip L'.tail, (P fun y => pr x.1 (W.J (evalParametricGroup y x.2).2)) ∧
      ∀ y ∈ V, ‖pr x.1 (W.J (evalParametricGroup y x.2).2)‖ ≤ ((c.R : ℝ) + 1) * L := by
    intro x hx
    obtain ⟨hxa, hxg⟩ := List.of_mem_zip hx
    have hxg' : x.2 ∈ L' := List.tail_subset _ hxg
    have ha' : x.1 ∈ a₀ :: legs := by simp [hla _ hxa]
    have e : ∀ y, pr x.1 (W.J (evalParametricGroup y x.2).2) = (x.2.2.map fun a => pr x.1 (sh (W.chg (a.1, a.2 y)) 0)).sum := fun y => by
      rw [TowerWithFamilies.J, pr_list_sum₂ (X.fin _ ha')]
      have sh0 : ∀ f : B.P → ℂ, sh f 0 = f := fun f => funext fun p => by simp [sh]
      simp [evalParametricGroup, ev, Function.comp_def, sh0]
    simp only [e]
    obtain ⟨_, _, hga⟩ := hG.1 _ hxg'
    refine ⟨P_sum hR _ _ fun a ha => pred_pr_shift_chg X hR ha' (hR.const 0) (hga a ha).2.1 _, fun y hy => ?_⟩
    refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
    refine (List.sum_le_card_nsmul _ L fun v hv => ?_).trans ?_
    · simp only [List.map_map, List.mem_map, Function.comp_apply] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      obtain ⟨hπ, _, hr'⟩ := hga a ha
      obtain ⟨h1, h2⟩ := hr' y hy
      have h := (X.leg x.1 ha' 0 (Sum.inl a.1, a.2 y)
        (in_inl hπ (by rw [abs_of_pos (by linarith)]; exact h2.le)) (by simp)).1
      rwa [chG_inl (a.1, a.2 y)] at h
    · simp only [List.length_map, nsmul_eq_mul]
      have h1 : x.2.2.length ≤ (entries L').length :=
        le_of_eq_of_le (List.length_map (fun a => (x.2.1, a))).symm
          (List.Sublist.length_le (List.sublist_flatten_of_mem (List.mem_map.2 ⟨x.2, hxg', rfl⟩)))
      have : (x.2.2.length : ℝ) ≤ c.R := Nat.cast_le.2 (h1.trans hm)
      nlinarith
  obtain ⟨o₀, hΓ, hint⟩ := X.point
  have ez : ∀ y, (la.zip (L'.map (evalParametricGroup y)).tail).map (fun x => pr x.1 (W.J x.2.2)) =
      (la.zip L'.tail).map fun x => pr x.1 (W.J (evalParametricGroup y x.2).2) := fun y => by
    rw [← List.map_tail, List.zip_map_right, List.map_map]; rfl
  simp only [integrand, hΓ, hint, List.map_const', List.prod_replicate, one_pow, mul_one, ez]
  refine ⟨hR.mul _ _ (hR.mul _ _ (hR.mul _ _ (hR.mul _ _ hcp hD.1) hM.1)
    (P_prod hR _ _ fun x hx => (hla' x hx).1)) (P_prod hR _ _ fun a ha => (hlo' a ha).1), fun y hy => ?_⟩
  simp only [norm_mul]
  have hz := norm_prod_le_pow (la.zip L'.tail) (fun x => pr x.1 (W.J (evalParametricGroup y x.2).2)) (fun _ => 1)
    (L := ((c.R : ℝ) + 1) * L) (fun x hx => by simpa using (hla' x hx).2 y hy) (by linarith)
  have ho := norm_prod_le_pow lo (fun a => pr a (TotalGroupData W (L'.map (evalParametricGroup y)))) (fun _ => 1)
    (L := ((c.R : ℝ) + 1) * L) (fun a ha => by simpa using (hlo' a ha).2 y hy) (by linarith)
  have h1 : ‖cross W (L'.map (evalParametricGroup y))‖ ≤ L ^ (c.R * c.R) :=
    (hcb y hy).trans (pow_le_pow_right₀ hL (Nat.mul_le_mul hm hm))
  have h2 := hD.2 y hy
  have h3 := hM.2 y hy
  have hzl : (List.map (fun _ => 1) (la.zip L'.tail)).sum ≤ la.length := by simp
  have hol : (List.map (fun _ => 1) lo).sum ≤ lo.length := by simp
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  rw [pow_add, pow_one, pow_add, pow_add]
  gcongr
  · exact hz.trans (pow_le_pow_right₀ hB1 hzl)
  · exact ho.trans (pow_le_pow_right₀ hB1 hol)

end

end ArtinGaloisProofs.GroupExpansionBounds
