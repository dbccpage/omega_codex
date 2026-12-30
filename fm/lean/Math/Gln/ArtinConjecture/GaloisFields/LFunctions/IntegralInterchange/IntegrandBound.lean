import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegralInterchange.ShiftedData
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.GroupExpansionBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {legs : List (B.P → ℂ)} {A₀ : B.P → ℂ}
  {L M₀ Λ Mb Cl : ℝ} {nmax : ℕ}

set_option maxHeartbeats 800000 in
theorem integrand_norm_bound (Dt : Dat W c i legs A₀ L M₀ Λ Mb Cl nmax) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hmb : ∀ (ℓ Cf : ℝ), 1 ≤ ℓ → 0 ≤ Cf → ∀ f ∈ W.LenK i ℓ, (∀ g, ‖f g‖ ≤ Cf) → ∀ Θ : B.P → ℂ,
      (∀ p, ‖Θ p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i f Θ‖ ≤ K₁ * Cf * ℓ)
    {la lo : List (B.P → ℂ)} (hla : ∀ a ∈ la, a ∈ legs) (hlo : ∀ a ∈ lo, a ∈ legs)
    {Y : Type} [TopologicalSpace Y] {V : Set Y} {u : Y → ℂ} (hu : ContinuousOn u V) (hu0 : ∀ y ∈ V, 0 ≤ (u y).re)
    {L' : List (ParametricGroupFunctions B Y)} (hG : IsAdmissibleGroupList W c i (fun f => ContinuousOn f V) V L') (hr : ∀ g ∈ L', g.2.length ≤ c.R)
    (hn : L'.length * c.R ≤ nmax) :
    ContinuousOn (fun y => integrandP W i (sh A₀ (u y)) (la.map (sh · (u y))) (lo.map (sh · (u y))) (L'.map (evalParametricGroup y))) V ∧
    ∀ y ∈ V, ‖integrandP W i (sh A₀ (u y)) (la.map (sh · (u y))) (lo.map (sh · (u y))) (L'.map (evalParametricGroup y))‖ ≤
      L ^ (nmax * nmax) * Real.exp (nmax * L) * (K₁ * Cl ^ lo.length * Λ ^ lo.length) * (c.R * L) ^ la.length := by
  have X := Dt.X
  have hR := reg_continuousOn (i := i) Dt.mean Dt.pb Dt.a3 V
  have hι := X.ι0
  have hL := X.L1
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hL
  have hnm : ∀ p : B.P, (nm p : ℂ) ≠ 0 := fun p => Nat.cast_ne_zero.2 (X.nm0 p).1
  have hb : ∀ p : B.P, nm (bar p) = nm p := fun p => (X.nm0 p).2
  have hm : (entries L').length ≤ nmax := (entries_le hr).trans hn
  have hR1 : (1 : ℝ) ≤ c.R := by
    have : 1 ≤ c.R := by unfold Consts.R; omega
    exact_mod_cast this
  have hJ : ∀ y, TotalGroupData W (L'.map (evalParametricGroup y)) =
      ((entries L').map fun e => sh (W.chg (e.2.1, e.2.2 y)) (e.1 y)).sum := fun y => by
    rw [totalGroupData_flat, flat_map_evg]; simp [Function.comp_def]
  have hJu : ∀ y, sh (TotalGroupData W (L'.map (evalParametricGroup y))) (u y) =
      ((entries L').map fun e => sh (W.chg (e.2.1, e.2.2 y)) (e.1 y + u y)).sum := fun y => by
    rw [hJ, sh_lsum]; simp only [sh_sh hnm]
  have hpr : ∀ a ∈ A₀ :: legs, ∀ e ∈ entries L',
      ContinuousOn (fun y => pr a (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y + u y))) V ∧
      ∀ y ∈ V, ‖pr a (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y + u y))‖ ≤ L := by
    intro a ha e he
    obtain ⟨hα, hs, hπ, hy⟩ := entries_mem hG he
    refine ⟨pred_pr_shift_chg X hR ha (hα.add hu) hs _, fun y hyV => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hy y hyV
    have h := X.leg a ha (e.1 y + u y) (Sum.inl e.2.1, e.2.2 y)
      (in_inl hπ (by rw [abs_of_pos (by linarith)]; exact h2.le)) (by rw [add_re]; linarith [hu0 y hyV])
    rw [chG_inl (e.2.1, e.2.2 y)] at h
    exact h.1
  have hsum : ∀ a ∈ A₀ :: legs, ∀ y, pr (sh a (u y)) (TotalGroupData W (L'.map (evalParametricGroup y))) =
      ((entries L').map fun e => pr a (sh (W.chg (e.2.1, e.2.2 y)) (e.1 y + u y))).sum := fun a ha y => by
    rw [pr_sh_left_eq_pr_sh_right hb, hJu, pr_list_sum₂ (X.fin a ha)]
  have hD : ContinuousOn (fun y => D (sh A₀ (u y)) (TotalGroupData W (L'.map (evalParametricGroup y)))) V ∧
      ∀ y ∈ V, ‖D (sh A₀ (u y)) (TotalGroupData W (L'.map (evalParametricGroup y)))‖ ≤ Real.exp (nmax * L) := by
    simp only [D, hsum A₀ (by simp)]
    refine ⟨(P_sum hR _ _ fun e he => (hpr A₀ (by simp) e he).1).cexp, fun y hy => ?_⟩
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
    refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
    refine (List.sum_le_card_nsmul _ L fun x hx => ?_).trans ?_
    · simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact (hpr A₀ (by simp) e he).2 y hy
    · simp only [List.length_map, nsmul_eq_mul]
      have : ((entries L').length : ℝ) ≤ nmax := Nat.cast_le.2 hm
      nlinarith
  set F : Y → W.K → ℂ := fun y g => (lo.map fun a => ∑' p, sh a (u y) p * W.x i p g).prod with hF
  set Θ : Y → B.P → ℂ := fun y => sh A₀ (u y) + TotalGroupData W (L'.map (evalParametricGroup y)) with hΘ
  have hRep : Rep W i V F (Λ ^ lo.length) :=
    rep_lo Dt.mul Dt.mono hnm hu lo fun a ha => ⟨X.fin a (by simp [hlo a ha]), Dt.legS a (hlo a ha)⟩
  have hball : ∀ y ∈ V, ∀ p, ‖Θ y p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro y hy p
    have e : TotalGroupData W (L'.map (evalParametricGroup y)) = ∑ k : Fin (entries L').length,
        sh (chG W (Sum.inl (entries L')[k].2.1, (entries L')[k].2.2 y)) ((entries L')[k].1 y) := by
      rw [hJ, ← Fin.sum_univ_fun_getElem]
      exact Finset.sum_congr rfl fun k _ => by rw [chG_inl ((entries L')[k].2.1, (entries L')[k].2.2 y)]; rfl
    simp only [hΘ]
    rw [e]
    refine Dt.ball _ _ _ hm (fun k => ?_) (u y) (hu0 y hy) p
    obtain ⟨_, _, hπ, hy'⟩ := entries_mem hG (List.getElem_mem k.2)
    obtain ⟨h0, h1, h2⟩ := hy' y hy
    simp only [Fin.getElem_fin]
    exact ⟨in_inl hπ (by rw [abs_of_pos (by linarith)]; exact h2.le), h0⟩
  have hcoord : ∀ p, ContinuousOn (fun y => Θ y p) V := by
    intro p
    simp only [hΘ, Pi.add_apply, hJ, Pi.list_sum_apply, List.map_map, Function.comp_def, sh]
    refine (continuousOn_const.mul (hu.neg.const_cpow (Or.inl (hnm p)))).add ?_
    have := P_sum hR (entries L') (fun e y => sh (W.chg (e.2.1, e.2.2 y)) (e.1 y) p) fun e he =>
      P_chg X hR (entries_mem hG he).1 (entries_mem hG he).2.1 _ p
    simpa [sh] using this
  have hM : ContinuousOn (fun y => W.placewiseMean i (F y) (Θ y)) V ∧
      ∀ y ∈ V, ‖W.placewiseMean i (F y) (Θ y)‖ ≤ K₁ * Cl ^ lo.length * Λ ^ lo.length := by
    refine ⟨continuousOn_meanK Dt.mean Dt.pb Dt.a3 (one_le_pow₀ Dt.Λ1) hRep hcoord hball, fun y hy => ?_⟩
    refine hmb _ _ (one_le_pow₀ Dt.Λ1) (pow_nonneg Dt.Cl0 _) (F y) (rep_mem hRep y) (fun g => ?_) (Θ y) (hball y hy)
    have h := norm_prod_le_pow lo (fun a => ∑' p, sh a (u y) p * W.x i p g) (fun _ => 1) (L := Cl)
      (fun a ha => by simpa using Dt.lf a (hlo a ha) (u y) (hu0 y hy) g) Dt.Cl0
    simpa [hF] using h
  have hla' : ∀ x ∈ la.zip L'.tail, ContinuousOn (fun y => pr (sh x.1 (u y)) (W.J (evalParametricGroup y x.2).2)) V ∧
      ∀ y ∈ V, ‖pr (sh x.1 (u y)) (W.J (evalParametricGroup y x.2).2)‖ ≤ c.R * L := by
    intro x hx
    obtain ⟨hxa, hxg⟩ := List.of_mem_zip hx
    have hxg' : x.2 ∈ L' := List.tail_subset _ hxg
    have ha' : x.1 ∈ A₀ :: legs := by simp [hla _ hxa]
    have e : ∀ y, pr (sh x.1 (u y)) (W.J (evalParametricGroup y x.2).2) =
        (x.2.2.map fun a => pr x.1 (sh (W.chg (a.1, a.2 y)) (u y))).sum := fun y => by
      rw [pr_sh_left_eq_pr_sh_right hb, sh_sum, pr_list_sum₂ (X.fin _ ha')]
      simp [evalParametricGroup, GroupExpansionBounds.ev, Function.comp_def]
    simp only [e]
    obtain ⟨_, _, hga⟩ := hG.1 _ hxg'
    refine ⟨P_sum hR _ _ fun a ha => pred_pr_shift_chg X hR ha' hu (hga a ha).2.1 _, fun y hy => ?_⟩
    refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
    refine (List.sum_le_card_nsmul _ L fun v hv => ?_).trans ?_
    · simp only [List.map_map, List.mem_map, Function.comp_apply] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      obtain ⟨hπ, _, hr'⟩ := hga a ha
      obtain ⟨h1, h2⟩ := hr' y hy
      have h := (X.leg x.1 ha' (u y) (Sum.inl a.1, a.2 y)
        (in_inl hπ (by rw [abs_of_pos (by linarith)]; exact h2.le)) (hu0 y hy)).1
      rwa [chG_inl (a.1, a.2 y)] at h
    · simp only [List.length_map, nsmul_eq_mul]
      have : (x.2.2.length : ℝ) ≤ c.R := Nat.cast_le.2 (hr _ hxg')
      nlinarith
  obtain ⟨o₀, hΓ, hint⟩ := X.point
  obtain ⟨hcp, hcb⟩ := pred_cross_and_norm_le X hR hG
  have ez : ∀ y, ((la.map (sh · (u y))).zip (L'.map (evalParametricGroup y)).tail).map (fun x => pr x.1 (W.J x.2.2)) =
      (la.zip L'.tail).map fun x => pr (sh x.1 (u y)) (W.J (evalParametricGroup y x.2).2) := fun y => by
    rw [← List.map_tail, List.zip_map_right, List.zip_map_left, List.map_map, List.map_map]; rfl
  have eI : ∀ y, integrandP W i (sh A₀ (u y)) (la.map (sh · (u y))) (lo.map (sh · (u y))) (L'.map (evalParametricGroup y)) =
      cross W (L'.map (evalParametricGroup y)) * D (sh A₀ (u y)) (TotalGroupData W (L'.map (evalParametricGroup y))) * W.placewiseMean i (F y) (Θ y) *
        ((la.zip L'.tail).map fun x => pr (sh x.1 (u y)) (W.J (evalParametricGroup y x.2).2)).prod := fun y => by
    simp only [integrandP, hΓ, hint, List.map_const', List.prod_replicate, one_pow, mul_one, ez, hF, hΘ, List.map_map,
      Function.comp_def]
  simp only [eI]
  refine ⟨((hcp.mul hD.1).mul hM.1).mul (P_prod hR _ _ fun x hx => (hla' x hx).1), fun y hy => ?_⟩
  simp only [norm_mul]
  have hz := norm_prod_le_pow (la.zip L'.tail) (fun x => pr (sh x.1 (u y)) (W.J (evalParametricGroup y x.2).2)) (fun _ => 1)
    (L := (c.R : ℝ) * L) (fun x hx => by simpa using (hla' x hx).2 y hy) (by positivity)
  have h1 : ‖cross W (L'.map (evalParametricGroup y))‖ ≤ L ^ (nmax * nmax) :=
    (hcb y hy).trans (pow_le_pow_right₀ hL (Nat.mul_le_mul hm hm))
  have hzl : (List.map (fun _ => 1) (la.zip L'.tail)).sum ≤ la.length := by simp
  have hB1 : (1 : ℝ) ≤ c.R * L := one_le_mul_of_one_le_of_one_le hR1 hL
  have hK0 : 0 ≤ K₁ * Cl ^ lo.length * Λ ^ lo.length :=
    mul_nonneg (mul_nonneg hK₁ (pow_nonneg Dt.Cl0 _)) (pow_nonneg (zero_le_one.trans Dt.Λ1) _)
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 (hD.2 y hy) (norm_nonneg _) (by positivity)) (hM.2 y hy)
    (norm_nonneg _) (by positivity)) (hz.trans (pow_le_pow_right₀ hB1 hzl)) (norm_nonneg _) (by positivity)

end ArtinGaloisProofs.A6Swap
