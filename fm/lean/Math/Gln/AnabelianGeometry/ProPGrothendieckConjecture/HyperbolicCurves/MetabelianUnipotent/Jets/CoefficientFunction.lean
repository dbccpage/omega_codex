import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.ClassCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (i : Ix h) (e : Fin r → Ix h)
  {V : A.P} {j : ℕ} {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l)
include hl
theorem formValue_hom_isBigO_localParameterAt_pow (jm : VanishingOrderRises) (t : ∀ n < j, isJetCoefficient V 1 l n 0) : A.bz 1 l =O[j3F V] fun W => localParameterAt₂ V W ^ j := formValue_isBigO_localParameterAt_pow jm hl.1 t (by rw [formValue_one_sub_one]; exact isBigO_zero _ _)
theorem exists_injective_germ_hom_at_one : ∃ (pt : ℂ_[p] → identityComponentPoints₂ l) (γ : identityComponentFunctions₂ l →+* ℂ_[p]⟦X⟧), (∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) ∧ Function.Injective γ ∧
    (∀ F, γ F ∈ ExponentialSumRing (Set.range l)) ∧ ∀ F, (γ F, F.1 ∘ pt) ∈ k2T p := by
  have : ∀ z : ℂ_[p], ∃ q : identityComponentPoints₂ l, ‖z‖ < (p : ℝ)⁻¹ → q.1.1 = z ∧ ∀ u, q.1.2.1 u = exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · obtain ⟨ψ, y⟩ := exists_character_eq_exp_mul_boundedHom hl o
      exact ⟨⟨(z, ψ), 0, o.le.trans ((inv_le_one_of_one_le₀ rw_p1.le).trans_eq (pow_zero _).symm), fun u _ => y u trivial⟩, fun _ => ⟨rfl, fun u => y u trivial⟩⟩
    · exact ⟨⟨(0, trivialSurfaceCharacter Y), 0, by simp, fun u _ => by simp [trivialSurfaceCharacter]⟩, fun a => (o a).elim⟩
  choose pt hpt using this
  choose γ₀ g1 g2 g3 using fun F : identityComponentFunctions₂ l => exists_germ_of_mem_identityComponentFunctions hl hpt F.2
  let γ : identityComponentFunctions₂ l →+* ℂ_[p]⟦X⟧ :=
    { toFun := γ₀
      map_one' := seriesOnDisc_fst_eq (g2 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g2 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g2 _) (mul_mem (g2 a) (g2 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g2 _) (add_mem (g2 a) (g2 b)) fun _ _ => rfl }
  exact ⟨pt, γ, hpt, (injective_iff_map_eq_zero γ).2 fun F o => Subtype.ext (g3 F o), g1, g2⟩
include S fr i
theorem formValue_sub_one_eq_mul_on_identityComponent (q : identityComponentPoints₂ l) (W : A.P) : A.bz q.1.2.1 (q.1.2.1 - 1) W = q.1.1 * A.bz 1 l W :=
  congrFun (((koszulCocycleRows_holds p Y S ⊤ h x fr characteristic_top_surfaceGroup X A i i).2.2.2 l hl).1 _ _ _ (isExponentialOnLine_of_isIdentityComponentPoint hl q.2.choose_spec)) W
theorem exists_jetCoefficient_mem_identityComponentFunctions (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) (t : ∀ n ≤ j, isJetCoefficient V 1 l n 0) (v : Fin r → identityComponentFunctions₂ l) (o : ∀ q : identityComponentPoints₂ l, ∀ n < j, isJetCoefficient V q.1.2.1 (j3c x i e q.1.2 fun k => (v k).1 q) n 0) :
    ∃ μ ∈ identityComponentFunctions₂ l, ∀ q : identityComponentPoints₂ l, isJetCoefficient V q.1.2.1 (j3c x i e q.1.2 fun k => (v k).1 q) j (μ q) := by
  have p0 := one_pos.trans (rw_p1 (p := p))
  obtain ⟨M, hM⟩ := (formValue_hom_isBigO_localParameterAt_pow (j := j + 1) hl jm fun n y => t n (by omega)).bound
  have U : ∀ n, ∃ L : {q : identityComponentPoints₂ l // isIdentityComponentPoint n l q.1.1 q.1.2} → ℂ_[p], ∀ ε > (0 : ℝ), ∀ᶠ W in j3F V, ∀ q : {q : identityComponentPoints₂ l // isIdentityComponentPoint n l q.1.1 q.1.2}, ‖A.bz q.1.1.2.1 (j3c x i e q.1.1.2 fun k => (v k).1 q.1) W - L q * localParameterAt₂ V W ^ j‖ ≤ ε * ‖localParameterAt₂ V W ^ j‖ := fun n => by
    choose K hK using fun k => bounded_of_mem_identityComponentFunctions hl (v k).2 n
    refine exists_uniform_jetCoefficient (K := ∑ k, K k) (M := p ^ n * M) jl jm (fun q : {q : identityComponentPoints₂ l // isIdentityComponentPoint n l q.1.1 q.1.2} => (coordinate_cocycle_spec (A := A) S fr i e q.1.1.2 fun k => (v k).1 q.1).1) (fun q u => ?_) (fun ε ε0 => ?_) (fun q => o q.1) (hM.mono fun W w q => ?_)
    · rw [j3c, Fintype.linearCombination_apply, Finset.sum_apply]
      exact norm_sum_le_of_le _ fun k _ => (norm_mul_le_mul_of_le_of_le (hK k q.1 q.2) (norm_kc_le_one characterDiscOfFreeGroup_holds S fr characteristic_top_surfaceGroup _ i _ trivial)).trans_eq (mul_one _)
    · obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt ((cocycle_continuous_and_map_mul hl.1).2.1.norm.mul (continuous_const (y := (p : ℝ) ^ (n + 2)))) (continuous_const (y := min 1 ε)))
        (by simpa [dp_one hl.1] using ε0)
      refine ⟨N.toOpenSubgroup, fun q u m => ?_⟩
      obtain ⟨a, b⟩ := lt_min_iff.1 (show ‖l u‖ * p ^ (n + 2) < _ from hN m)
      rw [q.2.2 u a.le, (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_le_inv_and_expSeries_bound q.2.1 a.le).1).1, mul_comm]
      exact (norm_mul_le_mul_of_le_of_le le_rfl (isIdentityComponentPoint_mono q.2 (n.le_add_right 2)).1).trans b.le
    · rw [formValue_sub_one_eq_mul_on_identityComponent S fr i hl, mul_assoc, ← norm_pow]
      exact norm_mul_le_mul_of_le_of_le q.2.1 w
  choose L U using U
  have U' : ∀ n (q : {q : identityComponentPoints₂ l // isIdentityComponentPoint n l q.1.1 q.1.2}), isJetCoefficient V q.1.1.2.1 (j3c x i e q.1.1.2 fun k => (v k).1 q.1) j (L n q) := fun n q => isJetCoefficient_iff_eventually_norm_le.2 fun ε a => (U n ε a).mono fun W w => w q
  refine ⟨fun q => L _ ⟨q, q.2.choose_spec⟩, mem_identityComponentFunctions_of_uniform_limit hl S fr i fun n ε a => ?_, fun q => U' _ ⟨q, q.2.choose_spec⟩⟩
  obtain ⟨W, w0, w⟩ := (frequently_localParameterAt_pow_ne_zero.and_eventually (U n ε a)).exists
  refine ⟨_, mul_mem (mem_identityComponentFunctions_of_isValueSeriesSum fun _ => isValueSeriesSum_const (localParameterAt₂ V W ^ j)⁻¹) (sum_mem (t := Finset.univ) fun k _ => mul_mem (v k).2
    (mem_identityComponentFunctions_of_isValueSeriesSum fun _ => isValueSeriesSum_bz_kc characterDiscOfFreeGroup_holds S fr characteristic_top_surfaceGroup hl A i (e k) W)), fun q y => ?_⟩
  have := w ⟨q, y⟩
  rw [(coordinate_cocycle_spec S fr i e _ _).2.2, isJetCoefficient_unique (U' n ⟨q, y⟩) (U' _ ⟨q, q.2.choose_spec⟩), ← div_le_iff₀ (norm_pos_iff.2 w0), ← norm_div, sub_div, mul_div_cancel_right₀ _ w0, div_eq_inv_mul] at this
  simpa only [Pi.mul_apply, Finset.sum_apply] using this
variable (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) (b9 : B9) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (en : EnumeratesComplementOfPair₂ i e) (x0 : l (x i) ≠ 0) {G : X.Ω} (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (hG : ∀ W, A.bz 1 l W = X.ev W G)
  {𝒱 : Set A.P} (cv : ∀ W, ∃ V ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W)
include b9 tg nc x0 lw rg hG
theorem formValue_hom_ne_zero : A.bz 1 l ≠ 0 := fun o => x0 ((b9 p Y S ⊤ h x fr characteristic_top_surfaceGroup X A tg nc rfl G 1 l 1 lw rg one_ne_zero hl.1 (fun W => by rw [formValue_one_sub_one, ← hG, o, one_mul]) fun W =>
  let ⟨ρ, b, s⟩ := exists_sheet_of_openSubgroup W ⊤; ⟨ρ, b, 0, s, fun _ _ => by simp [o]⟩).elim fun b y => (y _ trivial).trans (by simp))
include jl jm en cv
theorem coords_eq_zero_of_isJetCoefficient_zero (q : identityComponentPoints₂ l) (y : ‖q.1.1‖ < (p : ℝ)⁻¹) (z0 : q.1.1 ≠ 0) (hq : ∀ u, q.1.2.1 u = exp (q.1.1 * l u)) (w : Fin r → ℂ_[p])
    (o : ∀ V ∈ 𝒱, ∀ j, (∀ n ≤ j, isJetCoefficient V 1 l n 0) → isJetCoefficient V q.1.2.1 (j3c x i e q.1.2 w) j 0) : w = 0 := by
  obtain ⟨c1, c2, -⟩ := coordinate_cocycle_spec (A := A) S fr i e q.1.2 w
  have tz := formValue_sub_one_eq_mul_on_identityComponent (A := A) S fr i hl q
  have t1 : ∀ W, A.bz q.1.2.1 (q.1.2.1 - 1) W = q.1.1 * X.ev W G := fun W => by rw [tz, hG]
  obtain ⟨b, hb⟩ := b9 p Y S ⊤ h x fr characteristic_top_surfaceGroup X A tg nc rfl G _ _ _ lw rg z0 c1 t1 fun W => by
    obtain ⟨V, m, s, a, b⟩ := cv W
    obtain ⟨n, n1, n2⟩ := exists_order_of_formValue_ne_zero (V := V) jl jm hl.1 (formValue_hom_ne_zero S fr i hl b9 tg nc x0 lw rg hG)
    obtain ⟨ρ, β, M, u, v⟩ := exists_sheet_bound_of_formValue_isBigO lw c1 (norm_le_one_of_isExponentialOnLine hl (isExponentialOnLine_of_isIdentityComponentPoint hl q.2.choose_spec)) t1 (((formValue_isBigO_localParameterAt_pow jm c1 (fun a b => o V m a fun c d => n1 c (d.trans_lt b))
      (((formValue_hom_isBigO_localParameterAt_pow hl jm n1).const_mul_left _).congr_left fun W => (tz W).symm)).trans n2).congr_right hG)
    have g := fun f => ev_smul_apply_of_fixes_c (f := f) V.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1))
    have e1 := g _ V.2.2.1
    have e2 := g _ (s0_val u V u.2.1.1).1
    rw [b, mem_Fx_singleton_iff.1 (A.mp.ft a.1)] at e1
    rw [b, u.2.2.1 s a] at e2
    refine ⟨ρ, β, M, ?_⟩
    simp only [Cu.LayerPlaceCondition, Cu.IsNearbyPlace, IsSheetOverDisc, PadicSimpsonCocycles.SheetPlacesOverDisc, e1] at u v ⊢
    exact ⟨⟨u.1, ⟨⟨W.2.1, W.2.2.1, e1 ▸ u.2.1.1.2.2⟩, e2 ▸ u.2.1.2⟩, u.2.2⟩, v⟩
  refine q2_inj en (fun w => mul_ne_zero z0 x0 ?_) b (c2.symm.trans (funext fun k => hb _ trivial))
  rw [← norm_eq_zero, ← (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_line_le_inv hl y trivial)).1, ← hq, norm_eq_zero]
  exact w
end
end ProPGrothendieck.HyperbolicCurves
