import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.FirstOrderClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.LevelPoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} (V : A.P) (j : ℕ) (ψ ψ' : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) {l : Y.Q → ℂ_[p]}
theorem rowFlag_U : dp_U p ⊤ Y.x := ⟨fun _ => trivial, fun ψ w z =>
  have k := (exponentialLogarithm_ec_holds p _ _ _ _ Y.odd Y.r1 Y.fr).2.2.2.1 ψ w z
  ⟨k.1, k.2.1, fun c a b => (k.2.2.2 ψ c a rfl b).2⟩⟩
theorem norm_ec_single_le_one (k) (u) : ‖ec ⊤ Y.x ψ.1 (Pi.single k 1) u‖ ≤ 1 := (((exponentialLogarithm_ec_holds p _ _ _ _ Y.odd Y.r1 Y.fr).2.2.2.1 ψ.1 _ ψ.2.1).2.2.1 u trivial).trans (by simp [Pi.norm_single])
theorem bz_eq_yv_dotProduct {ψ c} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : A.bz ψ c V = A.yv ⊤ Y.x ψ V ⬝ᵥ (c ∘ Y.x) := (rowsStatement_holds p X Y.odd _ A ⊤ _ _ Y.r1 Y.fr).2.1 ψ c V z
def classOfCoordinates : (Fin Y.r → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p] := Fintype.linearCombination _ fun k => ec ⊤ Y.x ψ.1 (Pi.single k.succ 1)
theorem classOfCoordinates_z (w) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 (classOfCoordinates ψ w) ∧ classOfCoordinates ψ w ∘ Y.x = Fin.cons 0 w ∧ ∀ W, A.bz ψ.1 (classOfCoordinates ψ w) W = ∑ k, w k * A.yv ⊤ Y.x ψ.1 W k.succ := by
  have z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 (classOfCoordinates ψ w) := by
    convert dp_sum .univ w ψ.2.1 fun k => (rowFlag_U.2 ψ.1 (Pi.single k.succ 1) ψ.2.1).1 using 2
    simp [classOfCoordinates, Fintype.linearCombination_apply]
  have e : classOfCoordinates ψ w ∘ Y.x = Fin.cons 0 w := funext fun a => by
    rcases a.eq_zero_or_eq_succ with rfl | ⟨a, rfl⟩ <;> simp [classOfCoordinates, Fintype.linearCombination_apply, dp_val rowFlag_U ψ.2.1, Pi.single_apply, (Fin.succ_ne_zero _).symm]
  exact ⟨z, e, fun W => by rw [bz_eq_yv_dotProduct W z, e]; simp [dotProduct, Fin.sum_univ_succ, mul_comm]⟩
def coeffOrderGraph : Submodule ℂ_[p] ((Fin Y.r → ℂ_[p]) × ℂ_[p]) where
  carrier := {y | (∀ n < j, isCoeffOfOrder V ψ.1 (classOfCoordinates ψ y.1) n 0) ∧ isCoeffOfOrder V ψ.1 (classOfCoordinates ψ y.1) j y.2}
  zero_mem' := by simpa using ⟨fun _ _ => isCoeffOfOrder_0 ψ.2.1, isCoeffOfOrder_0 ψ.2.1⟩
  add_mem' a b := by
    have := fun {n L L' w w'} => isCoeffOfOrder_lin (V := V) (j := n) (L := L) (L' := L') 1 (classOfCoordinates_z (A := A) ψ w).1 (classOfCoordinates_z (A := A) ψ w').1
    exact ⟨fun n l => by simpa using this (a.1 n l) (b.1 n l), by simpa using this a.2 b.2⟩
  smul_mem' c _ a := by
    have := fun {n L w} y => isCoeffOfOrder_lin (V := V) (j := n) (L := L) c (classOfCoordinates_z (A := A) ψ w).1 ψ.2.1 y (isCoeffOfOrder_0 ψ.2.1)
    exact ⟨fun n l => by simpa using this (a.1 n l), by simpa using this a.2⟩
def flagGaloisElementMatrix (σ : padicAbsGaloisGroup p) (κ : MulAut Y.Q) (ψ ψ' : Y.Q → ℂ_[p]) : Matrix (Fin Y.r) (Fin Y.r) ℂ_[p] := .of fun n m => dp_P Y.x ψ' (fun u => σ • ec ⊤ Y.x ψ (Pi.single m.succ 1) (κ.symm u)) n
variable {V j ψ ψ'}
theorem Zc_galoisExtendCompletion_comp_symm {σ : padicAbsGaloisGroup p} {κ : MulAut Y.Q} (k : Continuous κ) (o : ∀ u, ψ'.1 (κ u) = σ • ψ.1 u) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 c) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ'.1 ((galoisExtendCompletion σ ∘ c) ∘ κ.symm) :=
  d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion z _) _ (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) k) fun _ => Iff.rfl) fun u _ => (congrArg ψ'.1 (κ.apply_symm_apply u)).symm.trans (o _)
theorem coeffOrderGraph_gal (tg : A.IsProPGroupOfCurve₂) {s g : X.Au} {κ : MulAut Y.Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t) (hg : g ∈ A.J) (v : s • V.1 = g • V.1) (o : ∀ u, ψ'.1 (κ u) = X.res s • ψ.1 u)
    (t : ∀ n ≤ j, isCoeffOfOrder V ψ.1 (ψ.1 - 1) n 0 ∧ isCoeffOfOrder V ψ'.1 (ψ'.1 - 1) n 0) {w L} (m : (w, L) ∈ coeffOrderGraph V j ψ) :
    (flagGaloisElementMatrix (X.res s) κ ψ.1 ψ'.1 *ᵥ (X.res s • w), (ψ'.1 (Y.x 0) - 1) * (X.res s • L / (cyclotomicScalar (X.res s) * ψ'.1 (A.π g)))) ∈ coeffOrderGraph V j ψ' := by
  have z := (classOfCoordinates_z (A := A) ψ w).1
  have z' := Zc_galoisExtendCompletion_comp_symm ga.1 o z
  have b : flagGaloisElementMatrix (X.res s) κ ψ.1 ψ'.1 *ᵥ (X.res s • w) = dp_P Y.x ψ'.1 ((galoisExtendCompletion (X.res s) ∘ classOfCoordinates ψ w) ∘ κ.symm) := funext fun a => by
    simp only [flagGaloisElementMatrix, dp_P, classOfCoordinates, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.linearCombination_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      padicAbsGalois_smul_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have G := fun n (l : n ≤ j) L (y : isCoeffOfOrder V ψ.1 _ n L) => isCoeffOfOrder_galois_twist ga st hg z z' (fun u => ⟨o u, by simp; rfl⟩) tg v (t n l).1 y
  generalize (galoisExtendCompletion (X.res s) ∘ classOfCoordinates ψ w) ∘ κ.symm = c at z' b G
  have z1 := d1_lin (-c (Y.x 0)) (cocycle_character_sub_one₂ z') ψ'.2.1
  have a := classOfCoordinates_z (A := A) ψ' (dp_P Y.x ψ'.1 c)
  have f := funext fun u => dp_ext rowFlag_U a.1 (d1_lin (ψ'.1 (Y.x 0) - 1) z' z1) (fun k => (congrFun a.2.1 k).trans (by
    rcases k.eq_zero_or_eq_succ with rfl | ⟨k, rfl⟩ <;> simp [dp_P] <;> ring)) (show u ∈ _ from trivial)
  replace G := fun n l L y => isCoeffOfOrder_lin (ψ'.1 (Y.x 0) - 1) z' z1 (G n l L y) (isCoeffOfOrder_lin _ (cocycle_character_sub_one₂ z') ψ'.2.1 (t n l).2 (isCoeffOfOrder_0 z'))
  rw [← show classOfCoordinates ψ' _ = _ • c + _ from f, ← b] at G
  exact ⟨fun n l => by simpa [padicAbsGalois_smul_def] using G n l.le 0 (m.1 n l), by simpa using G j le_rfl L m.2⟩
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q}
  {V : A.P} {j : ℕ} {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l)
include hl
theorem form_isBigO_localParameterAt_pow (jm : VanishingOrderRises) (t : ∀ n < j, isCoeffOfOrder V 1 l n 0) : A.bz 1 l =O[nearbyPlacesFilter V] fun W => localParameterAt V W ^ j := formValue_isBigO_nearby_localParameterAt_pow jm hl.1 t (by rw [form_trivial_character_sub_one_eq_zero]; exact isBigO_zero _ _)
theorem exists_injective_germ_at_one : ∃ (pt : ℂ_[p] → identityComponentPoints l) (γ : identityComponentFunctions l →+* ℂ_[p]⟦X⟧), (∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) ∧ Function.Injective γ ∧
    (∀ F, γ F ∈ ExponentialSumRing (Set.range l)) ∧ ∀ F, (γ F, F.1 ∘ pt) ∈ k2T p := by
  have : ∀ z : ℂ_[p], ∃ q : identityComponentPoints l, ‖z‖ < (p : ℝ)⁻¹ → q.1.1 = z ∧ ∀ u, q.1.2.1 u = exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · obtain ⟨ψ, y⟩ := exists_character_eq_exp_mul_boundedHom hl o
      exact ⟨⟨(z, ψ), 0, o.le.trans ((inv_le_one_of_one_le₀ rw_p1.le).trans_eq (pow_zero _).symm), fun u _ => y u trivial⟩, fun _ => ⟨rfl, fun u => y u trivial⟩⟩
    · exact ⟨⟨(0, ⟨1, d1_zero _, fun _ o => (o trivial).elim⟩), 0, by simp, fun u _ => by simp⟩, fun a => (o a).elim⟩
  choose pt hpt using this
  choose γ₀ g1 g2 g3 using fun F : identityComponentFunctions l => identityComponentFunctions_germ hl hpt F.2
  let γ : identityComponentFunctions l →+* ℂ_[p]⟦X⟧ :=
    { toFun := γ₀
      map_one' := seriesOnDisc_fst_eq (g2 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g2 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g2 _) (mul_mem (g2 a) (g2 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g2 _) (add_mem (g2 a) (g2 b)) fun _ _ => rfl }
  exact ⟨pt, γ, hpt, (injective_iff_map_eq_zero γ).2 fun F o => Subtype.ext (g3 F o), g1, g2⟩
theorem form_sub_one_eq_mul_of_identityComponentPoints (q : identityComponentPoints l) (W : A.P) : A.bz q.1.2.1 (q.1.2.1 - 1) W = q.1.1 * A.bz 1 l W :=
  congrFun (((rowsStatement_holds p X Y.odd _ A ⊤ _ _ Y.r1 Y.fr).2.2.2 l hl).1 _ _ _ (Ow_of_isLevelPointIdentityComponent hl q.2.choose_spec)) W
theorem exists_identityComponentFunctions_isCoeffOfOrder (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) (t : ∀ n ≤ j, isCoeffOfOrder V 1 l n 0) (v : Fin Y.r → identityComponentFunctions l) (o : ∀ q : identityComponentPoints l, ∀ n < j, isCoeffOfOrder V q.1.2.1 (classOfCoordinates q.1.2 fun k => (v k).1 q) n 0) :
    ∃ μ ∈ identityComponentFunctions l, ∀ q : identityComponentPoints l, isCoeffOfOrder V q.1.2.1 (classOfCoordinates q.1.2 fun k => (v k).1 q) j (μ q) := by
  have p0 := one_pos.trans (rw_p1 (p := p))
  obtain ⟨M, hM⟩ := (form_isBigO_localParameterAt_pow (j := j + 1) hl jm fun n y => t n (by omega)).bound
  have U : ∀ n, ∃ L : {q : identityComponentPoints l // isLevelPointIdentityComponent n l q.1.1 q.1.2} → ℂ_[p], ∀ ε > (0 : ℝ), ∀ᶠ W in nearbyPlacesFilter V, ∀ q : {q : identityComponentPoints l // isLevelPointIdentityComponent n l q.1.1 q.1.2}, ‖A.bz q.1.1.2.1 (classOfCoordinates q.1.1.2 fun k => (v k).1 q.1) W - L q * localParameterAt V W ^ j‖ ≤ ε * ‖localParameterAt V W ^ j‖ := fun n => by
    choose K hK using fun k => identityComponentFunctions_bd hl (v k).2 n
    refine exists_uniform_coeffOfOrder (K := ∑ k, K k) (M := p ^ n * M) jl jm (fun q : {q : identityComponentPoints l // isLevelPointIdentityComponent n l q.1.1 q.1.2} => (classOfCoordinates_z (A := A) q.1.1.2 fun k => (v k).1 q.1).1) (fun q u => ?_) (fun ε ε0 => ?_) (fun q => o q.1) (hM.mono fun W w q => ?_)
    · rw [classOfCoordinates, Fintype.linearCombination_apply, Finset.sum_apply]
      exact norm_sum_le_of_le _ fun k _ => (norm_mul_le_mul_of_le_of_le (hK k q.1 q.2) (norm_ec_single_le_one _ _ _)).trans_eq (mul_one _)
    · obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt ((cocycle_continuous_and_map_mul hl.1).2.1.norm.mul (continuous_const (y := (p : ℝ) ^ (n + 2)))) (continuous_const (y := min 1 ε)))
        (by simpa [dp_one hl.1] using ε0)
      refine ⟨N.toOpenSubgroup, fun q u m => ?_⟩
      obtain ⟨a, b⟩ := lt_min_iff.1 (show ‖l u‖ * p ^ (n + 2) < _ from hN m)
      rw [q.2.2 u a.le, (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_le_inv_and_expSeries_bound q.2.1 a.le).1).1, mul_comm]
      exact (norm_mul_le_mul_of_le_of_le le_rfl (isLevelPointIdentityComponent_le q.2 (n.le_add_right 2)).1).trans b.le
    · rw [form_sub_one_eq_mul_of_identityComponentPoints hl, mul_assoc, ← norm_pow]
      exact norm_mul_le_mul_of_le_of_le q.2.1 w
  choose L U using U
  have U' : ∀ n (q : {q : identityComponentPoints l // isLevelPointIdentityComponent n l q.1.1 q.1.2}), isCoeffOfOrder V q.1.1.2.1 (classOfCoordinates q.1.1.2 fun k => (v k).1 q.1) j (L n q) := fun n q => isCoeffOfOrder_iff.2 fun ε a => (U n ε a).mono fun W w => w q
  refine ⟨fun q => L _ ⟨q, q.2.choose_spec⟩, identityComponentFunctions_lim hl fun n ε a => ?_, fun q => U' _ ⟨q, q.2.choose_spec⟩⟩
  obtain ⟨W, w0, w⟩ := (frequently_nearby_localParameterAt_pow_ne_zero.and_eventually (U n ε a)).exists
  refine ⟨_, mul_mem (identityComponentFunctions_of fun _ => isAnalyticCharacterSum_const (localParameterAt V W ^ j)⁻¹) (sum_mem (t := Finset.univ) fun k _ => mul_mem (v k).2
    (identityComponentFunctions_of fun _ => vnR_yv_of_Hb hl A k.succ W)), fun q y => ?_⟩
  have := w ⟨q, y⟩
  rw [(classOfCoordinates_z _ _).2.2, isCoeffOfOrder_unique (U' n ⟨q, y⟩) (U' _ ⟨q, q.2.choose_spec⟩), ← div_le_iff₀ (norm_pos_iff.2 w0), ← norm_div, sub_div, mul_div_cancel_right₀ _ w0, div_eq_inv_mul] at this
  simpa only [Pi.mul_apply, Finset.sum_apply] using this
variable (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) (tg : A.IsProPGroupOfCurve₂) (x0 : l (Y.x 0) ≠ 0) {G : X.Ω} (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (hG : ∀ W, A.bz 1 l W = X.ev W G)
  {𝒱 : Set A.P} (cv : ∀ W, ∃ V ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W)
include tg x0 lw rg hG
theorem form_on_line_ne_zero : A.bz 1 l ≠ 0 := fun o => x0 ((coboundary_of_norm_form_le tg G 1 l 1 lw rg one_ne_zero hl.1 (fun W => by rw [form_trivial_character_sub_one_eq_zero, ← hG, o, one_mul]) fun W =>
  let ⟨ρ, b, s⟩ := open_exists_sheet_of_openSubgroup W ⊤; ⟨ρ, b, 0, s, fun _ _ => by simp [o]⟩).elim fun b y => (y _ trivial).trans (by simp))
include jl jm cv
theorem coordinates_eq_zero_of_isCoeffOfOrder_zero (q : identityComponentPoints l) (y : ‖q.1.1‖ < (p : ℝ)⁻¹) (z0 : q.1.1 ≠ 0) (hq : ∀ u, q.1.2.1 u = exp (q.1.1 * l u)) (w : Fin Y.r → ℂ_[p])
    (o : ∀ V ∈ 𝒱, ∀ j, (∀ n ≤ j, isCoeffOfOrder V 1 l n 0) → isCoeffOfOrder V q.1.2.1 (classOfCoordinates q.1.2 w) j 0) : w = 0 := by
  obtain ⟨c1, c2, -⟩ := classOfCoordinates_z (A := A) q.1.2 w
  have tz := form_sub_one_eq_mul_of_identityComponentPoints (A := A) hl q
  have t1 : ∀ W, A.bz q.1.2.1 (q.1.2.1 - 1) W = q.1.1 * X.ev W G := fun W => by rw [tz, hG]
  obtain ⟨b, hb⟩ := coboundary_of_norm_form_le tg G _ _ _ lw rg z0 c1 t1 fun W => by
    obtain ⟨V, m, s, a, b⟩ := cv W
    obtain ⟨n, n1, n2⟩ := exists_order_of_form_ne_zero (V := V) jl jm hl.1 (form_on_line_ne_zero hl tg x0 lw rg hG)
    obtain ⟨ρ, β, M, u, v⟩ := exists_norm_form_le_of_isBigO lw c1 (norm_le_one_of_isExponentialOnLine₂ hl (Ow_of_isLevelPointIdentityComponent hl q.2.choose_spec)) t1 (((formValue_isBigO_nearby_localParameterAt_pow jm c1 (fun a b => o V m a fun c d => n1 c (d.trans_lt b))
      (((form_isBigO_localParameterAt_pow hl jm n1).const_mul_left _).congr_left fun W => (tz W).symm)).trans n2).congr_right hG)
    have g := fun f => ev_smul_apply_of_fixes_c (f := f) V.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1))
    have e1 := g _ V.2.2.1
    have e2 := g _ (s0_val u V u.2.1.1).1
    rw [b, mem_Fx_singleton_iff.1 (A.mp.ft a.1)] at e1
    rw [b, u.2.2.1 s a] at e2
    refine ⟨ρ, β, M, ?_⟩
    simp only [Cu.LayerPlaceCondition, Cu.IsNearbyPlace, IsSheetOverDisc, PadicSimpsonCocycles.SheetPlacesOverDisc, e1] at u v ⊢
    exact ⟨⟨u.1, ⟨⟨W.2.1, W.2.2.1, e1 ▸ u.2.1.1.2.2⟩, e2 ▸ u.2.1.2⟩, u.2.2⟩, v⟩
  refine funext fun k => (congrFun c2 k.succ).symm.trans ((hb _ trivial).trans (mul_eq_zero_of_left ((mul_eq_zero.1 ((hb _ trivial).symm.trans (congrFun c2 0))).resolve_right fun w => mul_ne_zero z0 x0 ?_) _))
  rw [← norm_eq_zero, ← (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_line_le_inv hl y trivial)).1, ← hq, norm_eq_zero]
  exact w
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q}
  {V : A.P} {j : ℕ} {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l)
variable (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) (tg : A.IsProPGroupOfCurve₂) (x0 : l (Y.x 0) ≠ 0) {G : X.Ω} (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (hG : ∀ W, A.bz 1 l W = X.ev W G)
  {𝒱 : Set A.P} (cv : ∀ W, ∃ V ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W)
variable (V j l) in
def coeffOrderGraphOverRing : Submodule (identityComponentFunctions l) ((Fin Y.r → identityComponentFunctions l) × identityComponentFunctions l) := subspaceFamilySections _ fun q => coeffOrderGraph V j q.1.2
include hl jl jm
theorem exists_step_coeffOrderGraphOverRing (H : Submodule (identityComponentFunctions l) (Fin Y.r → identityComponentFunctions l)) (σ : A.P → Prop) (ex : ∃ j V, σ V ∧ (∀ n ≤ j, isCoeffOfOrder V 1 l n 0) ∧ ∃ v ∈ H, (v, 0) ∉ coeffOrderGraphOverRing V j l) :
    ∃ j V, σ V ∧ (∀ n ≤ j, isCoeffOfOrder V 1 l n 0) ∧ (∀ v ∈ H, ∃ μ, (v, μ) ∈ coeffOrderGraphOverRing V j l) ∧ ∃ v ∈ H, (v, 0) ∉ coeffOrderGraphOverRing V j l := by
  classical
  obtain ⟨V, s, a, b⟩ := Nat.find_spec ex
  refine ⟨_, V, s, a, fun w y => ?_, b⟩
  have c : ∀ n < Nat.find ex, (w, 0) ∈ coeffOrderGraphOverRing V n l := fun n lt => not_not.1 fun d => Nat.find_min ex lt ⟨V, s, fun k f => a k (f.trans lt.le), w, y, d⟩
  obtain ⟨ν, n1, n2⟩ := exists_identityComponentFunctions_isCoeffOfOrder hl jl jm a w fun q n lt => (c n lt q).2
  exact ⟨⟨ν, n1⟩, fun q => ⟨fun n lt => (c n lt q).2, n2 q⟩⟩
include tg x0 lw rg hG cv
theorem eq_zero_of_mem_coeffOrderGraphOverRing (v : Fin Y.r → identityComponentFunctions l) (o : ∀ j, ∀ V ∈ 𝒱, (∀ n ≤ j, isCoeffOfOrder V 1 l n 0) → (v, 0) ∈ coeffOrderGraphOverRing V j l) : v = 0 := funext fun k => by
  obtain ⟨pt, γ, hpt, gi, -, g2⟩ := exists_injective_germ_at_one hl
  have xm : (.X, id) ∈ k2T p := ⟨⟨(p : ℝ)⁻¹, fun k => by rw [coeff_X]; split_ifs with o <;> simp [o]⟩, fun z _ => mp_X z⟩
  have w : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → z * (v k).1 (pt z) = 0 := fun z y => mul_eq_zero.2 (or_iff_not_imp_left.2 fun z0 => congrFun (coordinates_eq_zero_of_isCoeffOfOrder_zero hl jl jm tg x0 lw rg hG cv (pt z)
    (by rwa [(hpt z y).1]) (by rwa [(hpt z y).1]) (by rw [(hpt z y).1]; exact (hpt z y).2) (fun k => (v k).1 (pt z)) fun V a j b => (o j V a b (pt z)).2) k)
  have : .X * γ (v k) = 0 := seriesOnDisc_fst_eq (mul_mem xm (g2 (v k))) (k2T p).zero_mem w
  exact gi (((mul_eq_zero.1 this).resolve_left X_ne_zero).trans (map_zero γ).symm)
theorem exists_flag_coeffOrderGraph (τ : A.P → Prop) : ∃ (t : Fin Y.r → {t : A.P × ℕ // t.1 ∈ 𝒱 ∧ ∀ n ≤ t.2, isCoeffOfOrder t.1 1 l n 0}) (B : Fin Y.r → Fin Y.r → identityComponentFunctions l) (μ : Fin Y.r → identityComponentFunctions l), ∀ n, μ n ≠ 0 ∧
      (∀ q : identityComponentPoints l, (fun k => (B n k).1 q, (μ n).1 q) ∈ coeffOrderGraph (t n).1.1 (t n).1.2 q.1.2) ∧ (∀ m > n, ∀ q : identityComponentPoints l, (fun k => (B m k).1 q, 0) ∈ coeffOrderGraph (t n).1.1 (t n).1.2 q.1.2) ∧
      (τ (t n).1.1 → ∀ m ≥ n, ∀ V ∈ 𝒱, ¬ τ V → ∀ j, (∀ n ≤ j, isCoeffOfOrder V 1 l n 0) → ∀ q : identityComponentPoints l, (fun k => (B m k).1 q, 0) ∈ coeffOrderGraph V j q.1.2) := by
  obtain ⟨_, γ, -, gi, -⟩ := exists_injective_germ_at_one hl
  have := gi.isDomain γ
  obtain ⟨K, hK⟩ : ∃ K : Submodule (identityComponentFunctions l) (Fin Y.r → identityComponentFunctions l), ∀ v, v ∈ K ↔ ∀ V ∈ 𝒱, ¬ τ V → ∀ j, (∀ n ≤ j, isCoeffOfOrder V 1 l n 0) → (v, 0) ∈ coeffOrderGraphOverRing V j l :=
    ⟨⨅ V ∈ 𝒱, ⨅ _ : ¬ τ V, ⨅ j, ⨅ _ : ∀ n ≤ j, isCoeffOfOrder V 1 l n 0, (coeffOrderGraphOverRing V j l).comap (.inl _ _ _), fun v => by simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.inl_apply]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : {t : A.P × ℕ // t.1 ∈ 𝒱 ∧ ∀ n ≤ t.2, isCoeffOfOrder t.1 1 l n 0} → Submodule (identityComponentFunctions l) ((Fin Y.r → identityComponentFunctions l) × identityComponentFunctions l), ∀ t v μ, (v, μ) ∈ Γ t ↔ (v, μ) ∈ coeffOrderGraphOverRing t.1.1 t.1.2 l ∧ (τ t.1.1 → v ∈ K) :=
    ⟨fun t => coeffOrderGraphOverRing t.1.1 t.1.2 l ⊓ ⨅ _ : τ t.1.1, K.comap (.fst _ _ _), fun t v μ => by simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.fst_apply]⟩
  obtain ⟨t, B, μ, H⟩ := exists_triangular_flag_of_graphs Γ (fun H n => by
    simp only [hΓ]
    by_cases k : H ≤ K
    · obtain ⟨j, V, m, a, b, v, c, d⟩ := exists_step_coeffOrderGraphOverRing hl jl jm H (· ∈ 𝒱) (by_contra fun o => n (eq_bot_iff.2 fun v m =>
        eq_zero_of_mem_coeffOrderGraphOverRing hl jl jm tg x0 lw rg hG cv v fun j V a b => by_contra fun c => o ⟨j, V, a, b, v, m, c⟩))
      exact ⟨⟨(V, j), m, a⟩, fun w y => (b w y).imp fun _ o => ⟨o, fun _ => k y⟩, v, c, fun y => d y.1⟩
    · obtain ⟨j, V, m, a, b, v, c, d⟩ := exists_step_coeffOrderGraphOverRing hl jl jm H (fun V => V ∈ 𝒱 ∧ ¬ τ V) (by_contra fun o => k fun v m => (hK v).2 fun V a b j c => by_contra fun d => o ⟨j, V, ⟨a, b⟩, c, v, m, d⟩)
      exact ⟨⟨(V, j), m.1, a⟩, fun w y => (b w y).imp fun _ o => ⟨o, fun y => (m.2 y).elim⟩, v, c, fun y => d y.1⟩) Y.r ⊤ (by rw [rank_top, rank_fin_fun])
  simp only [hΓ, hK] at H
  refine ⟨t, B, μ, fun n => ⟨(H n).2.1, (H n).2.2.1.1, fun m y => ((H n).2.2.2 m y).1, fun o m y => ?_⟩⟩
  rcases y.eq_or_lt with rfl | y
  exacts [(H n).2.2.1.2 o, ((H n).2.2.2 m y).2 o]
end
end ProPGrothendieck.HyperbolicCurves
