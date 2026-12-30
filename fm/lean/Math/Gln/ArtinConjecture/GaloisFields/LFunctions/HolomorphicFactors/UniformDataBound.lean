import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.HolomorphyStrip
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.GroupMeanBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {h : ℕ}

theorem norm_pos_of_places_ax (hax : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : 0 < nm p :=
  pow_pos (by have := hax.1 (pl p); omega) _

theorem one_le_cast_nm (hax : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (1 : ℝ) ≤ nm p := by
  exact_mod_cast norm_pos_of_places_ax hax p

theorem norm_sh (hax : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  simp [sh, Complex.norm_natCast_cpow_of_pos (norm_pos_of_places_ax hax p)]

theorem bd_sh (hax : B.toPlaces.HasBoundedNormMultiplicity) {a : B.P → ℂ} {K x y : ℝ} {u : ℂ} (hK : 0 ≤ K) (p : B.P)
    (ha : ‖a p‖ ≤ K * (nm p : ℝ) ^ x) (hxy : x - u.re ≤ y) : ‖sh a u p‖ ≤ K * (nm p : ℝ) ^ y := by
  rw [norm_sh hax]
  have h1 := one_le_cast_nm hax p
  calc ‖a p‖ * (nm p : ℝ) ^ (-u.re) ≤ K * (nm p : ℝ) ^ x * (nm p : ℝ) ^ (-u.re) := by gcongr
    _ = K * (nm p : ℝ) ^ (x - u.re) := by
      rw [mul_assoc, ← Real.rpow_add (by linarith), sub_eq_add_neg]
    _ ≤ K * (nm p : ℝ) ^ y := by gcongr

theorem theta_pos (c : Consts) : 0 < c.ϑ := by unfold Consts.ϑ; positivity

theorem theta_le (c : Consts) : c.ϑ ≤ 1 := by
  unfold Consts.ϑ
  rw [div_le_one (by positivity)]
  nlinarith

def IsUniformDataBound (W : TowerWithFamilies B) (c : Consts) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ π, B.rank π ≤ c.R → ∀ p, ‖W.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) ∧
    ∀ p, ‖W.φ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)

theorem exists_isUniformDataBound (hW : W.Ax c) : ∃ K, IsUniformDataBound W c K := by
  obtain ⟨K, h1, h2⟩ := hW.a4.b41
  refine ⟨max K 0, le_max_right _ _, fun π hπ p => ?_, fun p => ?_⟩
  · unfold TowerWithFamilies.dat off
    split_ifs
    · simp only [norm_zero]; positivity
    · exact (h1 π hπ p).trans (by gcongr; exact le_max_left _ _)
  · unfold TowerWithFamilies.φ off
    split_ifs
    · simp only [norm_zero]; positivity
    · exact (h2 p).trans (by gcongr; exact le_max_left _ _)

theorem norm_off_dt_le_mul_rpow {K : ℝ} (hb : IsUniformDataBound W c K) {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) {o : Option B.Form}
    (ho : o ∈ Y) (p : B.P) : ‖off W.S (dt B o) p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) := by
  match o, ho with
  | none, _ => exact hb.2.2 p
  | some π, ho =>
    have hr : B.rank π ≤ c.R := by
      rcases hY with rfl | rfl
      · obtain ⟨π', e, hr⟩ := ho
        cases e; exact hr
      · simp [Yφ] at ho
    exact hb.2.1 π hr p

theorem norm_az_le (hax : B.toPlaces.HasBoundedNormMultiplicity) (hbar : ∀ p : B.P, nm (bar p) = nm p) {K : ℝ} (hb : IsUniformDataBound W c K)
    {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) {ψ : Fin h → Option B.Form} (hψ : ∀ a, ψ a ∈ Y)
    {z : Fin h → ℂ} {r : ℝ} (hz : ∀ a, r ≤ (z a).re) (p : B.P) :
    ‖az W ψ z p‖ ≤ h * K * (nm p : ℝ) ^ (-c.ϑ - r) := by
  unfold az
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _a : Fin h, K * (nm p : ℝ) ^ (-c.ϑ - r) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine bd_sh hax hb.1 p (x := -c.ϑ) ?_ (by linarith [hz a])
        simpa [st, hbar] using norm_off_dt_le_mul_rpow hb hY (hψ a) (bar p)
    _ = _ := by simp [mul_assoc]

def aE (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ) (z : Fin h → ℂ) :
    B.P → ℂ :=
  let t : LineParameters h := (υ, 0, α)
  CoefficientwiseIntegralClaims.Θφ W i y' u t + (sh (az W ψ z) (-(u + CoefficientwiseIntegralClaims.lυ W i y' u t)) -
    sh (sh (az W ψ z) (-(u + CoefficientwiseIntegralClaims.lυ W i y' u t))) (CoefficientwiseIntegralClaims.lα W i y' t))

def aE' (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ) (z : Fin h → ℂ) :
    B.P → ℂ := st (aE W i ψ y' u υ α fun a => conj (z a))

theorem norm_aE_le (hax : B.toPlaces.HasBoundedNormMultiplicity) (hbar : ∀ p : B.P, nm (bar p) = nm p) {K : ℝ} (hb : IsUniformDataBound W c K)
    {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) {ψ : Fin h → Option B.Form} (hψ : ∀ a, ψ a ∈ Y)
    {y' : ℝ} (hy0 : 0 ≤ y') (hy : y' ≤ c.y) (hι : 0 ≤ W.ι i) (u : ℂ) (υ α : ℝ)
    {z : Fin h → ℂ} (hz : ∀ a, 2 * W.ι i ≤ (z a).re) (p : B.P) :
    ‖aE W i ψ y' u υ α z p‖ ≤ 2 * (h + 1) * K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  have hK := hb.1
  have hθ := theta_pos c
  have hy' : y' ≤ c.ϑ / 20 := hy
  let t : LineParameters h := (υ, 0, α)
  have e1 : (u + CoefficientwiseIntegralClaims.lυ W i y' u t).re = y' + W.ι i := by simp [CoefficientwiseIntegralClaims.lυ]
  have e2 : (CoefficientwiseIntegralClaims.lα W i y' t).re = 3 * y' + W.ι i := by simp [CoefficientwiseIntegralClaims.lα]
  have f1 : ‖sh W.φ (u + CoefficientwiseIntegralClaims.lυ W i y' u t) p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) :=
    bd_sh hax hK p (hb.2.2 p) (by rw [e1]; linarith)
  have f2 := bd_sh (u := CoefficientwiseIntegralClaims.lα W i y' t) (y := -c.ϑ / 2) hax hK p f1 (by rw [e2]; linarith)
  have f3 : ‖sh (az W ψ z) (-(u + CoefficientwiseIntegralClaims.lυ W i y' u t)) p‖ ≤ h * K * (nm p : ℝ) ^ (-c.ϑ / 2) :=
    bd_sh hax (by positivity) p (norm_az_le hax hbar hb hY hψ hz p) (by rw [Complex.neg_re, e1]; linarith)
  have f4 := bd_sh (u := CoefficientwiseIntegralClaims.lα W i y' t) (y := -c.ϑ / 2) hax (by positivity) p f3 (by rw [e2]; linarith)
  change ‖(sh W.φ (u + CoefficientwiseIntegralClaims.lυ W i y' u t) p - sh (sh W.φ (u + CoefficientwiseIntegralClaims.lυ W i y' u t)) (CoefficientwiseIntegralClaims.lα W i y' t) p) +
    (sh (az W ψ z) (-(u + CoefficientwiseIntegralClaims.lυ W i y' u t)) p -
      sh (sh (az W ψ z) (-(u + CoefficientwiseIntegralClaims.lυ W i y' u t))) (CoefficientwiseIntegralClaims.lα W i y' t) p)‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  linarith

theorem aE'_bd (hax : B.toPlaces.HasBoundedNormMultiplicity) (hbar : ∀ p : B.P, nm (bar p) = nm p) {K : ℝ} (hb : IsUniformDataBound W c K)
    {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) {ψ : Fin h → Option B.Form} (hψ : ∀ a, ψ a ∈ Y)
    {y' : ℝ} (hy0 : 0 ≤ y') (hy : y' ≤ c.y) (hι : 0 ≤ W.ι i) (u : ℂ) (υ α : ℝ)
    {z : Fin h → ℂ} (hz : ∀ a, 2 * W.ι i ≤ (z a).re) (p : B.P) :
    ‖aE' W i ψ y' u υ α z p‖ ≤ 2 * (h + 1) * K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  have := norm_aE_le hax hbar hb hY hψ hy0 hy hι u υ α (z := fun a => conj (z a))
    (fun a => by simpa using hz a) (bar p)
  simpa [aE', st, hbar] using this

theorem J_bd (hW : W.Ax c) {K : ℝ} (hb : IsUniformDataBound W c K) {y' : ℝ} (hy0 : 0 ≤ y') (hy : y' ≤ c.y) :
    ∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = y') → ∀ p,
      ‖W.J cf p‖ ≤ 2 * (cf.length : ℝ) * K * (nm p : ℝ) ^ (-c.ϑ / 2)
  | [], _, p => by simp [TowerWithFamilies.J]
  | ξ :: cf, hcf, p => by
    have ih := J_bd hW hb hy0 hy cf (fun η hη => hcf η (List.mem_cons_of_mem _ hη)) p
    obtain ⟨⟨hr, -⟩, hre⟩ := hcf ξ List.mem_cons_self
    have hy' : y' ≤ c.ϑ / 20 := hy
    have hθ := theta_pos c
    have g1 : ‖W.hm ξ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) :=
      bd_sh hW.pl hb.1 p (hb.2.1 _ (by rw [(hW.a4.star ξ.1).2.1]; exact hr) p)
        (by rw [Complex.neg_re, hre]; linarith)
    have g2 : ‖W.hp ξ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) :=
      bd_sh hW.pl hb.1 p (hb.2.1 _ hr p) (by rw [hre]; linarith)
    have e : W.J (ξ :: cf) p = (W.hm ξ p - W.hp ξ p) + W.J cf p := by simp [TowerWithFamilies.J, TowerWithFamilies.chg]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add g1 g2)) ih).trans (le_of_eq ?_))
    push_cast [List.length_cons]
    ring

theorem differentiable_az (hax : B.toPlaces.HasBoundedNormMultiplicity) (ψ : Fin h → Option B.Form) (p : B.P) :
    Differentiable ℂ fun z : Fin h → ℂ => az W ψ z p := by
  have hne : (nm p : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_of_places_ax hax p).ne'
  simp only [az, Finset.sum_apply, sh]
  exact Differentiable.fun_sum fun a _ =>
    ((differentiable_apply a).neg.const_cpow (Or.inl hne)).const_mul _

theorem differentiable_aE (hax : B.toPlaces.HasBoundedNormMultiplicity) (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ) (p : B.P) :
    Differentiable ℂ fun z : Fin h → ℂ => aE W i ψ y' u υ α z p := by
  have h1 := differentiable_az (W := W) hax ψ p
  simp only [aE, Pi.add_apply, Pi.sub_apply, sh]
  exact (((h1.mul_const _).sub ((h1.mul_const _).mul_const _))).const_add _

theorem aE'_cont (hax : B.toPlaces.HasBoundedNormMultiplicity) (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ) (p : B.P) :
    Continuous fun z : Fin h → ℂ => aE' W i ψ y' u υ α z p := by
  have h1 := (differentiable_aE (W := W) (i := i) hax ψ y' u υ α (bar p)).continuous
  exact Complex.continuous_conj.comp
    (h1.comp (continuous_pi fun a => Complex.continuous_conj.comp (continuous_apply a)))

theorem differentiable_aE_update (hax : B.toPlaces.HasBoundedNormMultiplicity) (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ) (p : B.P)
    (z : Fin h → ℂ) (k : Fin h) :
    Differentiable ℂ fun w => aE W i ψ y' u υ α (Function.update z k w) p :=
  (differentiable_aE hax ψ y' u υ α p).comp (hasFDerivAt_update z · |>.differentiableAt)

theorem differentiable_aE_prime_update (hax : B.toPlaces.HasBoundedNormMultiplicity) (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ) (p : B.P)
    (z : Fin h → ℂ) (k : Fin h) :
    Differentiable ℂ fun w => aE' W i ψ y' u υ α (Function.update z k w) p := by
  intro w
  have h1 := ((differentiable_aE_update (W := W) (i := i) hax ψ y' u υ α (bar p) (fun a => conj (z a)) k) (conj w)).conj_conj
  rw [Complex.conj_conj] at h1
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [aE', st, Function.comp_apply]
  congr 3
  funext a
  rcases eq_or_ne a k with rfl | hne <;> simp [*]

end ArtinGaloisProofs.GroupMeanBound
end
