import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Integrality

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Topology MumfordTateTateForms.LG Family Model

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {J Q : Type} [CommRing Q]
  {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ}
  {Z : LevelRing.Lin n g} {S : ThetaSystem Q Φ.ι g} {ev : Q →+* ℂ}

theorem Model.isRegularSeries_map {κ : Type} {R : Subring Q} {U : κ → MvPowerSeries (Fin g) Q} {h}
    (φ : Q →+* ℂ_[p]) (hφ : ∀ c ∈ R, ‖φ c‖ ≤ 1) (hU : ∀ i, HasCoeffsIn R (U i))
    (hh : h ∈ regular R U) : IsRegularSeries (fun i => map φ (U i)) (map φ h) := by
  have key {f} (hf : f ∈ polynomials R U) : IsRegularSeries (fun i => map φ (U i)) (map φ f) :=
    polynomials_le (A := (regularSeries fun i => map φ (U i)).toSubring.comap (map φ))
      (fun c _ => by rw [Subring.mem_comap, map_C]; exact isRegularSeries_C _)
      (isRegularSeries_self (U := fun i => map φ (U i))) hf
  obtain ⟨q, hq, h1, hhq⟩ := hh
  exact .of_mul (map_mul (map φ) h q ▸ key hhq) (key hq)
    (fun d => hφ _ (hasCoeffsIn_of_mem_regular hU (polynomials_le_regular hq) d)) (by simp [h1])

theorem HasTaylor.along {f : (Fin g → ℂ) → ℂ} {P} (h : HasTaylor f P) (a b : ℤ) :
    HasTaylor (fun v => f fun i => a * v (.inl i) + b * v (.inr i)) (along a b P) := by
  rw [along_apply]
  exact h.comp (fun i => ((hasTaylor_apply _).const_mul _).add ((hasTaylor_apply _).const_mul _))
    (by ext; simp)

variable (Φ r S y ev) in
structure SpecialisesTo : Prop where
  mem : y ∈ Φ.T
  theta_eq : ∀ i, map ev (S.theta i) = MumfordTateTateForms.tc (Φ.θ i y)
  weight_eq : ∀ j i, ev (S.weight j i) = r j i

namespace SpecialisesTo
variable (h : SpecialisesTo Φ r y S ev)
include h

theorem hasTaylor_theta (hΦ : Φ.Fam l) (i) : HasTaylor (Φ.θ i y) (map ev (S.theta i)) :=
  ⟨analyticAt_theta hΦ h.mem i 0, (h.theta_eq i).symm⟩

theorem hasTaylor_form (hΦ : Φ.Fam l) (j) : HasTaylor (form Φ r y j) (map ev (S.form j)) := by
  simpa only [ThetaSystem.form, map_sum, map_mul, map_C, h.theta_eq, h.weight_eq] using
    Model.hasTaylor_form (r := r) hΦ h.mem j

theorem hasTaylor_inv (hΦ : Φ.Fam l) (h1 : constantCoeff (S.form none) = 1) :
    HasTaylor (fun u => (form Φ r y none u)⁻¹) (map ev S.inv) := by
  have t := h.hasTaylor_form hΦ none
  have h0 : constantCoeff (map ev (S.form none)) ≠ 0 := by simp [h1]
  convert t.inv (t.constantCoeff_eq ▸ h0)
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one h0, ← map_mul, ThetaSystem.inv, invOfUnit_mul _ _ h1, map_one]

theorem hasTaylor_div (hΦ : Φ.Fam l) (h1 : constantCoeff (S.form none) = 1) {f P}
    (t : HasTaylor f (map ev P)) : HasTaylor (fun u => f u / form Φ r y none u) (map ev (P * S.inv)) := by
  rw [map_mul]
  exact t.mul (h.hasTaylor_inv hΦ h1)

theorem expands [Algebra ℚ Q] (hΦ : Φ.Fam l) {R : Subring Q} {F U} (L : S.HasLaw R F U) :
    (∀ i, Expands Φ ι r y (map (ι.comp ev) (U i)) (ratio Φ r y i)) ∧
    (∀ a, Expands Φ ι r y (map (ι.comp ev) (F.log a)) fun u => u a) ∧
    ∀ a, Expands Φ ι r y (map (ι.comp ev) (F.zeta a)) (MumfordTateTateForms.pd a (form Φ r y none) / form Φ r y none) := by
  have d {f P} := h.hasTaylor_div (f := f) (P := P) hΦ L.constantCoeff_form
  have e (a) : MumfordTateTateForms.tc (parameter Φ r y a) = map ev (S.parameter a) := (d (h.hasTaylor_form hΦ _)).2
  have key {f P P'} (k : subst S.parameter P = P') (t : HasTaylor f (map ev P')) :
      Expands Φ ι r y (map (ι.comp ev) P) f := by
    simp only [Expands, t.2, e, ← k, map_map]
    exact (map_subst L.isTangent.hasSubst P).symm
  refine ⟨fun i => key (L.subst_ratio i) (d (h.hasTaylor_theta hΦ i)),
    fun a => key (L.subst_log a) (by simpa using hasTaylor_apply a), fun a => key (L.subst_zeta a) (d ?_)⟩
  rw [map_pderiv]
  exact (h.hasTaylor_form hΦ none).pd a

end SpecialisesTo

section separated
variable (hΦ : Φ.Fam l) (hr : IsParameterSystem Φ r) {R : Subring Q} (ρ : Φ.Reg →+* Q)
  (hρ : ∀ f, ρ f ∈ R) {pt : J → Fin n → ℂ} {ev : J → Q →+* ℂ}
  (hinj : ∀ a b, (∀ s, ev s a = ev s b) → a = b) (hev : ∀ s f, ev s (ρ f) = f.1 (pt s))
  (hS : ∀ s, SpecialisesTo Φ r (pt s) S (ev s))
include hΦ hinj hS

include hr in
theorem Model.isNormalised : S.IsNormalised where
  value j := hinj _ _ fun s => by
    rw [← constantCoeff_map, ((hS s).hasTaylor_form hΦ j).constantCoeff_eq, form, hr.value _ (hS s).mem]
    simp
  deriv j k := hinj _ _ fun s => by
    rw [← constantCoeff_map, map_pderiv, (((hS s).hasTaylor_form hΦ j).pd k).constantCoeff_eq,
      partialDeriv_form_zero hΦ hr (hS s).mem]
    simp

include hev

theorem Model.additionFormula {i j} {c : Φ.ι × Φ.ι × Φ.ι × Φ.ι → Φ.Reg}
    (hc : ∀ y ∈ Φ.T, ∀ z w, Φ.θ i y (z + w) * Φ.θ j y (z - w) =
      ∑ q, (c q).1 y * (Φ.θ q.1 y z * Φ.θ q.2.1 y z * (Φ.θ q.2.2.1 y w * Φ.θ q.2.2.2 y w))) :
    S.AdditionFormula i j fun q => ρ (c q) := eq_of_map_eq hinj fun s => by
  have t (i) := ((hS s).hasTaylor_theta hΦ i).along
  simp only [map_mul, map_sum, map_C, map_along, hev]
  refine ((t i 1 1).mul (t j 1 (-1))).unique (.sum _ fun q : Φ.ι × Φ.ι × Φ.ι × Φ.ι =>
    (((t q.1 1 0).mul (t q.2.1 1 0)).mul ((t q.2.2.1 0 1).mul (t q.2.2.2 0 1))).const_mul _)
    (.of_forall fun v => ?_)
  simpa [Pi.add_def, sub_eq_add_neg] using hc _ (hS s).mem (fun i => v (.inl i)) fun i => v (.inr i)

include hρ

theorem Model.isQuadratic {f : (Fin n → ℂ) → (Fin g → ℂ) → ℂ} {P}
    (hf : ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, f y z = ∑ q, (c q).1 y * (Φ.θ q.1 y z * Φ.θ q.2 y z))
    (hP : ∀ s, HasTaylor (f (pt s)) (map (ev s) P)) : S.IsQuadratic R P := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun q => ρ (c q), fun _ => hρ _, eq_of_map_eq hinj fun s => ?_⟩
  have t := (hS s).hasTaylor_theta hΦ
  simp only [map_mul, map_sum, map_C, hev]
  exact (hP s).unique (.sum _ fun q : Φ.ι × Φ.ι => ((t q.1).mul (t q.2)).const_mul _)
    (.of_forall (hc _ (hS s).mem))

include hr

theorem Model.isOver : S.IsOver R where
  toIsNormalised := isNormalised hΦ hr hinj hS
  half := by
    obtain ⟨k, hk⟩ := dvd_of_mul_right_dvd hΦ.b_dvd.2.2
    let c : IntegersAwayFrom₂ K₀ Φ.b := ⟨(Φ.b : ℂ)⁻¹, Subring.subset_closure (.inl rfl)⟩
    refine ⟨ρ (algebraMap _ _ c) * k, mul_mem (hρ _) (natCast_mem _ _), hinj _ _ fun s => ?_⟩
    rw [map_mul, map_mul, hev, map_natCast, map_ofNat, map_one, mul_assoc,
      show (k * 2 : ℂ) = Φ.b by rw [hk]; push_cast; ring]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hΦ.b_dvd.2.1)
  weight_mem j i := by
    rw [hinj (S.weight j i) (ρ (algebraMap _ _ (r j i))) fun s => by rw [(hS s).weight_eq, hev]; rfl]
    exact hρ _
  quadrics := by
    obtain ⟨E, hE⟩ := exists_isQuadrics hΦ hr
    refine ⟨⟨fun i => ⟨_, hρ (E.origin i)⟩, fun i a => ⟨_, hρ (E.linear i a)⟩,
      fun i q => ⟨_, hρ (E.quadratic i q)⟩⟩, fun i => hinj _ _ fun s => ?_,
      fun i => eq_of_map_eq hinj fun s => ?_⟩
    · rw [← constantCoeff_map, ((hS s).hasTaylor_theta hΦ i).constantCoeff_eq, hev,
        hE.origin_eq _ (hS s).mem]
    have h1 := (isNormalised hΦ hr hinj hS).constantCoeff_form
    have x (a) := (hS s).hasTaylor_div hΦ h1 ((hS s).hasTaylor_form hΦ (some a))
    have v (i) := ((hS s).hasTaylor_div hΦ h1 ((hS s).hasTaylor_theta hΦ i)).sub
      (hasTaylor_const ((E.origin i).1 (pt s)))
    simp only [RingHom.comp_apply, Subring.coe_subtype, map_sub, map_mul, map_sum, map_C, hev]
    exact (v i).unique ((HasTaylor.sum _ fun a => (x a).const_mul _).sub
      (.sum _ fun q : Φ.ι × Φ.ι => ((v q.1).mul (v q.2)).const_mul _))
      ((eventually_form_ne_zero hΦ hr (hS s).mem).mono fun u hu => hE.solves _ (hS s).mem u hu i)
  addition i j :=
    let ⟨c, hc⟩ := hΦ.add i j
    ⟨_, fun q => hρ (c q), additionFormula hΦ ρ hinj hev hS hc⟩
  wronskian k i j := isQuadratic hΦ ρ hρ hinj hev hS (hΦ.wr k i j) fun s => by
    have t := (hS s).hasTaylor_theta hΦ
    simp only [map_sub, map_mul, map_pderiv]
    exact (((t i).pd k).mul (t j)).sub ((t i).mul ((t j).pd k))
  hessian k k' i := isQuadratic hΦ ρ hρ hinj hev hS (hΦ.hs k k' i) fun s => by
    have t := (hS s).hasTaylor_theta hΦ i
    simp only [map_sub, map_mul, map_pderiv]
    exact (t.mul ((t.pd k').pd k)).sub ((t.pd k).mul (t.pd k'))

theorem exists_hasLaw [Algebra ℚ Q] : ∃ F U, S.HasLaw R F U :=
  ⟨_, _, (Model.isOver hΦ hr ρ hρ hinj hev hS).hasLaw⟩

end separated

theorem IsModel.eq_map [Algebra ℚ Q] {R : Subring Q} {F U F' U'} (M : IsModel Φ ι r y F' U')
    (G : IsGoodFibre Φ ι r y Z) (h : SpecialisesTo Φ r y S ev) (L : S.HasLaw R F U) :
    (∀ i, U' i = map (ι.comp ev) (U i)) ∧ (∀ i, F'.quasiLog i = map (ι.comp ev) (F.quasiLog i)) ∧
      ∀ a, F'.add a = map (ι.comp ev) (F.add a) := by
  obtain ⟨hU, hl, hz⟩ := h.expands (ι := ι) G.fam.choose_spec.2 L
  have el (a) := G.eq_of_expands (M.expands_log a) (hl a)
  have ez (a) := G.eq_of_expands (M.expands_zeta a) (hz a)
  have H := M.isOver_top
  have s := hasSubst_of_constantCoeff_zero L.isOver.constantCoeff_add
  refine ⟨fun i => G.eq_of_expands (M.expands_ratio i) (hU i), fun i => ?_,
    congrFun (H.isTangent_log.eq_of_subst_eq (hasSubst_of_constantCoeff_zero H.constantCoeff_add)
      (s.map _) fun a => ?_)⟩
  · induction i using Fin.addCases <;>
      simp only [ThetaLaw.quasiLog, Fin.append_left, Fin.append_right, el, ez]
  · rw [H.log_add, el, ← map_subst s, L.isOver.log_add]
    simp only [left_eq_along, right_eq_along, map_add, map_along]

end MainClauses.AnabelianReciprocity.ProP.Comparison
