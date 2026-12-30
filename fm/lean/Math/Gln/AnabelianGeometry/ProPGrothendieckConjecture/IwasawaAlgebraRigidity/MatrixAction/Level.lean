import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.GroupAlgebraSeriesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.WeightExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.CharacterExistence

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
theorem mem_twistedContinuousCocycles_iff {θ c : G → ℂ_[p]} : c ∈ TwistedContinuousCocycles θ ↔ Continuous c ∧ ∀ u v, c (u * v) = c u + θ u * c v := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul s _ _ a => exact ⟨a.1.const_smul s, fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩, fun h => Submodule.subset_span h⟩
theorem exists_surjective_padicInt_hom_same_ker [Pf G] (hp : p ≠ 2) {χ : G →* ℤ_[p]ˣ} (c : Continuous χ) (h : ∀ u, ‖(χ u : ℤ_[p]) - 1‖ < 1) (n : ∃ u, χ u ≠ 1) : ∃ κ : G →ₜ* Multiplicative ℤ_[p], Function.Surjective κ ∧ ∀ u, χ u = 1 ↔ κ u = 1 := by
  obtain ⟨lg, l⟩ := (padic_log_existence p).1
  obtain ⟨f, f1, f2⟩ := NumberFieldCase₂.exists_continuous_log_hom_padicInt_units l
  have k : ∀ u, χ u = 1 ↔ (f (χ u)).toAdd = 0 := fun u => ⟨fun e => by simp [e], fun e => NumberFieldCase₂.padicInt_unit_eq_one_of_isOfFinOrder hp (by
    have := f2 (χ u)
    rw [e, map_zero, eq_comm, ((padic_log_existence p).2 lg l).2.1 _ ((NumberFieldCase₂.norm_padicIntToPadicComplex₃ _).trans (PadicInt.norm_units _))] at this
    exact Units.isOfFinOrder_val.1 ((Function.Injective.isOfFinOrder_iff (f := (NumberFieldCase₂.padicIntToPadicComplex₆ p).toMonoidHom) NumberFieldCase₂.isometry_padicIntToPadicComplex.injective).1 this)) ((PadicInt.norm_lt_one_iff_dvd _).1 (h u))⟩
  have c1 : Continuous fun u => (f (χ u)).toAdd := continuous_toAdd.comp (f1.comp c)
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c1.norm.continuousOn
  have g0 : ((f (χ g)).toAdd : ℚ_[p]) ≠ 0 := fun e => n.elim fun u a => a ((k u).2 (norm_le_zero_iff.1 ((hg trivial).trans_eq (norm_eq_zero.2 (PadicInt.coe_eq_zero.1 e)))))
  obtain ⟨a, ha⟩ : ∃ a : G → ℤ_[p], ∀ u, (a u : ℚ_[p]) = (f (χ u)).toAdd / (f (χ g)).toAdd := ⟨fun u => ⟨_, by rw [norm_div]; exact div_le_one_of_le₀ (hg trivial) (norm_nonneg _)⟩, fun _ => rfl⟩
  have ca : Continuous a := continuous_induced_rng.2 (((continuous_subtype_val.comp c1).div_const _).congr fun u => (ha u).symm)
  let κ : G →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun u => ofAdd (a u)) fun u v => congrArg ofAdd (PadicInt.ext (by simp [ha, add_div])), continuous_ofAdd.comp ca⟩
  have k1 : κ g = ofAdd 1 := congrArg ofAdd (PadicInt.ext ((ha g).trans (div_self g0)))
  have k2 : ∀ u, χ u = 1 ↔ a u = 0 := fun u => by rw [k, ← PadicInt.coe_eq_zero (x := a u), ha, div_eq_zero_iff, or_iff_left g0, PadicInt.coe_eq_zero]
  refine ⟨κ, fun a => ?_, k2⟩
  exact PadicInt.denseRange_natCast.induction_on (p := fun a => ofAdd a ∈ Set.range κ) a.toAdd ((isCompact_range κ.continuous).isClosed.preimage continuous_ofAdd) fun m => ⟨g ^ m, by rw [map_pow, k1, ← ofAdd_nsmul]; simp⟩
variable (κ : G →ₜ* Multiplicative ℤ_[p])
def nzL (j : ℕ) : Set (G →* ℂ_[p]) := {θ ∈ PPowerOrderCharacters p G | ∀ u, θ u = 1 ↔ (p : ℤ_[p]) ^ j ∣ (κ u).toAdd}
variable {κ} (s : Function.Surjective κ) {g : G} (hg : κ g = ofAdd 1)
include s hg
theorem character_eq_pow_appr {θ : G →* ℂ_[p]} (z : ∀ u, κ u = 1 → θ u = 1) {k} (e : θ ^ p ^ k = 1) (u : G) : θ u = θ g ^ (κ u).toAdd.appr k := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 ((κ u).toAdd.appr_spec k)
  obtain ⟨w, hw⟩ := s (ofAdd a)
  have := z ((g ^ (κ u).toAdd.appr k * w ^ p ^ k)⁻¹ * u) (toAdd.injective (by simp [hg, hw, ← ha]; ring))
  generalize (κ u).toAdd.appr k = m at this
  rw [← mul_inv_cancel_left (g ^ m * w ^ p ^ k) u, map_mul, this, map_mul, map_pow, map_pow, show θ w ^ p ^ k = 1 from DFunLike.congr_fun e w]
  simp
theorem forAlmostAllCyclotomicCharacters_iff_eventually {χ : G →* ℤ_[p]ˣ} (k : ∀ u, χ u = 1 ↔ κ u = 1) {T} : ForAlmostAllCyclotomicCharacters χ T ↔ ∀ᶠ j in atTop, ∀ θ ∈ nzL κ j, T θ := by
  have pg : ∀ j, (κ (g ^ p ^ j)).toAdd = p ^ j := fun j => by simp [hg]
  refine ⟨fun h => (h.eventually_all.2 fun θ a => ?_ : ∀ᶠ j in atTop, ∀ θ ∈ _, θ ∉ nzL κ j).mono fun j b θ c => by_contra fun n => b θ ⟨c.1, fun u e => (c.2 u).2 (by simp [(k u).1 e]), n⟩ c, fun h => ?_⟩
  · obtain ⟨i, e⟩ := a.1.2
    filter_upwards [eventually_gt_atTop i] with j l c
    have := (c.2 (g ^ p ^ i)).1 ((map_pow _ _ _).trans (DFunLike.congr_fun e g))
    rw [pg, pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit] at this
    omega
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  refine Set.Finite.of_finite_image (f := fun θ => θ g) ((Polynomial.nthRoots (p ^ J) (1 : ℂ_[p])).finite_toSet.subset ?_) fun θ a θ' a' e => ?_
  · rintro _ ⟨θ, a, rfl⟩
    obtain ⟨i, e⟩ := a.1.2
    obtain ⟨j, l, o⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one (show θ g ^ p ^ i = 1 from DFunLike.congr_fun e g))
    refine (Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos _)).2 (orderOf_dvd_iff_pow_eq_one.1 (o ▸ pow_dvd_pow p (le_of_not_ge fun q => a.2.2 (hJ j q θ ⟨a.1, fun u => ?_⟩))))
    rw [character_eq_pow_appr s hg (fun u e => a.2.1 u ((k u).2 e)) e, ← orderOf_dvd_iff_pow_eq_one, o, dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ l).trans (Ideal.mem_span_singleton.1 ((κ u).toAdd.appr_spec i))),
      ← Int.cast_natCast ((κ u).toAdd.appr i), PadicInt.pow_p_dvd_int_iff]
    norm_cast
  · obtain ⟨i, b⟩ := a.1.2
    obtain ⟨i', b'⟩ := a'.1.2
    ext u
    rw [character_eq_pow_appr s hg (fun u e => a.2.1 u ((k u).2 e)) (k := i + i') (by rw [pow_add, pow_mul, b, one_pow]), character_eq_pow_appr s hg (fun u e => a'.2.1 u ((k u).2 e)) (k := i + i') (by rw [pow_add, pow_mul', b', one_pow]), show θ g = θ' g from e]
omit s hg
def restrictPadicHom (κ : G →ₜ* Multiplicative ℤ_[p]) (D : Subgroup G) : D →ₜ* Multiplicative ℤ_[p] := ⟨κ.toMonoidHom.comp D.subtype, κ.continuous.comp continuous_subtype_val⟩
def padicLayerSubgroup (κ : G →ₜ* Multiplicative ℤ_[p]) (j : ℕ) : Subgroup G := (Ideal.span {(p : ℤ_[p]) ^ j}).toAddSubgroup.toSubgroup.comap κ.toMonoidHom
theorem nz_H {j u} : u ∈ padicLayerSubgroup κ j ↔ (p : ℤ_[p]) ^ j ∣ (κ u).toAdd := Ideal.mem_span_singleton
theorem nz_Ho (j) : IsOpen (padicLayerSubgroup κ j : Set G) := by
  have : (padicLayerSubgroup κ j : Set G) = (fun u => (κ u).toAdd) ⁻¹' Metric.closedBall 0 ((p : ℝ) ^ (-j : ℤ)) := Set.ext fun u => by
    rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]; rfl
  exact this ▸ (IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).preimage (continuous_toAdd.comp κ.continuous)
theorem nz_res {D : Subgroup G} {j θ} (h : θ ∈ nzL κ j) : θ.comp D.subtype ∈ nzL (restrictPadicHom κ D) j :=
  ⟨⟨h.1.1.comp_continuous continuous_subtype_val, h.1.2.imp fun _ e => MonoidHom.ext fun u => DFunLike.congr_fun e u.1⟩, fun u => h.2 u.1⟩
theorem nz_ext [IsTopologicalGroup G] {D : Subgroup G} (s : Function.Surjective (restrictPadicHom κ D)) {j θ} (h : θ ∈ nzL (restrictPadicHom κ D) j) : ∃ θ' ∈ nzL κ j, θ'.comp D.subtype = θ := by
  let l := (restrictPadicHom κ D).toMonoidHom.liftOfRightInverse _ (Function.rightInverse_surjInv s) ⟨θ.toHomUnits, fun u e => Units.ext ((h.2 u).2 (by simp [show restrictPadicHom κ D u = 1 from e]))⟩
  let θ' := (Units.coeHom _).comp (l.comp κ.toMonoidHom)
  have e : ∀ (u : G) (d : D), restrictPadicHom κ D d = κ u → θ' u = θ d := fun u d e => congrArg Units.val ((congrArg l e.symm).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ d))
  have k : ∀ u, θ' u = 1 ↔ (p : ℤ_[p]) ^ j ∣ (κ u).toAdd := fun u => (s (κ u)).elim fun d a => by rw [e u d a, h.2, a]
  refine ⟨θ', ⟨⟨(IsLocallyConstant.iff_exists_open _).2 fun u => ⟨(u⁻¹ * ·) ⁻¹' padicLayerSubgroup κ j, (nz_Ho j).preimage (by fun_prop), by simp, fun v a => ?_⟩, j, MonoidHom.ext fun u => ?_⟩, k⟩, MonoidHom.ext fun d => e _ d rfl⟩
  · rw [← mul_inv_cancel_left u v, map_mul, (k _).2 (nz_H.1 a), mul_one]
  · exact (map_pow _ _ _).symm.trans ((k _).2 (by simp))
theorem constantCoeff_linear_substitution {n} (γ : Matrix (Fin n) (Fin n) ℚ_[p]) (f : MvPowerSeriesOverPadicSeries p n) : MvPowerSeries.constantCoeff (ls γ f) = MvPowerSeries.constantCoeff f := by
  have z : ∀ i, MvPowerSeries.constantCoeff (lf (γ.transpose i)) = 0 := fun i => by simp [lf, Algebra.smul_def]
  have h := MvPowerSeries.hasSubst_of_constantCoeff_zero z
  have := MvPowerSeries.constantCoeff_subst_eq_zero h z (f := f - .C (MvPowerSeries.constantCoeff f)) (by simp)
  rw [MvPowerSeries.subst_sub h, map_sub, sub_eq_zero, MvPowerSeries.subst_C] at this
  simpa [ls] using this
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
