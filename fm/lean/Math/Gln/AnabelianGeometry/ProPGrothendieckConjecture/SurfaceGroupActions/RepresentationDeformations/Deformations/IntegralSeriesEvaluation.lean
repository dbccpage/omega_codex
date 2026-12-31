import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ τ n : Type} [Fintype n] [DecidableEq n]
theorem mem_padicComplexInt_iff_norm_le_one (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm, PadicComplexInt, Valuation.mem_valuationSubring_iff]
  simp only [Valued.v.norm_def, PadicComplex.RankOne.hom_eq_embedding]
  rw [Valuation.embedding_restrict]
  exact NNReal.coe_le_one.symm
theorem padicComplexInt_norm_le_one (x : 𝓞_ℂ_[p]) : ‖(x : ℂ_[p])‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one _).1 x.2
theorem mem_jacobson_bot_of_norm_lt_one (x : 𝓞_ℂ_[p]) (h : ‖(x : ℂ_[p])‖ < 1) : x ∈ Ideal.jacobson (⊥ : Ideal 𝓞_ℂ_[p]) := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  rintro ⟨u, rfl⟩
  have e : ‖((u * u⁻¹ : 𝓞_ℂ_[p]ˣ) : 𝓞_ℂ_[p]).1‖ = 1 := by simp
  rw [Units.val_mul, MulMemClass.coe_mul, norm_mul] at e
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (padicComplexInt_norm_le_one _)).ne e
theorem mem_jacobson_bot_of_constantCoeff_eq_zero {O : Type} [CommRing O] [IsLocalRing O] (f : MvPowerSeries σ O) (h : MvPowerSeries.constantCoeff f = 0) :
    f ∈ Ideal.jacobson (⊥ : Ideal (MvPowerSeries σ O)) := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  intro u
  rw [MvPowerSeries.isUnit_iff_constantCoeff, h] at u
  exact not_isUnit_zero u
abbrev integralSeriesMap (p : ℕ) [Fact p.Prime] (σ : Type) : MvPowerSeries σ 𝓞_ℂ_[p] →+* PS p σ := MvPowerSeries.map (𝓞_ℂ_[p]).subtype
theorem integralSeriesMap_injective : Function.Injective (integralSeriesMap p σ) := fun _ _ h => funext fun I => Subtype.ext (congrFun h I)
theorem exists_integral_lift_of_isIntegralResiduallyTrivial (ρ : X.Q →* Matrix n n (PS p σ)) (f : IsIntegralResiduallyTrivial ρ) : ∃ u : X.Q →* GL n (MvPowerSeries σ 𝓞_ℂ_[p]), ∀ q, (u q).1.map (integralSeriesMap p σ) = ρ q := by
  let v : X.Q → Matrix n n (MvPowerSeries σ 𝓞_ℂ_[p]) := fun q => .of fun k l I => ⟨ρ q k l I, (mem_padicComplexInt_iff_norm_le_one _).2 ((f k l I).2 q).1⟩
  have e : ∀ q, (integralSeriesMap p σ).mapMatrix (v q) = ρ q := fun q => rfl
  have j : Function.Injective (integralSeriesMap p σ).mapMatrix (α := Matrix n n _) := Matrix.map_injective integralSeriesMap_injective
  exact ⟨MonoidHom.toHomUnits ⟨⟨v, j (by rw [e, map_one, map_one])⟩, fun x y => j (by rw [map_mul, e, e, e, map_mul])⟩, e⟩
theorem monoidHom_series_ext_of_generators {ρ ρ' : X.Q →* Matrix n n (PS p σ)} (f : ∀ k l I, Continuous fun q => ρ q k l I) (f' : ∀ k l I, Continuous fun q => ρ' q k l I)
    (h : ∀ i, ρ (X.z i) = ρ' (X.z i)) : ρ = ρ' := by
  refine MonoidHom.ext (mem_of_isClosed_of_generators_mem₄ (ρ.eqLocus ρ') ?_ h)
  convert isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun I => isClosed_eq (f k l I) (f' k l I)
  ext q
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun e k l I => congrArg (· k l I) e, fun e => Matrix.ext fun k l => funext (e k l)⟩
theorem vl_comp_generators {A : Type} [CommRing A] (u : X.Q →* GL n A) (i) : vl (u ∘ X.a) (u ∘ X.b) i = (u (X.z i)).1 := by cases i <;> rfl
theorem surfaceRelation_comp_eq_one {A : Type} [CommRing A] (u : X.Q →* GL n A) : rel (u ∘ X.a) (u ∘ X.b) = 1 := by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one]
omit [Fintype n] [DecidableEq n] in
theorem matrix_ext_of_constant_coeff {A B : Matrix n n (PS p Empty)} (h : ∀ k l, A k l 0 = B k l 0) : A = B :=
  Matrix.ext fun k l => funext fun I => Subsingleton.elim 0 I ▸ h k l
theorem isIntegralResiduallyTrivial_of_isSpecializationAt (ek : PowerSeriesEvaluationSubalgebra) {ρ : X.Q →* Matrix n n (PS p σ)} [Finite σ] [Nonempty n] (f : IsIntegralResiduallyTrivial ρ) {t ρ'} (h : IsSpecializationAt ρ t ρ') : IsIntegralResiduallyTrivial ρ' := by
  obtain ⟨r, a, b⟩ := ek.2 p X σ n ρ f t h.1
  rwa [show ρ' = r from MonoidHom.ext fun q => matrix_ext_of_constant_coeff fun k l => (h.2 q k l).unique (a.2 q k l)]
theorem at_of_hasSum_generators (ek : PowerSeriesEvaluationSubalgebra) {ρ : X.Q →* Matrix n n (PS p σ)} [Finite σ] [Nonempty n] (f : IsIntegralResiduallyTrivial ρ) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {ρ'} (f' : IsIntegralResiduallyTrivial ρ')
    (h : ∀ i k l, HasSum (fun I : σ →₀ ℕ => ρ (X.z i) k l I * I.prod fun i m => t i ^ m) (ρ' (X.z i) k l 0)) : IsSpecializationAt ρ t ρ' := by
  obtain ⟨r, a, b⟩ := ek.2 p X σ n ρ f t ht
  rwa [monoidHom_series_ext_of_generators (fun k l I => (f' k l I).1) (fun k l I => (b k l I).1) fun i => matrix_ext_of_constant_coeff fun k l => (h i k l).unique (a.2 _ k l)]
theorem eq_scalar_of_commute_constantCoeff {ρ : X.Q →* Matrix n n (PS p Empty)} (f : IsIntegralResiduallyTrivial ρ) (h : HasScalarCommutant₂ ρ) (Z : Matrix n n ℂ_[p])
    (z : ∀ i, Z * (ρ (X.z i)).map MvPowerSeries.constantCoeff = (ρ (X.z i)).map MvPowerSeries.constantCoeff * Z) : ∃ s, Z = scalar n s := by
  let c : PS p Empty →+* ℂ_[p] := MvPowerSeries.constantCoeff
  let r : X.Q →* Matrix n n ℂ_[p] := c.mapMatrix.toMonoidHom.comp ρ
  have rc : Continuous r := continuous_matrix fun k l => (f k l 0).1
  let D : Subgroup X.Q :=
    { carrier := {q | Z * r q = r q * Z}
      one_mem' := by simp
      mul_mem' := fun {x y} a b => by
        show _ = _
        rw [map_mul]
        exact Commute.mul_right a b
      inv_mem' := fun {x} a => Commute.units_inv_right (u := r.toHomUnits x) a }
  have e : c.mapMatrix (Z.map MvPowerSeries.C) = Z := by ext; simp [c]
  obtain ⟨s, w⟩ := h (Z.map MvPowerSeries.C) fun q => matrix_ext_of_constant_coeff fun k l => by
    have := mem_of_isClosed_of_generators_mem₄ D (isClosed_eq (continuous_const.mul rc) (rc.mul continuous_const)) z q
    refine congrFun (congrFun (show c.mapMatrix (Z.map MvPowerSeries.C * ρ q) = c.mapMatrix (ρ q * Z.map MvPowerSeries.C) from ?_) k) l
    rw [map_mul, map_mul, e]
    exact this
  refine ⟨c s, ?_⟩
  rw [← e, w]
  simp [diagonal_map]
def ThEv (t : σ → ℂ_[p]) (φ : MvPowerSeries σ 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) : Prop :=
  ∀ f, HasSum (fun I : σ →₀ ℕ => (f I : ℂ_[p]) * I.prod fun i m => t i ^ m) (φ f) ∧ ‖(φ f : ℂ_[p]) - f 0‖ < 1
theorem exists_series_evaluation_of_norm_lt_one (ek : PowerSeriesEvaluationSubalgebra) [Finite σ] {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) : ∃ φ, ThEv t φ := by
  obtain ⟨_, _, -, h⟩ := ek.1 p σ
  exact (h t ht).2
theorem ThEv.mon {t : σ → ℂ_[p]} {φ} (h : ThEv t φ) (I c) : (φ (MvPowerSeries.monomial I c) : ℂ_[p]) = c * I.prod fun i m => t i ^ m := by
  classical
  have e : ∀ J, MvPowerSeries.monomial I c J = if J = I then c else 0 := fun J => MvPowerSeries.coeff_monomial J I c
  refine (h _).1.unique ?_
  convert hasSum_single I fun J j => ?_
  · rw [e, if_pos rfl]
  · rw [e, if_neg j]; simp
theorem ThEv.c {t : σ → ℂ_[p]} {φ} (h : ThEv t φ) (c) : φ (MvPowerSeries.C c) = c := Subtype.ext (by simpa using h.mon 0 c)
theorem ThEv.x {t : σ → ℂ_[p]} {φ} (h : ThEv t φ) (i) : (φ (MvPowerSeries.X i) : ℂ_[p]) = t i := by
  simpa [MvPowerSeries.X] using h.mon (.single i 1) 1
theorem ThEv.jac {t : σ → ℂ_[p]} {φ} (h : ThEv t φ) (f) (z : MvPowerSeries.constantCoeff f = 0) : φ f ∈ Ideal.jacobson (⊥ : Ideal 𝓞_ℂ_[p]) :=
  mem_jacobson_bot_of_norm_lt_one _ (by simpa [show f 0 = 0 from z] using (h f).2)
theorem ThEv.series_eval_rename {t : τ → ℂ_[p]} (e : σ ↪ τ) {φ ψ} (h : ThEv t φ) (h' : ThEv (t ∘ e) ψ) (f) : φ (MvPowerSeries.rename e f) = ψ f := by
  refine Subtype.ext ((h _).1.unique (((Finsupp.mapDomain_injective e.injective).hasSum_iff fun I i => ?_).1 ?_))
  · rw [show MvPowerSeries.rename e f I = 0 from MvPowerSeries.coeff_rename_eq_zero e f i]; simp
  · convert (h' f).1 using 2 with I
    rw [Function.comp_apply, ← Finsupp.embDomain_eq_mapDomain, Finsupp.prod_embDomain,
      show MvPowerSeries.rename e f (I.embDomain e) = f I from MvPowerSeries.coeff_embDomain_rename e f I]
    rfl
end ProPGrothendieck.SurfaceGroupOuterActions.B
