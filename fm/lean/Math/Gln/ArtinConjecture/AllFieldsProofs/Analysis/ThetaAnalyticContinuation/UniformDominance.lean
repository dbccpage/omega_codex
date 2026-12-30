import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.MeasureCoefficientBound
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.WeakLimits
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionRules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.PoleMeasureCoefficients
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
  {b : ℤ}

theorem under_scalar {X : Type} {𝔅 : Set (X → ℂ_[p])} {c : ℝ} (c0 : 0 ≤ c) {f : X → A} (hf : Under 𝔅 c f) {a : C} (ha : ‖a‖ ≤ 1) :
    Under 𝔅 c fun x => a • f x := by
  let L : A →ₗ[ℂ_[p]] A :=
    { toFun := fun v => a • v
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun t v => by
        rw [RingHom.id_apply, algebra_compatible_smul C t v, algebra_compatible_smul C t (a • v), smul_smul, smul_smul, mul_comm] }
  have le : ∀ v, ‖L v‖ ≤ 1 * ‖v‖ := fun v => by
    show ‖a • v‖ ≤ _
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  exact (hf.map (L.mkContinuous 1 le)).mono ((mul_le_mul_of_nonneg_right (L.mkContinuous_norm_le zero_le_one le) c0).trans_eq (one_mul c))

theorem under_sum {X κ : Type} {𝔅 : Set (X → ℂ_[p])} {c : ℝ} (c0 : 0 ≤ c) (s : Finset κ) {f : κ → X → A}
    (hf : ∀ i ∈ s, Under 𝔅 c (f i)) : Under 𝔅 c fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact BoundedFunctionSets.zero c0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem under_ev (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) {m : Emb p K → ℤ} (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ) :
    ∃ h c, 0 ≤ c ∧ ∀ (α : Pole p (F.Idx N)) (χ : Chars G C),
      Under (doms N K P.s h) c fun x => (algHom m x.det : ℂ_[p])⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ := by
  obtain ⟨M, hM⟩ := hι.point.bdd
  obtain ⟨c₀, coef⟩ := coef_poleMeasure Z hρ
  obtain ⟨h, c, dom⟩ := Par.coef_dom K (R := Λ) (A := A) P ι hι.point.bdd hι.ok big
  refine ⟨h, ‖((p : ℂ_[p]) ^ c₀)⁻¹‖ * |c|, by positivity, fun α χ => ?_⟩
  have (W : OpenSubgroup G) : Finite (G ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen
  let _ (W : OpenSubgroup G) : Fintype (G ⧸ W.toSubgroup) := Fintype.ofFinite _
  refine Under.of_tendsto (l := (atBot : Filter (OpenSubgroup G))) (φ := fun U x => ∑ q : G ⧸ U.toSubgroup,
    (χ q.out : C) • (algHom m x.det : ℂ_[p])⁻¹ • ι ((Iwasawa.proj U (poleMeasure Z α (P.hk ρ 1 x))).coeff q))
    (.of_forall fun U => under_sum (by positivity) _ fun q _ => under_scalar (by positivity) ?_ (Chars.norm_eq_one χ q.out).le) fun x => ?_
  · refine BoundedFunctionSets.of_eq (BoundedFunctionSets.const_smul ((dom _ (coef U q.out α)).mono (le_abs_self c)) ((p : ℂ_[p]) ^ c₀)⁻¹) fun x => ?_
    simp only [Pi.smul_apply, QuotientGroup.out_eq', map_mul, map_pow, map_natCast]
    rw [← map_natCast (algebraMap ℂ_[p] A), ← map_pow, ← Algebra.smul_def, smul_comm _ ((p : ℂ_[p]) ^ c₀),
      inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne _))]
  · refine ((Integ.tendsto_riemannSum_integral hM (p := p) (Chars.continuous_val χ) (poleMeasure Z α (P.hk ρ 1 x))).const_smul (algHom m x.det : ℂ_[p])⁻¹).congr fun U => ?_
    rw [Integ.riemannSum₃, Integ.S_mapDomain, show ∀ (f : G ⧸ U.toSubgroup → C) (y : MonoidAlgebra Λ (G ⧸ U.toSubgroup)),
      Integ.S ι f y = y.coeff.sum fun g a => f g • ι a from fun _ _ => rfl, Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _

variable (C) in
def algebraicCharacterBaseChange (m : Emb p K → ℤ) : Chars Kˣ C :=
  ⟨(Units.map (algebraMap ℂ_[p] C).toMonoidHom).comp (algHom m).toMonoidHom,
    ((continuous_algebraMap ℂ_[p] C).units_map _).comp (algHom m).continuous⟩

variable (C S ι P ρ Z) in
def fs (α : Pole p (F.Idx N)) (χ : Chars G C) (x : GL (Fin N) K) : A :=
  (χ (S.π (Matrix.GeneralLinearGroup.det x)) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ

theorem thetaU_eq (χ : Chars G C) : thetaU (C := C) S ι P ρ Z χ = ∑' α, tt F P.s (fs C S ι P ρ Z α χ) α := rfl

set_option maxHeartbeats 1000000 in
theorem under_fs (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) {m : Emb p K → ℤ} (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ)
    {U : Set (Chars G C)} (hU : U ⊆ hyp C S.π (cmType K P.s) m) (af : Chars.Affinoid ((fun χ : Chars G C => χ.comp S.π) '' U)) :
    ∃ h c, 0 ≤ c ∧ ∀ (α : Pole p (F.Idx N)), ∀ χ ∈ U, Under (doms N K P.s h) c (fs C S ι P ρ Z α χ) := by
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  let W : Set (Chars Kˣ C) := (fun χ : Chars G C => algebraicCharacterBaseChange C m / χ.comp S.π) '' U
  have n1 (χ : Chars G C) (u : Kˣ) : ‖(χ (S.π u) : C)‖ = 1 := Chars.norm_eq_one χ _
  have val (χ : Chars G C) (u : Kˣ) : ((algebraicCharacterBaseChange C m / χ.comp S.π) u : C) = (algebraicCharacterBaseChange C m u : C) / χ (S.π u) := by
    rw [← Units.val_div_eq_div_val]; rfl
  have hW : Chars.Affinoid W := by
    refine ⟨fun u => ⟨‖(algebraicCharacterBaseChange C m u : C)‖, ?_⟩, fun ε hε => ?_⟩
    · rintro _ ⟨χ, -, rfl⟩
      rw [val, norm_div, n1, div_one]
    · filter_upwards [af.equi ε hε, Metric.nhds_basis_closedBall.tendsto_right_iff.1
        ((Units.continuous_val.comp (map_continuous (algebraicCharacterBaseChange C m))).tendsto 1) ε hε] with u hu hu' ψ hψ
      obtain ⟨χ, hχ, rfl⟩ := hψ
      have h1 : ‖(χ (S.π u) : C) - 1‖ ≤ ε := hu _ ⟨χ, hχ, rfl⟩
      have h2 : ‖(algebraicCharacterBaseChange C m u : C) - 1‖ ≤ ε := by simpa [dist_eq_norm] using hu'
      rw [val, show (algebraicCharacterBaseChange C m u : C) / χ (S.π u) - 1 = ((algebraicCharacterBaseChange C m u : C) - 1 - ((χ (S.π u) : C) - 1)) / χ (S.π u) by
        rw [sub_sub_sub_cancel_right, sub_div, div_self (Units.ne_zero _)], norm_div, n1, div_one, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rwa [norm_neg]))
  obtain ⟨h, c, c0, dom⟩ := under_ev (F := F) (C := C) (Z := Z) hρ hι big
  obtain ⟨h', le, k⟩ := ((eventually_ge_atTop h).and (under_char (N := N) (s := P.s) hW <| by
    rintro _ ⟨χ, hχ, rfl⟩ σ hσ
    rw [wt_div, wt_map (algHom m) (algebraMap ℂ_[p] C) (continuous_algebraMap _ _)
      (fun a => (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C a).symm) (η := ⇑(algebraicCharacterBaseChange C m)) (fun u => rfl),
      (isAlg_algHom m).1, (isAlg_algHom m).2, map_intCast, hU hχ σ hσ, sub_self])).exists
  let AC : C →L[ℂ_[p]] A := (IsScalarTower.toAlgHom ℂ_[p] C A).toLinearMap.mkContinuous ‖(1 : A)‖ fun a => by
    show ‖algebraMap C A a‖ ≤ _
    rw [norm_algebraMap, mul_comm]
  refine ⟨h', ‖AC‖ * 1 * c, by positivity, fun α χ hχ => ?_⟩
  refine BoundedFunctionSets.of_eq (((k _ ⟨χ, hχ, rfl⟩).map AC).under_doms_mul ((dom α χ).under_doms_mono le)) fun x => ?_
  show algebraMap C A _ * _ = _
  by_cases z : P.hk ρ 1 x = 0
  · have z' : ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ = 0 := by
      have : poleMeasure Z α (P.hk ρ 1 x) = 0 := Iwasawa.ext fun U => MonoidAlgebra.coeff_injective <| Finsupp.ext fun q => by
        induction q using QuotientGroup.induction_on with
        | _ g => rw [poleMeasure_spec, z, map_zero, map_zero]; simp
      rw [this]
      simpa using ev_algebraMap (p := p) ι (0 : Λ) χ
    simp [fs, z']
  have mem : x ∈ Vec.cpt K N := by
    rw [Par.hk] at z
    split_ifs at z with e
    · obtain ⟨g, hg, g', hg', e⟩ := e
      exact Overconvergence.mem_cpt (o := P.o) (by rw [e, mul_one]; exact mul_mem hg hg')
    · exact absurd rfl z
  rw [Set.indicator_of_mem mem, val, ← Algebra.smul_def, fs]
  dsimp only
  rw [ algebra_compatible_smul C (algHom m _ : ℂ_[p])⁻¹, smul_smul]
  congr 1
  show algebraMap ℂ_[p] C (algHom m _ : ℂ_[p]) / _ * _ = _
  rw [div_mul_eq_mul_div, ← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one, one_div]

theorem hol_thetaU (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) (hb : P.big ≤ b) {m : Emb p K → ℤ} (hm : ∀ σ ∈ cmType K P.s, b ≤ m σ) :
    HolOn (hyp C S.π (cmType K P.s) m) (thetaU (C := C) S ι P ρ Z) := by
  intro U hU af
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨h, c, c0, dom⟩ := under_fs (F := F) (Z := Z) hρ hι (fun σ hσ => hb.trans (hm σ hσ)) hU (af.comp S.π)
  obtain ⟨β, β0, hβ⟩ := tt_null N h F P.s A
  refine (UnifLim.tsum (M := Chars.monomials G C) (F := fun α χ => tt F P.s (fs C S ι P ρ Z α χ) α) (fun α => ?_) fun ε hε => ?_).approx
  · refine UnifLim.of_approx c fun ε hε => ?_
    obtain ⟨n, hn⟩ := (tt_approx N h F P.s A hε).exists
    refine ⟨fun χ => (dirac N F P.s n).sum fun x v => v α • fs C S ι P ρ Z α χ x, ?_, fun χ hχ => hn c _ (dom α χ hχ) α⟩
    refine UnifLim.sum _ fun x _ => ?_
    have k : Chars.Approx U fun χ : Chars G C => fs C S ι P ρ Z α χ x :=
      (((Chars.Approx.apply (U := U) (S.π (Matrix.GeneralLinearGroup.det x))⁻¹).smul af (hι.point.hol_ev (p := p) _ U af)).congr
        fun χ _ => by rw [fs, map_inv, Units.val_inv_eq_inv_val])
    exact (((Chars.Approx.const (U := U) (algebraMap ℂ_[p] C ((dirac N F P.s n) x α))).smul af k).congr
      fun χ _ => algebraMap_smul C _ _).unif
  · have : Tendsto (fun α => c * β α) cofinite (𝓝 0) := by simpa using β0.const_mul c
    filter_upwards [this.eventually (eventually_le_nhds hε)] with α hα χ hχ
    exact (hβ c _ (dom α χ hχ) α).trans hα

theorem bdd_thetaU (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) (hb : P.big ≤ b) {m : Emb p K → ℤ} (hm : ∀ σ ∈ cmType K P.s, b ≤ m σ)
    {r : ℝ} (hr : r < 1) : ∃ M : ℝ, ∀ χ ∈ hyp C S.π (cmType K P.s) m ∩ Chars.ball C E.D r, ‖thetaU (C := C) S ι P ρ Z χ‖ ≤ M := by
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have af : Chars.Affinoid ((fun χ : Chars G C => χ.comp S.π) '' (hyp C S.π (cmType K P.s) m ∩ Chars.ball C E.D r)) := by
    refine ⟨fun u => ⟨1, ?_⟩, fun ε hε => ?_⟩
    · rintro _ ⟨χ, -, rfl⟩; exact (Chars.norm_eq_one χ _).le
    let D : Subgroup G := E.D
    obtain ⟨V, hV, sub⟩ := (mem_nhds_subtype (D : Set G) (1 : D) _).1 ((Chars.affinoid_ball (p := p) (G := D) (C := C) hr).equi ε hε)
    filter_upwards [(map_continuous S.π).tendsto' 1 1 (map_one _) hV,
      (Units.continuous_val.tendsto' (1 : Kˣ) (1 : K) rfl).eventually (Metric.ball_mem_nhds (1 : K) one_pos)] with u hu hu' ψ hψ
    obtain ⟨χ, ⟨-, hχ⟩, rfl⟩ := hψ
    have n : ‖(u : K)‖ = 1 := by
      have : ‖((u : K) - 1)‖ < ‖(1 : K)‖ := by simpa [dist_eq_norm] using hu'
      have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne
      rw [sub_add_cancel, max_eq_right this.le, norm_one] at e
      exact e
    exact sub (a := ⟨S.π u, S.mem u n⟩) hu (χ.comp ⟨D.subtype, continuous_subtype_val⟩) fun d _ => hχ _ d.2
  obtain ⟨h, c, c0, dom⟩ := under_fs (F := F) (Z := Z) hρ hι (fun σ hσ => hb.trans (hm σ hσ)) Set.inter_subset_left af
  obtain ⟨β, β0, hβ⟩ := tt_null N h F P.s A
  obtain ⟨M, hM⟩ := β0.bddAbove_range_of_cofinite
  refine ⟨c * max M 0, fun χ hχ => ?_⟩
  rw [thetaU_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg c0 (le_max_right _ _)) fun α =>
    (hβ c _ (dom α χ hχ) α).trans (mul_le_mul_of_nonneg_left ((hM ⟨α, rfl⟩).trans (le_max_left _ _)) c0)

end ThetaMeasures.MeasureCoefficientBound.PoleMeasureCoefficients
