import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.MeasureTheory
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceSumConvergence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem det_adelicUnipotent_eq_one {k : Type} [Field k] [NumberField k] {r : ℕ} (u : AdelicUpperUnipotent k r) : (u.1.val).det = 1 := by
  have h : AdelicUpperUnipotent k r ≤ (Matrix.GeneralLinearGroup.det : RamanujanSelberg.G k r →* (RamanujanSelberg.Ad k)ˣ).ker := by
    unfold AdelicUpperUnipotent
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_of_upperTriangular hu.1]
    simp [hu.2]
  have h2 := h u.2
  rw [MonoidHom.mem_ker] at h2
  have h3 := congrArg Units.val h2
  rwa [Matrix.GeneralLinearGroup.val_det_apply] at h3

section
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def abD (d : RamanujanSelberg.Ad k) : ℝ := (∏ᶠ w : RamanujanSelberg.Pl k, ‖d.2 w‖) * ∏ w : InfinitePlace k,
  ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (d.1 w)‖ ^ 2

theorem localAbsDet_eq_norm_det (x : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : localAbsDet x w = ‖((x.val).det).2 w‖ := by
  unfold localAbsDet
  congr 1
  exact (RingHom.map_det _ _).symm

theorem det_complex_component (x : RamanujanSelberg.G k r) (w : InfinitePlace k) : (cI w x).det =
    InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) ((x.val).det.1 w) := by
  let φ : RamanujanSelberg.Ad k →+* ℂ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
    ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))
  exact (RingHom.map_det φ x.val).symm

theorem ab_eq (x : RamanujanSelberg.G k r) : ab x = abD (x.val).det := by
  unfold ab abD
  simp only [localAbsDet_eq_norm_det, det_complex_component]
end
section
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem det_trans (a : RationalGeneralLinear k r) (u u' : AdelicUpperUnipotent k r) : ((u'.1⁻¹ * a.1 * u.1).val).det = (a.1.val).det := by
  have h1 : (u'.1⁻¹.val).det = 1 := det_adelicUnipotent_eq_one ⟨u'.1⁻¹, (AdelicUpperUnipotent k r).inv_mem u'.2⟩
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_adelicUnipotent_eq_one u, h1, one_mul, mul_one]

theorem adelicAbs_algebraMap_eq_one (d : k) (hd : d ≠ 0) : abD (algebraMap k (RamanujanSelberg.Ad k) d) = 1 := by
  unfold abD
  have hf : ∀ w : RamanujanSelberg.Pl k, ‖(algebraMap k (RamanujanSelberg.Ad k) d).2 w‖ = FinitePlace.mk w d := fun w => rfl
  have hi : ∀ w : InfinitePlace k, ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
      ((algebraMap k (RamanujanSelberg.Ad k) d).1 w)‖ ^ 2 = w d ^ w.mult := fun w => by
    have hm : w.mult = 2 := by
      unfold InfinitePlace.mult
      rw [if_neg (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w))]
    rw [hm, InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
    show ‖InfinitePlace.Completion.extensionEmbedding w (d : w.Completion)‖ ^ 2 = _
    rw [InfinitePlace.Completion.extensionEmbedding_coe, InfinitePlace.norm_embedding_eq]
    rfl
  have hF : ∏ᶠ (w : FinitePlace k), w d = ∏ᶠ (v : RamanujanSelberg.Pl k), FinitePlace.mk v d := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v d
  simp only [hf, hi]
  rw [← hF, mul_comm]
  exact prod_abs_eq_one hd

theorem prodF (a : RationalGeneralLinear k r) (u u' : AdelicUpperUnipotent k r) : ab (u'.1⁻¹ * a.1 * u.1) = 1 := by
  rw [ab_eq, det_trans]
  obtain ⟨γ, hγ⟩ := a.2
  have e : (a.1.val).det = algebraMap k (RamanujanSelberg.Ad k) (γ.val.det) := by
    rw [← hγ]
    exact (RingHom.map_det _ _).symm
  rw [e]
  exact adelicAbs_algebraMap_eq_one _ (Matrix.isUnits_det_units γ).ne_zero
end

theorem q_gt' {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) : 1 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)
section cov
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem unit_mul (u : (RamanujanSelberg.Ad k)ˣ) (w : RamanujanSelberg.Pl k) : u.val.2 w * (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w = 1 := by
  have h : (u.val * (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val).2 w = (1 : RamanujanSelberg.Ad k).2 w := by rw [u.mul_inv]
  exact h

theorem unit_comp {y : RamanujanSelberg.Ad k} (hy : IsUnit y) (w : RamanujanSelberg.Pl k) : ∃ z : w.adicCompletion k, y.2 w * z = 1 := by
  obtain ⟨u, rfl⟩ := hy
  exact ⟨(u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w, unit_mul u w⟩

theorem norm_zpow {w : RamanujanSelberg.Pl k} {z : w.adicCompletion k} (hz : z ≠ 0) : ∃ n : ℤ, ‖z‖ = RamanujanSelberg.q w ^ n := by
  have hv : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  refine ⟨(WithZero.unzero hv).toAdd, ?_⟩
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv]
  unfold RamanujanSelberg.q
  push_cast
  rfl

theorem norm_le_one_int {w : RamanujanSelberg.Pl k} {z : w.adicCompletion k} (hz : z ∈ w.adicCompletionIntegers k) : ‖z‖ ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff).2 hz

theorem unit_exp {y : RamanujanSelberg.Ad k} (hy : IsUnit y) (w : RamanujanSelberg.Pl k) : ∃ n : ℤ, ‖y.2 w‖ = RamanujanSelberg.q w ^ n := by
  obtain ⟨z, hz⟩ := unit_comp hy w
  exact norm_zpow (left_ne_zero_of_mul_eq_one hz)

theorem unit_fin {y : RamanujanSelberg.Ad k} (hy : IsUnit y) : {w : RamanujanSelberg.Pl k | ‖y.2 w‖ ≠ 1}.Finite := by
  obtain ⟨u, rfl⟩ := hy
  have h1 := u.val.2.2
  have h2 := (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2.2
  rw [Filter.eventually_cofinite] at h1 h2
  refine (h1.union h2).subset fun w hw => ?_
  by_contra hc
  have hc1 : u.val.2 w ∈ w.adicCompletionIntegers k := by by_contra h; exact hc (Or.inl h)
  have hc2 : (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w ∈ w.adicCompletionIntegers k := by by_contra h; exact hc (Or.inr h)
  have e := unit_mul u w
  have a1 : ‖u.val.2 w‖ ≤ 1 := norm_le_one_int hc1
  have a2 : ‖(u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w‖ ≤ 1 := norm_le_one_int hc2
  have a3 : ‖u.val.2 w‖ * ‖(u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w‖ = 1 := by
    rw [← norm_mul, e, norm_one]
  apply hw
  nlinarith [norm_nonneg (u.val.2 w), norm_nonneg ((u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w)]

theorem exp_zero {w : RamanujanSelberg.Pl k} {n : ℤ} (h : RamanujanSelberg.q w ^ n = 1) : n = 0 :=
  (zpow_eq_one_iff_right₀ (zero_le_one.trans (q_gt' w).le) (q_gt' w).ne').1 h

theorem cover (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (x : RamanujanSelberg.G k r) : ∃ t : ValuationSlice k, ∀ v, avF x v = RamanujanSelberg.q v.1 ^ (-t v) := by
  have hD : IsUnit (x.val).det := Matrix.isUnits_det_units x
  have hcD : IsUnit (g.c (x.val).det) := hD.map g.c
  have hconj : ∀ w, ‖(x.val).det.2 (conjOf w)‖ = ‖(g.c (x.val).det).2 w‖ := fun w =>
    ((hCS k g.c g.hc).2 _ w).symm
  choose e1 he1 using unit_exp hD
  choose e2 he2 using unit_exp hcD
  let tf : (places k).V → ℤ := fun v => if (places k).split v then -(e1 v.1 + e2 v.1) else -(e1 v.1)
  have hfin : (Function.support tf).Finite := by
    refine ((unit_fin hD).union (unit_fin hcD)).preimage Subtype.val_injective.injOn |>.subset fun v hv => ?_
    have hv' : tf v ≠ 0 := hv
    by_contra hc
    have c1 : ‖(x.val).det.2 v.1‖ = 1 := by by_contra h; exact hc (Or.inl h)
    have c2 : ‖(g.c (x.val).det).2 v.1‖ = 1 := by by_contra h; exact hc (Or.inr h)
    have z1 : e1 v.1 = 0 := exp_zero ((he1 v.1).symm.trans c1)
    have z2 : e2 v.1 = 0 := exp_zero ((he2 v.1).symm.trans c2)
    apply hv'
    simp only [tf, z1, z2]
    split_ifs <;> simp
  refine ⟨Finsupp.ofSupportFinite tf hfin, fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe]
  have hq0 : RamanujanSelberg.q v.1 ≠ 0 := (zero_lt_one.trans (q_gt' v.1)).ne'
  unfold avF
  simp only [tf]
  split_ifs with hs
  · rw [localAbsDet_eq_norm_det, localAbsDet_eq_norm_det, hconj, he1, he2, ← zpow_add₀ hq0, neg_neg]
  · rw [localAbsDet_eq_norm_det, he1, neg_neg]
end cov
end ArtinGaloisProofs.SliceSumConvergence
