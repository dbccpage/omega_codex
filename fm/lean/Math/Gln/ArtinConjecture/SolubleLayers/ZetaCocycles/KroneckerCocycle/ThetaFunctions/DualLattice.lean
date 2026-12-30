import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.FiniteDimension
noncomputable section
open Matrix Filter Topology Set MeasureTheory Module
open scoped Real ComplexOrder ComplexConjugate
namespace ArtinSoluble.Z.K.Th
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' H'' : Matrix J J ℂ} {θ θ' f : (J → ℂ) → ℂ} {a b z w : J → ℂ}

def imForm (H : Matrix J J ℂ) : LinearMap.BilinForm ℝ (J → ℂ) :=
  .mk₂ ℝ (fun a b => (herm H a b).im) (by simp)
    (fun c a b => by show (herm H ((c : ℂ) • a) b).im = _; rw [herm_smul_left]; simp) (by simp)
    fun c a b => by show (herm H a ((c : ℂ) • b)).im = _; rw [herm_smul_right]; simp

theorem imForm_apply : imForm H a b = (herm H a b).im := rfl

theorem im_swap (h : H.IsHermitian) (a b : J → ℂ) : (herm H b a).im = -(herm H a b).im := by
  rw [herm_swap h]; simp

variable (J) in
def realBasis : Basis (Σ _ : J, Fin 2) ℝ (J → ℂ) := Pi.basis fun _ => Complex.basisOneI

theorem volume_realBasis : volume (ZSpan.fundamentalDomain (realBasis J)) = 1 := by
  have : ZSpan.fundamentalDomain (realBasis J) = univ.pi fun _ => Complex.measurableEquivPi ⁻¹' univ.pi fun _ => Ico 0 1 := by
    ext; simp [realBasis, Sigma.forall]
  rw [this, volume_pi_pi, Complex.volume_preserving_equiv_pi.measure_preimage_equiv, volume_pi_pi]; simp

theorem det_imForm [DecidableEq J] (H : Matrix J J ℂ) :
    (LinearMap.toMatrix₂ (realBasis J) (realBasis J) (imForm H)).det = Complex.normSq H.det := by
  have : LinearMap.toMatrix₂ (realBasis J) (realBasis J) (imForm H) =
      (LinearMap.toMatrix (realBasis J) (realBasis J) ((toLin' (-Complex.I • Hᵀ)).restrictScalars ℝ))ᵀ := by
    ext i ⟨j, k⟩
    rw [LinearMap.toMatrix₂_apply, transpose_apply, LinearMap.toMatrix_apply, imForm_apply, herm, dotProduct_mulVec,
      LinearMap.coe_restrictScalars, toLin'_apply, smul_mulVec, mulVec_transpose]
    generalize realBasis J i ᵥ* H = v
    fin_cases k <;> simp [realBasis]
  rw [this, det_transpose, LinearMap.det_toMatrix, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    LinearMap.det_toLin', det_smul]
  simp

theorem nondeg (h : H.PosDef) : (imForm H).Nondegenerate := by
  constructor <;> intro z hz <;> by_contra h0 <;>
    simpa [imForm_apply, (herm_pos h h0).ne'] using hz (Complex.I • z)

def dual (L : Submodule ℤ (J → ℂ)) (H : Matrix J J ℂ) : Submodule ℤ (J → ℂ) := (imForm H).dualSubmodule L

theorem mem_dual : a ∈ dual L H ↔ ∀ b ∈ L, ∃ m : ℤ, (herm H a b).im = m := by
  simp [dual, LinearMap.BilinForm.mem_dualSubmodule, imForm_apply, eq_comm]

theorem le_dual (h : IsPol L H) : L ≤ dual L H := fun a ha => mem_dual.2 fun b hb =>
  let ⟨m, e⟩ := h.even a ha b hb; ⟨2 * m, by simpa using e⟩

theorem exists_basis (h : IsLat L) : ∃ b : Basis (Σ _ : J, Fin 2) ℝ (J → ℂ), L = Submodule.span ℤ (range b) := by
  have := h.discrete; have : IsZLattice ℝ L := ⟨h.span⟩
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  exact ⟨b.reindex (b.indexEquiv (realBasis J)), by rw [Basis.range_reindex, Basis.ofZLatticeBasis_span]⟩

theorem mem_lattice_of_heisenbergCommutator_eq_one (h : IsPol L H) (hz : ∀ a ∈ dual L H, heisenbergCommutator H z a = 1) : z ∈ L := by
  obtain ⟨b, rfl⟩ := exists_basis h.lat
  rw [← (imForm H).dualSubmodule_flip_dualSubmodule_of_basis (nondeg h.pos) b]
  intro a ha
  obtain ⟨m, e⟩ := heisenbergCommutator_eq_one_iff.1 (hz a ha)
  exact Submodule.mem_one.2 ⟨-m, by show _ = (herm H a z).im; rw [im_swap h.pos.1, e]; simp⟩

theorem exists_heisenbergCommutator_eq_character (hL : IsLat L) (h : H.PosDef) (χ : (J → ℂ) → ℂ) (h1 : ∀ a ∈ L, ‖χ a‖ = 1)
    (hm : ∀ a ∈ L, ∀ b ∈ L, χ (a + b) = χ a * χ b) : ∃ z, ∀ a ∈ L, heisenbergCommutator H a z = χ a := by
  obtain ⟨b, e⟩ := exists_basis hL
  have e' (a) : a ∈ L ↔ a ∈ AddSubgroup.closure (range b) := by
    rw [e, ← Submodule.span_int_eq_addSubgroupClosure]; rfl
  obtain ⟨z, hz⟩ : ∃ z, ∀ i, imForm H z (b i) = (χ (b i)).arg / (2 * π) :=
    ⟨((imForm H).toDual (nondeg h)).symm (b.constr ℝ fun i => (χ (b i)).arg / (2 * π)), fun i => by
      rw [LinearMap.BilinForm.apply_toDual_symm_apply, Basis.constr_basis]⟩
  have h0 : heisenbergCommutator H 0 z = χ 0 := by
    have := hm 0 L.zero_mem 0 L.zero_mem
    rw [add_zero, left_eq_mul₀ (norm_ne_zero_iff.1 (by simp [h1 0 L.zero_mem]))] at this
    simp [heisenbergCommutator, this]
  refine ⟨z, fun a ha => ?_⟩
  simp only [e'] at ha hm h1
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    rw [← Complex.norm_mul_exp_arg_mul_I (χ a), h1 a (AddSubgroup.subset_closure ha)]
    obtain ⟨i, rfl⟩ := ha
    rw [heisenbergCommutator, im_swap h.1, ← imForm_apply, hz]; push_cast; rw [one_mul]; congr 1; field_simp
  | zero => exact h0
  | add a b ha hb i j => rw [heisenbergCommutator_add_left, hm a ha b hb, i, j]
  | neg a ha i =>
    rw [← add_neg_cancel a, heisenbergCommutator_add_left, hm a ha _ (neg_mem ha), ← i] at h0
    exact mul_left_cancel₀ heisenbergCommutator_ne_zero h0

theorem covolume_span [DecidableEq J] (b : Basis (Σ _ : J, Fin 2) ℝ (J → ℂ)) :
    ZLattice.covolume (Submodule.span ℤ (range b)) = |(realBasis J).det b| := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume (realBasis J), Measure.real, volume_realBasis]; simp

theorem index_dual [DecidableEq J] (h : IsPol L H) :
    (L.toAddSubgroup.relIndex (dual L H).toAddSubgroup : ℝ) = Complex.normSq (H.det * ZLattice.covolume L) := by
  have le := le_dual h
  obtain ⟨b, rfl⟩ := exists_basis h.lat
  rw [dual, (imForm H).dualSubmodule_span_of_basis (nondeg h.pos) b] at le ⊢
  have e : LinearMap.toMatrix₂ ((imForm H).dualBasis (nondeg h.pos) b) b (imForm H) = 1 := by
    ext i j; simp [LinearMap.BilinForm.apply_dualBasis_left, Matrix.one_apply, eq_comm]
  rw [← LinearMap.toMatrix₂_mul_basis_toMatrix (realBasis J) (realBasis J)] at e
  have e := congrArg (|det ·|) e
  simp only [det_mul, det_transpose, det_imForm, ← Basis.det_apply, det_one, abs_one, abs_mul,
    abs_of_nonneg (Complex.normSq_nonneg _)] at e
  generalize (imForm H).dualBasis (nondeg h.pos) b = c at *
  have i : ((Submodule.span ℤ (range b)).toAddSubgroup.relIndex (Submodule.span ℤ (range c)).toAddSubgroup : ℝ) = |c.det b| := by
    rw [AddSubgroup.relIndex_eq_natAbs_det (Submodule.span ℤ (range b)).toAddSubgroup (Submodule.span ℤ (range c)).toAddSubgroup
      le (b.restrictScalars ℤ) (c.restrictScalars ℤ), Nat.cast_natAbs, Int.cast_abs, Basis.det_apply]
    erw [Basis.det_apply, Int.cast_det]
    congr 2; ext i j
    exact (c.restrictScalars_repr_apply ℤ _ i).trans (congrArg (c.repr · i) (b.restrictScalars_apply ℤ j))
  have m := congrArg abs ((realBasis J).det_mul_det c b)
  rw [abs_mul] at m
  rw [i, covolume_span, map_mul, Complex.normSq_ofReal]
  linear_combination -|c.det b| * e + Complex.normSq H.det * |(realBasis J).det b| * m

end ArtinSoluble.Z.K.Th
