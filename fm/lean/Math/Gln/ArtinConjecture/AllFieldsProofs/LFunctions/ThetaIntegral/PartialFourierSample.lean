import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.HaarModulus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Matrix
open ArtinSoluble.Z.K (psi idem Af Pl)
open ArtinSoluble.Z.K.Ad (ev val psi_spec)
open ArtinSoluble.X.Katz (SquareMatrix₂ IsSchwartzBruhat₂ mix ft mean)
open scoped Classical
namespace ArtinAllFieldsLemmas.DeformedThetaSumEntire

variable {K : Type} [Field K] [NumberField K]

def sc (x : Af K) : SquareMatrix₂ 1 (Af K) := Matrix.of fun _ _ => x

theorem scalar_entry_zero_zero (y : SquareMatrix₂ 1 (Af K)) : sc (y 0 0) = y := by
  ext i j; fin_cases i; fin_cases j; rfl

theorem sc_add (x y : Af K) : sc (x + y) = sc x + sc y := rfl

theorem continuous_sc : Continuous (sc (K := K)) := continuous_matrix fun _ _ => continuous_id

variable (T : Set (Pl K)) (h : SquareMatrix₂ 1 (Af K) → ℂ)

def F (x : Af K) : SquareMatrix₂ 1 (Af K) → ℂ :=
  (ArtinSoluble.X.Katz.integralMatricesOff T).indicator fun u => h (sc (idem T * u 0 0 + idem Tᶜ * x)) * psi K (-(idem T * (u 0 0 * x)))

def sampleFunction (x : K) : ℂ := ft T h (sc (algebraMap K (Af K) x))

theorem mix_sc (u : SquareMatrix₂ 1 (Af K)) (x : Af K) : mix T u (sc x) = sc (idem T * u 0 0 + idem Tᶜ * x) := by
  ext i j; fin_cases i; fin_cases j; simp [mix, sc]

theorem tr_sc (u : SquareMatrix₂ 1 (Af K)) (x : Af K) : (u * sc x).trace = u 0 0 * x := by
  simp [Matrix.trace, Matrix.mul_apply, sc]

theorem sample_eq_selfDual_mul_mean (x : K) : sampleFunction T h x =
    (ArtinSoluble.X.Katz.selfDual T : ℂ) ^ (1 * 1) * mean (F T h (algebraMap K (Af K) x)) := by
  simp only [sampleFunction, ft, F, mix_sc, tr_sc]

theorem idem_idem (x : Af K) : idem T * (idem T * x) = idem T * x :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases m : w ∈ T <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, m]

theorem idem_compl (x : Af K) : idem T * (idem Tᶜ * x) = 0 :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases m : w ∈ T <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, m]

theorem idem_split (x : Af K) : idem T * x + idem Tᶜ * x = x :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases m : w ∈ T <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, m]

theorem mem_integralOutside_iff_idem_mul_mem {u : SquareMatrix₂ 1 (Af K)} : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T ↔ idem Tᶜ * u 0 0 ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
  constructor
  · intro m w
    rw [ArtinSoluble.Z.K.Ad.val_eq, map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
    by_cases e : w ∈ T
    · simp [e]
    · rw [if_pos (Set.mem_compl e), one_mul]
      exact Valued.toNormedField.norm_le_one_iff.1 (m w e 0 0)
  · intro m w e i j
    fin_cases i; fin_cases j
    have := m w
    rw [ArtinSoluble.Z.K.Ad.val_eq, map_mul, ArtinSoluble.Z.K.Ad.ev_idem] at this
    rw [if_pos (Set.mem_compl e), one_mul] at this
    exact Valued.toNormedField.norm_le_one_iff.2 this

theorem integralOutside_eq_preimage : ArtinSoluble.X.Katz.integralMatricesOff T = (fun u : SquareMatrix₂ 1 (Af K) => idem Tᶜ * u 0 0) ⁻¹' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)) :=
  Set.ext fun _ => mem_integralOutside_iff_idem_mul_mem T

theorem isClopen_integralOutside : IsClopen (ArtinSoluble.X.Katz.integralMatricesOff T : Set (SquareMatrix₂ 1 (Af K))) := by
  rw [integralOutside_eq_preimage]
  have o : IsOpen ((ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toAddSubgroup : Set (Af K)) := ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂
  exact IsClopen.preimage ⟨AddSubgroup.isClosed_of_isOpen _ o, o⟩ (by fun_prop)

variable {T h} (s : IsSchwartzBruhat₂ h)
include s

theorem cpt_supp : IsCompact ((fun y : SquareMatrix₂ 1 (Af K) => y 0 0) '' Function.support h) := by
  have c : IsClosed (Function.support h) := ((s.1.isClopen_fiber 0).2.isClosed_compl)
  have := s.2
  rw [HasCompactSupport, tsupport, c.closure_eq] at this
  exact this.image (by fun_prop)

theorem eventually_period : ∀ᶠ a : Af K in 𝓝 0, ∀ z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, ∀ y, h (y + sc (a * z)) = h y := by
  obtain ⟨Λ, -, o, inv⟩ := ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.exists_period s
  have o' : (sc (K := K)) ⁻¹' (Λ : Set (SquareMatrix₂ 1 (Af K))) ∈ 𝓝 (0 : Af K) :=
    (o.preimage continuous_sc).mem_nhds Λ.zero_mem
  have := (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K)).eventually_forall_of_forall_eventually
    (P := fun a z => sc (a * z) ∈ Λ) fun z _ => (continuous_mul.tendsto' ((0 : Af K), z) 0 (zero_mul _)) o'
  exact this.mono fun a ha z hz y => inv y _ (ha z hz)

theorem F_lc (x : Af K) : IsLocallyConstant (F T h x) := by
  have c0 : Continuous fun u : SquareMatrix₂ 1 (Af K) => u 0 0 := continuous_id.matrix_elem 0 0
  have c1 : Continuous fun u : SquareMatrix₂ 1 (Af K) => sc (idem T * u 0 0 + idem Tᶜ * x) :=
    continuous_sc.comp ((continuous_const.mul c0).add continuous_const)
  have c2 : Continuous fun u : SquareMatrix₂ 1 (Af K) => -(idem T * (u 0 0 * x)) :=
    (continuous_const.mul (c0.mul continuous_const)).neg
  have l : IsLocallyConstant fun u : SquareMatrix₂ 1 (Af K) => h (sc (idem T * u 0 0 + idem Tᶜ * x)) * psi K (-(idem T * (u 0 0 * x))) :=
    IsLocallyConstant.comp₂ (s.1.comp_continuous c1) (psi_spec.1.comp_continuous c2) (· * ·)
  exact (LocallyConstant.indicator ⟨_, l⟩ (isClopen_integralOutside (K := K) T)).2

omit s in
theorem continuous_join : Continuous fun q : Af K × Af K => sc (idem T * q.1 + q.2) :=
  continuous_sc.comp ((continuous_const.mul continuous_fst).add continuous_snd)

theorem F_cpt (x : Af K) : HasCompactSupport (F T h x) := by
  · refine .intro (K := (fun q : Af K × Af K => sc (idem T * q.1 + q.2)) ''
      (((fun y : SquareMatrix₂ 1 (Af K) => y 0 0) '' Function.support h) ×ˢ (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K))))
      (((cpt_supp s).prod ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles).image continuous_join) fun u hu => ?_
    refine Set.indicator_apply_eq_zero.2 fun m => ?_
    by_contra ne
    refine hu ⟨(idem T * u 0 0 + idem Tᶜ * x, idem Tᶜ * u 0 0), ⟨⟨_, left_ne_zero_of_mul ne, rfl⟩, (mem_integralOutside_iff_idem_mul_mem T).1 m⟩, ?_⟩
    simp only [mul_add, idem_idem, idem_compl, add_zero, idem_split, scalar_entry_zero_zero]

theorem schwartz_fourierIntegrand (x : Af K) : IsSchwartzBruhat₂ (F T h x) := ⟨F_lc s x, F_cpt s x⟩

theorem sample_eq_selfDual_mul_haarIntegral (x : K) : sampleFunction T h x =
    (ArtinSoluble.X.Katz.selfDual T : ℂ) ^ (1 * 1) * ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.J (F T h (algebraMap K (Af K) x)) := by
  rw [sample_eq_selfDual_mul_mean, ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.mean_eq (schwartz_fourierIntegrand s _)]

omit s in
theorem F_shift {x e : Af K} (he : ∀ y, h (y + sc (idem Tᶜ * e)) = h y) (u : SquareMatrix₂ 1 (Af K)) :
    F T h (x + e) u = F T h x u * psi K (-(idem T * (u 0 0 * e))) := by
  by_cases m : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T
  · simp only [F, Set.indicator_of_mem m]
    rw [mul_add (idem Tᶜ), ← add_assoc, sc_add, he, mul_assoc (h _), ← AddChar.map_add_eq_mul]
    congr 2; ring
  · simp [F, Set.indicator_of_notMem m]

omit s in
theorem F_ne {x : Af K} {u : SquareMatrix₂ 1 (Af K)} (ne : F T h x u ≠ 0) :
    idem T * u 0 0 + idem Tᶜ * x ∈ (fun y : SquareMatrix₂ 1 (Af K) => y 0 0) '' Function.support h := by
  have m : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T := Set.mem_of_indicator_ne_zero ne
  rw [F, Set.indicator_of_mem m] at ne
  exact ⟨_, left_ne_zero_of_mul ne, rfl⟩

omit s in
theorem psi_eq (u x e : Af K) : psi K (-(idem T * (u * e))) = psi K (-(idem T * (idem T * u + idem Tᶜ * x) * e)) := by
  rw [mul_add, idem_idem, idem_compl, add_zero, mul_assoc]

end ArtinAllFieldsLemmas.DeformedThetaSumEntire
