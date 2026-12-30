import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Frames
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.InertiaConjugates.FittingDecomposition
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.GoodReductionProperties

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Matrix ProP.Family ProP.Family.Varieties ProP.Count ProP.Index.Package
open Two.Comparison (CrystallineLaws CrystallineIsUnique CrystallineCompares)

variable {ι : ℂ ≃+* ℂ_[2]} {l : ℕ} [Fact l.Prime]

namespace Conjugates
variable {g : ℕ} {Ω Ω' Ω'' : Mat g ℂ} {σ σ' : ℂ ≃+* ℂ} {t t' : Mat (g + g) ℤ_[l]} {w w' B : Mat (g + g) ℂ}

structure IsConjugation (σ : ℂ ≃+* ℂ) (Ω Ω' : Mat g ℂ) (t : Mat (g + g) ℤ_[l]) : Prop where
  ne_two : l ≠ 2
  source : IsPeriodMatrix Ω
  target : IsPeriodMatrix Ω'
  isConjugate : IsConjugate σ Ω Ω'
  isTateMatrix : IsTateMatrix σ Ω Ω' t

def Intertwines (Ω Ω' : Mat g ℂ) (t : Mat (g + g) ℤ_[l]) (B : Mat (g + g) ℂ) : Prop :=
  ∀ ⦃φ φ'⦄, IsHom Ω Ω φ → IsHom Ω' Ω' φ' →
    SemiconjBy t (φ.map (Int.cast : ℤ → ℤ_[l])) (φ'.map (Int.cast : ℤ → ℤ_[l])) →
    SemiconjBy B (φ.map (Int.cast : ℤ → ℂ)) (φ'.map (Int.cast : ℤ → ℂ))

theorem semiconjBy_inv {R : Type} [CommRing R] {u a b : Mat g R} (hu : IsUnit u) (h : SemiconjBy u a b) :
    SemiconjBy u⁻¹ b a := by
  obtain ⟨u, rfl⟩ := hu
  exact coe_units_inv u ▸ h.units_inv_symm_left

namespace IsConjugation
variable (k : IsConjugation σ Ω Ω' t)
include k

theorem isUnit : IsUnit t := isUnit_of_isTateMatrix k.ne_two k.source k.target k.isTateMatrix

theorem between (k' : IsConjugation σ' Ω Ω'' t') : IsConjugation (σ' * σ⁻¹) Ω' Ω'' (t' * t⁻¹) :=
  ⟨k.ne_two, k.target, k'.target, isConjugate_mul k'.isConjugate (isConjugate_inv k.source k.isConjugate),
    isTateMatrix_mul k'.isTateMatrix (isTateMatrix_inv k.ne_two k.source k.target k.isTateMatrix)⟩

theorem exists_hom {φ} (hφ : IsHom Ω Ω φ) : ∃ φ', IsConjugateHom σ Ω Ω' Ω Ω' φ φ' ∧
    SemiconjBy t (φ.map (Int.cast : ℤ → ℤ_[l])) (φ'.map (Int.cast : ℤ → ℤ_[l])) :=
  (exists_isConjugateHom k.source k.target k.source k.target k.isConjugate k.isConjugate hφ).imp fun _ h =>
    ⟨h, h.tate k.ne_two k.source k.target k.isTateMatrix k.isTateMatrix⟩

theorem commutesWithEnd (unit : IsUnit w) (hw : Intertwines Ω Ω' t w) (hB : Intertwines Ω Ω' t B) :
    CommutesWithEnd Ω (w⁻¹ * B) := fun _ hφ =>
  let ⟨_, hφ', e⟩ := k.exists_hom hφ
  (semiconjBy_inv unit (hw hφ hφ'.1 e)).mul_left (hB hφ hφ'.1 e)

theorem exists_symplectic (hB : Intertwines Ω Ω' t B) :
    ∃ h x, HasMultiplier h 1 ∧ Intertwines Ω Ω' t h ∧ CommutesWithEnd Ω x ∧ B = h * x := by
  obtain ⟨κ⟩ := (MumfordTateTateForms.LG.LevelRing.fieldRow.1 l).1
  obtain ⟨j⟩ : Nonempty (ℤ_[l] →+* ℂ) :=
    ⟨κ.symm.toRingHom.comp ((algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom)⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℤ_[l]ˣ, HasMultiplier t χ :=
    ⟨_, multiplier_of_isTateMatrix k.ne_two k.source k.target k.isConjugate k.isTateMatrix⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (j χ)⁻¹ two_pos
  have symplectic := (hχ.map j).smul a
  rw [ha, (χ.isUnit.map j).inv_mul_cancel] at symplectic
  have unit := symplectic.isUnit isUnit_one
  have intertwines : Intertwines Ω Ω' t (a • t.map j) := fun φ φ' _ _ e =>
    .smul_left (by simpa [Function.comp_def] using e.map j.mapMatrix) a
  exact ⟨_, _, symplectic, intertwines, k.commutesWithEnd unit intertwines hB,
    (mul_nonsing_inv_cancel_left _ _ (unit.map detMonoidHom)).symm⟩

theorem isPartnerEntry (hB : Intertwines Ω Ω' t B) : IsPartnerEntry Ω B :=
  let ⟨h, x, symplectic, _, rest⟩ := k.exists_symplectic hB
  ⟨h, x, symplectic, rest⟩

end IsConjugation

variable (ι) in
structure IsIdentification (σ : ℂ ≃+* ℂ) (Ω Ω' : Mat g ℂ) (t : Mat (g + g) ℤ_[l]) (w : Mat (g + g) ℂ) : Prop where
  isConjugation : IsConjugation σ Ω Ω' t
  isUnit : IsUnit w
  intertwines : Intertwines Ω Ω' t w
  crystalline : ∃ B, IsCrystalline ι σ Ω Ω' B ∧ ∀ (r : ℕ) (R : Summand Ω r), 2 ≤ r →
    IsFull (decomposition ι) (R.rep ι) → w * R.incl = B * R.incl

section rotations
variable (rotations : HeckeTranslatesByRotationsExist ι l (IsCrystalline ι)) (laws : CrystallineLaws ι)
  (unique : CrystallineIsUnique ι) (hg : 0 < g) (good : IsGoodVariety ι Ω)
include rotations laws unique hg good

theorem exists_isIdentification (hσ : IsInertial ι σ) (k : IsConjugation σ Ω Ω' t) :
    ∃ w, IsIdentification ι σ Ω Ω' t w := by
  obtain ⟨-, -, -, -, -, _, B, -, -, -, -, -, hB, hom⟩ :=
    rotations g Ω Ω' σ t hg good k.target hσ k.isConjugate k.isTateMatrix 1 one_pos
  obtain ⟨h, x, symplectic, intertwines, hx, rfl⟩ :=
    k.exists_symplectic (B := B) fun φ φ' hφ hφ' e => (hom φ φ' hφ hφ' e).2
  obtain ⟨y, unit, hy⟩ := exists_isUnit_mul_eq x
  refine ⟨h * y, k, (symplectic.isUnit isUnit_one).mul unit,
    fun φ _ hφ hφ' e => (intertwines hφ hφ' e).mul_left (hy _ (hx φ hφ)).1, _, hB, fun r R hr full => ?_⟩
  have inverse := unique g r Ω Ω R 1 _ _ good.good (fun β β' => good.isAlgebraic _ ⟨β, β', rfl⟩) hr full
    (inv_mul_cancel σ ▸ laws.mul (laws.inv hB) hB) (laws.one k.source)
  have agree := (hy _ (Commute.span_right (Set.forall_mem_image.2 hx) _ R.mem_span)).2 (rosati (h * x) * h)
    (by rw [mul_assoc _ h, ← Matrix.mul_assoc _ R.incl, inverse, Matrix.one_mul])
  simpa only [Matrix.mul_assoc, R.proj_mul_incl, Matrix.mul_one] using congrArg (h * · * R.incl) agree

theorem exists_column (good' : IsGoodVariety ι Ω') (hw : IsIdentification ι σ Ω Ω' t w)
    (hw' : IsIdentification ι σ' Ω Ω'' t' w') {ε : ℝ} (hε : 0 < ε) :
    letI X := product Ω' Ω''
    ∃ (Y : _) (y : Transport ι ε (prod Ω' Ω'') Y) (c s : ℤ) (P b : Mat (g + g) ℂ), c ≠ 0 ∧ s ≠ 0 ∧
      IsPartnerEntry Ω P ∧ IsEdgeEntry ι Ω b ∧ ∀ φ, IsHom Ω Ω φ → ∃ ψ, IsHom Ω' Y ψ ∧
        ψ.map (Int.cast : ℤ → ℤ_[l]) * t = y.tate l * (c • (X.inl.map (Int.cast : ℤ → ℤ_[l]) * t) +
          s • (X.inr.map (Int.cast : ℤ → ℤ_[l]) * t')) * φ.map (Int.cast : ℤ → ℤ_[l]) ∧
        ψ.map (Int.cast : ℤ → ℂ) * w = y.deRham * s • (X.inl.map (Int.cast : ℤ → ℂ) * P +
          X.inr.map (Int.cast : ℤ → ℂ) * w' * b) * φ.map (Int.cast : ℤ → ℂ) := by
  obtain ⟨k, -, hw, C, hC, agree⟩ := hw
  obtain ⟨k', unit, hw', C', hC', agree'⟩ := hw'
  have det := (isUnit_iff_isUnit_det _).1 unit
  have between := k.between k'
  obtain ⟨Y, y, ψ, c, s, A, B, hψ, c0, s0, onTate, onDeRham, hB, hom⟩ := rotations g Ω' Ω'' _ _ hg good' k'.target
    (isInertial_mul hC'.isInertial (isInertial_inv hC.isInertial)) between.isConjugate between.isTateMatrix ε hε
  refine ⟨Y, y, c, s, A * w, w'⁻¹ * (B * w), c0, s0, k.isPartnerEntry fun φ φ' hφ hφ' e => ?_,
    ⟨k'.commutesWithEnd unit hw' fun φ φ'' hφ hφ'' e' => ?_, fun r R hr full => ?_⟩, fun φ hφ => ?_⟩
  · obtain ⟨φ'', hφ'', e'⟩ := between.exists_hom hφ'
    exact .mul_left (hom φ' φ'' hφ' hφ''.1 e').1 (hw hφ hφ' e)
  · obtain ⟨φ', hφ', e⟩ := k.exists_hom hφ
    exact .mul_left (hom φ' φ'' hφ'.1 hφ'' (e'.mul_left (semiconjBy_inv k.isUnit e))).2 (hw hφ hφ'.1 e)
  · have same := unique g r Ω Ω'' R σ' _ _ good.good (fun β β' => good.isAlgebraic _ ⟨β, β', rfl⟩) hr full
      (inv_mul_cancel_right σ' σ ▸ laws.mul hB hC) hC'
    rw [Matrix.mul_assoc, Matrix.mul_assoc, agree r R hr full, ← Matrix.mul_assoc B, same, ← agree' r R hr full,
      nonsing_inv_mul_cancel_left _ _ det]
  obtain ⟨φ', hφ', e⟩ := k.exists_hom hφ
  refine ⟨ψ * φ', Varieties.isHom_mul hψ hφ'.1, ?_, ?_⟩ <;> rw [Motives.Subvarieties.intCast_mul, Matrix.mul_assoc]
  · simp only [← e.eq, onTate, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 k.isUnit)]
  · simp only [← (hw hφ hφ'.1 e).eq, onDeRham, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ det]

end rotations

section frames
variable {S : Set ℂ} {τ : ℂ ≃+* ℂ} {Z : ℕ → Mat g ℂ} {γ : ℕ → Mat (g + g) ℤ_[l]} {F v : ℕ → Mat (g + g) ℂ}
  (hv : ∀ i, IsIdentification ι (τ ^ i) Ω (Z i) (γ i) (v i)) (hF : ∀ i, IsDeRhamFrame (Z i) (F i))
include hv hF

theorem areFrames (homs : HomsAreAlgebraic) (chart : SmallDisc.SeparatingChartExists ι) (hg : 0 < g)
    (hZ : ∀ i, IsVarietyOver S (Z i)) (n : ℕ) : AreFrames S Ω τ n (F * v) := fun i _ => by
  obtain ⟨k, unit, intertwines, -⟩ := hv i
  refine ⟨(HasMultiplier.isUnit (hF i).legendre (by simp)).mul unit, fun φ L hL => ?_⟩
  obtain ⟨φ', hφ', e⟩ := k.exists_hom ⟨L, hL⟩
  replace e := (intertwines ⟨L, hL⟩ hφ'.1 e).eq
  obtain ⟨L', hL'⟩ := hφ'.1
  obtain ⟨A, hA, first⟩ := (hF i).filtration
  refine ⟨?_, A * L' * A⁻¹, ?_, (trace_conj hA L').trans ?_⟩
  · rw [Pi.mul_apply, mul_assoc (F i), e, Matrix.mul_inv_rev, ← mul_assoc (F i), mul_assoc,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 unit)]
    exact homs g g _ _ S _ _ φ' hg (hZ i) (hZ i) (hF i) (hF i) hφ'.1
  · simp only [Pi.mul_apply, Frames.firstKind_mul, first, Matrix.mul_assoc, e,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hA)]
    rw [← Matrix.mul_assoc (periods _), hL', Matrix.mul_assoc]
  · obtain ⟨_, _, _, _, standard, -, family, _, mem, rfl, -⟩ := chart l g Ω k.ne_two hg k.source
    exact trace_conjugate standard family mem k.target k.isConjugate hφ' hL hL'

theorem compares (fontaine : CrystallineCompares ι) (good : IsGoodVariety ι Ω) (hτ : IsInertial ι τ) (n : ℕ) :
    Compares ι Ω τ n (F * v) := by
  choose B hB agree using fun i => (hv i).crystalline
  refine fontaine g n Ω τ Z B _ good.good (fun β β' => good.isAlgebraic _ ⟨β, β', rfl⟩) hτ (fun i _ => hB i)
    fun i _ r R hr full => (hF i).filtration.imp fun A hA => ⟨hA.1, ?_⟩
  simp only [Pi.mul_apply, Frames.firstKind_mul, hA.2, Matrix.mul_assoc, agree i r R hr full]

end frames
end Conjugates

open Conjugates in
theorem conjugatesHaveColumns_of (hl : l ≠ 2) (rotations : HeckeTranslatesByRotationsExist ι l (IsCrystalline ι))
    (laws : CrystallineLaws ι) (unique : CrystallineIsUnique ι) (fontaine : CrystallineCompares ι)
    (frames : FramesExist) (homs : HomsAreAlgebraic) (chart : SmallDisc.SeparatingChartExists ι)
    (conjugate : GoodReductionOfConjugate (ι : ℂ →+* ℂ_[2])) : ConjugatesHaveColumns ι l := by
  intro g n Ω S τ hg hΩ reduction hτ
  have good {A : Mat g ℂ} (h : IsVarietyOver S A) (k : GoodReduction (ι : ℂ →+* ℂ_[2]) A) : IsGoodVariety ι A :=
    ⟨h.1, fun _ hc => isAlgebraic_apply ι.toRingHom (fun s hs => (hτ.fixes s hs).1) (moduli_subset h hc), k⟩
  have inertial := isInertial_pow hτ.isInertial
  choose Ω' h' k using fun i : ℕ => exists_isConjugate (σ := τ ^ i) hΩ.1 fun ζ hζ =>
    (MulAction.stabilizer (ℂ ≃+* ℂ) ζ).pow_mem (hτ.fixes_root ζ hζ) i
  choose t ht using fun i => exists_isTateMatrix l hΩ.1 (h' i) (k i)
  choose F hF using fun i => frames g _ hg (h' i)
  choose w hw using fun i => exists_isIdentification rotations laws unique hg (good hΩ reduction) (inertial i)
    ⟨hl, hΩ.1, h' i, k i, ht i⟩
  have hΩ' (i) : IsVarietyOver S (Ω' i) := (ProP.Count.Periods.isVarietyOver_conjugate_iff hΩ.1 (h' i) (k i)).2 <|
    image_subset_of_fixes (moduli_subset hΩ) (pow_mem ((mem_fixingSubgroup_iff _).2 fun s hs => (hτ.fixes s hs).2) i)
  have reduction' (i) := (conjugate g Ω _ _ hΩ.1 (h' i) (inertial i).1 (k i)).1 reduction
  exact ⟨Ω', t, F, w, fun i => ⟨hΩ' i, reduction' i, k i, ht i, hF i⟩, areFrames hw hF homs chart hg hΩ' n,
    compares hw hF fontaine (good hΩ reduction) hτ.isInertial n, fun i j _ =>
      exists_column rotations laws unique hg (good hΩ reduction) (good (hΩ' i) (reduction' i)) (hw i) (hw j)⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Count
