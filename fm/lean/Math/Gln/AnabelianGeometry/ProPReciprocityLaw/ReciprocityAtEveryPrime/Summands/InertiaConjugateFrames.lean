import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.FontaineComparisonOfEndomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LocalMapsAreGlobalAtTwo

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Matrix Family Family.Varieties ProP.Count Index.Package Two.Count Two.Count.Conjugates
open Two (IsCrystalline IsGoodVariety IsDeRhamFrame Transport)
open Eigenforms.Summands (HasLineOrHyperplane ComparesEndomorphisms)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω Ω' Ω'' : Mat g ℂ} {σ σ' : ℂ ≃+* ℂ} {t t' : Mat (g + g) ℤ_[3]} {w w' : Mat (g + g) ℂ}

variable (ι Ω) in
def AgreeOnParts (a b : Mat (g + g) ℂ) : Prop :=
  ∀ (r : ℕ) (R : Summand Ω r), ¬HasLineOrHyperplane (decomposition ι) (R.rep ι) → a * R.incl = b * R.incl

variable (ι σ Ω Ω' t w) in
structure IsCrystallineIdentification : Prop extends IsIdentification ι σ Ω Ω' t w where
  agrees : ∃ B, IsCrystalline ι σ Ω Ω' B ∧ AgreeOnParts ι Ω w B

variable (sen : AnabelianReciprocityLaw.DeRham.AxSenTate 2) (good : IsGoodVariety ι Ω)
include sen good

theorem agreeOnParts_of_isCrystalline (h : IsCrystalline ι σ Ω Ω' w) (h' : IsCrystalline ι σ Ω Ω' w') :
    AgreeOnParts ι Ω w w' := fun _ _ hR =>
  mul_incl_eq_of_isCrystalline sen good.good (fun β β' => good.isAlgebraic _ ⟨β, β', rfl⟩) hR h h'

theorem comparesEndomorphisms {τ : ℂ ≃+* ℂ} {Z : ℕ → Mat g ℂ} {γ : ℕ → Mat (g + g) ℤ_[3]} {F v : ℕ → Mat (g + g) ℂ}
    (hv : ∀ i, IsCrystallineIdentification ι Ω (Z i) (τ ^ i) (γ i) (v i)) (hF : ∀ i, IsDeRhamFrame (Z i) (F i))
    (hτ : IsInertial ι τ) (n : ℕ) : ComparesEndomorphisms ι Ω τ n (F * v) := by
  choose B hB agree using fun i => (hv i).agrees
  refine comparesEndomorphisms_of_isCrystalline sen good.good (fun β β' => good.isAlgebraic _ ⟨β, β', rfl⟩) hτ
    (fun i _ => hB i) fun i _ r R hR => (hF i).filtration.imp fun A hA => ⟨hA.1, ?_⟩
  simp only [Pi.mul_apply, Frames.firstKind_mul, hA.2, Matrix.mul_assoc, agree i r R hR]

variable (H : SmallDiscFacts ι) (hg : 0 < g)
include H hg

theorem exists_isCrystallineIdentification (hσ : IsInertial ι σ) (k : IsConjugation σ Ω Ω' t) :
    ∃ w, IsCrystallineIdentification ι Ω Ω' σ t w := by
  obtain ⟨-, -, -, -, -, _, B, -, -, -, -, -, hB, hom⟩ :=
    H.rotations g Ω Ω' σ t hg good k.target hσ k.isConjugate k.isTateMatrix 1 one_pos
  obtain ⟨h, x, symplectic, intertwines, hx, rfl⟩ :=
    k.exists_symplectic (B := B) fun φ φ' hφ hφ' e => (hom φ φ' hφ hφ' e).2
  obtain ⟨y, unit, hy⟩ := exists_isUnit_mul_eq x
  have back : IsCrystalline ι 1 Ω Ω (rosati (h * x) * (h * x)) := inv_mul_cancel σ ▸ H.laws.mul (H.laws.inv hB) hB
  have agree {r} (R : Summand Ω r) (inverse : rosati (h * x) * (h * x) * R.incl = (1 : Mat (g + g) ℂ) * R.incl) :
      h * y * R.incl = h * x * R.incl := by
    have := (hy _ (Commute.span_right (Set.forall_mem_image.2 hx) _ R.mem_span)).2 (rosati (h * x) * h)
      (by rw [mul_assoc _ h, ← Matrix.mul_assoc _ R.incl, inverse, Matrix.one_mul])
    simpa only [Matrix.mul_assoc, R.proj_mul_incl, Matrix.mul_one] using congrArg (h * · * R.incl) this
  exact ⟨h * y, ⟨k, (symplectic.isUnit isUnit_one).mul unit,
    fun φ _ hφ hφ' e => (intertwines hφ hφ' e).mul_left (hy _ (hx φ hφ)).1, _, hB, fun r R hr full => agree R <|
      H.unique g r Ω Ω R 1 _ _ good.good (fun β β' => good.isAlgebraic _ ⟨β, β', rfl⟩) hr full back (H.laws.one k.source)⟩,
    _, hB, fun r R hR => agree R (agreeOnParts_of_isCrystalline sen good back (H.laws.one k.source) r R hR)⟩

theorem exists_rotationColumn (good' : IsGoodVariety ι Ω') (hw : IsCrystallineIdentification ι Ω Ω' σ t w)
    (hw' : IsCrystallineIdentification ι Ω Ω'' σ' t' w') {ε : ℝ} (hε : 0 < ε) :
    letI X := product Ω' Ω''
    ∃ (Y : _) (y : Transport ι ε (prod Ω' Ω'') Y) (c s : ℤ) (P b : Mat (g + g) ℂ), c ≠ 0 ∧ s ≠ 0 ∧
      IsPartnerEntry Ω P ∧ (CommutesWithEnd Ω b ∧ AgreeOnParts ι Ω b 1) ∧ ∀ φ, IsHom Ω Ω φ → ∃ ψ, IsHom Ω' Y ψ ∧
        ψ.map (Int.cast : ℤ → ℤ_[3]) * t = y.tate 3 * (c • (X.inl.map (Int.cast : ℤ → ℤ_[3]) * t) +
          s • (X.inr.map (Int.cast : ℤ → ℤ_[3]) * t')) * φ.map (Int.cast : ℤ → ℤ_[3]) ∧
        ψ.map (Int.cast : ℤ → ℂ) * w = y.deRham * s • (X.inl.map (Int.cast : ℤ → ℂ) * P +
          X.inr.map (Int.cast : ℤ → ℂ) * w' * b) * φ.map (Int.cast : ℤ → ℂ) := by
  obtain ⟨⟨k, -, hw, -⟩, C, hC, agree⟩ := hw
  obtain ⟨⟨k', unit, hw', -⟩, C', hC', agree'⟩ := hw'
  have det := (isUnit_iff_isUnit_det _).1 unit
  have between := k.between k'
  obtain ⟨Y, y, ψ, c, s, A, B, hψ, c0, s0, onTate, onDeRham, hB, hom⟩ := H.rotations g Ω' Ω'' _ _ hg good' k'.target
    (isInertial_mul hC'.isInertial (isInertial_inv hC.isInertial)) between.isConjugate between.isTateMatrix ε hε
  refine ⟨Y, y, c, s, A * w, w'⁻¹ * (B * w), c0, s0, k.isPartnerEntry fun φ φ' hφ hφ' e => ?_,
    ⟨k'.commutesWithEnd unit hw' fun φ φ'' hφ hφ'' e' => ?_, fun r R hR => ?_⟩, fun φ hφ => ?_⟩
  · obtain ⟨φ'', hφ'', e'⟩ := between.exists_hom hφ'
    exact .mul_left (hom φ' φ'' hφ' hφ''.1 e').1 (hw hφ hφ' e)
  · obtain ⟨φ', hφ', e⟩ := k.exists_hom hφ
    exact .mul_left (hom φ' φ'' hφ'.1 hφ'' (e'.mul_left (semiconjBy_inv k.isUnit e))).2 (hw hφ hφ'.1 e)
  · have same := agreeOnParts_of_isCrystalline sen good (inv_mul_cancel_right σ' σ ▸ H.laws.mul hB hC) hC' r R hR
    rw [Matrix.mul_assoc, Matrix.mul_assoc, agree r R hR, ← Matrix.mul_assoc B, same, ← agree' r R hR,
      nonsing_inv_mul_cancel_left _ _ det, Matrix.one_mul]
  obtain ⟨φ', hφ', e⟩ := k.exists_hom hφ
  refine ⟨ψ * φ', Varieties.isHom_mul hψ hφ'.1, ?_, ?_⟩ <;> rw [Motives.Subvarieties.intCast_mul, Matrix.mul_assoc]
  · simp only [← e.eq, onTate, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 k.isUnit)]
  · simp only [← (hw hφ hφ'.1 e).eq, onDeRham, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ det]

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
