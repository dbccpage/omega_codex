import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HorizontalIntegrals
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Inertia
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix MvPowerSeries ProP.Family ProP.Family.Varieties Two.Model
open ProP.Comparison (BoundedBy IsBounded)
open ProP.Count (Mat IsInertial)

structure FormalGroupHypotheses₂ (ι : ℂ ≃+* ℂ_[2]) : Prop where
  models : ModelsExist ι
  law : LawIsIntegral ι
  critical : IntegralsAreCritical ι
  bounded : CoordinatesAreBounded ι
  points : ModelsHavePoints ι
  homs : HomsAreIntegral ι
  congruent : SeriesAreCongruent ι
  conjugates : Two.Model.ConjugatesExist ι
  conjugateLaws : LawsAreConjugate ι
  inertia : InertiaRepresents ι
  nearby : NearbyModelsExist ι
  unramified : InertiaActsTrivially ι

variable {ι : ℂ ≃+* ℂ_[2]} {g g' g'' l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {σ : ℂ ≃+* ℂ}

section
variable {Ω' : Mat g' ℂ} {Ω'' : Mat g'' ℂ} (M : Model ι Ω) (M' : Model ι Ω') {M'' : Model ι Ω''}

def Realises (γ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ_[l])
    (B : Matrix (Fin (g' + g')) (Fin (g + g)) ℂ) : Prop :=
  ∃ ψ, M.Represents M' γ ψ ∧ classes (fun i => subst ψ (M'.integrals i)) = act (B.map ι) (classes M.integrals)

theorem realises_hom (I : FormalGroupHypotheses₂ ι) {φ} (h : IsHom Ω Ω' φ) :
    Realises M M' (φ.map (Int.cast : ℤ → ℤ_[l])) (φ.map Int.cast) := by
  have H := I.homs _ _ _ _ M M' φ h
  refine ⟨_, H.represents l, ?_⟩
  rw [← classes_act, classes_eq]
  simpa [act_apply] using H.integrals

variable {M M'}

theorem Realises.comp {γ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ_[l]}
    {γ' : Matrix (Fin (g'' + g'')) (Fin (g' + g')) ℤ_[l]} {B : Matrix (Fin (g' + g')) (Fin (g + g)) ℂ}
    {B' : Matrix (Fin (g'' + g'')) (Fin (g' + g')) ℂ} (h' : Realises M' M'' γ' B') (h : Realises M M' γ B) :
    Realises M M'' (γ' * γ) (B' * B) := by
  obtain ⟨ψ, h, e⟩ := h
  obtain ⟨ψ', h', e'⟩ := h'
  have sub := hasSubst_of_constantCoeff_zero h.constantCoeff_eq
  refine ⟨_, h'.comp h, ?_⟩
  rw [Matrix.map_mul, ← act_act, ← e]
  rw [← classes_act, classes_eq] at e' ⊢
  refine fun i => (e' i).imp fun m hm => ?_
  simpa only [subst_sub sub, subst_act sub,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h'.constantCoeff_eq) sub] using
    hm.subst h.constantCoeff_eq h.integral

end

variable {Ω' : Mat g ℂ} {M : Model ι Ω} {M' : Model ι Ω'} {γ : Mat (g + g) ℤ_[l]} {B : Mat (g + g) ℂ}

theorem Realises.classes_eq (I : FormalGroupHypotheses₂ ι) (hl : l ≠ 2) {s : ℤ} (hs : s ≠ 0)
    (h : Realises M M' (s • γ) (s • B)) (id : M.Represents M' γ X) :
    classes M'.integrals = act (B.map ι) (classes M.integrals) := by
  obtain ⟨ψ, h, e⟩ := h
  obtain ⟨ψ', h', e'⟩ := realises_hom (l := l) M' M' I (isHom_smul s (isHom_one Ω'))
  have cast (R : Type) [CommRing R] : (s • (1 : Mat (g + g) ℤ)).map (Int.cast : ℤ → R) = s • 1 :=
    (map_zsmul (Int.castRingHom R).mapMatrix s 1).trans (by rw [_root_.map_one])
  have smul (B : Mat (g + g) ℂ) : (s • B).map ι = (s : ℂ_[2]) • B.map ι :=
    (map_zsmul ι.mapMatrix s B).trans (Int.cast_smul_eq_zsmul ..).symm
  have k := h'.comp id
  rw [cast, smul_mul_assoc, one_mul, subst_self] at k
  obtain ⟨ρ, hρ, near⟩ := I.congruent _ _ l _ _ M M' _ ψ ψ' hl h k
  have := Comparison.classes_eq.2 fun j => ProP.Comparison.isBounded_subst_sub_subst 2
    (isBounded_pderiv_integrals M' I.law j) hρ h.constantCoeff_eq h'.constantCoeff_eq h.integral near
  rw [e, e', cast, smul, smul, smul_act, smul_act, Matrix.map_one _ (map_zero ι) (map_one ι), act_one] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 hs) this.symm

theorem conjugates_inv (h : M.Conjugates σ M') : M'.Conjugates σ⁻¹ M :=
  ⟨isConjugate_inv M.isPeriodMatrix h.1, fun j β β' => σ.symm_apply_eq.2 (h.2 j β β').symm⟩

theorem cyclotomicCharacter_eq_one (hl : l ≠ 2) (h : IsInertial ι σ) :
    (cyclotomicCharacter ℂ l σ : ℤ_[l]) = 1 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have root := Complex.isPrimitiveRoot_exp (l ^ n) (NeZero.ne _)
  have := cyclotomicCharacter.spec l σ _ root.pow_eq_one
  rw [inertial_apply_of_pow_eq_one h (Nat.Prime.odd_of_ne_two Fact.out hl).pow.not_two_dvd_nat
    root.pow_eq_one] at this
  have := (root.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 ((pow_one _).trans this)
  rw [← root.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this.symm

theorem symplectic_tate {ε : ℝ} {t : Transport ι ε Ω Ω'} (h : t.IsRegular) (hl : l ≠ 2) :
    (t.tate l)ᵀ * riemannForm ℤ_[l] g * t.tate l = riemannForm ℤ_[l] g := by
  suffices ∀ n, ((t.tate l)ᵀ * riemannForm ℤ_[l] g * t.tate l).map (PadicInt.toZModPow n) =
      (riemannForm ℤ_[l] g).map (PadicInt.toZModPow n) from
    Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun n => congrFun₂ (this n) i j
  intro n
  have := h.label_symplectic (l ^ n) (Nat.Prime.odd_of_ne_two Fact.out hl).pow
  change Matrix.map _ (Int.castRingHom (ZMod (l ^ n))) = _ at this
  simp only [Matrix.map_mul, transpose_map, ProP.Comparison.Transport.map_riemannForm, h.map_tate_of_ne_two l hl]
    at this ⊢
  exact this

theorem inv_eq_rosati {R : Type} [CommRing R] {U : Mat (g + g) R}
    (h : Uᵀ * riemannForm R g * U = riemannForm R g) : U⁻¹ = rosati U :=
  inv_eq_left_inv (rosati_mul_self_of_symplectic h)

theorem compositesAreCrystalline_of (I : FormalGroupHypotheses₂ ι) (near : TransportsAreNear ι)
    (regular : TransportsAreRegular ι) : CompositesAreCrystalline ι := by
  intro n Z hn hZ good
  obtain ⟨N, -⟩ := I.models n Z hZ good
  obtain ⟨ε₁, h₁, flat⟩ := horizontal I.law I.critical I.bounded near n Z N hn
  obtain ⟨ε₂, h₂, nearby⟩ := I.nearby n Z N hn
  obtain ⟨ε₃, h₃, regular⟩ := regular n Z hn hZ
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, ?_⟩
  intro ε le Y t g l _ Ω Ω' σ γ B s ψ χ hl hs hΩ hΩ' hσ conj hγ hψ hχ etale deRham
  simp only [le_min_iff] at le
  obtain ⟨N', hr, same⟩ := nearby ε le.2.1 Y t
  replace flat : _ = act (t.deRham.map ι) _ := flat Y (t.mono le.1) N' hr
  have forth : Realises N N' (t.tate l) t.deRham := ⟨X, (same l hl).1, by rwa [subst_self]⟩
  have back : Realises N' N (t.tate l)⁻¹ t.deRham⁻¹ := ⟨X, (same l hl).2, by
    rw [subst_self, flat, act_act, ← Matrix.map_mul, inv_eq_rosati t.symplectic,
      rosati_mul_self_of_symplectic t.symplectic]
    simp⟩
  refine ⟨hΩ, hΩ', hσ, conj, fun M M' h => ⟨?_, ?_⟩⟩
  · refine Realises.classes_eq I hl hs ?_ (I.inertia _ l _ _ M M' σ γ hl hσ h hγ)
    rw [← etale, ← deRham]
    exact ((realises_hom N M' I hχ).comp back).comp (realises_hom M N' I hψ)
  · refine Realises.classes_eq I hl hs ?_ (I.inertia _ l _ _ M' M _ _ hl (isInertial_inv hσ)
      (conjugates_inv h) (isTateMatrix_inv hl hΩ hΩ' hγ))
    have multiplier := multiplier_of_isTateMatrix hl hΩ hΩ' conj hγ
    rw [cyclotomicCharacter_eq_one hl hσ, one_smul] at multiplier
    have smul {R : Type} [CommRing R] (U : Mat (g + g) R) : s • rosati U = rosati (s • U) := by
      simp only [← Int.cast_smul_eq_zsmul R, rosati_smul]
    rw [inv_eq_rosati multiplier, smul, smul, ← etale, ← deRham, inv_eq_rosati t.symplectic,
      inv_eq_rosati (symplectic_tate (regular ε le.2.2 Y t) hl)]
    simp only [rosati_mul, rosati_rosati, ← rosati_map]
    exact (realises_hom N' M I (isHom_rosati hΩ t.isPeriodMatrix hψ)).comp
      (forth.comp (realises_hom M' N I (isHom_rosati hZ hΩ' hχ)))

theorem crystallineLaws_of (I : FormalGroupHypotheses₂ ι) : CrystallineLaws ι where
  one {g Ω} h := ⟨h, h, isInertial_one, isConjugate_one Ω, fun M M' k => by
    have := Realises.classes_eq (l := 3) (B := 1) I (by decide) one_ne_zero
      (by simpa using realises_hom (l := 3) M M' I (isHom_one Ω))
      (I.inertia _ 3 _ _ M M' 1 1 (by decide) isInertial_one k (isTateMatrix_one h))
    simp [this, rosati_one]⟩
  mul h' h := ⟨h.source, h'.target, isInertial_mul h'.isInertial h.isInertial,
    isConjugate_mul h'.isConjugate h.isConjugate, fun M M'' k => by
      obtain ⟨M', c⟩ := I.conjugates _ _ _ M _ h.target h.isInertial.1 h.isConjugate
      have e := h.integrals M M' c
      have e' := h'.integrals M' M'' ⟨h'.isConjugate, fun j β β' => c.2 j β β' ▸ k.2 j β β'⟩
      rw [rosati_mul, Matrix.map_mul, Matrix.map_mul, ← act_act, ← act_act, ← e.1, ← e'.2]
      exact ⟨e'.1, e.2⟩⟩
  inv h := ⟨h.target, h.source, isInertial_inv h.isInertial, isConjugate_inv h.source h.isConjugate,
    fun M' M k => by
      rw [rosati_rosati]
      exact (h.integrals M M' (conjugates_inv k)).symm⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
