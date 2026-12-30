import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Rigidity.RigidityLemma
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proper.ExtensionFromLaurent
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isProper_twoAffineLineCover

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 6400000 in
example : True := trivial

noncomputable section
namespace ProjectiveLineTwoAffineCover
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

attribute [local instance] MvPolynomial.gradedAlgebra

variable (S : Type u) [CommRing S]

abbrev 𝒜 : ℕ → Submodule S (MvPolynomial (Fin 2) S) := MvPolynomial.homogeneousSubmodule (Fin 2) S

theorem X_mem (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) S) ∈ 𝒜 S 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X S i)

theorem C_mem (s : S) : (MvPolynomial.C s : MvPolynomial (Fin 2) S) ∈ 𝒜 S 0 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C _ s)

theorem X_mul_X_mem : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ∈ 𝒜 S 2 :=
  SetLike.mul_mem_graded (X_mem S 0) (X_mem S 1)

noncomputable def ψ : S →+* ↥(𝒜 S 0) where
  toFun s := ⟨MvPolynomial.C s, C_mem S s⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem ψ_bijective : Function.Bijective (ψ S) := by
  constructor
  · intro a b h
    have := congrArg Subtype.val h
    exact MvPolynomial.C_injective _ _ this
  · rintro ⟨p, hp⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    refine ⟨MvPolynomial.coeff 0 p, Subtype.ext ?_⟩
    change MvPolynomial.C (MvPolynomial.coeff 0 p) = p
    by_cases h0 : p = 0
    · subst h0; simp
    · exact ((CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp (hp.totalDegree h0)).symm

theorem adjoin_X_eq_top : Algebra.adjoin (↥(𝒜 S 0)) (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) S)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C s =>
    have : (MvPolynomial.C s : MvPolynomial (Fin 2) S) = algebraMap (↥(𝒜 S 0)) (MvPolynomial (Fin 2) S) (ψ S s) := rfl
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)

scoped instance finiteType_𝒜0 : Algebra.FiniteType (↥(𝒜 S 0)) (MvPolynomial (Fin 2) S) := by
  classical
  exact ⟨⟨(Finset.univ : Finset (Fin 2)).image MvPolynomial.X, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact adjoin_X_eq_top S⟩⟩

section Charts
variable (S : Type u) [CommRing S]
open HomogeneousLocalization

abbrev X0 : MvPolynomial (Fin 2) S := MvPolynomial.X 0
abbrev X1 : MvPolynomial (Fin 2) S := MvPolynomial.X 1

theorem mem_one_smul {p : MvPolynomial (Fin 2) S} (h : p ∈ 𝒜 S 1) : p ∈ 𝒜 S (1 • 1) := by simpa using h

def t₀ : Away (𝒜 S) (X0 S) := Away.mk (𝒜 S) (X_mem S 0) 1 (X1 S) (mem_one_smul S (X_mem S 1))

def t₁ : Away (𝒜 S) (X1 S) := Away.mk (𝒜 S) (X_mem S 1) 1 (X0 S) (mem_one_smul S (X_mem S 0))

@[scoped simp] theorem val_t₀ : (t₀ S).val = Localization.mk (X1 S) (⟨X0 S ^ 1, 1, rfl⟩ : Submonoid.powers (X0 S)) :=
  Away.val_mk _ _ _ _ _
@[scoped simp] theorem val_t₁ : (t₁ S).val = Localization.mk (X0 S) (⟨X1 S ^ 1, 1, rfl⟩ : Submonoid.powers (X1 S)) :=
  Away.val_mk _ _ _ _ _

def b₀ : Polynomial S →+* Away (𝒜 S) (X0 S) :=
  Polynomial.eval₂RingHom ((fromZeroRingHom (𝒜 S) _).comp (ψ S)) (t₀ S)

def b₁ : Polynomial S →+* Away (𝒜 S) (X1 S) :=
  Polynomial.eval₂RingHom ((fromZeroRingHom (𝒜 S) _).comp (ψ S)) (t₁ S)

@[scoped simp] theorem b₀_C (s : S) : b₀ S (Polynomial.C s) = fromZeroRingHom (𝒜 S) _ (ψ S s) := by simp [b₀]
@[scoped simp] theorem b₀_X : b₀ S Polynomial.X = t₀ S := by simp [b₀]
@[scoped simp] theorem b₁_C (s : S) : b₁ S (Polynomial.C s) = fromZeroRingHom (𝒜 S) _ (ψ S s) := by simp [b₁]
@[scoped simp] theorem b₁_X : b₁ S Polynomial.X = t₁ S := by simp [b₁]

theorem val_fromZeroRingHom_ψ (x : Submonoid (MvPolynomial (Fin 2) S)) (s : S) :
    (fromZeroRingHom (𝒜 S) x (ψ S s)).val = algebraMap (MvPolynomial (Fin 2) S) (Localization x) (MvPolynomial.C s) := by
  rw [← Localization.mk_one_eq_algebraMap]; rfl

def d₀ : MvPolynomial (Fin 2) S →+* Polynomial S := (MvPolynomial.aeval ![(1 : Polynomial S), Polynomial.X]).toRingHom

def d₁ : MvPolynomial (Fin 2) S →+* Polynomial S := (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial S)]).toRingHom

@[scoped simp] theorem dehomogenizeZero_coordZero_eq_one : d₀ S (X0 S) = 1 := by simp [d₀]
@[scoped simp] theorem d₀_X1 : d₀ S (X1 S) = Polynomial.X := by simp [d₀]
@[scoped simp] theorem d₀_C (s : S) : d₀ S (MvPolynomial.C s) = Polynomial.C s := by simp [d₀]
@[scoped simp] theorem dehomogenizeOne_coordZero_eq_X : d₁ S (X0 S) = Polynomial.X := by simp [d₁]
@[scoped simp] theorem d₁_X1 : d₁ S (X1 S) = 1 := by simp [d₁]
@[scoped simp] theorem d₁_C (s : S) : d₁ S (MvPolynomial.C s) = Polynomial.C s := by simp [d₁]

def e₀ : Away (𝒜 S) (X0 S) →+* Polynomial S :=
  (Localization.awayLift (d₀ S) (X0 S) (by rw [dehomogenizeZero_coordZero_eq_one]; exact isUnit_one)).comp
    (algebraMap (Away (𝒜 S) (X0 S)) (Localization.Away (X0 S)))

def e₁ : Away (𝒜 S) (X1 S) →+* Polynomial S :=
  (Localization.awayLift (d₁ S) (X1 S) (by rw [d₁_X1]; exact isUnit_one)).comp
    (algebraMap (Away (𝒜 S) (X1 S)) (Localization.Away (X1 S)))

theorem e₀_b₀ : (e₀ S).comp (b₀ S) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro s
    simp only [RingHom.comp_apply, b₀_C, RingHom.id_apply, e₀, HomogeneousLocalization.algebraMap_apply,
      val_fromZeroRingHom_ψ]
    erw [IsLocalization.Away.lift_eq]
    exact d₀_C S s
  · simp only [RingHom.comp_apply, b₀_X, RingHom.id_apply, e₀, HomogeneousLocalization.algebraMap_apply, val_t₀]
    rw [Localization.awayLift_mk (d₀ S) (X0 S) (X1 S) 1 (by rw [dehomogenizeZero_coordZero_eq_one, one_mul]) 1]
    simp

theorem e₁_b₁ : (e₁ S).comp (b₁ S) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro s
    simp only [RingHom.comp_apply, b₁_C, RingHom.id_apply, e₁, HomogeneousLocalization.algebraMap_apply,
      val_fromZeroRingHom_ψ]
    erw [IsLocalization.Away.lift_eq]
    exact d₁_C S s
  · simp only [RingHom.comp_apply, b₁_X, RingHom.id_apply, e₁, HomogeneousLocalization.algebraMap_apply, val_t₁]
    rw [Localization.awayLift_mk (d₁ S) (X1 S) (X0 S) 1 (by rw [d₁_X1, one_mul]) 1]
    simp

end Charts

section Equivs
variable (S : Type u) [CommRing S]
open HomogeneousLocalization

theorem b₀_injective : Function.Injective (b₀ S) := by
  intro a b h
  have := congrArg (e₀ S) h
  rwa [← RingHom.comp_apply, ← RingHom.comp_apply, e₀_b₀, RingHom.id_apply, RingHom.id_apply] at this

theorem b₁_injective : Function.Injective (b₁ S) := by
  intro a b h
  have := congrArg (e₁ S) h
  rwa [← RingHom.comp_apply, ← RingHom.comp_apply, e₁_b₁, RingHom.id_apply, RingHom.id_apply] at this

def rangeSub (f : MvPolynomial (Fin 2) S) (b : Polynomial S →+* Away (𝒜 S) f)
    (hb : ∀ s, b (Polynomial.C s) = fromZeroRingHom (𝒜 S) _ (ψ S s)) : Subalgebra (↥(𝒜 S 0)) (Away (𝒜 S) f) :=
  { b.range with
    algebraMap_mem' := fun a => by
      obtain ⟨s, rfl⟩ := (ψ_bijective S).2 a
      exact ⟨Polynomial.C s, by rw [hb]; rfl⟩ }

theorem mem_rangeSub {f : MvPolynomial (Fin 2) S} {b : Polynomial S →+* Away (𝒜 S) f} {hb} {y : Away (𝒜 S) f} :
    y ∈ rangeSub S f b hb ↔ y ∈ b.range := Iff.rfl

theorem surjective_of_gens {f : MvPolynomial (Fin 2) S} (hf : f ∈ 𝒜 S 1) (b : Polynomial S →+* Away (𝒜 S) f)
    (hb : ∀ s, b (Polynomial.C s) = fromZeroRingHom (𝒜 S) _ (ψ S s))
    (hgen : ∀ (a : ℕ) (ai : Fin 2 → ℕ) (hai : ∑ i, ai i • (1 : ℕ) = a • 1),
      Away.mk (𝒜 S) hf a (∏ i, MvPolynomial.X i ^ ai i) (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun i _ ↦ X_mem S i) ∈ b.range) :
    Function.Surjective b := by
  have htop := Away.adjoin_mk_prod_pow_eq_top (𝒜 := 𝒜 S) hf (Fin 2) MvPolynomial.X (adjoin_X_eq_top S) (fun _ => 1) (X_mem S)
  have hle : Algebra.adjoin (↥(𝒜 S 0)) { x | ∃ (a : ℕ) (ai : Fin 2 → ℕ) (hai : ∑ i, ai i • (1 : ℕ) = a • 1) (_ : ∀ i, ai i ≤ 1),
      Away.mk (𝒜 S) hf a (∏ i, MvPolynomial.X i ^ ai i) (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun i _ ↦ X_mem S i) = x } ≤
      rangeSub S f b hb := by
    rw [Algebra.adjoin_le_iff]
    rintro x ⟨a, ai, hai, -, rfl⟩
    exact hgen a ai hai
  intro y
  have hy : y ∈ (⊤ : Subalgebra (↥(𝒜 S 0)) (Away (𝒜 S) f)) := Algebra.mem_top
  rw [← htop] at hy
  exact (mem_rangeSub S).mp (hle hy)

theorem val_b₀_X_pow (n : ℕ) : (b₀ S (Polynomial.X ^ n)).val =
    Localization.mk (X1 S ^ n) (⟨X0 S ^ n, n, rfl⟩ : Submonoid.powers (X0 S)) := by
  rw [map_pow, b₀_X, val_pow, val_t₀, Localization.mk_pow]
  congr 1
  exact Subtype.ext (by simp [SubmonoidClass.coe_pow])

theorem val_b₁_X_pow (n : ℕ) : (b₁ S (Polynomial.X ^ n)).val =
    Localization.mk (X0 S ^ n) (⟨X1 S ^ n, n, rfl⟩ : Submonoid.powers (X1 S)) := by
  rw [map_pow, b₁_X, val_pow, val_t₁, Localization.mk_pow]
  congr 1
  exact Subtype.ext (by simp [SubmonoidClass.coe_pow])

theorem b₀_surjective : Function.Surjective (b₀ S) := by
  refine surjective_of_gens S (X_mem S 0) (b₀ S) (b₀_C S) fun a ai hai => ⟨Polynomial.X ^ ai 1, ?_⟩
  apply val_injective
  rw [val_b₀_X_pow, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Fin.prod_univ_two]
  simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
  change X0 S ^ a * X1 S ^ ai 1 = X0 S ^ ai 1 * (MvPolynomial.X 0 ^ ai 0 * MvPolynomial.X 1 ^ ai 1)
  rw [← hai]; ring

theorem b₁_surjective : Function.Surjective (b₁ S) := by
  refine surjective_of_gens S (X_mem S 1) (b₁ S) (b₁_C S) fun a ai hai => ⟨Polynomial.X ^ ai 0, ?_⟩
  apply val_injective
  rw [val_b₁_X_pow, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Fin.prod_univ_two]
  simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
  change X1 S ^ a * X0 S ^ ai 0 = X1 S ^ ai 0 * (MvPolynomial.X 0 ^ ai 0 * MvPolynomial.X 1 ^ ai 1)
  rw [← hai]; ring

def B₀ : Polynomial S ≃+* Away (𝒜 S) (X0 S) := RingEquiv.ofBijective (b₀ S) ⟨b₀_injective S, b₀_surjective S⟩

def B₁ : Polynomial S ≃+* Away (𝒜 S) (X1 S) := RingEquiv.ofBijective (b₁ S) ⟨b₁_injective S, b₁_surjective S⟩

@[scoped simp] theorem B₀_apply (p : Polynomial S) : B₀ S p = b₀ S p := rfl
@[scoped simp] theorem B₁_apply (p : Polynomial S) : B₁ S p = b₁ S p := rfl

theorem B₀_symm_eq_e₀ : (B₀ S).symm.toRingHom = e₀ S := by
  apply RingHom.ext; intro y
  obtain ⟨p, rfl⟩ := b₀_surjective S y
  change (B₀ S).symm (B₀ S p) = e₀ S (b₀ S p)
  rw [RingEquiv.symm_apply_apply, ← RingHom.comp_apply, e₀_b₀, RingHom.id_apply]

theorem B₁_symm_eq_e₁ : (B₁ S).symm.toRingHom = e₁ S := by
  apply RingHom.ext; intro y
  obtain ⟨p, rfl⟩ := b₁_surjective S y
  change (B₁ S).symm (B₁ S p) = e₁ S (b₁ S p)
  rw [RingEquiv.symm_apply_apply, ← RingHom.comp_apply, e₁_b₁, RingHom.id_apply]

end Equivs

section Overlap
variable (S : Type u) [CommRing S]
open HomogeneousLocalization

abbrev X01 : MvPolynomial (Fin 2) S := X0 S * X1 S

theorem hx01 : X01 S = X0 S * X1 S := rfl
theorem hx10 : X01 S = X1 S * X0 S := mul_comm _ _

def m₀ : Away (𝒜 S) (X0 S) →+* Away (𝒜 S) (X01 S) := awayMap (𝒜 S) (X_mem S 1) (hx01 S)
def m₁ : Away (𝒜 S) (X1 S) →+* Away (𝒜 S) (X01 S) := awayMap (𝒜 S) (X_mem S 0) (hx10 S)

theorem isLocalization_m₀ :
    letI := (m₀ S).toAlgebra
    IsLocalization.Away (t₀ S) (Away (𝒜 S) (X01 S)) := by
  have h := Away.isLocalization_mul (𝒜 := 𝒜 S) (X_mem S 0) (X_mem S 1) (hx01 S) one_ne_zero
  have ht : Away.isLocalizationElem (𝒜 := 𝒜 S) (X_mem S 0) (X_mem S 1) = t₀ S := by
    apply val_injective; simp [Away.val_mk, t₀]
  rw [ht] at h
  exact h

def B₀₁ : LaurentPolynomial S ≃+* Away (𝒜 S) (X01 S) :=
  letI := (m₀ S).toAlgebra
  haveI := isLocalization_m₀ S
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (Polynomial.X : Polynomial S))
    (T := Submonoid.powers (t₀ S)) (LaurentPolynomial S) (Away (𝒜 S) (X01 S)) (B₀ S)
    (by rw [Submonoid.map_powers]; simp)

theorem B₀₁_toLaurent (p : Polynomial S) : B₀₁ S (Polynomial.toLaurent p) = m₀ S (B₀ S p) := by
  letI := (m₀ S).toAlgebra
  haveI := isLocalization_m₀ S
  rw [← LaurentPolynomial.algebraMap_eq_toLaurent]
  exact IsLocalization.ringEquivOfRingEquiv_eq _ p

theorem B₀₁_comp_toLaurent : (B₀₁ S).toRingHom.comp (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S) =
    (m₀ S).comp (B₀ S).toRingHom := RingHom.ext (B₀₁_toLaurent S)

theorem m₀_fromZero (s : S) : m₀ S (fromZeroRingHom (𝒜 S) _ (ψ S s)) = fromZeroRingHom (𝒜 S) _ (ψ S s) :=
  awayMap_fromZeroRingHom ..
theorem m₁_fromZero (s : S) : m₁ S (fromZeroRingHom (𝒜 S) _ (ψ S s)) = fromZeroRingHom (𝒜 S) _ (ψ S s) :=
  awayMap_fromZeroRingHom ..

theorem m₀_t₀_mul_m₁_t₁ : m₀ S (t₀ S) * m₁ S (t₁ S) = 1 := by
  apply val_injective
  rw [val_mul, val_one, m₀, m₁, t₀, t₁, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, Localization.mk_mul,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ring

theorem B₀₁_comp_toLaurentInv :
    (B₀₁ S).toRingHom.comp (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)) = (m₁ S).comp (B₁ S).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro s
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Polynomial.toLaurent_C]
    change B₀₁ S (LaurentPolynomial.invert (LaurentPolynomial.C s)) = m₁ S (B₁ S (Polynomial.C s))
    rw [show LaurentPolynomial.invert (LaurentPolynomial.C s) = LaurentPolynomial.C s by simp, ← Polynomial.toLaurent_C,
      B₀₁_toLaurent, B₀_apply, B₁_apply, b₀_C, b₁_C, m₀_fromZero, m₁_fromZero]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Polynomial.toLaurent_X]
    change B₀₁ S (LaurentPolynomial.invert (LaurentPolynomial.T 1)) = m₁ S (B₁ S Polynomial.X)
    rw [LaurentPolynomial.invert_T, B₁_apply, b₁_X]

    have h1 : B₀₁ S (LaurentPolynomial.T 1) = m₀ S (t₀ S) := by
      rw [← Polynomial.toLaurent_X, B₀₁_toLaurent, B₀_apply, b₀_X]
    have h2 : B₀₁ S (LaurentPolynomial.T (-1)) * B₀₁ S (LaurentPolynomial.T 1) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add]; simp
    rw [h1] at h2
    have h3 := m₀_t₀_mul_m₁_t₁ S
    calc B₀₁ S (LaurentPolynomial.T (-1)) = B₀₁ S (LaurentPolynomial.T (-1)) * (m₀ S (t₀ S) * m₁ S (t₁ S)) := by
          rw [h3, mul_one]
      _ = m₁ S (t₁ S) := by rw [← mul_assoc, h2, one_mul]

end Overlap

section SchemeLevel
variable (S : Type u) [CommRing S]
open HomogeneousLocalization

def j₀ : Spec (CommRingCat.of (Away (𝒜 S) (X0 S))) ⟶ Proj (𝒜 S) := Proj.awayι (𝒜 S) (X0 S) (X_mem S 0) one_pos
def j₁ : Spec (CommRingCat.of (Away (𝒜 S) (X1 S))) ⟶ Proj (𝒜 S) := Proj.awayι (𝒜 S) (X1 S) (X_mem S 1) one_pos
def j₀₁ : Spec (CommRingCat.of (Away (𝒜 S) (X01 S))) ⟶ Proj (𝒜 S) := Proj.awayι (𝒜 S) (X01 S) (X_mul_X_mem S) two_pos

scoped instance : IsOpenImmersion (j₀ S) := by unfold j₀; infer_instance
scoped instance : IsOpenImmersion (j₁ S) := by unfold j₁; infer_instance

theorem m₀_j₀ : Spec.map (CommRingCat.ofHom (m₀ S)) ≫ j₀ S = j₀₁ S := Proj.SpecMap_awayMap_awayι ..
theorem m₁_j₁ : Spec.map (CommRingCat.ofHom (m₁ S)) ≫ j₁ S = j₀₁ S := Proj.SpecMap_awayMap_awayι ..

def specIso {R T : Type u} [CommRing R] [CommRing T] (e : R ≃+* T) : Spec (CommRingCat.of T) ≅ Spec (CommRingCat.of R) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from RingHom.ext e.apply_symm_apply,
      CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from RingHom.ext e.symm_apply_apply,
      CommRingCat.ofHom_id, Spec.map_id]

def c₀ : Spec (CommRingCat.of (Polynomial S)) ≅ Spec (CommRingCat.of (Away (𝒜 S) (X0 S))) := specIso (B₀ S).symm
def c₁ : Spec (CommRingCat.of (Polynomial S)) ≅ Spec (CommRingCat.of (Away (𝒜 S) (X1 S))) := specIso (B₁ S).symm
def c₀₁ : Spec (CommRingCat.of (LaurentPolynomial S)) ≅ Spec (CommRingCat.of (Away (𝒜 S) (X01 S))) := specIso (B₀₁ S).symm

theorem c₀_hom : (c₀ S).hom = Spec.map (CommRingCat.ofHom (B₀ S).symm.toRingHom) := rfl
theorem c₁_hom : (c₁ S).hom = Spec.map (CommRingCat.ofHom (B₁ S).symm.toRingHom) := rfl
theorem c₀₁_hom : (c₀₁ S).hom = Spec.map (CommRingCat.ofHom (B₀₁ S).symm.toRingHom) := rfl

def i₀ : Spec (CommRingCat.of (Polynomial S)) ⟶ Proj (𝒜 S) := (c₀ S).hom ≫ j₀ S
def i₁ : Spec (CommRingCat.of (Polynomial S)) ⟶ Proj (𝒜 S) := (c₁ S).hom ≫ j₁ S

scoped instance : IsOpenImmersion (i₀ S) := by unfold i₀; infer_instance
scoped instance : IsOpenImmersion (i₁ S) := by unfold i₁; infer_instance

def p : Proj (𝒜 S) ⟶ Spec (CommRingCat.of S) := Proj.toSpecZero (𝒜 S) ≫ Spec.map (CommRingCat.ofHom (ψ S))

scoped instance isIso_specMap_ψ : IsIso (Spec.map (CommRingCat.ofHom (ψ S))) := by
  change IsIso (Spec.map (RingEquiv.ofBijective (ψ S) (ψ_bijective S)).toCommRingCatIso.hom)
  infer_instance

scoped instance isProper_p : IsProper (p S) := by unfold p; infer_instance

theorem toLaurent_B₀symm : CommRingCat.ofHom (B₀ S).symm.toRingHom ≫
    CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S) =
      CommRingCat.ofHom (m₀ S) ≫ CommRingCat.ofHom (B₀₁ S).symm.toRingHom := by
  apply CommRingCat.hom_ext; apply RingHom.ext; intro y
  obtain ⟨q, rfl⟩ := (B₀ S).surjective y
  change Polynomial.toLaurent ((B₀ S).symm (B₀ S q)) = (B₀₁ S).symm (m₀ S (B₀ S q))
  rw [RingEquiv.symm_apply_apply, ← B₀₁_toLaurent, RingEquiv.symm_apply_apply]

theorem toLaurentInv_B₁symm : CommRingCat.ofHom (B₁ S).symm.toRingHom ≫
    CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)) =
      CommRingCat.ofHom (m₁ S) ≫ CommRingCat.ofHom (B₀₁ S).symm.toRingHom := by
  apply CommRingCat.hom_ext; apply RingHom.ext; intro y
  obtain ⟨q, rfl⟩ := (B₁ S).surjective y
  have := congrArg (fun φ => φ q) (B₀₁_comp_toLaurentInv S)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
  change (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp Polynomial.toLaurent) ((B₁ S).symm (B₁ S q)) =
    (B₀₁ S).symm (m₁ S (B₁ S q))
  rw [RingEquiv.symm_apply_apply, ← this]
  change _ = (B₀₁ S).symm ((B₀₁ S) _)
  rw [RingEquiv.symm_apply_apply]; rfl

theorem glue : Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)) ≫ i₀ S =
    Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))) ≫ i₁ S := by
  rw [i₀, i₁, c₀_hom, c₁_hom, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, toLaurent_B₀symm, toLaurentInv_B₁symm,
    Spec.map_comp_assoc, Spec.map_comp_assoc, m₀_j₀, m₁_j₁]

theorem specMap_toLaurent_comp_chartZero : Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)) ≫ (c₀ S).hom =
    (c₀₁ S).hom ≫ Spec.map (CommRingCat.ofHom (m₀ S)) := by
  rw [c₀_hom, c₀₁_hom, ← Spec.map_comp, ← Spec.map_comp, toLaurent_B₀symm]

theorem specMap_invert_toLaurent_comp_chartOne : Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))) ≫ (c₁ S).hom =
    (c₀₁ S).hom ≫ Spec.map (CommRingCat.ofHom (m₁ S)) := by
  rw [c₁_hom, c₀₁_hom, ← Spec.map_comp, ← Spec.map_comp, toLaurentInv_B₁symm]

theorem isPullback_m : IsPullback (Spec.map (CommRingCat.ofHom (m₀ S))) (Spec.map (CommRingCat.ofHom (m₁ S))) (j₀ S) (j₁ S) := by
  refine IsPullback.of_iso_pullback ⟨by rw [m₀_j₀, m₁_j₁]⟩
    (Proj.pullbackAwayιIso (𝒜 S) (X_mem S 0) one_pos (X_mem S 1) one_pos (hx01 S)).symm ?_ ?_
  · exact Proj.pullbackAwayιIso_inv_fst ..
  · exact Proj.pullbackAwayιIso_inv_snd (hx := hx01 S) ..

theorem isPullback_i : IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))
    (Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))) (i₀ S) (i₁ S) := by
  refine IsPullback.of_iso (isPullback_m S) (c₀₁ S).symm (c₀ S).symm (c₁ S).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← specMap_toLaurent_comp_chartZero, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← specMap_invert_toLaurent_comp_chartOne, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp, i₀]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp, i₁]

theorem i₀_p : i₀ S ≫ p S = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) := by
  rw [i₀, p, c₀_hom, Category.assoc, j₀, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro s
  change (B₀ S).symm (fromZeroRingHom (𝒜 S) _ (ψ S s)) = algebraMap S (Polynomial S) s
  rw [← b₀_C, ← B₀_apply, RingEquiv.symm_apply_apply]
  rfl

theorem i₁_p : i₁ S ≫ p S = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) := by
  rw [i₁, p, c₁_hom, Category.assoc, j₁, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro s
  change (B₁ S).symm (fromZeroRingHom (𝒜 S) _ (ψ S s)) = algebraMap S (Polynomial S) s
  rw [← b₁_C, ← B₁_apply, RingEquiv.symm_apply_apply]
  rfl

theorem cover : Set.range (i₀ S).base ∪ Set.range (i₁ S).base = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have htop := Proj.iSup_basicOpen_eq_top' (𝒜 S) (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) S)
    (fun i => ⟨1, X_mem S i⟩) (adjoin_X_eq_top S)
  have hx : x ∈ (⨆ i, Proj.basicOpen (𝒜 S) (MvPolynomial.X i) : (Proj (𝒜 S)).Opens) := by rw [htop]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  fin_cases i
  · left
    change x ∈ Proj.basicOpen (𝒜 S) (X0 S) at hi
    rw [← Proj.opensRange_awayι (𝒜 S) (X0 S) (X_mem S 0) one_pos] at hi
    obtain ⟨y, rfl⟩ := hi
    refine ⟨(c₀ S).inv.base y, ?_⟩
    rw [i₀, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply _ (c₀ S).hom, Iso.inv_hom_id]; rfl
  · right
    change x ∈ Proj.basicOpen (𝒜 S) (X1 S) at hi
    rw [← Proj.opensRange_awayι (𝒜 S) (X1 S) (X_mem S 1) one_pos] at hi
    obtain ⟨y, rfl⟩ := hi
    refine ⟨(c₁ S).inv.base y, ?_⟩
    rw [i₁, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply _ (c₁ S).hom, Iso.inv_hom_id]; rfl

end SchemeLevel

section Integral
variable (S : Type u) [CommRing S]
open HomogeneousLocalization

theorem toLaurent_eq_algebraMap : (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S) =
    algebraMap (Polynomial S) (LaurentPolynomial S) :=
  RingHom.ext fun f => (LaurentPolynomial.algebraMap_eq_toLaurent f).symm

scoped instance isOpenImmersion_toLaurent :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))) := by
  rw [toLaurent_eq_algebraMap]
  exact IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial S)

scoped instance isOpenImmersion_toLaurentInv :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  haveI : IsIso (Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom)) := by
    change IsIso (specIso (LaurentPolynomial.invert (R := S)).toRingEquiv).hom
    infer_instance
  infer_instance

def ch : Bool → (Spec (CommRingCat.of (Polynomial S)) ⟶ Proj (𝒜 S))
  | false => i₀ S
  | true => i₁ S

scoped instance isOpenImmersion_chartMap (b : Bool) : IsOpenImmersion (ch S b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion (i₀ S))
  · exact inferInstanceAs (IsOpenImmersion (i₁ S))

theorem isIntegral [IsDomain S] : IsIntegral (Proj (𝒜 S)) := by

  let 𝒰 : (Proj (𝒜 S)).OpenCover :=
    Scheme.Cover.mkOfCovers Bool (fun _ => Spec (CommRingCat.of (Polynomial S))) (ch S)
      (fun x => by
        rcases (Set.eq_univ_iff_forall.mp (cover S) x) with ⟨y, hy⟩ | ⟨y, hy⟩
        · exact ⟨false, y, hy⟩
        · exact ⟨true, y, hy⟩)
  haveI : ∀ b, IsReduced (𝒰.X b) := fun b => inferInstanceAs (IsReduced (Spec (CommRingCat.of (Polynomial S))))
  have hred : IsReduced (Proj (𝒜 S)) := IsReduced.of_openCover _ 𝒰

  haveI : IrreducibleSpace ↥(Spec (CommRingCat.of (Polynomial S))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Polynomial S)))
  haveI : IrreducibleSpace ↥(Spec (CommRingCat.of (LaurentPolynomial S))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (LaurentPolynomial S)))
  have h0 : IsIrreducible (Set.range (i₀ S).base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (i₀ S).base.hom.continuous.continuousOn

  set g := Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))) with hg
  have hgopen : IsOpen (Set.range g.base) := g.isOpenEmbedding.isOpen_range
  have hgne : (Set.range g.base).Nonempty := Set.range_nonempty _
  have hgdense : Dense (Set.range g.base) := hgopen.dense hgne
  have hcl : closure (Set.range (i₀ S).base) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← cover S, Set.union_subset_iff]
    refine ⟨subset_closure, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure (Set.range g.base) := hgdense y
    have h1 : (i₁ S).base y ∈ closure ((i₁ S).base '' Set.range g.base) :=
      map_mem_closure (i₁ S).base.hom.continuous hy fun _ h => Set.mem_image_of_mem _ h
    refine closure_mono ?_ h1
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨(Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))).base z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, glue S]
  have hirr : IrreducibleSpace ↥(Proj (𝒜 S)) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hcl]
    exact h0.closure
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨hirr, hred⟩

end Integral

theorem main (S : Type u) [CommRing S] :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of S)) (i₀ i₁ : Spec (CommRingCat.of (Polynomial S)) ⟶ P),
      IsProper p ∧ IsOpenImmersion i₀ ∧ IsOpenImmersion i₁ ∧
      i₀ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) ∧
      i₁ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) ∧
      Set.range i₀.base ∪ Set.range i₁.base = Set.univ ∧
      Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)) ≫ i₀ =
        Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
          (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))) ≫ i₁ ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))
        (Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
          (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))) i₀ i₁ ∧
      (IsDomain S → IsIntegral P) :=
  ⟨Proj (𝒜 S), p S, i₀ S, i₁ S, isProper_p S, inferInstance, inferInstance, i₀_p S, i₁_p S, cover S, glue S,
    isPullback_i S, fun h => @isIntegral S _ h⟩

end ProjectiveLineTwoAffineCover
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_twoAffineLineCover.ProjectiveLineTwoAffineCover"
end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_twoAffineLineCover.ProjectiveLineTwoAffineCover"

theorem solution (S : Type u) [CommRing S] :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of S)) (i₀ i₁ : Spec (CommRingCat.of (Polynomial S)) ⟶ P),
      IsProper p ∧ IsOpenImmersion i₀ ∧ IsOpenImmersion i₁ ∧
      i₀ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) ∧
      i₁ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) ∧
      Set.range i₀.base ∪ Set.range i₁.base = Set.univ ∧
      Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)) ≫ i₀ =
        Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
          (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))) ≫ i₁ ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))
        (Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
          (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))) i₀ i₁ ∧
      (IsDomain S → IsIntegral P) :=
  ProjectiveLineTwoAffineCover.main S
end S_AlgebraicGeometry_exists_isProper_twoAffineLineCover
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in

theorem AlgebraicGeometry.exists_isProper_twoAffineLineCover (S : Type u) [CommRing S] :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of S)) (i₀ i₁ : Spec (CommRingCat.of (Polynomial S)) ⟶ P),
      IsProper p ∧ IsOpenImmersion i₀ ∧ IsOpenImmersion i₁ ∧
      i₀ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) ∧
      i₁ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) ∧
      Set.range i₀.base ∪ Set.range i₁.base = Set.univ ∧
      Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)) ≫ i₀ =
        Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
          (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S))) ≫ i₁ ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))
        (Spec.map (CommRingCat.ofHom (((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom).comp
          (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)))) i₀ i₁ ∧
      (IsDomain S → IsIntegral P) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isProper_twoAffineLineCover.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial LaurentPolynomial NeronModelInfra GoodReductionJacobian"

universe u

noncomputable section

namespace TorusAndAffineLineToAbelianVariety

namespace ProjectiveLine

variable (S : Type u) [CommRing S]

abbrev A1 : Scheme.{u} := Spec (CommRingCat.of S[X])

abbrev Gm : Scheme.{u} := Spec (CommRingCat.of S[T;T⁻¹])

abbrev f₀ : Gm S ⟶ A1 S :=
  Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : S[X] →+* S[T;T⁻¹]))

abbrev f₁ : Gm S ⟶ A1 S :=
  Spec.map (CommRingCat.ofHom
    ((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom.comp
      (Polynomial.toLaurent : S[X] →+* S[T;T⁻¹])))

scoped instance isOpenImmersion_f₀ : IsOpenImmersion (f₀ S) :=
  IsOpenImmersion.of_isLocalization (R := S[X]) (S := S[T;T⁻¹]) Polynomial.X

theorem f₁_eq : f₁ S =
    Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom) ≫ f₀ S := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem invert_comp_invert :
    (LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom.comp
      (LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom = RingHom.id _ :=
  RingHom.ext fun x => (LaurentPolynomial.invert (R := S)).symm_apply_apply x

scoped instance isIso_specMap_invert :
    IsIso (Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, invert_comp_invert, CommRingCat.ofHom_id,
      Spec.map_id]; exact ⟨rfl, rfl⟩⟩

scoped instance isOpenImmersion_f₁ : IsOpenImmersion (f₁ S) := by
  rw [f₁_eq]; infer_instance

end ProjectiveLine
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine"

def ProjectiveLine (S : Type u) [CommRing S] : Scheme.{u} :=
  pushout (ProjectiveLine.f₀ S) (ProjectiveLine.f₁ S)

namespace ProjectiveLine

variable (S : Type u) [CommRing S]

def ι₀ : A1 S ⟶ ProjectiveLine S := pushout.inl (f₀ S) (f₁ S)

def ι₁ : A1 S ⟶ ProjectiveLine S := pushout.inr (f₀ S) (f₁ S)

@[reassoc]
theorem glue_condition : f₀ S ≫ ι₀ S = f₁ S ≫ ι₁ S := pushout.condition

scoped instance isOpenImmersion_ι₀ : IsOpenImmersion (ι₀ S) :=
  (Scheme.IsLocallyDirected.openCover (span (f₀ S) (f₁ S))).map_prop WalkingSpan.left

scoped instance isOpenImmersion_ι₁ : IsOpenImmersion (ι₁ S) :=
  (Scheme.IsLocallyDirected.openCover (span (f₀ S) (f₁ S))).map_prop WalkingSpan.right

theorem f₀_comp_algebraMap_eq :
    f₀ S ≫ Spec.map (CommRingCat.ofHom (algebraMap S S[X])) =
      f₁ S ≫ Spec.map (CommRingCat.ofHom (algebraMap S S[X])) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a <;> simp

def toSpec : ProjectiveLine S ⟶ Spec (CommRingCat.of S) :=
  pushout.desc (Spec.map (CommRingCat.ofHom (algebraMap S S[X])))
    (Spec.map (CommRingCat.ofHom (algebraMap S S[X]))) (f₀_comp_algebraMap_eq S)

@[reassoc (attr := simp)]
theorem ι₀_toSpec : ι₀ S ≫ toSpec S = Spec.map (CommRingCat.ofHom (algebraMap S S[X])) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem ι₁_toSpec : ι₁ S ≫ toSpec S = Spec.map (CommRingCat.ofHom (algebraMap S S[X])) :=
  pushout.inr_desc _ _ _

theorem hom_ext {W : Scheme.{u}} (g h : ProjectiveLine S ⟶ W) (h₀ : ι₀ S ≫ g = ι₀ S ≫ h)
    (h₁ : ι₁ S ≫ g = ι₁ S ≫ h) : g = h :=
  pushout.hom_ext h₀ h₁

theorem mem_range_ι₀_or_mem_range_ι₁ (x : ProjectiveLine S) :
    x ∈ Set.range (ι₀ S).base ∨ x ∈ Set.range (ι₁ S).base := by
  obtain ⟨i, y, hy⟩ := (Scheme.IsLocallyDirected.openCover (span (f₀ S) (f₁ S))).exists_eq x
  rcases i with (_ | _ | _)
  · left
    refine ⟨(f₀ S).base y, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    change (colimit.ι (span (f₀ S) (f₁ S)) WalkingSpan.left) ((span (f₀ S) (f₁ S)).map
      (WidePushoutShape.Hom.init WalkingPair.left) y) = x
    rw [← Scheme.Hom.comp_apply, colimit.w]
    exact hy
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

def pt (a : S) : Spec (CommRingCat.of S) ⟶ ProjectiveLine S :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ ι₀ S

@[reassoc (attr := simp)]
theorem pt_toSpec (a : S) : pt S a ≫ toSpec S = 𝟙 _ := by
  rw [pt, Category.assoc, ι₀_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (Polynomial.evalRingHom a).comp (algebraMap S S[X]) = RingHom.id S from
      RingHom.ext fun x => by simp, CommRingCat.ofHom_id, Spec.map_id]

section Functoriality

variable {S} {S' : Type u} [CommRing S']

def homOfRingHoms (a₀ a₁ : S[X] →+* S'[X]) (b : S[T;T⁻¹] →+* S'[T;T⁻¹])
    (h₀ : b.comp Polynomial.toLaurent = (Polynomial.toLaurent).comp a₀)
    (h₁ : b.comp ((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom.comp Polynomial.toLaurent) =
      ((LaurentPolynomial.invert (R := S')).toRingEquiv.toRingHom.comp Polynomial.toLaurent).comp a₁) :
    ProjectiveLine S' ⟶ ProjectiveLine S :=
  pushout.map (f₀ S') (f₁ S') (f₀ S) (f₁ S) (Spec.map (CommRingCat.ofHom a₀))
    (Spec.map (CommRingCat.ofHom a₁)) (Spec.map (CommRingCat.ofHom b))
    (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h₀])
    (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h₁])

variable (a₀ a₁ : S[X] →+* S'[X]) (b : S[T;T⁻¹] →+* S'[T;T⁻¹])
    (h₀ : b.comp Polynomial.toLaurent = (Polynomial.toLaurent).comp a₀)
    (h₁ : b.comp ((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom.comp Polynomial.toLaurent) =
      ((LaurentPolynomial.invert (R := S')).toRingEquiv.toRingHom.comp Polynomial.toLaurent).comp a₁)

@[reassoc (attr := simp)]
theorem ι₀_homOfRingHoms :
    ι₀ S' ≫ homOfRingHoms a₀ a₁ b h₀ h₁ = Spec.map (CommRingCat.ofHom a₀) ≫ ι₀ S :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem ι₁_homOfRingHoms :
    ι₁ S' ≫ homOfRingHoms a₀ a₁ b h₀ h₁ = Spec.map (CommRingCat.ofHom a₁) ≫ ι₁ S :=
  pushout.inr_desc _ _ _

end Functoriality
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine"

end ProjectiveLine
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine"

end TorusAndAffineLineToAbelianVariety
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

namespace TorusAndAffineLineToAbelianVariety
namespace ProjectiveLine

variable (S : Type u) [CommRing S]

theorem range_ι₁_inter_range_ι₀_nonempty [Nontrivial S] :
    (Set.range (ι₁ S).base ∩ Set.range (ι₀ S).base).Nonempty := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Gm S))
  refine ⟨(f₀ S ≫ ι₀ S).base z, ⟨(f₁ S).base z, ?_⟩, ⟨(f₀ S).base z, rfl⟩⟩
  rw [glue_condition]
  rfl

scoped instance isIntegral [IsDomain S] : IsIntegral (ProjectiveLine S) := by
  let 𝒰 := Scheme.IsLocallyDirected.openCover (span (f₀ S) (f₁ S))
  haveI : IsDomain S[T;T⁻¹] :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (X : S[X])) S[T;T⁻¹]
      (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  haveI : ∀ i, IsReduced (𝒰.X i) := by
    rintro (_ | _ | _)
    · change IsReduced (Gm S); infer_instance
    · change IsReduced (A1 S); infer_instance
    · change IsReduced (A1 S); infer_instance
  haveI : IsReduced (ProjectiveLine S) := IsReduced.of_openCover _ 𝒰
  have hA : IsIrreducible (Set.range (ι₀ S).base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (A1 S)).image _
      (ι₀ S).base.hom.continuous.continuousOn
  have hB : IsIrreducible (Set.range (ι₁ S).base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (A1 S)).image _
      (ι₁ S).base.hom.continuous.continuousOn
  have hBA : Set.range (ι₁ S).base ⊆ closure (Set.range (ι₀ S).base) :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hB.isPreirreducible
      (ι₀ S).isOpenEmbedding.isOpen_range (range_ι₁_inter_range_ι₀_nonempty S)).trans
      (closure_mono Set.inter_subset_right)
  have huniv : closure (Set.range (ι₀ S).base) = Set.univ :=
    Set.eq_univ_of_univ_subset fun x _ =>
      (mem_range_ι₀_or_mem_range_ι₁ S x).elim (fun h => subset_closure h) fun h => hBA h
  haveI : IrreducibleSpace (ProjectiveLine S) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← huniv]
    exact hA.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

scoped instance compactSpace : CompactSpace (ProjectiveLine S) := by
  refine ⟨?_⟩
  have h : Set.range (ι₀ S).base ∪ Set.range (ι₁ S).base = Set.univ :=
    Set.eq_univ_of_forall fun x => mem_range_ι₀_or_mem_range_ι₁ S x
  rw [← h]
  exact (isCompact_range (ι₀ S).base.hom.continuous).union
    (isCompact_range (ι₁ S).base.hom.continuous)

theorem mem_range_f₀_iff (p : A1 S) : p ∈ Set.range (f₀ S).base ↔ (X : S[X]) ∉ p.asIdeal := by
  have h := PrimeSpectrum.localization_away_comap_range (R := S[X]) S[T;T⁻¹] (X : S[X])
  have hb : ⇑(f₀ S).base = PrimeSpectrum.comap (algebraMap S[X] S[T;T⁻¹]) :=
    funext fun x => Spec.map_apply _ x
  rw [hb]
  exact Set.ext_iff.mp h p

theorem mem_range_f₁_iff (p : A1 S) : p ∈ Set.range (f₁ S).base ↔ (X : S[X]) ∉ p.asIdeal := by
  rw [← mem_range_f₀_iff, f₁_eq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr, Set.image_univ]
  exact (Scheme.homeoOfIso (asIso (Spec.map (CommRingCat.ofHom
    (LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom)))).surjective

theorem ι₀_apply_eq_ι₁_apply_iff (x₀ x₁ : A1 S) :
    (ι₀ S).base x₀ = (ι₁ S).base x₁ ↔ ∃ w : Gm S, (f₀ S).base w = x₀ ∧ (f₁ S).base w = x₁ := by
  constructor
  · intro h
    obtain ⟨k, fi, fj, w, h₁, h₂⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := span (f₀ S) (f₁ S))
        (i := WalkingSpan.left) (j := WalkingSpan.right) (xi := x₀) (xj := x₁)).mp h
    rcases k with (_ | _ | _)
    · rcases fi with _ | _
      rcases fj with _ | _
      exact ⟨w, h₁, h₂⟩
    · rcases fj with _ | _
    · rcases fi with _ | _
  · rintro ⟨w, rfl, rfl⟩
    change (f₀ S ≫ ι₀ S).base w = (f₁ S ≫ ι₁ S).base w
    rw [glue_condition]

end TorusAndAffineLineToAbelianVariety.ProjectiveLine
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

namespace TorusAndAffineLineToAbelianVariety
namespace ProjectiveLine

section BaseChange

variable {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')

theorem ringHom_T_neg_one {B : Type*} [CommRing B] (b : S[T;T⁻¹] →+* B) (v : B)
    (h : b (T 1) * v = 1) : b (T (-1)) = v := by
  calc b (T (-1)) = b (T (-1)) * (b (T 1) * v) := by rw [h, mul_one]
    _ = b (T (-1) * T 1) * v := by rw [map_mul, mul_assoc]
    _ = v := by rw [← T_add, neg_add_cancel, T_zero, map_one, one_mul]

def laurentOverlapBaseChange : S[T;T⁻¹] →+* S'[T;T⁻¹] :=
  IsLocalization.Away.lift (X : S[X])
    (g := (Polynomial.toLaurent : S'[X] →+* _).comp (Polynomial.mapRingHom φ))
    (by simpa using isUnit_T (R := S') 1)

@[scoped simp]
theorem laurentOverlapBaseChange_toLaurent (p : S[X]) :
    laurentOverlapBaseChange φ (Polynomial.toLaurent p) = Polynomial.toLaurent (Polynomial.map φ p) :=
  IsLocalization.Away.lift_eq (x := (X : S[X])) _ p

@[scoped simp]
theorem laurentOverlapBaseChange_C (s : S) :
    laurentOverlapBaseChange φ (LaurentPolynomial.C s) = LaurentPolynomial.C (φ s) := by
  rw [← Polynomial.toLaurent_C, laurentOverlapBaseChange_toLaurent, Polynomial.map_C, Polynomial.toLaurent_C]

@[scoped simp]
theorem laurentOverlapBaseChange_T (n : ℤ) : laurentOverlapBaseChange φ (T n) = T n := by
  have h1 : laurentOverlapBaseChange φ (T 1) = T 1 := by
    rw [← Polynomial.toLaurent_X, laurentOverlapBaseChange_toLaurent, Polynomial.map_X, Polynomial.toLaurent_X]
  have hn1 : laurentOverlapBaseChange φ (T (-1)) = T (-1) :=
    ringHom_T_neg_one _ _ (by rw [h1, ← T_add]; rfl)

  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [T_add, map_mul, ih, h1]; exact (T_add _ _).symm
  | pred n ih => rw [sub_eq_add_neg, T_add, map_mul, ih, hn1]; exact (T_add _ _).symm

theorem laurentOverlapBaseChange_comp_f₁ :
    (laurentOverlapBaseChange φ).comp ((LaurentPolynomial.invert (R := S)).toRingEquiv.toRingHom.comp Polynomial.toLaurent) =
      ((LaurentPolynomial.invert (R := S')).toRingEquiv.toRingHom.comp Polynomial.toLaurent).comp
        (Polynomial.mapRingHom φ) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

def map : ProjectiveLine S' ⟶ ProjectiveLine S :=
  homOfRingHoms (Polynomial.mapRingHom φ) (Polynomial.mapRingHom φ) (laurentOverlapBaseChange φ)
    (IsLocalization.Away.lift_comp (x := (X : S[X])) _) (laurentOverlapBaseChange_comp_f₁ φ)

@[reassoc (attr := simp)]
theorem ι₀_map : ι₀ S' ≫ map φ = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫ ι₀ S :=
  ι₀_homOfRingHoms _ _ _ _ _

@[reassoc (attr := simp)]
theorem ι₁_map : ι₁ S' ≫ map φ = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫ ι₁ S :=
  ι₁_homOfRingHoms _ _ _ _ _

@[reassoc (attr := simp)]
theorem map_toSpec : map φ ≫ toSpec S = toSpec S' ≫ Spec.map (CommRingCat.ofHom φ) := by
  apply hom_ext
  · rw [ι₀_map_assoc, ι₀_toSpec, ι₀_toSpec_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext x <;> simp
  · rw [ι₁_map_assoc, ι₁_toSpec, ι₁_toSpec_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext x <;> simp

@[reassoc]
theorem pt_map (s : S) : pt S' (φ s) ≫ map φ = Spec.map (CommRingCat.ofHom φ) ≫ pt S s := by
  rw [pt, pt, Category.assoc, ι₀_map, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2; ext x <;> simp

theorem preimage_opensRange_ι₀ : map φ ⁻¹ᵁ (ι₀ S).opensRange = (ι₀ S').opensRange := by
  ext x
  simp only [TopologicalSpace.Opens.map_coe, Scheme.Hom.coe_opensRange, Set.mem_preimage,
    Set.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    rcases mem_range_ι₀_or_mem_range_ι₁ S' x with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨z, rfl⟩
    ·
      have hx : (map φ).base ((ι₁ S').base z) =
          (ι₁ S).base ((Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))).base z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ι₁_map]
      rw [hx] at hy
      obtain ⟨w, hw₀, hw₁⟩ := (ι₀_apply_eq_ι₁_apply_iff S _ _).mp hy
      have hz : (X : S'[X]) ∉ z.asIdeal := by
        have := (mem_range_f₁_iff S _).mp ⟨w, hw₁⟩
        rwa [Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, CommRingCat.hom_ofHom,
          Polynomial.coe_mapRingHom, Polynomial.map_X] at this
      obtain ⟨w', rfl⟩ := (mem_range_f₁_iff S' z).mpr hz
      exact ⟨(f₀ S').base w', by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, glue_condition]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))).base y, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ι₀_map]⟩

theorem preimage_opensRange_ι₁ : map φ ⁻¹ᵁ (ι₁ S).opensRange = (ι₁ S').opensRange := by
  ext x
  simp only [TopologicalSpace.Opens.map_coe, Scheme.Hom.coe_opensRange, Set.mem_preimage,
    Set.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    rcases mem_range_ι₀_or_mem_range_ι₁ S' x with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hx : (map φ).base ((ι₀ S').base z) =
          (ι₀ S).base ((Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))).base z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ι₀_map]
      rw [hx] at hy
      obtain ⟨w, hw₀, hw₁⟩ := (ι₀_apply_eq_ι₁_apply_iff S _ _).mp hy.symm
      have hz : (X : S'[X]) ∉ z.asIdeal := by
        have := (mem_range_f₀_iff S _).mp ⟨w, hw₀⟩
        rwa [Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, CommRingCat.hom_ofHom,
          Polynomial.coe_mapRingHom, Polynomial.map_X] at this
      obtain ⟨w', rfl⟩ := (mem_range_f₀_iff S' z).mpr hz
      exact ⟨(f₁ S').base w', by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, glue_condition]⟩
    · exact ⟨z, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))).base y, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ι₁_map]⟩

attribute [local instance] Polynomial.algebra in

theorem isPullback_chart :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)))
      (Spec.map (CommRingCat.ofHom (algebraMap S' S'[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap S S[X]))) (Spec.map (CommRingCat.ofHom φ)) := by
  letI := φ.toAlgebra
  have h := CommRingCat.isPushout_of_isPushout S S' S[X] S'[X]

  have := isPullback_SpecMap_of_isPushout _ _ _ _ h

  exact this.flip

theorem isPullback_map :
    IsPullback (map φ) (toSpec S') (toSpec S) (Spec.map (CommRingCat.ofHom φ)) := by
  let 𝒰 : (ProjectiveLine S).OpenCover :=
    Scheme.Cover.mkOfCovers WalkingPair (fun _ => A1 S)
      (fun j => WalkingPair.casesOn j (ι₀ S) (ι₁ S))
      (fun x => (mem_range_ι₀_or_mem_range_ι₁ S x).elim (fun ⟨y, hy⟩ => ⟨.left, y, hy⟩)
        fun ⟨y, hy⟩ => ⟨.right, y, hy⟩)
      (by rintro (_ | _) <;> dsimp only <;> infer_instance)
  refine Scheme.isPullback_of_openCover _ _ _ _ 𝒰 ?_
  rintro (_ | _)
  · have sq := (IsOpenImmersion.isPullback _ _ _ _ (ι₀_map φ) (preimage_opensRange_ι₀ φ)).flip
    change IsPullback (pullback.snd (map φ) (ι₀ S)) (pullback.fst (map φ) (ι₀ S) ≫ toSpec S')
      (ι₀ S ≫ toSpec S) _
    rw [ι₀_toSpec]
    refine (isPullback_chart φ).of_iso sq.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_ <;> simp
  · have sq := (IsOpenImmersion.isPullback _ _ _ _ (ι₁_map φ) (preimage_opensRange_ι₁ φ)).flip
    change IsPullback (pullback.snd (map φ) (ι₁ S)) (pullback.fst (map φ) (ι₁ S) ≫ toSpec S')
      (ι₁ S ≫ toSpec S) _
    rw [ι₁_toSpec]
    refine (isPullback_chart φ).of_iso sq.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_ <;> simp

end BaseChange
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

end TorusAndAffineLineToAbelianVariety.ProjectiveLine
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

namespace TorusAndAffineLineToAbelianVariety
namespace ProjectiveLine

section Package

variable {S : Type u} [CommRing S] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of S))
  (i₀ i₁ : A1 S ⟶ P) [IsOpenImmersion i₀] [IsOpenImmersion i₁]
  (hi₀ : i₀ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S S[X])))
  (hi₁ : i₁ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S S[X])))
  (hcov : Set.range i₀.base ∪ Set.range i₁.base = Set.univ)
  (hglue : f₀ S ≫ i₀ = f₁ S ≫ i₁) (hpb : IsPullback (f₀ S) (f₁ S) i₀ i₁)

def toPkg : ProjectiveLine S ⟶ P := pushout.desc i₀ i₁ hglue

@[reassoc (attr := simp)] theorem ι₀_toPkg : ι₀ S ≫ toPkg i₀ i₁ hglue = i₀ := pushout.inl_desc _ _ _
@[reassoc (attr := simp)] theorem ι₁_toPkg : ι₁ S ≫ toPkg i₀ i₁ hglue = i₁ := pushout.inr_desc _ _ _

def pkgCover : P.OpenCover :=
  Scheme.Cover.mkOfCovers WalkingPair (fun _ => A1 S) (fun j => WalkingPair.casesOn j i₀ i₁)
    (fun x => by
      have hx : x ∈ Set.range i₀.base ∪ Set.range i₁.base := by rw [hcov]; trivial
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨.left, y, hy⟩
      · exact ⟨.right, y, hy⟩)
    (by rintro (_ | _) <;> dsimp only <;> infer_instance)

include hpb in
theorem localMorphisms_agree_on_overlap (a b : WalkingPair) :
    pullback.fst ((pkgCover i₀ i₁ hcov).f a) ((pkgCover i₀ i₁ hcov).f b) ≫
        WalkingPair.casesOn (motive := fun _ => A1 S ⟶ ProjectiveLine S) a (ι₀ S) (ι₁ S) =
      pullback.snd ((pkgCover i₀ i₁ hcov).f a) ((pkgCover i₀ i₁ hcov).f b) ≫
        WalkingPair.casesOn (motive := fun _ => A1 S ⟶ ProjectiveLine S) b (ι₀ S) (ι₁ S) := by
  rcases a with _ | _ <;> rcases b with _ | _
  · change pullback.fst i₀ i₀ ≫ ι₀ S = pullback.snd i₀ i₀ ≫ ι₀ S
    congr 1
    rw [← cancel_mono i₀]; exact pullback.condition
  · change pullback.fst i₀ i₁ ≫ ι₀ S = pullback.snd i₀ i₁ ≫ ι₁ S
    rw [← hpb.isoPullback_inv_fst, ← hpb.isoPullback_inv_snd, Category.assoc, Category.assoc,
      glue_condition]
  · change pullback.fst i₁ i₀ ≫ ι₁ S = pullback.snd i₁ i₀ ≫ ι₀ S
    rw [← hpb.flip.isoPullback_inv_fst, ← hpb.flip.isoPullback_inv_snd, Category.assoc,
      Category.assoc, glue_condition]
  · change pullback.fst i₁ i₁ ≫ ι₁ S = pullback.snd i₁ i₁ ≫ ι₁ S
    congr 1
    rw [← cancel_mono i₁]; exact pullback.condition

def fromPkg : P ⟶ ProjectiveLine S :=
  (pkgCover i₀ i₁ hcov).glueMorphisms
    (fun j => WalkingPair.casesOn (motive := fun _ => A1 S ⟶ ProjectiveLine S) j (ι₀ S) (ι₁ S))
    (localMorphisms_agree_on_overlap i₀ i₁ hcov hpb)

@[reassoc (attr := simp)]
theorem i₀_fromPkg : i₀ ≫ fromPkg i₀ i₁ hcov hpb = ι₀ S :=
  Scheme.Cover.ι_glueMorphisms (pkgCover i₀ i₁ hcov) _ _ WalkingPair.left

@[reassoc (attr := simp)]
theorem i₁_fromPkg : i₁ ≫ fromPkg i₀ i₁ hcov hpb = ι₁ S :=
  Scheme.Cover.ι_glueMorphisms (pkgCover i₀ i₁ hcov) _ _ WalkingPair.right

def isoPkg : ProjectiveLine S ≅ P where
  hom := toPkg i₀ i₁ hglue
  inv := fromPkg i₀ i₁ hcov hpb
  hom_inv_id := by
    apply ProjectiveLine.hom_ext
    · rw [ι₀_toPkg_assoc, i₀_fromPkg, Category.comp_id]
    · rw [ι₁_toPkg_assoc, i₁_fromPkg, Category.comp_id]
  inv_hom_id := by
    apply Scheme.Cover.hom_ext (pkgCover i₀ i₁ hcov)
    rintro (_ | _)
    · change i₀ ≫ _ = i₀ ≫ _
      rw [i₀_fromPkg_assoc, ι₀_toPkg, Category.comp_id]
    · change i₁ ≫ _ = i₁ ≫ _
      rw [i₁_fromPkg_assoc, ι₁_toPkg, Category.comp_id]

include hi₀ hi₁ in
theorem toPkg_comp : toPkg i₀ i₁ hglue ≫ p = toSpec S := by
  apply ProjectiveLine.hom_ext
  · rw [ι₀_toPkg_assoc, hi₀, ι₀_toSpec]
  · rw [ι₁_toPkg_assoc, hi₁, ι₁_toSpec]

include hi₀ hi₁ hcov hglue hpb in

theorem isProper_toSpec_of_pkg [IsProper p] : IsProper (toSpec S) := by
  rw [← toPkg_comp p i₀ i₁ hi₀ hi₁ hglue, show toPkg i₀ i₁ hglue = (isoPkg i₀ i₁ hcov hglue hpb).hom from rfl]
  infer_instance

end Package
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

end TorusAndAffineLineToAbelianVariety.ProjectiveLine
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

namespace TorusAndAffineLineToAbelianVariety

open NeronModelInfra GoodReductionJacobian

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  (G : RelativeGroupLaw R f)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (schemeHomOverComp ψ hψ x) := by
  set c := schemeHomOverComp ψ hψ (G.inv t x)
  set y := schemeHomOverComp ψ hψ x
  have hcy : G.mul t' c y = G.one t' := by
    rw [← G.mul_natural, G.inv_mul_cancel, G.one_natural]
  calc c = G.mul t' c (G.one t') := (G.mul_one t' c).symm
    _ = G.mul t' c (G.mul t' y (G.inv t' y)) := by rw [G.mul_inv_cancel]
    _ = G.mul t' (G.mul t' c y) (G.inv t' y) := (G.mul_assoc t' _ _ _).symm
    _ = G.inv t' y := by rw [hcy, G.one_mul]

theorem eq_of_mul_inv_eq_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a b : SchemeHomOver t f) (h : G.mul t a (G.inv t b) = G.one t) : a = b := by
  calc a = G.mul t a (G.one t) := (G.mul_one t a).symm
    _ = G.mul t a (G.mul t (G.inv t b) b) := by rw [G.inv_mul_cancel]
    _ = G.mul t (G.mul t a (G.inv t b)) b := (G.mul_assoc t _ _ _).symm
    _ = b := by rw [h, G.one_mul]

theorem coe_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (G.one t).1 = t ≫ (G.one (𝟙 _)).1 := by
  have := G.one_natural (𝟙 _) t t (Category.comp_id t)
  rw [← this, schemeHomOverComp_coe]

end TorusAndAffineLineToAbelianVariety
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

namespace TorusAndAffineLineToAbelianVariety

open TorusAndAffineLineToAbelianVariety.ProjectiveLine GoodReductionJacobian

variable (k : Type u) [Field k]

def ev1 : k[T;T⁻¹] →+* k :=
  IsLocalization.Away.lift (X : k[X]) (g := Polynomial.evalRingHom (1 : k)) (by simp)

@[scoped simp] theorem laurentEvalOne_toLaurent (p : k[X]) : ev1 k (Polynomial.toLaurent p) = p.eval 1 :=
  IsLocalization.Away.lift_eq (x := (X : k[X])) _ p

@[scoped simp] theorem ev1_C (a : k) : ev1 k (LaurentPolynomial.C a) = a := by
  rw [← Polynomial.toLaurent_C, laurentEvalOne_toLaurent, Polynomial.eval_C]

@[scoped simp] theorem laurentEvalOne_T (n : ℤ) : ev1 k (T n) = 1 := by
  have h1 : ev1 k (T 1) = 1 := by rw [← Polynomial.toLaurent_X, laurentEvalOne_toLaurent, Polynomial.eval_X]
  have hn1 : ev1 k (T (-1)) = 1 := ringHom_T_neg_one _ _ (by rw [h1, mul_one])
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [T_add, map_mul, ih, h1, mul_one]
  | pred n ih => rw [sub_eq_add_neg, T_add, map_mul, ih, hn1, mul_one]

theorem laurentEvalOne_comp_algebraMap : (ev1 k).comp (algebraMap k k[T;T⁻¹]) = RingHom.id k :=
  RingHom.ext fun a => by
    rw [RingHom.comp_apply, ← LaurentPolynomial.C_eq_algebraMap, ev1_C, RingHom.id_apply]

def y₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (ev1 k))

theorem y₀_comp : y₀ k ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = 𝟙 _ := by
  rw [y₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp, laurentEvalOne_comp_algebraMap, CommRingCat.ofHom_id,
    Spec.map_id]

def actA : k[X] →+* (k[T;T⁻¹])[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap k k[T;T⁻¹])) (Polynomial.C (T 1) * X)

def polynomialToLaurentCoeffPolynomial : k[X] →+* (k[T;T⁻¹])[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap k k[T;T⁻¹])) (Polynomial.C (T (-1)) * X)

@[scoped simp] theorem scalingCoaction_C (a : k) : actA k (Polynomial.C a) = Polynomial.C (LaurentPolynomial.C a) := by
  simp [actA]
@[scoped simp] theorem scalingCoaction_X : actA k X = Polynomial.C (T 1) * X := by simp [actA]
@[scoped simp] theorem actA'_C (a : k) : polynomialToLaurentCoeffPolynomial k (Polynomial.C a) = Polynomial.C (LaurentPolynomial.C a) := by
  simp [polynomialToLaurentCoeffPolynomial]
@[scoped simp] theorem actA'_X : polynomialToLaurentCoeffPolynomial k X = Polynomial.C (T (-1)) * X := by simp [polynomialToLaurentCoeffPolynomial]

theorem isUnit_toLaurent_scalingCoaction_X : IsUnit (Polynomial.toLaurent (actA k X)) := by
  rw [scalingCoaction_X, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
  exact ((isUnit_T (R := k) 1).map (LaurentPolynomial.C (R := k[T;T⁻¹]))).mul (isUnit_T 1)

def actB : k[T;T⁻¹] →+* (k[T;T⁻¹])[T;T⁻¹] :=
  IsLocalization.Away.lift (X : k[X]) (g := (Polynomial.toLaurent).comp (actA k))
    (by simpa using isUnit_toLaurent_scalingCoaction_X k)

@[scoped simp] theorem laurentScalingCoaction_toLaurent (p : k[X]) :
    actB k (Polynomial.toLaurent p) = Polynomial.toLaurent (actA k p) :=
  IsLocalization.Away.lift_eq (x := (X : k[X])) _ p

@[scoped simp] theorem laurentScalingCoaction_C (a : k) :
    actB k (LaurentPolynomial.C a) = LaurentPolynomial.C (LaurentPolynomial.C a) := by
  rw [← Polynomial.toLaurent_C, laurentScalingCoaction_toLaurent, scalingCoaction_C, Polynomial.toLaurent_C, Polynomial.toLaurent_C]

theorem laurentScalingCoaction_T_one : actB k (T 1) = LaurentPolynomial.C (T 1) * T 1 := by
  have h := laurentScalingCoaction_toLaurent k X
  rwa [scalingCoaction_X, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, Polynomial.toLaurent_X] at h

theorem laurentScalingCoaction_T_neg_one : actB k (T (-1)) = LaurentPolynomial.C (T (-1)) * T (-1) :=
  ringHom_T_neg_one _ _ (by
    rw [laurentScalingCoaction_T_one, mul_mul_mul_comm, ← T_add, ← map_mul, ← T_add]
    simp)

theorem laurentScalingCoaction_comp_invert :
    (actB k).comp ((LaurentPolynomial.invert (R := k)).toRingEquiv.toRingHom.comp Polynomial.toLaurent) =
      ((LaurentPolynomial.invert (R := k[T;T⁻¹])).toRingEquiv.toRingHom.comp Polynomial.toLaurent).comp
        (polynomialToLaurentCoeffPolynomial k) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [Polynomial.toLaurent_C, laurentScalingCoaction_C, actA'_C]
  · simp [Polynomial.toLaurent_C, Polynomial.toLaurent_X, laurentScalingCoaction_T_neg_one, actA'_X]

def act : ProjectiveLine k[T;T⁻¹] ⟶ ProjectiveLine k :=
  homOfRingHoms (actA k) (polynomialToLaurentCoeffPolynomial k) (actB k) (IsLocalization.Away.lift_comp (x := (X : k[X])) _)
    (laurentScalingCoaction_comp_invert k)

abbrev π : ProjectiveLine k[T;T⁻¹] ⟶ ProjectiveLine k := map (algebraMap k k[T;T⁻¹])

abbrev σ : ProjectiveLine k ⟶ ProjectiveLine k[T;T⁻¹] := map (ev1 k)

theorem act_toSpec : act k ≫ toSpec k =
    toSpec k[T;T⁻¹] ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) := by
  apply ProjectiveLine.hom_ext
  · rw [act, ι₀_homOfRingHoms_assoc, ι₀_toSpec,
      ι₀_toSpec_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext x <;> simp
  · rw [act, ι₁_homOfRingHoms_assoc, ι₁_toSpec,
      ι₁_toSpec_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext x <;> simp

theorem σ_act : σ k ≫ act k = 𝟙 _ := by
  apply ProjectiveLine.hom_ext
  · rw [Category.comp_id, ι₀_map_assoc, act,
      ι₀_homOfRingHoms, ← Spec.map_comp_assoc]
    conv_rhs => rw [← Category.id_comp (ι₀ k)]
    congr 1
    rw [← Spec.map_id]; congr 1; ext x <;> simp
  · rw [Category.comp_id, ι₁_map_assoc, act,
      ι₁_homOfRingHoms, ← Spec.map_comp_assoc]
    conv_rhs => rw [← Category.id_comp (ι₁ k)]
    congr 1
    rw [← Spec.map_id]; congr 1; ext x <;> simp

theorem σ_π : σ k ≫ π k = 𝟙 _ := by
  apply ProjectiveLine.hom_ext
  · rw [Category.comp_id, ι₀_map_assoc, ι₀_map,
      ← Spec.map_comp_assoc]
    conv_rhs => rw [← Category.id_comp (ι₀ k)]
    congr 1
    rw [← Spec.map_id]; congr 1; ext x <;> simp
  · rw [Category.comp_id, ι₁_map_assoc, ι₁_map,
      ← Spec.map_comp_assoc]
    conv_rhs => rw [← Category.id_comp (ι₁ k)]
    congr 1
    rw [← Spec.map_id]; congr 1; ext x <;> simp

theorem σ_toSpec : σ k ≫ toSpec k[T;T⁻¹] = toSpec k ≫ y₀ k := map_toSpec _

theorem pt_zero_act : pt k[T;T⁻¹] 0 ≫ act k =
    Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) ≫ pt k 0 := by
  rw [pt, pt, Category.assoc, act, ι₀_homOfRingHoms, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp <;> try rfl

theorem pt_zero_π : pt k[T;T⁻¹] 0 ≫ π k =
    Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) ≫ pt k 0 := by
  have := pt_map (algebraMap k k[T;T⁻¹]) 0
  rwa [map_zero] at this

theorem pt_one_act : pt k[T;T⁻¹] 1 ≫ act k = f₀ k ≫ ι₀ k := by
  rw [pt, Category.assoc, act, ι₀_homOfRingHoms, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [Polynomial.toLaurent_C]
  · simp [Polynomial.toLaurent_C, Polynomial.toLaurent_X]

theorem pt_one_π : pt k[T;T⁻¹] 1 ≫ π k =
    Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) ≫ pt k 1 := by
  have := pt_map (algebraMap k k[T;T⁻¹]) 1
  rwa [map_one] at this

theorem connectedSpace_Gm : ConnectedSpace (Spec (CommRingCat.of k[T;T⁻¹])) := by
  haveI : IsDomain k[T;T⁻¹] :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (X : k[X])) k[T;T⁻¹]
      (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  infer_instance

section Family

variable {k} {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f)
  (ψ : ProjectiveLine k ⟶ A) (hψ : ψ ≫ f = toSpec k)

variable (k) in

abbrev tR : ProjectiveLine k[T;T⁻¹] ⟶ Spec (CommRingCat.of k) :=
  toSpec k[T;T⁻¹] ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))

def pAct : SchemeHomOver (tR k) f :=
  ⟨act k ≫ ψ, by rw [Category.assoc, hψ, act_toSpec]⟩

def affineLineAuxiliaryPoint : SchemeHomOver (tR k) f :=
  ⟨π k ≫ ψ, by rw [Category.assoc, hψ, map_toSpec]⟩

def ΦR : ProjectiveLine k[T;T⁻¹] ⟶ A :=
  (G.mul (tR k) (pAct ψ hψ) (G.inv (tR k) (affineLineAuxiliaryPoint ψ hψ))).1

theorem ΦR_comp : ΦR G ψ hψ ≫ f = tR k :=
  (G.mul (tR k) (pAct ψ hψ) (G.inv (tR k) (affineLineAuxiliaryPoint ψ hψ))).2

theorem comp_ΦR {T : Scheme.{u}} (g : T ⟶ ProjectiveLine k[T;T⁻¹]) (t : T ⟶ Spec (CommRingCat.of k))
    (hg : g ≫ tR k = t) :
    g ≫ ΦR G ψ hψ = (G.mul t ⟨g ≫ act k ≫ ψ, by rw [Category.assoc, Category.assoc, hψ, act_toSpec, ← hg]⟩
      (G.inv t ⟨g ≫ π k ≫ ψ, by rw [Category.assoc, Category.assoc, hψ, map_toSpec, ← hg]⟩)).1 := by
  have := congrArg Subtype.val (G.mul_natural (tR k) t g hg (pAct ψ hψ) (G.inv (tR k) (affineLineAuxiliaryPoint ψ hψ)))
  rw [schemeHomOverComp_coe] at this
  rw [ΦR, this, inv_natural G]
  rfl

theorem σ_ΦR : σ k ≫ ΦR G ψ hψ = toSpec k ≫ (G.one (𝟙 _)).1 := by
  rw [comp_ΦR G ψ hψ (σ k) (toSpec k) (by rw [← Category.assoc, σ_toSpec, Category.assoc, y₀_comp,
    Category.comp_id])]
  have h1 : (⟨σ k ≫ act k ≫ ψ, by simp only [← Category.assoc, σ_act, Category.id_comp]; exact hψ⟩ :
      SchemeHomOver (toSpec k) f) = ⟨ψ, hψ⟩ :=
    Subtype.ext (by simp only [← Category.assoc, σ_act, Category.id_comp])
  have h2 : (⟨σ k ≫ π k ≫ ψ, by simp only [← Category.assoc, σ_π, Category.id_comp]; exact hψ⟩ :
      SchemeHomOver (toSpec k) f) = ⟨ψ, hψ⟩ :=
    Subtype.ext (by simp only [← Category.assoc, σ_π, Category.id_comp])
  rw [h1, h2, G.mul_inv_cancel, coe_one G]

end Family
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

end TorusAndAffineLineToAbelianVariety
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

namespace TorusAndAffineLineToAbelianVariety

open TorusAndAffineLineToAbelianVariety.ProjectiveLine GoodReductionJacobian

variable {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}

theorem f₀_ι₀_comp_eq [IsProper (toSpec k)] (hA : AbelianSchemePropertyBundle k f)
    (ψ : ProjectiveLine k ⟶ A) (hψ : ψ ≫ f = toSpec k) :
    f₀ k ≫ ι₀ k ≫ ψ = Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) ≫ pt k 1 ≫ ψ := by
  obtain ⟨G⟩ := hA.hasGroupLaw
  haveI := hA.proper

  let fY : Spec (CommRingCat.of k[T;T⁻¹]) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))
  have hpb : IsPullback (π k) (toSpec k[T;T⁻¹]) (toSpec k) fY := isPullback_map _
  let e := hpb.isoPullback
  have e_fst : e.hom ≫ pullback.fst _ _ = π k := hpb.isoPullback_hom_fst
  have e_snd : e.hom ≫ pullback.snd _ _ = toSpec k[T;T⁻¹] := hpb.isoPullback_hom_snd
  let Φ : pullback (toSpec k) fY ⟶ A := e.inv ≫ ΦR G ψ hψ
  have hΦ : Φ ≫ f = pullback.fst (toSpec k) fY ≫ toSpec k := by
    simp only [Φ, Category.assoc, ΦR_comp]
    change e.inv ≫ (toSpec k[T;T⁻¹] ≫ fY) = _
    rw [← e_snd, Category.assoc, e.inv_hom_id_assoc]
    exact pullback.condition.symm

  have hσ : pullback.lift (𝟙 _) (toSpec k ≫ y₀ k)
      (by rw [Category.id_comp, Category.assoc, y₀_comp, Category.comp_id]) = σ k ≫ e.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, e_fst, σ_π]
    · rw [pullback.lift_snd, Category.assoc, e_snd, σ_toSpec]
  have hconst : pullback.lift (𝟙 _) (toSpec k ≫ y₀ k)
      (by rw [Category.id_comp, Category.assoc, y₀_comp, Category.comp_id]) ≫ Φ =
      toSpec k ≫ (G.one (𝟙 _)).1 := by
    rw [hσ, Category.assoc, e.hom_inv_id_assoc, σ_ΦR]

  have H := AlgebraicGeometry.exists_eq_snd_comp_of_comp_eq_const_of_isProper k (toSpec k) fY
    (connectedSpace_Gm k) f (pt k 0) (pt_toSpec k 0) (y₀ k) (y₀_comp k) Φ hΦ (G.one (𝟙 _)).1 hconst

  have hτ : pullback.lift (fY ≫ pt k 0) (𝟙 _)
      (by rw [Category.assoc, pt_toSpec, Category.comp_id, Category.id_comp]) = pt k[T;T⁻¹] 0 ≫ e.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, e_fst, pt_zero_π]
    · rw [pullback.lift_snd, Category.assoc, e_snd, pt_toSpec]
  have hτΦ : pullback.lift (fY ≫ pt k 0) (𝟙 _)
      (by rw [Category.assoc, pt_toSpec, Category.comp_id, Category.id_comp]) ≫ Φ = fY ≫ (G.one (𝟙 _)).1 := by
    rw [hτ, Category.assoc, e.hom_inv_id_assoc,
      comp_ΦR G ψ hψ (pt k[T;T⁻¹] 0) fY (by rw [← Category.assoc, pt_toSpec, Category.id_comp])]
    have h1 : (⟨pt k[T;T⁻¹] 0 ≫ act k ≫ ψ, by
          rw [Category.assoc, Category.assoc, hψ, act_toSpec, pt_toSpec_assoc]⟩ : SchemeHomOver fY f) =
        ⟨pt k[T;T⁻¹] 0 ≫ π k ≫ ψ, by rw [Category.assoc, Category.assoc, hψ, map_toSpec, pt_toSpec_assoc]⟩ :=
      Subtype.ext (by simp only [← Category.assoc, pt_zero_act, pt_zero_π])
    rw [h1, G.mul_inv_cancel, coe_one G]
  rw [hτΦ] at H

  have key := congrArg (fun g => pt k[T;T⁻¹] 1 ≫ e.hom ≫ g) H
  rw [e.hom_inv_id_assoc, reassoc_of% e_snd, pt_toSpec_assoc,
    comp_ΦR G ψ hψ (pt k[T;T⁻¹] 1) fY (by rw [← Category.assoc, pt_toSpec, Category.id_comp])] at key
  have key' := congrArg Subtype.val
    (eq_of_mul_inv_eq_one G fY _ _ (Subtype.ext (key.trans (coe_one G fY).symm)))
  simp only at key'
  rwa [← Category.assoc, pt_one_act, ← Category.assoc, pt_one_π, Category.assoc, Category.assoc] at key'

end TorusAndAffineLineToAbelianVariety
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

namespace TorusAndAffineLineToAbelianVariety

open TorusAndAffineLineToAbelianVariety.ProjectiveLine GoodReductionJacobian

variable {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}

theorem isProper_toSpec (k : Type u) [Field k] : IsProper (toSpec k) := by
  obtain ⟨P, p, i₀, i₁, hP, hI₀, hI₁, hi₀, hi₁, hcov, hglue, hpb, -⟩ :=
    AlgebraicGeometry.exists_isProper_twoAffineLineCover k
  exact isProper_toSpec_of_pkg p i₀ i₁ hi₀ hi₁ hcov hglue hpb

theorem isDominant_f₀ : IsDominant (f₀ k) := by
  refine ⟨?_⟩
  rw [DenseRange]
  refine IsOpen.dense (f₀ k).isOpenEmbedding.isOpen_range ?_
  obtain ⟨z⟩ := (inferInstance : Nonempty (Gm k))
  exact ⟨_, Set.mem_range_self z⟩

theorem exists_eq_comp_of_hom_spec_polynomial (hA : AbelianSchemePropertyBundle k f)
    (ψ₀ : Spec (CommRingCat.of (Polynomial k)) ⟶ A)
    (hψ₀ : ψ₀ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :
    ∃ a : Spec (CommRingCat.of k) ⟶ A, a ≫ f = 𝟙 _ ∧
      ψ₀ = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) ≫ a := by
  haveI := hA.proper
  haveI := isProper_toSpec k

  let inv : k[T;T⁻¹] →+* k[T;T⁻¹] := (LaurentPolynomial.invert (R := k)).toRingEquiv.toRingHom
  obtain ⟨ψ₁, hψ₁, hψ₁f⟩ := AlgebraicGeometry.exists_toLaurent_comp_eq_of_isProper f
    (Spec.map (CommRingCat.ofHom inv) ≫ f₀ k ≫ ψ₀) (by
      rw [Category.assoc, Category.assoc, hψ₀, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun a => by
        simp only [RingHom.comp_apply, Polynomial.algebraMap_eq, Polynomial.toLaurent_C]
        exact (LaurentPolynomial.invert (R := k)).commutes a)
  have w : f₀ k ≫ ψ₀ = f₁ k ≫ ψ₁ := by
    rw [f₁_eq, Category.assoc, hψ₁, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      invert_comp_invert, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

  let ψ : ProjectiveLine k ⟶ A := pushout.desc ψ₀ ψ₁ w
  have hι₀ψ : ι₀ k ≫ ψ = ψ₀ := pushout.inl_desc _ _ _
  have hι₁ψ : ι₁ k ≫ ψ = ψ₁ := pushout.inr_desc _ _ _
  have hψ : ψ ≫ f = toSpec k := by
    apply ProjectiveLine.hom_ext
    · rw [reassoc_of% hι₀ψ, hψ₀, ι₀_toSpec]
    · rw [reassoc_of% hι₁ψ, hψ₁f, ι₁_toSpec]

  have core := f₀_ι₀_comp_eq hA ψ hψ
  rw [hι₀ψ] at core

  haveI := isDominant_f₀ (k := k)
  refine ⟨pt k 1 ≫ ψ, by rw [Category.assoc, hψ, pt_toSpec], ?_⟩
  refine ext_of_isDominant_of_isSeparated f
    (by rw [Category.assoc, Category.assoc, hψ, pt_toSpec, Category.comp_id, hψ₀]) (f₀ k) ?_
  rw [core, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 3
  exact (RingHom.ext fun x => by
    rw [RingHom.comp_apply, Polynomial.algebraMap_eq, Polynomial.toLaurent_C,
      LaurentPolynomial.C_eq_algebraMap]).symm

theorem exists_point_eq_of_hom_torus_abelianVariety
    (hA : AbelianSchemePropertyBundle k f)
    (φ : Spec (CommRingCat.of (LaurentPolynomial k)) ⟶ A)
    (hφ : φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) :
    ∃ a : Spec (CommRingCat.of k) ⟶ A, a ≫ f = 𝟙 _ ∧
      φ = Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))) ≫ a := by
  haveI := hA.proper
  obtain ⟨ψ₀, hψ₀, hψ₀f⟩ := AlgebraicGeometry.exists_toLaurent_comp_eq_of_isProper f φ hφ
  obtain ⟨a, ha, h0⟩ := exists_eq_comp_of_hom_spec_polynomial hA ψ₀ hψ₀f
  refine ⟨a, ha, ?_⟩
  rw [← hψ₀, h0, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 3
  exact RingHom.ext fun x => by
    rw [RingHom.comp_apply, Polynomial.algebraMap_eq, Polynomial.toLaurent_C,
      LaurentPolynomial.C_eq_algebraMap]

end TorusAndAffineLineToAbelianVariety
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety.ProjectiveLine FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.TorusAndAffineLineToAbelianVariety"

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 6400000 in
theorem solution
    {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    (hA : AbelianSchemePropertyBundle k f)
    (ψ : Spec (CommRingCat.of (Polynomial k)) ⟶ A)
    (hψ : ψ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :
    ∃ a : Spec (CommRingCat.of k) ⟶ A, a ≫ f = 𝟙 _ ∧
      ψ = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) ≫ a :=
  TorusAndAffineLineToAbelianVariety.exists_eq_comp_of_hom_spec_polynomial hA ψ hψ
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~exists_toLaurent_comp_eq_of_isProper~exists_eq_snd_comp_of_comp_eq_const_of_isProper~exists_isProper_twoAffineLineCover NeronModelInfra GoodReductionJacobian"

universe u
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_eq_comp_of_hom_spec_polynomial
    {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    (hA : AbelianSchemePropertyBundle k f)
    (ψ : Spec (CommRingCat.of (Polynomial k)) ⟶ A)
    (hψ : ψ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :
    ∃ a : Spec (CommRingCat.of k) ⟶ A, a ≫ f = 𝟙 _ ∧
      ψ = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) ≫ a := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_comp_of_hom_spec_polynomial.solution
end
