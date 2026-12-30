import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CentralCharacter
import Gln.ArtinConjecture.AllFields.EveryField.Operators.FaceKernel
import Gln.ArtinConjecture.AllFields.EveryField.Operators.FaceKatz
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
open Matrix Function IsLocalRing
namespace ArtinAllFields.EF.Op.Bd
open Ch ArtinAllFields.Cx Lc
variable {p : ℕ} [Fact p.Prime] (n n' : ℕ) [NeZero n] [NeZero n']

section
open ArtinAllFields.Zeta (kernel)
variable {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] {X : Side p K} (κ : X.KroneckerData A)

theorem boundary_katz : ∃ (w : A) (u : Bool → ℤ_[p]ˣ), ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : A →ₐ[ℤ_[p]] R), IsNilpotent (p : R) → IsUnit (φ w) ∧
    ∀ b (W W₁ W₂ : Type) [AddCommGroup W] [Module R W] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] π (σ : Submodule R (LA n n' K → W))
    (μ : W₁ →ₗ[R] W₂ →ₗ[R] W) π₁ π₂ S S', IsStep X S π σ → IsProd p S σ μ π₁ π₂ → IsLev p S' → S ⊆ S' →
    ∀ (ι : Type) [Fintype ι] (la : (Af K)ˣ → R) (la₁ la₂ : ι → (Af K)ˣ → R), IsClassFn S' la → (∀ i, IsClassFn S' (la₁ i) ∧ IsClassFn S' (la₂ i)) →
    (∀ x y, la (x * y) = ∑ i, la₁ i x * la₂ i y) →
    Htpy R (-(deg K * (n * n') : ℕ)) (Sh.Face.endMap X S b π σ μ π₁ π₂ {b} ∘ X.zeta S' (φ ∘ kernel κ _ _ ·) la _)
      (⇑(((u b).val • φ w) • ∑ i, TensorProduct.map (X.zeta S' (φ ∘ kernel κ n n ·) (fun x => (eps p .univ R x⁻¹ : R) ^ n' * la₁ i x) (Sh.Face.low X S π₁))
        (X.zeta S' (φ ∘ kernel κ n' n' ·) (la₂ i) (Sh.Face.low X S π₂))) ∘ Sh.Face.endMap X S b π σ μ π₁ π₂ {b}) := by
  choose u B using boundary_smul n n' X
  obtain ⟨w, s, H⟩ := isFace_katz κ
  refine ⟨w (n * n'), fun b => u b * (cond b (s n n') (s n' n)).map (Int.castRingHom ℤ_[p]).toMonoidHom, fun R _ _ φ nil => ?_⟩
  obtain ⟨un, H⟩ := H R φ nil
  refine ⟨un _, fun b W W₁ W₂ _ _ _ _ _ _ π σ μ π₁ π₂ S S' st pr lev le ι _ la la₁ la₂ hl cl sum => ?_⟩
  have tw {la : (Af K)ˣ → R} (h : IsClassFn S' la) : IsTwFn S' 1 la := ⟨h.1, by simpa using h.2, h.3⟩
  refine B b R W W₁ W₂ π σ μ π₁ π₂ S S' st pr lev le 1 (fun N _ => (φ ∘ kernel κ N N ·)) (KernelFaceDefs.mass ((cond b (s n n') (s n' n)).val * φ (w (n * n')))) 1
    (fun N _ => CentralCharacter₄.cocycle_map (ArtinAllFields.Zeta.isKernel κ N N) φ) ?_ (isCentral_mass _ _) ι la _ la₂ (tw hl) (fun i => ⟨CentralCharacter₄.twFn_eps X lev nil (tw (cl i).1) n', tw (cl i).2⟩)
    ((cond b (s n n') (s n' n)).val * φ (w (n * n'))) (fun x y => ?_) _ ?_
  · cases b
    · rw [Nat.mul_comm]; exact H n' n S'
    · exact H n n' S'
  · rw [CentralCharacter₄.integ_mass]; simp only [Prod.fst_one, Prod.snd_one, one_pow, div_one, Pi.one_apply, one_mul, sum, Finset.mul_sum, mul_assoc]
  · simp [Algebra.smul_def, mul_assoc]

theorem hasBdry_katz : ∃ (w : A) (u : Bool → ℤ_[p]ˣ), ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : A →ₐ[ℤ_[p]] R), IsNilpotent (p : R) → IsUnit (φ w) ∧
    ∀ b (W₁ W₂ : Type) [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] (π₁ : Submodule R (GA K n → W₁)) (π₂ : Submodule R (GA K n' → W₂))
    S' (la : (Af K)ˣ →* Rˣ), IsLev p S' → IsClassFn S' la → HasBdry X S' b π₁ π₂ (fun N _ => (φ ∘ kernel κ N N ·)) (la ·) ((u b).val • φ w) := by
  obtain ⟨w, u, H⟩ := boundary_katz n n' κ
  refine ⟨w, u, fun R _ _ φ nil => ⟨(H R φ nil).1, fun b W₁ W₂ _ _ _ _ π₁ π₂ S' la lev hl W _ _ π σ μ S st pr le => ?_⟩⟩
  have c := CentralCharacter₄.classFn_val hl
  have := (H R φ nil).2 b W W₁ W₂ π σ μ π₁ π₂ S S' st pr lev le Unit _ _ _ c (fun _ => ⟨c, c⟩) (by simp)
  rwa [Fintype.sum_unique] at this
end

open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
variable {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} (𝔰 : Stage Q K F) (X : Side p K)

namespace CentralCharacter₄
theorem cen_mul (z z') : 𝔰.cen (z * z') = 𝔰.cen z * 𝔰.cen z' :=
  (Finset.prod_congr rfl fun v _ => (((𝔰.X.inc v).toMonoidHom.comp (Units.map (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers (F v)).toMonoidHom)).map_mul (z v) (z' v))).trans Finset.prod_mul_distrib

theorem continuous_cen : Continuous 𝔰.cen := continuous_finsetProd _ fun v _ => (𝔰.X.inc v).continuous.comp <|
  (Continuous.units_map (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers (F v)).toMonoidHom (continuous_induced_rng.2 continuous_subtype_val)).comp (continuous_apply v)

theorem part_cen (z) : part (wild p K)ᶜ (𝔰.cen z) = 1 := part_prod (K := K) _ fun v w h => by
  rw [𝔰.X.inc_eq]; exact ArtinSoluble.L.Op.AdelicRules.ev_idele_ne (fun e => 𝔰.X.range_place.le ⟨v, e.symm⟩ h) _
end CentralCharacter₄

variable [Fact (7 ≤ p)] {Λ A R : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] [CommRing R] {𝔰} (τ : 𝔰.Twist Λ A) (φ : A →+* R)

def thetaUnit (ω ω' : (Af K)ˣ →* Rˣ) : R :=
  integ (fun U => φ (kappaAll F n n' τ.𝔟 τ.s U)) fun z => (ω (𝔰.cen (Prod.fst ∘ z))).val * (ω' (𝔰.cen (Prod.snd ∘ z))).val

theorem thetaUnit_id (ω ω') : thetaUnit n n' τ (.id A) ω ω' = τ.faceUnit n n' (ω · |>.val) (ω' · |>.val) := by
  simp only [Stage.Twist.faceUnit, integ, Stage.Twist.κ, RingHom.map_one, one_smul]; rfl

include X

variable (𝔰) in
include 𝔰 in
theorem CentralCharacter₄.root (v) : ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p := X.mu.elim fun _ h => ⟨_, h.map_of_injective ((𝔰.X.π v).comp (algebraMap K _)).injective⟩

section
variable {ω ω' : (Af K)ˣ →* Rˣ} (h : IsLocallyConstant (ω ∘ 𝔰.cen)) (h' : IsLocallyConstant (ω' ∘ 𝔰.cen))
include h h'

theorem isUnit_thetaUnit : IsUnit (thetaUnit n n' τ φ ω ω') :=
  have k := isUnitDist_kappaAll (Q := Q) (F := F) (a := n) (b := n') (𝔟 := τ.𝔟) (s := τ.s) (CentralCharacter₄.root 𝔰 X)
  let c := MonoidHom.mk' 𝔰.cen (CentralCharacter₄.cen_mul 𝔰)
  CentralCharacter₄.isUnit_integ φ k.dist k.inv ((ω.comp c).comp (.compLeft (.fst _ (Z2 p)ˣ) P) * (ω'.comp c).comp (.compLeft (.snd (Z2 p)ˣ _) P)) (CentralCharacter₄.smooth_pair h h')

theorem map_thetaUnit {R' : Type} [CommRing R'] (f : R →+* R') {ν ν' : (Af K)ˣ →* R'ˣ} (e : ∀ z, (ν (𝔰.cen z)).val = f (ω (𝔰.cen z)).val)
    (e' : ∀ z, (ν' (𝔰.cen z)).val = f (ω' (𝔰.cen z)).val) : thetaUnit n n' τ (f.comp φ) ν ν' = f (thetaUnit n n' τ φ ω ω') := by
  have k := isUnitDist_kappaAll (Q := Q) (F := F) (a := n) (b := n') (𝔟 := τ.𝔟) (s := τ.s) (CentralCharacter₄.root 𝔰 X)
  simp only [thetaUnit, e, e', ← f.map_mul]
  exact integ_mapₛₗ (k.dist.map φ.toAddMonoidHom) (CentralCharacter₄.isSchwartz_of_isLocallyConstant_compact (CentralCharacter₄.smooth_pair h h')) f.toSemilinearMap
end

variable (𝔰)

theorem CentralCharacter₄.hasFace : ∃ w : (Witt p)ˣ, ∀ (Λ A : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
    [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] (τ : 𝔰.Twist Λ A) b, ∃ (e : ℤˣ) (m : Set (P → (Z2 p)ˣ × (Z2 p)ˣ) → A),
    (∀ U, IsClopen U → m U = e.val * algebraMap Λ A (algebraMap _ Λ w.val) * kappaAll F n n' τ.𝔟 τ.s U) ∧
    ∀ S, 𝔰.IsModulus S → HasFace X S b τ.χ n n' (fun U => m ((fun z => (𝔰.cen (Prod.fst ∘ z), 𝔰.cen (Prod.snd ∘ z))) ⁻¹' U)) (τ.ker X) := by
  obtain ⟨w, u, H⟩ := 𝔰.isFace X 𝔰.s
  refine ⟨w ^ (n * n'), fun Λ A _ _ _ _ _ _ _ _ _ τ b => ?_⟩
  cases b
  · obtain ⟨e, h⟩ := kappaAll_swap (Q := Q) (F := F) (a := n) (b := n') (𝔟 := τ.𝔟) (s := τ.s) (CentralCharacter₄.root 𝔰 X)
    refine ⟨e * u n' n, fun U => algebraMap _ Λ ((u n' n : ℤ) * w.val ^ (n' * n)) • kappaAll F n' n τ.𝔟 τ.s ((Prod.swap ∘ ·) ⁻¹' U), fun U c => ?_, H n' n Λ A τ rfl⟩
    simp only [h U c, Units.smul_def, Algebra.smul_def, RingHom.map_mul, map_intCast, Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val, n.mul_comm n', eq_intCast]; ring
  · refine ⟨u n n', fun U => algebraMap _ Λ ((u n n' : ℤ) * w.val ^ (n * n')) • kappaAll F n n' τ.𝔟 τ.s U, fun U c => ?_, H n n' Λ A τ rfl⟩
    simp only [Algebra.smul_def, RingHom.map_mul, map_intCast, Units.val_pow_eq_pow_val]

theorem hasBdry_theta : ∃ (w : (Witt p)ˣ) (u : Bool → ℤ_[p]ˣ), ∀ (Λ A : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] (τ : 𝔰.Twist Λ A) b, ∃ e : ℤˣ,
    ∀ (R W₁ W₂ : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] (φ : A →+* R)
    (π₁ : Submodule R (GA K n → W₁)) (π₂ : Submodule R (GA K n' → W₂)) S' (la ω₁ ω₂ : (Af K)ˣ →* Rˣ), τ.IsGlobal S' → IsClassFn S' la →
    Acts X 𝔰.cen π₁ ω₁ → Acts X 𝔰.cen π₂ ω₂ → HasBdry X S' b π₁ π₂ (fun N _ => (φ ∘ τ.ker X N ·)) (fun x => (la x).val * φ (τ.tame x))
      ((u b).val • (φ (e.val * algebraMap Λ A (algebraMap _ Λ w.val)) * thetaUnit n n' τ φ (cenChar p n n' la ω₁) (cenChar p n' 0 la ω₂))) := by
  choose u B using CentralCharacter₄.boundary_tame n n' X
  obtain ⟨w, H⟩ := CentralCharacter₄.hasFace n n' 𝔰 X
  refine ⟨w, u, fun Λ A _ _ _ _ _ _ _ _ _ τ b => ?_⟩
  obtain ⟨e, m, eq, H⟩ := H Λ A τ b
  exact ⟨e, fun R W₁ W₂ _ _ _ _ _ _ φ π₁ π₂ S' la ω₁ ω₂ g => B b A R W₁ W₂ P (Z2 p)ˣ φ π₁ π₂ S' τ.χ (τ.ker X) τ.ψ 𝔰.cen m _ _ (CentralCharacter₄.continuous_cen 𝔰) (CentralCharacter₄.part_cen 𝔰)
    (isUnitDist_kappaAll (Q := Q) (F := F) (a := n) (b := n') (𝔟 := τ.𝔟) (s := τ.s) (CentralCharacter₄.root 𝔰 X)).dist eq (fun N _ _ h => τ.isZeta N X g h) (H S' g.1) la ω₁ ω₂⟩

end ArtinAllFields.EF.Op.Bd
