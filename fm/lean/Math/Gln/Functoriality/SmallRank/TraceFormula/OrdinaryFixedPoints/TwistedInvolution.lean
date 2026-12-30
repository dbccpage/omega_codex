import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.DefiniteGroupStatements
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.SimultaneousDiagonalisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.NonOrdinaryVanishing
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.LocalStatement
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.DominantRoot
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.Landherr
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B]

def TwistedStar (β : Bˣ) (b : B) : B := ((β⁻¹ : Bˣ) : B) * star b * β

lemma Fb_map_add₂ (β : Bˣ) (x y : B) : TwistedStar β (x + y) = TwistedStar β x + TwistedStar β y := by
  simp only [TwistedStar, star_add, mul_add, add_mul]
lemma Fb_mul_rev (β : Bˣ) (x y : B) : TwistedStar β (x * y) = TwistedStar β y * TwistedStar β x := by
  simp only [TwistedStar, star_mul, mul_assoc, Units.mul_inv_cancel_left]
lemma star_alg (a : k) : star (algebraMap k B a) = algebraMap k B (star a) := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, Algebra.algebraMap_eq_smul_one]
lemma twistedInvolution_algebraMap (β : Bˣ) (a : k) : TwistedStar β (algebraMap k B a) = algebraMap k B (star a) := by
  rw [TwistedStar, star_alg, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]
lemma twistedInvolution_pow (β : Bˣ) (z : B) (n : ℕ) : TwistedStar β (z ^ n) = TwistedStar β z ^ n := by
  induction n with
  | zero => simp [TwistedStar]
  | succ n ih => rw [pow_succ, Fb_mul_rev, ih, pow_succ']
lemma Fb_aeval_eq_eval2 (β : Bˣ) (z : B) (p : k[X]) :
    TwistedStar β (aeval z p) = eval₂ ((algebraMap k B).comp (starRingEnd k)) (TwistedStar β z) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Fb_map_add₂, hp, hq, eval₂_add]
  | monomial n a =>
    rw [aeval_monomial, Fb_mul_rev, twistedInvolution_pow, twistedInvolution_algebraMap, eval₂_monomial, ← Algebra.commutes]
    rfl
lemma Fb_involutive (β : Bˣ) (hβ : star (β : B) = β) (b : B) : TwistedStar β (TwistedStar β b) = b := by
  have : star ((β⁻¹ : Bˣ) : B) = ((β⁻¹ : Bˣ) : B) := by
    rw [Units.val_inv_eq_inv_val, star_inv₀, hβ]
  simp only [TwistedStar, star_mul, star_star, this, hβ, mul_assoc]
  simp
lemma twistedInvolution_zero (β : Bˣ) : TwistedStar β 0 = 0 := by simp [TwistedStar]

lemma Fb_eq_inv_mul_inv_of_similitude {γ β : Bˣ} {c : ℚ} (hc : 0 < c) (h : (β : B) = algebraMap k B c * (star (γ : B) * β * γ)) :
    TwistedStar β γ = algebraMap k B ((c : k)⁻¹) * ((γ⁻¹ : Bˣ) : B) := by
  have c0 : (c : k) ≠ 0 := by exact_mod_cast hc.ne'
  have e : algebraMap k B ((c : k)⁻¹) * β = star (γ : B) * β * γ := by
    calc _ = algebraMap k B ((c : k)⁻¹) * (algebraMap k B c * (star (γ : B) * β * γ)) := by rw [← h]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]
  have e2 : ((β⁻¹ : Bˣ) : B) * star (γ : B) * β * γ = algebraMap k B ((c : k)⁻¹) := by
    calc _ = ((β⁻¹ : Bˣ) : B) * (star (γ : B) * β * γ) := by simp only [mul_assoc]
      _ = ((β⁻¹ : Bˣ) : B) * (algebraMap k B ((c : k)⁻¹) * β) := by rw [e]
      _ = _ := by rw [← mul_assoc, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]
  rw [TwistedStar, ← e2, mul_assoc _ (γ : B), Units.mul_inv, mul_one]

section K
variable (k) [FiniteDimensional k B] (γ : Bˣ)
instance fact_irr : Fact (Irreducible (minpoly k (γ : B))) :=
  ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral _)⟩
abbrev MinpolyRootField : Type := AdjoinRoot (minpoly k (γ : B))
def iK : MinpolyRootField k γ →ₐ[k] B := Ideal.Quotient.liftₐ _ (aeval (γ : B)) fun a ha => by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul, minpoly.aeval, mul_zero]
lemma iK_mk_eq_aeval (p : k[X]) : iK k γ (AdjoinRoot.mk _ p) = aeval (γ : B) p := rfl
lemma iK_apply_root : iK k γ (AdjoinRoot.root _) = γ := by
  rw [AdjoinRoot.root, iK_mk_eq_aeval, aeval_X]
lemma injective_iK : Function.Injective (iK k γ) := (iK k γ).toRingHom.injective
end K
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B]
section K
variable (k) [FiniteDimensional k B] (γ : Bˣ) (c : ℚ)
def x0 : MinpolyRootField k γ := AdjoinRoot.of _ ((c : k)⁻¹) * (AdjoinRoot.root _)⁻¹
lemma iK_of_eq_algebraMap (a : k) : iK k γ (AdjoinRoot.of _ a) = algebraMap k B a := by
  rw [← AdjoinRoot.algebraMap_eq]; exact (iK k γ).commutes a
lemma iK_x0_eq_inv_mul_inv : iK k γ (x0 k γ c) = algebraMap k B ((c : k)⁻¹) * ((γ⁻¹ : Bˣ) : B) := by
  simp only [x0, map_mul, map_inv₀, iK_apply_root, iK_of_eq_algebraMap, Units.val_inv_eq_inv_val]
def ExistsHermitianTwistingUnit : Prop := ∃ β : Bˣ, star (β : B) = β ∧ TwistedStar β γ = algebraMap k B ((c : k)⁻¹) * ((γ⁻¹ : Bˣ) : B)
lemma iK_map_eval2 (p : k[X]) (x : MinpolyRootField k γ) : iK k γ (eval₂ ((AdjoinRoot.of _).comp (starRingEnd k)) x p) =
    eval₂ ((algebraMap k B).comp (starRingEnd k)) (iK k γ x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, eval₂_add]
  | monomial n a => rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow, RingHom.comp_apply, iK_of_eq_algebraMap]; rfl
def tau (h : ExistsHermitianTwistingUnit k γ c) : MinpolyRootField k γ →+* MinpolyRootField k γ :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (starRingEnd k)) (x0 k γ c) (by
    obtain ⟨β, -, hβ⟩ := h
    apply injective_iK k γ
    rw [map_zero, iK_map_eval2, iK_x0_eq_inv_mul_inv, ← hβ, ← Fb_aeval_eq_eval2, minpoly.aeval, twistedInvolution_zero])
variable {k γ c}
lemma twistedInvolution_minpolyRootField_embedding (h : ExistsHermitianTwistingUnit k γ c) (β : Bˣ) (hβ : TwistedStar β γ = algebraMap k B ((c : k)⁻¹) * ((γ⁻¹ : Bˣ) : B)) (y : MinpolyRootField k γ) :
    TwistedStar β (iK k γ y) = iK k γ (tau k γ c h y) := by
  induction y using AdjoinRoot.induction_on with
  | ih p => rw [iK_mk_eq_aeval, tau, AdjoinRoot.lift_mk, iK_map_eval2, iK_x0_eq_inv_mul_inv, ← hβ, Fb_aeval_eq_eval2]
lemma tau_tau (h : ExistsHermitianTwistingUnit k γ c) (y : MinpolyRootField k γ) : tau k γ c h (tau k γ c h y) = y := by
  obtain ⟨β, h1, h2⟩ := id h
  apply injective_iK k γ
  rw [← twistedInvolution_minpolyRootField_embedding h β h2, ← twistedInvolution_minpolyRootField_embedding h β h2, Fb_involutive β h1]
lemma tau_of (h : ExistsHermitianTwistingUnit k γ c) (a : k) : tau k γ c h (AdjoinRoot.of _ a) = AdjoinRoot.of _ (star a) := by
  rw [tau, AdjoinRoot.lift_of]; rfl
def stK (h : ExistsHermitianTwistingUnit k γ c) : StarRing (MinpolyRootField k γ) where
  star := tau k γ c h
  star_involutive := tau_tau h
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _
lemma smK (h : ExistsHermitianTwistingUnit k γ c) : @StarModule k (MinpolyRootField k γ) _ (stK h).toStar _ := by
  let _ := stK h
  exact ⟨fun a x => by
    change tau k γ c h (a • x) = star a • tau k γ c h x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, tau_of]⟩
variable (k γ)
lemma frK : Module.finrank k (MinpolyRootField k γ) = (minpoly k (γ : B)).natDegree :=
  (AdjoinRoot.powerBasis (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := k) (γ : B)))).finrank.trans
    (AdjoinRoot.powerBasis_dim _)
instance fdK : FiniteDimensional k (MinpolyRootField k γ) :=
  (AdjoinRoot.powerBasis (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := k) (γ : B)))).finite
instance nfK : NumberField (MinpolyRootField k γ) := NumberField.of_module_finite k (MinpolyRootField k γ)
end K

lemma c_eq {N : ℕ} (hN : N ≠ 0) {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ)
    {γ β β' : Bˣ} {c c' : ℚ} (hc : 0 < c) (hc' : 0 < c')
    (h : (β : B) = algebraMap k B c * (star (γ : B) * β * γ))
    (h' : (β' : B) = algebraMap k B c' * (star (γ : B) * β' * γ)) : c = c' := by
  have key : ∀ (β : Bˣ) (c : ℚ), (β : B) = algebraMap k B c * (star (γ : B) * β * γ) →
      (c : ℂ) ^ N * (star (ψ γ).det * (ψ γ).det) = 1 := fun β c h => by
    have d0 : (ψ β).det ≠ 0 := by
      have := congrArg Matrix.det (show ψ β * ψ ((β⁻¹ : Bˣ) : B) = 1 by rw [← map_mul, Units.mul_inv, map_one])
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have ed : (ψ (algebraMap k B (c : k))).det = (c : ℂ) ^ N := by
      rw [hA.1, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_ratCast]
    have := congrArg (fun b => (ψ b).det) h
    rw [map_mul, map_mul, map_mul, hA.2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      ed] at this
    refine mul_right_cancel₀ d0 ?_
    rw [one_mul]; nth_rw 2 [this]
    ring
  have e := (key β c h).trans (key β' c' h').symm
  have x0 : star (ψ γ).det * (ψ γ).det ≠ 0 := fun e0 => by
    have := key β c h; rw [e0, mul_zero] at this; exact zero_ne_one this
  have := mul_right_cancel₀ x0 e
  rw [← Rat.cast_pow, ← Rat.cast_pow, Rat.cast_inj] at this
  exact (pow_left_inj₀ hc.le hc'.le hN).1 this
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ}

def arc [FiniteDimensional k B] (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
    (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2) (φ₁ : k →+* ℂ)
    (ψ₁ : B →+* Matrix (Fin N) (Fin N) ℂ) (h₁ : IsArch φ₁ ψ₁) : UnitaryBaseChange.Arc (E := k) B N where
  I := InfinitePlace k
  φ w := if w = InfinitePlace.mk φ₁ then φ₁ else w.embedding
  bij := by
    have : (fun w : InfinitePlace k => InfinitePlace.mk (if w = InfinitePlace.mk φ₁ then φ₁ else w.embedding)) =
        id := by
      funext w; split_ifs with h
      · exact h.symm
      · exact w.mk_embedding
    rw [this]; exact Function.bijective_id
  ψ w := if w = InfinitePlace.mk φ₁ then ψ₁ else (hd w.embedding).choose
  scal w a := by
    split_ifs
    · exact h₁.1 a
    · exact (hd _).choose_spec.1 a
  sg _ _ := 1
  adj w b := by
    simp only [Units.val_one, Int.cast_one, Matrix.diagonal_one, one_mul, mul_one]
    split_ifs
    · exact h₁.2 b
    · exact (hd _).choose_spec.2 b
  central := hc
  simple := inferInstance
  dim := hdim
section
variable [FiniteDimensional k B] (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
    (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2) (φ₁ : k →+* ℂ)
    (ψ₁ : B →+* Matrix (Fin N) (Fin N) ℂ) (h₁ : IsArch φ₁ ψ₁)
lemma arc_φ : (arc hd hc hdim φ₁ ψ₁ h₁).φ (InfinitePlace.mk φ₁) = φ₁ := if_pos rfl
lemma arc_ψ : (arc hd hc hdim φ₁ ψ₁ h₁).ψ (InfinitePlace.mk φ₁) = ψ₁ := if_pos rfl
end

lemma pair {M P : Matrix (Fin N) (Fin N) ℂ} {x y : Fin N → ℂ} {μ ν : ℂ} (hx : M *ᵥ x = μ • x)
    (hy : M *ᵥ y = ν • y) : star x ⬝ᵥ (Mᴴ * P * M) *ᵥ y = star μ * ν * (star x ⬝ᵥ P *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, hy, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hx,
    Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def]
  ring
lemma pairR {M P : Matrix (Fin N) (Fin N) ℂ} {c : ℂ} (hP : P = c • (Mᴴ * P * M)) {x y : Fin N → ℂ} {μ ν : ℂ}
    (hx : M *ᵥ x = μ • x) (hy : M *ᵥ y = ν • y) :
    star x ⬝ᵥ P *ᵥ y = c * star μ * ν * (star x ⬝ᵥ P *ᵥ y) := by
  conv_lhs => rw [hP]
  rw [Matrix.smul_mulVec, dotProduct_smul, pair hx hy, smul_eq_mul]; ring
lemma arch_eq_smul_conjTranspose_mul_mul {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ) {γ β : Bˣ} {c : ℚ}
    (h : (β : B) = algebraMap k B c * (star (γ : B) * β * γ)) :
    ψ β = (c : ℂ) • ((ψ γ)ᴴ * ψ β * ψ γ) := by
  conv_lhs => rw [h]
  rw [map_mul, hA.1, map_mul, map_mul, hA.2, map_ratCast, Matrix.scalar_apply, ← smul_eq_diagonal_mul]
end Tw
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]

lemma cm_of {γ : Bˣ} {c : ℚ} (h : ExistsHermitianTwistingUnit k γ c) (σ : MinpolyRootField k γ →+* ℂ)
    (hcm : (c : ℂ) * (star (σ (AdjoinRoot.root _)) * σ (AdjoinRoot.root _)) = 1) (x : MinpolyRootField k γ) :
    σ (tau k γ c h x) = conj (σ x) := by
  have e := AdjoinRoot.ringHom_ext (f := σ.comp (tau k γ c h)) (g := (starRingEnd ℂ).comp σ) ?_ ?_
  · exact RingHom.congr_fun e x
  · ext a
    simp only [RingHom.comp_apply, tau_of]
    exact UnitaryTraceComparison.CMClassFieldTheory.emb_star (σ.comp (AdjoinRoot.of _)) a
  · have μ0 : σ (AdjoinRoot.root _) ≠ 0 := fun e => by rw [e] at hcm; simp at hcm
    have c0 : (c : ℂ) ≠ 0 := fun e => by rw [e] at hcm; simp at hcm
    simp only [RingHom.comp_apply, tau, AdjoinRoot.lift_root, x0, map_mul, map_inv₀, map_ratCast,
      starRingEnd_apply]
    calc _ = (c : ℂ)⁻¹ * (σ (AdjoinRoot.root _))⁻¹ * ((c : ℂ) * (star (σ (AdjoinRoot.root _)) *
          σ (AdjoinRoot.root _))) := by rw [hcm, mul_one]
      _ = _ := by field_simp

lemma scalar_mul_star_mul_eigenvalue_eq_one {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ) {γ β : Bˣ} {c : ℚ}
    (hβ : (β : B) = algebraMap k B c * (star (γ : B) * β * γ)) {e : Fin N → ℂ} {μ : ℂ}
    (he : ψ γ *ᵥ e = μ • e) (h0 : star e ⬝ᵥ ψ β *ᵥ e ≠ 0) : (c : ℂ) * (star μ * μ) = 1 := by
  have := pairR (arch_eq_smul_conjTranspose_mul_mul hA hβ) he he
  refine (mul_right_cancel₀ h0 ?_).symm
  rw [one_mul]; nth_rw 1 [this]; ring

variable (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
    (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2)
include hd hc hdim
lemma eig_ex (hN : 0 < N) {γ : Bˣ} (σ : MinpolyRootField k γ →+* ℂ) {ψ : B →+* Matrix (Fin N) (Fin N) ℂ}
    (hA : IsArch (σ.comp (algebraMap k (MinpolyRootField k γ))) ψ) :
    ∃ e ≠ 0, ψ γ *ᵥ e = σ (AdjoinRoot.root _) • e := by
  obtain ⟨e, e0, he⟩ := UnitaryBaseChange.Ct.exists_common_eigenvector_of_embedding (arc hd hc hdim _ ψ hA) (iK k γ) hN (AdjoinRoot.adjoinRoot_eq_top)
    (InfinitePlace.mk _) σ (arc_φ hd hc hdim _ ψ hA).symm
  refine ⟨e, e0, ?_⟩
  have := he (AdjoinRoot.root _)
  rwa [iK_apply_root, arc_ψ] at this
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]
  (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
  (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2)
include hd hc hdim

lemma cm_all (hN : 0 < N) (I : Inf k B N) {γ β : Bˣ} {lam : Qb} {c : ℚ}
    (hβ : (β : B) = algebraMap k B c * (star (γ : B) * β * γ))
    (hpos : UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsTotallyPosDef k N (β : B) ∨ ∃ v, v ≠ 0 ∧ I.ψ γ *ᵥ v = I.φ lam • v ∧ UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsPositiveVectorSignature I (β : B) v)
    (h : ExistsHermitianTwistingUnit k γ c) (σ : MinpolyRootField k γ →+* ℂ) (x : MinpolyRootField k γ) : σ (tau k γ c h x) = conj (σ x) := by
  refine cm_of h σ ?_ x
  have hdef : ∀ σ : MinpolyRootField k γ →+* ℂ, (∀ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch (σ.comp (algebraMap k (MinpolyRootField k γ))) ψ → (ψ (β : B)).PosDef) →
      (c : ℂ) * (star (σ (AdjoinRoot.root _)) * σ (AdjoinRoot.root _)) = 1 := fun σ H => by
    obtain ⟨ψ, hA⟩ := hd (σ.comp (algebraMap k (MinpolyRootField k γ)))
    obtain ⟨e, e0, he⟩ := eig_ex hd hc hdim hN σ hA
    exact scalar_mul_star_mul_eigenvalue_eq_one hA hβ he ((H ψ hA).dotProduct_mulVec_pos e0).ne'
  rcases hpos with hT | ⟨v, v0, hv, t1, t2, t3⟩
  · exact hdef σ fun ψ hA => hT _ ψ hA
  let φ₀ := I.φ.comp (algebraMap k Qb)
  have h0 : ∀ σ : MinpolyRootField k γ →+* ℂ, σ.comp (algebraMap k (MinpolyRootField k γ)) = φ₀ →
      (c : ℂ) * (star (σ (AdjoinRoot.root _)) * σ (AdjoinRoot.root _)) = 1 := fun σ hσ => by
    have hA : IsArch (σ.comp (algebraMap k (MinpolyRootField k γ))) I.ψ := hσ ▸ I.arch
    have hv0 : (c : ℂ) * (star (I.φ lam) * I.φ lam) = 1 := scalar_mul_star_mul_eigenvalue_eq_one I.arch hβ hv (fun e => by
      rw [e] at t1; exact lt_irrefl _ t1)
    by_cases el : σ (AdjoinRoot.root _) = I.φ lam
    · rw [el]; exact hv0
    obtain ⟨e, e0, he⟩ := eig_ex hd hc hdim hN σ hA
    refine scalar_mul_star_mul_eigenvalue_eq_one I.arch hβ he fun z => ?_
    have l0 : I.φ lam ≠ 0 := fun e => by rw [e] at hv0; simp at hv0
    have p := pairR (arch_eq_smul_conjTranspose_mul_mul I.arch hβ) hv he
    have : star v ⬝ᵥ I.ψ β *ᵥ e = 0 := by
      by_contra ne
      have := mul_right_cancel₀ ne ((one_mul _).trans p)
      apply el
      have e2 : (c : ℂ) * star (I.φ lam) = (I.φ lam)⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc, hv0])
      rw [e2] at this
      field_simp at this
      exact this.symm
    have := t2 e e0 this
    rw [z] at this
    exact lt_irrefl _ this
  by_cases hw : InfinitePlace.mk (σ.comp (algebraMap k (MinpolyRootField k γ))) = InfinitePlace.mk φ₀
  · rcases InfinitePlace.mk_eq_iff.1 hw with e | e
    · exact h0 σ e
    · have := h0 ((starRingEnd ℂ).comp σ) (by rw [← e]; rfl)
      simp only [RingHom.comp_apply, starRingEnd_apply, star_star] at this
      rw [← this]; ring
  · exact hdef σ fun ψ hA => t3 _ ψ hA hw
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A Filter WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K] [IsCMField K]
  [Algebra E K] [StarModule E K]

lemma norm_sgn (C : AdConj E) (hE : UnitaryTraceComparison.CMClassFieldTheory.Unr E) (S : Finset (InfinitePlace K)) (W : InfinitePlace K)
    (hW : W ∈ S) (hS : Odd S.card) : ∃ (t : Kˣ) (κ : UnitaryTraceComparison.FiniteAdelicUnits E K), star (t : K) = t ∧
      UnitaryTraceComparison.dgF C κ * κ = UnitaryTraceComparison.rationalToFiniteAdelicUnits t ∧ ∀ φ : K →+* ℂ,
        0 < (φ t).re * (if InfinitePlace.mk φ ∈ S ∧ InfinitePlace.mk φ ≠ W then -1 else 1) := by
  have hU : UnitaryTraceComparison.CMClassFieldTheory.Unr K := UnitaryTraceComparison.CMClassFieldTheory.unr_up hE
  obtain ⟨C'⟩ := adConjExists K
  let ε : (K →+* ℂ) → ℝ := fun φ => if InfinitePlace.mk φ ∈ S ∧ InfinitePlace.mk φ ≠ W then -1 else 1
  obtain ⟨t, η, t1, t2, t3, t4⟩ := UnitaryTraceComparison.CMClassFieldTheory.par_b hU (fun _ => 0) (by simp) ε
    (fun φ => by dsimp only [ε]; split_ifs <;> norm_num) (fun φ φ' h => by simp only [ε, h]) {W} (by simp)
  have η1 : η = 1 := by
    rcases t2 with rfl | rfl
    · rfl
    exfalso
    refine UnitaryTraceComparison.CMClassFieldTheory.par_a hU t t.ne_zero t1 (fun u hu => by simpa using t3 u hu) S hS fun φ => ?_
    have := t4 φ
    simp only [ε, Finset.mem_singleton] at this
    by_cases q : InfinitePlace.mk φ = W
    · rw [if_neg (fun h => h.2 q), if_pos q] at this
      rw [if_pos (q ▸ hW)]; linarith
    · rw [if_neg q] at this
      by_cases r : InfinitePlace.mk φ ∈ S
      · rw [if_pos ⟨r, q⟩] at this; rw [if_pos r]; linarith
      · rw [if_neg (fun h => r h.1)] at this; rw [if_neg r]; linarith
  subst η1
  let s : (Ad K)ˣ := Units.map (algebraMap K (Ad K)).toMonoidHom t
  obtain ⟨κ', hκ'⟩ := UnitaryTraceComparison.CMClassFieldTheory.ad_norm C' hU s (by
    change C'.c (algebraMap K (Ad K) t) = algebraMap K (Ad K) t
    rw [C'.ext]; exact congrArg _ t1) fun u hu => by
    change Even (log (Valued.v (algebraMap K (Ew K u) (t : K))))
    rw [v_alg]; simpa using t3 u hu
  let Ψ := RingEquiv.ofBijective _ (UnitaryTraceComparison.CMClassFieldTheory.Ps_bij (E := E) (K := K))
  refine ⟨t, Units.map Ψ.symm.toMonoidHom κ', t1, ?_, fun φ => by simpa [ε] using t4 φ⟩
  have h1 : UnitaryTraceComparison.CMClassFieldTheory.AdeleTensorHom E K (Ψ.symm κ') = κ' := Ψ.apply_symm_apply _
  refine Units.ext (UnitaryTraceComparison.CMClassFieldTheory.Ps_bij.1 ?_)
  change UnitaryTraceComparison.CMClassFieldTheory.AdeleTensorHom E K (dag K (adc C) (Ψ.symm κ') * Ψ.symm κ') = UnitaryTraceComparison.CMClassFieldTheory.AdeleTensorHom E K ((1 : Ad E) ⊗ₜ[E] (t : K))
  rw [map_mul, UnitaryTraceComparison.CMClassFieldTheory.Ps_dag_eq_conj_Ps C C', h1, UnitaryTraceComparison.CMClassFieldTheory.Ps_tmul, map_one, one_mul, ← hκ']
  rfl
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped Matrix ComplexOrder
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {N : ℕ}

lemma GL_mulVec_injective (V : GL (Fin N) ℂ) : Function.Injective V.val.mulVec := fun x y h => by
  have := congrArg ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec] using this
lemma vT (V : GL (Fin N) ℂ) (y : Fin N → ℂ) : V.val *ᵥ ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
lemma qV (V P : Matrix (Fin N) (Fin N) ℂ) (x z : Fin N → ℂ) :
    star (V *ᵥ x) ⬝ᵥ P *ᵥ (V *ᵥ z) = star x ⬝ᵥ (Vᴴ * P * V) *ᵥ z := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star x), ← Matrix.star_mulVec]
lemma posDef_conjTranspose_mul_mul_iff (V : GL (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) ℂ) : (V.valᴴ * X * V.val).PosDef ↔ X.PosDef := by
  refine ⟨fun h => ?_, fun h => h.conjTranspose_mul_mul_same (GL_mulVec_injective V)⟩
  have := h.conjTranspose_mul_mul_same (GL_mulVec_injective V⁻¹)
  have hh : ∀ Y, (V⁻¹ : GL _ ℂ).valᴴ * (V.valᴴ * Y) = Y := fun Y => by
    rw [← mul_assoc, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, one_mul]
  have e : (V⁻¹ : GL _ ℂ).valᴴ * (V.valᴴ * X * V.val) * (V⁻¹ : GL _ ℂ).val = X := by
    simp only [mul_assoc, Units.mul_inv, mul_one, hh]
  rwa [e] at this
lemma posDef_iff_diagonal_pos (V : GL (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ)
    (h : V.valᴴ * X * V.val = diagonal fun a => (d a : ℂ)) : X.PosDef ↔ ∀ a, 0 < d a := by
  rw [← posDef_conjTranspose_mul_mul_iff V, h, posDef_diagonal_iff]
  simp only [Complex.zero_lt_real]

lemma eigenvector_coords_eq {M : Matrix (Fin N) (Fin N) ℂ} (V : GL (Fin N) ℂ) {d : Fin N → ℂ} (h : M * V.val = V.val * diagonal d)
    {x : Fin N → ℂ} {z : ℂ} (hx : M *ᵥ x = z • x) (b : Fin N) :
    d b * ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ x) b = z * ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ x) b := by
  have h' : (V⁻¹ : GL _ ℂ).val * M = diagonal d * (V⁻¹ : GL _ ℂ).val := by
    have e1 : (V⁻¹ : GL _ ℂ).val * (M * V.val) * (V⁻¹ : GL _ ℂ).val = (V⁻¹ : GL _ ℂ).val * M := by
      rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    have e2 : (V⁻¹ : GL _ ℂ).val * (V.val * diagonal d) * (V⁻¹ : GL _ ℂ).val =
        diagonal d * (V⁻¹ : GL _ ℂ).val := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [← e1, h, e2]
  have := congrFun (congrArg ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ ·) hx) b
  rw [Matrix.mulVec_mulVec, h', ← Matrix.mulVec_mulVec, mulVec_diagonal, Matrix.mulVec_smul] at this
  simpa using this
lemma eig_supp {M : Matrix (Fin N) (Fin N) ℂ} (V : GL (Fin N) ℂ) {d : Fin N → ℂ} (hd : Function.Injective d)
    (h : M * V.val = V.val * diagonal d) {x : Fin N → ℂ} {a : Fin N} (hx : M *ᵥ x = d a • x) (b : Fin N)
    (hb : b ≠ a) : ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ x) b = 0 := by
  have := eigenvector_coords_eq V h hx b
  by_contra ne
  exact hb (hd (mul_right_cancel₀ ne this))
lemma eig_val {M : Matrix (Fin N) (Fin N) ℂ} (V : GL (Fin N) ℂ) {d : Fin N → ℂ}
    (h : M * V.val = V.val * diagonal d) {x : Fin N → ℂ} {z : ℂ} (hx : M *ᵥ x = z • x) (x0 : x ≠ 0) :
    ∃ a, d a = z := by
  by_contra hn
  push Not at hn
  apply x0
  rw [← vT V x]
  have : (V⁻¹ : GL (Fin N) ℂ).val *ᵥ x = 0 := funext fun b => by
    have := eigenvector_coords_eq V h hx b
    have h2 : (d b - z) * ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ x) b = 0 := by rw [sub_mul, this, sub_self]
    simpa using (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hn b))
  rw [this, Matrix.mulVec_zero]
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped Matrix ComplexOrder
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {N : ℕ}
lemma inv_mulVec_mulVec₂ (V : GL (Fin N) ℂ) (x : Fin N → ℂ) : (V⁻¹ : GL (Fin N) ℂ).val *ᵥ (V.val *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

lemma sigTri (V : GL (Fin N) ℂ) (P : Matrix (Fin N) (Fin N) ℂ) (g : Fin N → ℝ)
    (hG : V.valᴴ * P * V.val = diagonal fun a => (g a : ℂ)) (a₀ : Fin N) (v : Fin N → ℂ) (hv : v ≠ 0)
    (hw : ∀ b, b ≠ a₀ → ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ v) b = 0) :
    (0 < (star v ⬝ᵥ (P *ᵥ v)).re ∧ ∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (P *ᵥ y) = 0 →
      (star y ⬝ᵥ (P *ᵥ y)).re < 0) ↔ (0 < g a₀ ∧ ∀ b, b ≠ a₀ → g b < 0) := by
  have quad : ∀ y, (star y ⬝ᵥ (P *ᵥ y)).re = ∑ a, g a * ‖((V⁻¹ : GL (Fin N) ℂ).val *ᵥ y) a‖ ^ 2 := fun y => by
    conv_lhs => rw [← vT V y]
    rw [qV, hG, UnitaryBaseChange.Ct.qf, Complex.ofReal_re]
  have cross : ∀ y, star v ⬝ᵥ (P *ᵥ y) = star (((V⁻¹ : GL (Fin N) ℂ).val *ᵥ v) a₀) * (g a₀ * ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ y) a₀) := fun y => by
    conv_lhs => rw [← vT V y, ← vT V v]
    rw [qV, hG]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_eq_single a₀ (fun b _ hb => by rw [hw b hb]; simp) (fun h => absurd (Finset.mem_univ _) h)
  have w0 : ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ v) a₀ ≠ 0 := fun e => hv (by
    rw [← vT V v]
    have : (V⁻¹ : GL (Fin N) ℂ).val *ᵥ v = 0 := funext fun b => by
      by_cases hb : b = a₀
      · rw [hb, e]; rfl
      · exact hw b hb
    rw [this, mulVec_zero])
  have qv : (star v ⬝ᵥ (P *ᵥ v)).re = g a₀ * ‖((V⁻¹ : GL (Fin N) ℂ).val *ᵥ v) a₀‖ ^ 2 := by
    rw [quad, Finset.sum_eq_single a₀ (fun b _ hb => by rw [hw b hb]; simp) (fun h => absurd (Finset.mem_univ _) h)]
  have n0 : 0 < ‖((V⁻¹ : GL (Fin N) ℂ).val *ᵥ v) a₀‖ ^ 2 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨pos_of_mul_pos_left (qv ▸ h1) n0.le, fun b hb => ?_⟩
    have y0 : V.val *ᵥ Pi.single b 1 ≠ 0 := fun e => by
      have := GL_mulVec_injective V (e.trans (mulVec_zero _).symm)
      simpa using congrFun this b
    have := h2 _ y0 (by rw [cross, inv_mulVec_mulVec₂]; simp [Pi.single_apply, Ne.symm hb])
    rw [quad, inv_mulVec_mulVec₂, Finset.sum_eq_single b (fun a _ ha => by simp [Pi.single_apply, ha]) (by simp)] at this
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨qv ▸ mul_pos h1 n0, fun y y0 hy => ?_⟩
    rw [cross] at hy
    have z0 : ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ y) a₀ = 0 := by
      rcases mul_eq_zero.1 hy with h | h
      · exact absurd (star_eq_zero.1 h) w0
      · exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 h1.ne')
    obtain ⟨b, hb⟩ : ∃ b, ((V⁻¹ : GL (Fin N) ℂ).val *ᵥ y) b ≠ 0 := by
      by_contra hn
      push Not at hn
      apply y0
      rw [← vT V y, show (V⁻¹ : GL (Fin N) ℂ).val *ᵥ y = 0 from funext hn, mulVec_zero]
    have ba : b ≠ a₀ := fun e => hb (e ▸ z0)
    rw [quad]
    calc _ < ∑ _a : Fin N, (0 : ℝ) := Finset.sum_lt_sum (fun a _ => by
          by_cases ha : a = a₀
          · rw [ha, z0]; simp
          · exact mul_nonpos_of_nonpos_of_nonneg (h2 a ha).le (by positivity))
          ⟨b, Finset.mem_univ _, mul_neg_of_neg_of_pos (h2 b ba) (by positivity)⟩
      _ = 0 := by simp
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]

lemma star_mul_eq_mul_twistedInvolution (β : Bˣ) (b : B) : star b * β = β * TwistedStar β b := by
  rw [TwistedStar, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

variable (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
  (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2)
  {γ : Bˣ} {c : ℚ} (h : ExistsHermitianTwistingUnit k γ c) (hcm : ∀ (σ : MinpolyRootField k γ →+* ℂ) x, σ (tau k γ c h x) = conj (σ x))
  {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ)
  (Ev : UnitaryBaseChange.Ct.Eig (arc hd hc hdim φ ψ hA) (iK k γ) (AdjoinRoot.root _) (InfinitePlace.mk φ))
include hcm

lemma dgB (y : MinpolyRootField k γ) : ψ (iK k γ y) * Ev.V.val = Ev.V.val * diagonal fun a => Ev.σ a y := by
  have := Ev.dg y
  rwa [arc_ψ] at this

lemma exists_conjTranspose_mul_mul_eq_real_diagonal {β : Bˣ} (hh : star (β : B) = β) (hF : ∀ y, TwistedStar β (iK k γ y) = iK k γ (tau k γ c h y)) :
    ∃ g : Fin N → ℝ, Ev.V.valᴴ * ψ β * Ev.V.val = diagonal fun a => (g a : ℂ) := by
  set G := Ev.V.valᴴ * ψ β * Ev.V.val
  have rel : ∀ y, (ψ (iK k γ y))ᴴ * ψ β = ψ β * ψ (iK k γ (tau k γ c h y)) := fun y => by
    rw [← hA.2, ← map_mul, star_mul_eq_mul_twistedInvolution, hF, map_mul]
  have hDt : ∀ y, (diagonal fun a => Ev.σ a (tau k γ c h y)) = (diagonal fun a => Ev.σ a y)ᴴ := fun y => by
    rw [diagonal_conjTranspose]; congr 1; funext a; rw [hcm]; rfl
  have comm : ∀ y, G * (diagonal fun a => Ev.σ a y)ᴴ = (diagonal fun a => Ev.σ a y)ᴴ * G := fun y => by
    have e1 : Ev.V.valᴴ * (ψ (iK k γ y))ᴴ * ψ β * Ev.V.val = (diagonal fun a => Ev.σ a y)ᴴ * G := by
      rw [← conjTranspose_mul, dgB hd hc hdim h hcm hA Ev, conjTranspose_mul]; simp only [G, mul_assoc]
    have e2 : Ev.V.valᴴ * (ψ β * ψ (iK k γ (tau k γ c h y))) * Ev.V.val = G * (diagonal fun a => Ev.σ a y)ᴴ := by
      rw [← hDt, mul_assoc, mul_assoc, dgB hd hc hdim h hcm hA Ev]; simp only [G, mul_assoc]
    rw [← e1, ← e2, ← rel]; simp only [mul_assoc]
  have hG : G = diagonal G.diag := by
    refine UnitaryBaseChange.Ct.diag_of (d := fun a => star (Ev.σ a (AdjoinRoot.root _))) (fun a b e => Ev.ig (star_injective e)) ?_
    have := comm (AdjoinRoot.root _)
    rwa [diagonal_conjTranspose] at this
  have herm : Gᴴ = G := by
    simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, ← hA.2, hh, mul_assoc]
  have st : ∀ a, star (G a a) = G a a := fun a => by
    conv_rhs => rw [← herm]
    rfl
  refine ⟨fun a => (G a a).re, ?_⟩
  change G = _
  conv_lhs => rw [hG]
  congr 1; funext a
  exact (Complex.conj_eq_iff_re.1 (st a)).symm

lemma posB {β : Bˣ} {g : Fin N → ℝ} (hg : Ev.V.valᴴ * ψ β * Ev.V.val = diagonal fun a => (g a : ℂ))
    (t : MinpolyRootField k γ) (ht : tau k γ c h t = t) :
    (ψ ((β : B) * iK k γ t)).PosDef ↔ ∀ a, 0 < g a * (Ev.σ a t).re := by
  refine posDef_iff_diagonal_pos Ev.V _ _ ?_
  have r : ∀ a, Ev.σ a t = ((Ev.σ a t).re : ℂ) := fun a => by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [← hcm, ht]
  rw [map_mul, ← mul_assoc, mul_assoc _ (ψ (iK k γ t)), dgB hd hc hdim h hcm hA Ev, ← mul_assoc, hg,
    diagonal_mul_diagonal]
  congr 1; funext a; push_cast; rw [← r a]
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]

lemma ev_root {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ) (b : B)
    {v : Fin N → ℂ} {z : ℂ} (v0 : v ≠ 0) (hv : ψ b *ᵥ v = z • v) : eval₂ φ z (minpoly k b) = 0 := by
  have powv : ∀ n : ℕ, (ψ b) ^ n *ᵥ v = z ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have key : ∀ p : k[X], ψ (aeval b p) *ᵥ v = eval₂ φ z p • v := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, hp, hq, eval₂_add, add_smul]
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, hA.1, ← Matrix.mulVec_mulVec, powv, eval₂_monomial, mul_smul]
      ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
  have := key (minpoly k b)
  rw [minpoly.aeval, map_zero, Matrix.zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right v0

variable (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
  (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2)
include hd hc hdim
lemma root_ev (hN : 0 < N) {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ) (b : Bˣ)
    {z : ℂ} (hz : eval₂ φ z (minpoly k (b : B)) = 0) : ∃ v ≠ 0, ψ b *ᵥ v = z • v := by
  let σ : MinpolyRootField k b →+* ℂ := AdjoinRoot.lift φ z hz
  have hσ : σ.comp (algebraMap k (MinpolyRootField k b)) = φ := by
    ext a; simp [σ, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  obtain ⟨v, v0, hv⟩ := eig_ex hd hc hdim hN σ (hσ ▸ hA)
  exact ⟨v, v0, by rw [hv, AdjoinRoot.lift_root]⟩

lemma posDef_of_infinitePlace_eq (hN : 0 < N) {φ φ' : k →+* ℂ} {ψ ψ' : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ)
    (hA' : IsArch φ' ψ') (hw : InfinitePlace.mk φ = InfinitePlace.mk φ') {h : B} (hh : star h = h)
    (hp : (ψ h).PosDef) : (ψ' h).PosDef := by
  have h0 : h ≠ 0 := fun e => by
    have := hp.dotProduct_mulVec_pos (x := Pi.single ⟨0, hN⟩ 1) (by simp)
    rw [e, map_zero, Matrix.zero_mulVec, dotProduct_zero] at this
    exact lt_irrefl _ this
  have herm' : (ψ' h).IsHermitian := by
    change (ψ' h)ᴴ = ψ' h
    rw [← hA'.2, hh]
  rw [herm'.posDef_iff_eigenvalues_pos]
  intro i
  set e := ⇑(herm'.eigenvectorBasis i)
  have he : ψ' h *ᵥ e = ((herm'.eigenvalues i : ℝ) : ℂ) • e := by
    rw [herm'.mulVec_eigenvectorBasis i, Complex.coe_smul]
  have e0 : e ≠ 0 := fun z => herm'.eigenvectorBasis.orthonormal.ne_zero i (by
    ext j; simpa using congrFun z j)
  have hz := ev_root hA' h e0 he
  have hz' : eval₂ φ ((herm'.eigenvalues i : ℝ) : ℂ) (minpoly k h) = 0 := by
    rcases InfinitePlace.mk_eq_iff.1 hw with r | r
    · rwa [r]
    · have := congrArg (starRingEnd ℂ) hz
      rw [map_zero, hom_eval₂, ← r, Complex.conj_ofReal] at this
      convert this using 2
      ext a; simp [ComplexEmbedding.conjugate_coe_eq]
  obtain ⟨w, w0, hw'⟩ := root_ev hd hc hdim hN hA (Units.mk0 h h0) hz'
  have p := hp.dotProduct_mulVec_pos w0
  rw [Units.val_mk0] at hw'
  rw [hw', dotProduct_smul] at p
  have s : star w ⬝ᵥ w = ((∑ a, (1 : ℝ) * ‖w a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← UnitaryBaseChange.Ct.qf]; simp
  have sp : 0 < ∑ a, (1 : ℝ) * ‖w a‖ ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hn; push Not at hn; exact w0 (funext hn)
    exact Finset.sum_pos' (fun a _ => by positivity) ⟨j, Finset.mem_univ _, by
      have := norm_pos_iff.2 hj
      positivity⟩
  rw [s, smul_eq_mul, ← Complex.ofReal_mul, Complex.zero_lt_real] at p
  exact pos_of_mul_pos_left p sp.le
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw

lemma norm_sgn' {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K] [Algebra E K]
    [st : StarRing K] [sm : StarModule E K] (hc : ∀ (φ : K →+* ℂ) x, φ (star x) = conj (φ x))
    (C : AdConj E) (hE : UnitaryTraceComparison.CMClassFieldTheory.Unr E) (S : Finset (InfinitePlace K)) (W : InfinitePlace K)
    (hW : W ∈ S) (hS : Odd S.card) : ∃ (t : Kˣ) (κ : UnitaryTraceComparison.FiniteAdelicUnits E K), star (t : K) = t ∧
      UnitaryTraceComparison.dgF C κ * κ = UnitaryTraceComparison.rationalToFiniteAdelicUnits t ∧ ∀ φ : K →+* ℂ,
        0 < (φ t).re * (if InfinitePlace.mk φ ∈ S ∧ InfinitePlace.mk φ ≠ W then -1 else 1) := by
  have : IsCMField K := UnitaryTraceComparison.CMClassFieldTheory.isCMField_of_map_star_eq_conj (E := E) hc
  obtain rfl : st = IsCMField.starRing K := UnitaryTraceComparison.CMClassFieldTheory.star_ext _ _ fun x => by
    let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    exact φ.injective ((hc φ x).trans (IsCMField.complexEmbedding_complexConj K φ x).symm)
  exact norm_sgn C hE S W hW hS

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {K : Type} [Field K] [Algebra k K] (ι : K →ₐ[k] B)

def Phi : Ad k ⊗[k] K →ₐ[k] Ad k ⊗[k] B := Algebra.TensorProduct.map (AlgHom.id k (Ad k)) ι
lemma Phi_tmul (a : Ad k) (y : K) : Phi ι (a ⊗ₜ y) = a ⊗ₜ ι y := rfl

lemma Phi_comm {c : B} (hc : ∀ y, c * ι y = ι y * c) (x : Ad k ⊗[k] K) :
    ((1 : Ad k) ⊗ₜ[k] c) * Phi ι x = Phi ι x * ((1 : Ad k) ⊗ₜ[k] c) := by
  induction x with
  | zero => simp
  | add x y a b => rw [map_add, mul_add, add_mul, a, b]
  | tmul a y => simp only [Phi_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hc]

variable [StarRing K] [StarModule k K] (C : AdConj k) {β : Bˣ} (hF : ∀ y, TwistedStar β (ι y) = ι (star y))
include hF
lemma dag_Phi_mul_one_tmul (x : Ad k ⊗[k] K) : dag B (adc C) (Phi ι x) * ((1 : Ad k) ⊗ₜ[k] (β : B)) =
    ((1 : Ad k) ⊗ₜ[k] (β : B)) * Phi ι (dag K (adc C) x) := by
  induction x with
  | zero => simp
  | add x y a b => rw [map_add, map_add, map_add, map_add, add_mul, mul_add, a, b]
  | tmul a y =>
    rw [Phi_tmul, dagger_tmul₂, dagger_tmul₂, Phi_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, star_mul_eq_mul_twistedInvolution, hF]

lemma adjoint_mul_map_eq_rational {κ : UnitaryTraceComparison.FiniteAdelicUnits k K} {t : Kˣ} (ht : UnitaryTraceComparison.dgF C κ * κ = UnitaryTraceComparison.rationalToFiniteAdelicUnits t) :
    UnitaryTraceComparison.dgF C (Units.map (Phi ι).toRingHom.toMonoidHom κ) * UnitaryTraceComparison.rationalToFiniteAdelicUnits β *
      Units.map (Phi ι).toRingHom.toMonoidHom κ = UnitaryTraceComparison.rationalToFiniteAdelicUnits (β * Units.map ι.toRingHom.toMonoidHom t) := by
  refine Units.ext ?_
  have e : dag K (adc C) κ.val * κ.val = (1 : Ad k) ⊗ₜ[k] (t : K) := congrArg Units.val ht
  change dag B (adc C) (Phi ι κ.val) * ((1 : Ad k) ⊗ₜ[k] (β : B)) * Phi ι κ.val =
    (1 : Ad k) ⊗ₜ[k] ((β : B) * ι t)
  rw [dag_Phi_mul_one_tmul ι C hF, mul_assoc, ← map_mul, e, Phi_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]
  (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
  (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2)
  {γ : Bˣ} {c : ℚ} (h : ExistsHermitianTwistingUnit k γ c) (hcm : ∀ (σ : MinpolyRootField k γ →+* ℂ) x, σ (tau k γ c h x) = conj (σ x))
  (hN : 0 < N) (hdeg : (minpoly k (γ : B)).natDegree = N)
  {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ} (hA : IsArch φ ψ)
  {β : Bˣ} (hh : star (β : B) = β) (hF : ∀ y, TwistedStar β (iK k γ y) = iK k γ (tau k γ c h y))
  {t : MinpolyRootField k γ} (ht : tau k γ c h t = t)
include hd hc hdim hA hcm hN hdeg hh hF ht

lemma eigenEmbedding_comp_algebraMap (Ev : UnitaryBaseChange.Ct.Eig (arc hd hc hdim φ ψ hA) (iK k γ) (AdjoinRoot.root _) (InfinitePlace.mk φ)) (a) :
    (Ev.σ a).comp (algebraMap k (MinpolyRootField k γ)) = φ := by
  have := Ev.ov a
  rwa [arc_φ] at this

lemma away (hp : ∀ σ : MinpolyRootField k γ →+* ℂ, σ.comp (algebraMap k (MinpolyRootField k γ)) = φ → 0 < (σ t).re) :
    (ψ ((β : B) * iK k γ t)).PosDef ↔ (ψ β).PosDef := by
  obtain ⟨Ev⟩ := UnitaryBaseChange.Ct.exEig (arc hd hc hdim φ ψ hA) (iK k γ) hN (AdjoinRoot.adjoinRoot_eq_top)
    ((frK k γ).trans hdeg) (InfinitePlace.mk φ)
  obtain ⟨g, hg⟩ := exists_conjTranspose_mul_mul_eq_real_diagonal hd hc hdim h hcm hA Ev hh hF
  rw [posB hd hc hdim h hcm hA Ev hg t ht, posDef_iff_diagonal_pos Ev.V _ g hg]
  refine forall_congr' fun a => ?_
  have := hp _ (eigenEmbedding_comp_algebraMap hd hc hdim h hcm hN hdeg hA hh hF ht Ev a)
  exact ⟨fun e => pos_of_mul_pos_left e this.le, fun e => mul_pos e this⟩

lemma atv {v : Fin N → ℂ} (v0 : v ≠ 0) {z : ℂ} (hv : ψ γ *ᵥ v = z • v)
    (hp : ∀ σ : MinpolyRootField k γ →+* ℂ, σ.comp (algebraMap k (MinpolyRootField k γ)) = φ →
      (σ (AdjoinRoot.root _) = z → 0 < (σ t).re) ∧ (σ (AdjoinRoot.root _) ≠ z → (σ t).re < 0)) :
    (0 < (star v ⬝ᵥ (ψ β *ᵥ v)).re ∧ ∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (ψ β *ᵥ y) = 0 →
      (star y ⬝ᵥ (ψ β *ᵥ y)).re < 0) ↔ (ψ ((β : B) * iK k γ t)).PosDef := by
  obtain ⟨Ev⟩ := UnitaryBaseChange.Ct.exEig (arc hd hc hdim φ ψ hA) (iK k γ) hN (AdjoinRoot.adjoinRoot_eq_top)
    ((frK k γ).trans hdeg) (InfinitePlace.mk φ)
  obtain ⟨g, hg⟩ := exists_conjTranspose_mul_mul_eq_real_diagonal hd hc hdim h hcm hA Ev hh hF
  have dg : ψ γ * Ev.V.val = Ev.V.val * diagonal fun a => Ev.σ a (AdjoinRoot.root _) := by
    have := dgB hd hc hdim h hcm hA Ev (AdjoinRoot.root _)
    rwa [iK_apply_root] at this
  obtain ⟨a₀, ha₀⟩ := eig_val Ev.V dg hv v0
  rw [sigTri Ev.V _ g hg a₀ v v0 fun b hb => eig_supp Ev.V Ev.ig dg (ha₀ ▸ hv) b hb,
    posB hd hc hdim h hcm hA Ev hg t ht]
  have ov := eigenEmbedding_comp_algebraMap hd hc hdim h hcm hN hdeg hA hh hF ht Ev
  have p0 : 0 < (Ev.σ a₀ t).re := (hp _ (ov a₀)).1 ha₀
  have p1 : ∀ b, b ≠ a₀ → (Ev.σ b t).re < 0 := fun b hb =>
    (hp _ (ov b)).2 fun e => hb (Ev.ig (e.trans ha₀.symm))
  constructor
  · rintro ⟨h1, h2⟩ a
    by_cases e : a = a₀
    · rw [e]; exact mul_pos h1 p0
    · exact mul_pos_of_neg_of_neg (h2 a e) (p1 a e)
  · intro H
    refine ⟨pos_of_mul_pos_left (H a₀) p0.le, fun b hb => ?_⟩
    rcases mul_pos_iff.1 (H b) with e | e
    · exact absurd e.2 (not_lt.2 (p1 b hb).le)
    · exact e.1
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]

lemma commute_minpolyRootField_embedding {γ : Bˣ} {c' : B} (h : c' * γ = γ * c') (y : MinpolyRootField k γ) : c' * iK k γ y = iK k γ y * c' := by
  induction y using AdjoinRoot.induction_on with
  | ih p =>
    rw [iK_mk_eq_aeval]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]
    | monomial n a =>
      rw [aeval_monomial]
      exact Commute.mul_right (show Commute c' _ from (Algebra.commutes a c').symm) (Commute.pow_right h n)

theorem core (C : AdConj k) (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
    (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2) (hN : 0 < N) (hodd : Odd N)
    (hU : UnitaryTraceComparison.CMClassFieldTheory.Unr k) (I : Inf k B N) (γ : Bˣ) (lam : Qb) (hdeg : (minpoly k (γ : B)).natDegree = N)
    (hl : aeval lam (minpoly k (γ : B)) = 0) (β₀ : Bˣ) (c : ℚ) (hc0 : 0 < c) (hh0 : star (β₀ : B) = β₀)
    (hβ0 : (β₀ : B) = algebraMap k B c * (star (γ : B) * β₀ * γ))
    (hpos : UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsTotallyPosDef k N (β₀ : B) ∨ ∃ v, v ≠ 0 ∧ I.ψ γ *ᵥ v = I.φ lam • v ∧ UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsPositiveVectorSignature I (β₀ : B) v) :
    ∃ t κ, UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsPositiveTwist I C γ lam t κ := by
  have hB : ExistsHermitianTwistingUnit k γ c := ⟨β₀, hh0, Fb_eq_inv_mul_inv_of_similitude hc0 hβ0⟩
  have hcm : ∀ (σ : MinpolyRootField k γ →+* ℂ) x, σ (tau k γ c hB x) = conj (σ x) :=
    fun σ x => cm_all hd hc hdim hN I hβ0 hpos hB σ x
  let st := stK hB
  have sm := smK hB
  let φ₀ : k →+* ℂ := I.φ.comp (algebraMap k Qb)
  have hχ : eval₂ φ₀ (I.φ lam) (minpoly k (γ : B)) = 0 := by
    have := congrArg I.φ hl
    rwa [map_zero, aeval_def, hom_eval₂] at this
  let χ : MinpolyRootField k γ →+* ℂ := AdjoinRoot.lift φ₀ (I.φ lam) hχ
  have χo : χ.comp (algebraMap k (MinpolyRootField k γ)) = φ₀ := by ext a; simp [χ, AdjoinRoot.algebraMap_eq]
  have χr : χ (AdjoinRoot.root _) = I.φ lam := AdjoinRoot.lift_root hχ
  let S : Finset (InfinitePlace (MinpolyRootField k γ)) :=
    Finset.univ.filter fun W => W.comap (algebraMap k (MinpolyRootField k γ)) = InfinitePlace.mk φ₀
  have hSc : S.card = N := (UnitaryTraceComparison.CMClassFieldTheory.card_over (InfinitePlace.mk φ₀)).trans ((frK k γ).trans hdeg)
  have hmem : ∀ σ : MinpolyRootField k γ →+* ℂ, InfinitePlace.mk σ ∈ S ↔
      InfinitePlace.mk (σ.comp (algebraMap k (MinpolyRootField k γ))) = InfinitePlace.mk φ₀ := fun σ => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, InfinitePlace.comap_mk]
  have hWS : InfinitePlace.mk χ ∈ S := (hmem χ).2 (by rw [χo])
  obtain ⟨t, κ, t1, t2, t3⟩ := norm_sgn' (E := k) (K := MinpolyRootField k γ) (fun φ x => hcm φ x) C hU S
    (InfinitePlace.mk χ) hWS (hSc ▸ hodd)
  have ht : tau k γ c hB t = t := t1
  have hpI : ∀ σ : MinpolyRootField k γ →+* ℂ, σ.comp (algebraMap k (MinpolyRootField k γ)) = φ₀ →
      (σ (AdjoinRoot.root _) = I.φ lam → 0 < (σ t).re) ∧ (σ (AdjoinRoot.root _) ≠ I.φ lam → (σ t).re < 0) :=
    fun σ hσ => by
    constructor
    · intro e
      have : σ = χ := AdjoinRoot.ringHom_ext (by
        rw [← AdjoinRoot.algebraMap_eq]; exact hσ.trans χo.symm) (by rw [e, χr])
      have h3 := t3 σ
      rw [if_neg (fun h => h.2 (by rw [this])), mul_one] at h3
      exact h3
    · intro e
      have ne : InfinitePlace.mk σ ≠ InfinitePlace.mk χ := fun E => by
        rcases InfinitePlace.mk_eq_iff.1 E with r | r
        · exact e (by rw [r, χr])
        · refine IsTotallyComplex.complexEmbedding_not_isReal φ₀ (RingHom.ext fun a => ?_)
          have h1 : χ (algebraMap k _ a) = φ₀ a := RingHom.congr_fun χo a
          have h2 : σ (algebraMap k _ a) = φ₀ a := RingHom.congr_fun hσ a
          have h3 : ComplexEmbedding.conjugate σ (algebraMap k _ a) = χ (algebraMap k _ a) := by rw [r]
          rw [ComplexEmbedding.conjugate_coe_eq] at h3
          rw [ComplexEmbedding.conjugate_coe_eq, ← h2]
          exact h3.trans (h1.trans h2.symm)
      have h3 := t3 σ
      rw [if_pos ⟨(hmem σ).2 (by rw [hσ]), ne⟩] at h3
      linarith
  have hpoff : ∀ φ : k →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ → ∀ σ : MinpolyRootField k γ →+* ℂ,
      σ.comp (algebraMap k (MinpolyRootField k γ)) = φ → 0 < (σ t).re := fun φ hw σ hσ => by
    have h3 := t3 σ
    rw [if_neg (fun h => hw (hσ ▸ (hmem σ).1 h.1)), mul_one] at h3
    exact h3
  refine ⟨Units.map (iK k γ).toRingHom.toMonoidHom t, Units.map (Phi (iK k γ)).toRingHom.toMonoidHom κ, ?_, ?_⟩
  · intro c' hc'
    have hcom : ∀ y, (c' : B) * iK k γ y = iK k γ y * c' := commute_minpolyRootField_embedding (congrArg Units.val hc')
    exact ⟨Units.ext (hcom t), Units.ext (Phi_comm (iK k γ) hcom κ.val)⟩
  · intro β c₁ hc1 hh hβ
    have e : c = c₁ := c_eq hN.ne' I.arch hc0 hc1 hβ0 hβ
    subst e
    have hF : ∀ y, TwistedStar β (iK k γ y) = iK k γ (tau k γ c hB y) := twistedInvolution_minpolyRootField_embedding hB β (Fb_eq_inv_mul_inv_of_similitude hc1 hβ)
    have hstar : star ((β : B) * iK k γ t) = (β : B) * iK k γ t := by
      rw [star_mul, hh, star_mul_eq_mul_twistedInvolution, hF, ht]
    refine ⟨adjoint_mul_map_eq_rational (iK k γ) C (fun y => hF y) t2, hstar, fun v v0 hv => ?_⟩
    have h1 := atv hd hc hdim hB hcm hN hdeg I.arch hh hF ht v0 hv hpI
    constructor
    · rintro ⟨a1, a2, a3⟩
      have hP := h1.1 ⟨a1, a2⟩
      intro φ ψ hA
      by_cases hw : InfinitePlace.mk φ = InfinitePlace.mk φ₀
      · exact posDef_of_infinitePlace_eq hd hc hdim hN I.arch hA hw.symm hstar hP
      · exact (away hd hc hdim hB hcm hN hdeg hA hh hF ht (hpoff φ hw)).2 (a3 φ ψ hA hw)
    · intro H
      obtain ⟨a1, a2⟩ := h1.2 (H φ₀ I.ψ I.arch)
      exact ⟨a1, a2, fun φ ψ hA hw => (away hd hc hdim hB hcm hN hdeg hA hh hF ht (hpoff φ hw)).1 (H φ ψ hA)⟩
end UnitarySimilitudeShimura.Tw
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
theorem tw : Tw := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S hH I γ lam hdeg hl ⟨β₀, c, hc0, hh0, hβ0, hpos⟩
  exact UnitarySimilitudeShimura.Tw.core C (fun φ => hH.dat.definite φ) hH.dat.central hH.dat.dim (by have := hH.one; omega) hH.odd hH.unr
    I γ lam hdeg hl β₀ c hc0 hh0 hβ0 hpos
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]

lemma c_uniq (C C' : AdConj k) (x : Ad k) : C.c x = C'.c x := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  have h : conjPlace k (conjPlace k u) = u := cPl_cPl u
  rw [c_apply C h, c_apply C' h]
  have e1 : WeilDeligneTheory.F.Ex (starRingEnd k) (DefiniteUnitaryGroup.cw C h) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
  have e2 : WeilDeligneTheory.F.Ex (starRingEnd k) (DefiniteUnitaryGroup.cw C' h) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
  rw [e1.uniq e2]

lemma dag_eq_star (C : AdConj k) (x : Ad k ⊗[k] B) : dag B (adc C) x = star x := by
  induction x with
  | zero => simp
  | add x y a b => rw [map_add, star_add, a, b]
  | tmul a b =>
    rw [dagger_tmul₂, TensorProduct.star_tmul]
    exact congrArg (· ⊗ₜ[k] star b) (c_uniq C (UnitaryLift.cA k) a)

lemma exists_eq_conjTranspose_mul_self_of_posDef {M : Matrix (Fin N) (Fin N) ℂ} (h : M.PosDef) : ∃ y : GL (Fin N) ℂ, M = y.valᴴ * y.val := by
  have he := h.isHermitian
  have pos := he.posDef_iff_eigenvalues_pos.1 h
  obtain ⟨y, rfl⟩ : ∃ y : Matrix (Fin N) (Fin N) ℂ, M = yᴴ * y := by
    refine ⟨diagonal (fun i => ((Real.sqrt (he.eigenvalues i) : ℝ) : ℂ)) * star (he.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ), ?_⟩
    have e := he.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at e
    conv_lhs => rw [e]
    rw [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose, diagonal_conjTranspose,
      mul_assoc, mul_assoc, ← mul_assoc (diagonal (star _)), diagonal_mul_diagonal]
    congr 3
    funext i
    simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pos i).le]
    rfl
  have hd : y.det ≠ 0 := fun e => by
    have := h.det_pos
    rw [det_mul, e, mul_zero] at this
    exact lt_irrefl _ this
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero y hd, rfl⟩

lemma land' (hL : UnitaryBaseChange.LandherrDivisionAlgebra) (C : AdConj k)
    (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
    (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2) (hodd : Odd N) (hU : UnitaryLift.Unr k)
    (hsp : ∀ w : Pl k, conjPlace k w = w → Nonempty (Spl B N w)) {h : Bˣ} (hh : star (h : B) = h)
    (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (hx : UnitaryTraceComparison.rationalToFiniteAdelicUnits h = UnitaryTraceComparison.dgF C x * x) (hp : UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsTotallyPosDef k N (h : B)) :
    ∃ b : Bˣ, h = star b * b := by
  let φ₁ : k →+* ℂ := Classical.choice inferInstance
  obtain ⟨ψ₁, h₁⟩ := hd φ₁
  let A := arc hd hc hdim φ₁ ψ₁ h₁
  refine hL k B N A hodd hU (fun _ _ => rfl) hsp h (Units.ext hh) ⟨x, ?_⟩ fun i => ?_
  · refine Units.ext ?_
    have := congrArg Units.val hx
    change (1 : Ad k) ⊗ₜ[k] (h : B) = dag B (adc C) x.val * x.val at this
    rw [dag_eq_star] at this
    exact this
  · have hS : A.S i = 1 := by
      change diagonal (fun _ => (((1 : ℤˣ) : ℤ) : ℂ)) = 1
      simp
    have hA : IsArch (A.φ i) (A.ψ i) := ⟨A.scal i, fun b => by
      have := A.adj i b
      simpa [A, arc, Matrix.diagonal_one] using this⟩
    obtain ⟨y, hy⟩ := exists_eq_conjTranspose_mul_self_of_posDef (hp _ _ hA)
    exact ⟨y, by rw [hS, one_mul, mul_one, hy]⟩
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k]

lemma exists_rat_mem_of_isOpen_rationalFiniteAdeles {x : Ad k} (hx : x ∈ RationalFiniteAdeles k) {U : Set (Ad k)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r : ℚ, algebraMap k (Ad k) (r : k) ∈ U := by
  have hc : x ∈ closure (((algebraMap k (Ad k)).comp (algebraMap ℚ k)).range : Set (Ad k)) := hx
  obtain ⟨y, hy, r, rfl⟩ := mem_closure_iff.1 hc U hU hxU
  exact ⟨r, by simpa using hy⟩

lemma conj_eq_self_of_mem_rationalFiniteAdeles (C : AdConj k) {x : Ad k} (hx : x ∈ RationalFiniteAdeles k) : C.c x = x := by
  have hc : x ∈ closure (((algebraMap k (Ad k)).comp (algebraMap ℚ k)).range : Set (Ad k)) := hx
  have cl : IsClosed {y : Ad k | C.c y = y} := isClosed_eq (cont_c C) continuous_id
  refine closure_minimal ?_ cl hc
  rintro _ ⟨r, rfl⟩
  change C.c (algebraMap k (Ad k) (algebraMap ℚ k r)) = algebraMap k (Ad k) (algebraMap ℚ k r)
  rw [C.ext]
  congr 1
  simp

lemma exists_rat_approx_rationalFiniteAdeles {x : Ad k} (hx : x ∈ RationalFiniteAdeles k) (m : Ad k) :
    ∃ r : ℚ, ∀ u : Pl k, Valued.v (((algebraMap k (Ad k) (r : k) - x) * m) u) ≤ 1 := by
  have hU : IsOpen {y : Ad k | ∀ u : Pl k, Valued.v (((y - x) * m) u) ≤ 1} :=
    (hat_open (E := k)).preimage ((continuous_id.sub continuous_const).mul continuous_const)
  exact exists_rat_mem_of_isOpen_rationalFiniteAdeles hx hU fun u => by
    rw [sub_self, zero_mul]
    change Valued.v (0 : Ew k u) ≤ 1
    simp

lemma val_ad (u : Pl k) (a : k) : Valued.v ((algebraMap k (Ad k) a) u) = u.valuation k a := v_alg u a
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k]

lemma split_nat (D : ℕ) : ∀ m : ℕ, 0 < m → ∃ a b e : ℕ, m = a * b ∧ Nat.Coprime b D ∧ a ∣ D ^ e := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hc : Nat.Coprime m D
    · exact ⟨1, m, 0, by simp, hc, by simp⟩
    obtain ⟨q, hq, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    obtain ⟨m', rfl⟩ := h1
    have m0 : 0 < m' := Nat.pos_of_mul_pos_left hm
    obtain ⟨a, b, e, rfl, h3, h4⟩ := ih m' (by nlinarith [hq.two_le]) m0
    exact ⟨q * a, b, e + 1, by ring, h3, by rw [pow_succ']; exact Nat.mul_dvd_mul h2 h4⟩

lemma v_one_iff (u : Pl k) (x : 𝓞 k) : u.valuation k (x : k) = 1 ↔ x ∉ u.asIdeal := by
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := k) u x]
  have := HeightOneSpectrum.valuation_le_one (K := k) u x
  exact ⟨fun e => by simp [show u.valuation k ((algebraMap (𝓞 k) k) x) = 1 from e],
    fun h => le_antisymm this (not_lt.1 h)⟩

lemma v_cop (u : Pl k) {b D : ℕ} (hb : Nat.Coprime b D) (hD : (D : 𝓞 k) ∈ u.asIdeal) :
    u.valuation k (b : k) = 1 := by
  have := (v_one_iff u (b : 𝓞 k)).2 fun hm => u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
    obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 hb
    have e' : (x : 𝓞 k) * (b : 𝓞 k) + (y : 𝓞 k) * (D : 𝓞 k) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) e
    rw [← e']
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hD)))
  simpa using this

lemma v_div (u : Pl k) {a D e : ℕ} (ha : a ∣ D ^ e) (hD : (D : 𝓞 k) ∉ u.asIdeal) :
    u.valuation k (a : k) = 1 := by
  have := (v_one_iff u (a : 𝓞 k)).2 fun hm => hD (by
    obtain ⟨x, hx⟩ := ha
    have : ((D : 𝓞 k)) ^ e ∈ u.asIdeal := by
      have e' : ((D : 𝓞 k)) ^ e = (a : 𝓞 k) * (x : 𝓞 k) := by exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 k) hx
      rw [e']; exact Ideal.mul_mem_right _ _ hm
    exact u.isPrime.mem_of_pow_mem _ this)
  simpa using this
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k]

lemma v_rat (u : Pl k) (r : ℚ) : u.valuation k (r : k) * u.valuation k ((r.den : ℕ) : k) =
    u.valuation k ((r.num.natAbs : ℕ) : k) := by
  rw [← map_mul]
  have e : (r : k) * ((r.den : ℕ) : k) = (r.num : k) := by
    have d0 : ((r.den : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
    rw [Rat.cast_def]; field_simp
  rw [e]
  rcases Int.natAbs_eq r.num with h | h <;> rw [h] <;> simp

lemma val_c (ν : (Ad k)ˣ) (hν : ν.val ∈ RationalFiniteAdeles k) :
    ∃ c : ℚ, 0 < c ∧ ∀ u : Pl k, Valued.v (ν.val u) = u.valuation k (c : k) := by
  obtain ⟨s0, s1⟩ := FiniteAdeleRing.isUnit_iff.1 ν.isUnit
  have fin : {u : Pl k | ¬ Valued.v (ν.val u) = 1}.Finite := s1
  let D : ℕ := ∏ u ∈ fin.toFinset, Ideal.absNorm u.asIdeal
  have D0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot
  have hT : ∀ u : Pl k, Valued.v (ν.val u) ≠ 1 → (D : 𝓞 k) ∈ u.asIdeal := fun u hu => by
    obtain ⟨x, hx⟩ : Ideal.absNorm u.asIdeal ∣ D := Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 hu)
    have e : (D : 𝓞 k) = (Ideal.absNorm u.asIdeal : 𝓞 k) * (x : 𝓞 k) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 k) hx
    rw [e]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  obtain ⟨r, hr⟩ := exists_rat_approx_rationalFiniteAdeles hν (((ν⁻¹ : (Ad k)ˣ) : Ad k) * algebraMap k (Ad k) ((D : k)⁻¹))
  have inv : ∀ u : Pl k, Valued.v (((ν⁻¹ : (Ad k)ˣ) : Ad k) u) * Valued.v (ν.val u) = 1 := fun u => by
    rw [← map_mul]
    have := congrArg (fun x : Ad k => x u) ν.inv_mul
    change ((ν⁻¹ : (Ad k)ˣ) : Ad k) u * ν.val u = 1 at this
    rw [this, map_one]
  have key : ∀ u : Pl k, (D : 𝓞 k) ∈ u.asIdeal → u.valuation k (r : k) = Valued.v (ν.val u) := fun u hD => by
    have hv : u.valuation k (D : k) < 1 := by
      simpa using (HeightOneSpectrum.valuation_lt_one_iff_mem (K := k) u (D : 𝓞 k)).2 hD
    have d0 : u.valuation k (D : k) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 D0)
    have n0 : Valued.v (ν.val u) ≠ 0 := (Valuation.ne_zero_iff _).2 (s0 u)
    have h1 := hr u
    change Valued.v ((algebraMap k (Ew k u) (r : k) - ν.val u) * (((ν⁻¹ : (Ad k)ˣ) : Ad k) u *
      algebraMap k (Ew k u) ((D : k)⁻¹))) ≤ 1 at h1
    rw [map_mul, map_mul, v_alg, map_inv₀] at h1
    have h2 : Valued.v (algebraMap k (Ew k u) (r : k) - ν.val u) < Valued.v (ν.val u) := by
      have h3 : Valued.v (algebraMap k (Ew k u) (r : k) - ν.val u) ≤ u.valuation k (D : k) * Valued.v (ν.val u) := by
        calc _ = Valued.v (algebraMap k (Ew k u) (r : k) - ν.val u) * (Valued.v (((ν⁻¹ : (Ad k)ˣ) : Ad k) u) *
              (u.valuation k (D : k))⁻¹) * (u.valuation k (D : k) * Valued.v (ν.val u)) := by
              have e : Valued.v (((ν⁻¹ : (Ad k)ˣ) : Ad k) u) * (u.valuation k (D : k))⁻¹ *
                  (u.valuation k (D : k) * Valued.v (ν.val u)) = 1 := by
                rw [mul_assoc, ← mul_assoc (u.valuation k (D : k))⁻¹, inv_mul_cancel₀ d0, one_mul, inv]
              rw [mul_assoc, e, mul_one]
          _ ≤ 1 * (u.valuation k (D : k) * Valued.v (ν.val u)) := mul_le_mul_left h1 _
          _ = _ := one_mul _
      exact h3.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 n0) hv)
    rw [← v_alg, ← sub_add_cancel (algebraMap k (Ew k u) (r : k)) (ν.val u), add_comm]
    exact Valuation.map_add_eq_of_lt_left _ h2
  by_cases r0 : r = 0
  · refine ⟨1, one_pos, fun u => ?_⟩
    have : Valued.v (ν.val u) = 1 := by
      by_contra hne
      have := key u (hT u hne)
      rw [r0, Rat.cast_zero, map_zero] at this
      exact (Valuation.ne_zero_iff _).2 (s0 u) this.symm
    rw [this]; simp
  obtain ⟨a₁, b₁, e₁, h1, c1, d1⟩ := split_nat D r.num.natAbs (Int.natAbs_pos.2 (Rat.num_ne_zero.2 r0))
  obtain ⟨a₂, b₂, e₂, h2, c2, d2⟩ := split_nat D r.den r.den_pos
  have a1 : a₁ ≠ 0 := fun e => by rw [e, zero_mul] at h1; exact (Rat.num_ne_zero.2 r0) (Int.natAbs_eq_zero.1 h1)
  have a2 : a₂ ≠ 0 := fun e => by rw [e, zero_mul] at h2; exact r.den_nz h2
  refine ⟨(a₁ : ℚ) / a₂, by positivity, fun u => ?_⟩
  have a2k : (a₂ : k) ≠ 0 := Nat.cast_ne_zero.2 a2
  have ec : u.valuation k (((a₁ : ℚ) / a₂ : ℚ) : k) * u.valuation k (a₂ : k) = u.valuation k (a₁ : k) := by
    rw [← map_mul]; congr 1; push_cast; field_simp
  have v2 : u.valuation k (a₂ : k) ≠ 0 := (Valuation.ne_zero_iff _).2 a2k
  by_cases hD : (D : 𝓞 k) ∈ u.asIdeal
  · have := v_rat u r
    rw [h1, h2, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, v_cop u c1 hD, v_cop u c2 hD, mul_one, mul_one, ← ec] at this
    rw [← key u hD]
    exact mul_right_cancel₀ v2 this
  · rw [v_div u d2 hD, mul_one, v_div u d1 hD] at ec
    rw [ec]
    by_contra hne
    exact hD (hT u hne)
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k]

lemma zero_of_div (z : 𝓞 k) (h : ∀ n : ℕ, 0 < n → ∃ y : 𝓞 k, z = n * y) : z = 0 := by
  let b := RingOfIntegers.basis k
  refine b.ext_elem fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  set x := b.repr z i with hx
  obtain ⟨y, hy⟩ := h (x.natAbs + 1) (by omega)
  have e : x = ((x.natAbs + 1 : ℕ) : ℤ) * b.repr y i := by
    have e1 : z = ((x.natAbs + 1 : ℕ) : ℤ) • y := by rw [hy, zsmul_eq_mul]; simp
    conv_lhs => rw [hx, e1]
    rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact Int.eq_zero_of_abs_lt_dvd (Dvd.intro _ e.symm) (by
    rw [Int.abs_eq_natAbs]; omega)

lemma exists_rat_of_mem_rationalFiniteAdeles {a : k} (ha : algebraMap k (Ad k) a ∈ RationalFiniteAdeles k) : ∃ r : ℚ, a = r := by
  let d := Module.finrank ℚ k
  have d0 : (d : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  let τ := Algebra.trace ℚ k
  have key : ∀ n : ℕ, 0 < n → ∃ (y : 𝓞 k) (m : ℤ), (d : k) * a - (τ a : k) = n * ((m : k) - d * y) := fun n hn => by
    have n0 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    obtain ⟨r, hr⟩ := exists_rat_approx_rationalFiniteAdeles ha (algebraMap k (Ad k) ((n : k)⁻¹))
    have hv : ∀ u : Pl k, u.valuation k (((r : k) - a) * (n : k)⁻¹) ≤ 1 := fun u => by
      have := hr u
      rwa [← map_sub, ← map_mul, val_ad] at this
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k _ hv
    have e1 : (r : k) - a = n * (y : k) := by
      have : (y : k) = ((r : k) - a) * (n : k)⁻¹ := hy
      rw [this]; field_simp
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := ℚ) (R := ℤ) (RingOfIntegers.isIntegral_coe y))
    refine ⟨y, m, ?_⟩
    have hm' : τ (y : k) = m := by simpa using hm.symm
    have e2 : (d : ℚ) * r - τ a = n * m := by
      have := congrArg τ e1
      rw [map_sub, show (r : k) = algebraMap ℚ k r by simp, Algebra.trace_algebraMap,
        show (n : k) * (y : k) = (n : ℚ) • (y : k) by simp [Algebra.smul_def], map_smul, hm', smul_eq_mul] at this
      simpa using this
    have e3 : (d : k) * r - (τ a : k) = n * m := by exact_mod_cast congrArg (Rat.cast : ℚ → k) e2
    linear_combination e3 - (d : k) * e1
  obtain ⟨y₁, m₁, h₁⟩ := key 1 one_pos
  rw [Nat.cast_one, one_mul] at h₁
  have z0 : (m₁ : 𝓞 k) - d * y₁ = 0 := by
    refine zero_of_div _ fun n hn => ?_
    obtain ⟨y, m, h⟩ := key n hn
    refine ⟨(m : 𝓞 k) - d * y, FaithfulSMul.algebraMap_injective (𝓞 k) k ?_⟩
    simp only [map_sub, map_mul, map_intCast, map_natCast]
    simp only [RingOfIntegers.coe_eq_algebraMap] at h h₁
    linear_combination h - h₁
  have : (d : k) * a - (τ a : k) = 0 := by
    rw [h₁]
    have := congrArg (algebraMap (𝓞 k) k) z0
    simp only [map_sub, map_mul, map_intCast, map_natCast, map_zero] at this
    simpa only [RingOfIntegers.coe_eq_algebraMap] using this
  refine ⟨τ a / d, ?_⟩
  push_cast
  field_simp
  linear_combination this
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B]

def includeLeftAdeleUnits : (Ad k)ˣ →* UnitaryTraceComparison.FiniteAdelicUnits k B :=
  Units.map (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := Ad k) (B := B)).toMonoidHom
lemma includeLeftAdeleUnits_val (z : (Ad k)ˣ) : (includeLeftAdeleUnits (B := B) z).val = (z : Ad k) ⊗ₜ[k] (1 : B) := rfl

lemma norm_form (C : AdConj k) {β h : Bˣ} (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (n a : Ad k) (z : (Ad k)ˣ)
    (hsim : dag B (adc C) x.val * ((1 : Ad k) ⊗ₜ[k] (β : B)) * x.val = n ⊗ₜ[k] (1 : B))
    (hh : (1 : Ad k) ⊗ₜ[k] (h : B) = (a ⊗ₜ[k] (1 : B)) * ((1 : Ad k) ⊗ₜ[k] (β : B)))
    (hs : a * n = C.c z * z) :
    UnitaryTraceComparison.rationalToFiniteAdelicUnits h = UnitaryTraceComparison.dgF C (includeLeftAdeleUnits z * x⁻¹) * (includeLeftAdeleUnits z * x⁻¹) := by
  refine Units.ext ?_
  set Xi := (x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val
  set W := dag B (adc C) Xi
  have f1 : W * dag B (adc C) x.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have f2 : (1 : Ad k) ⊗ₜ[k] (β : B) = W * (n ⊗ₜ[k] (1 : B)) * Xi := by
    rw [← hsim]
    calc _ = (W * dag B (adc C) x.val) * ((1 : Ad k) ⊗ₜ[k] (β : B)) * (x.val * Xi) := by
          rw [f1, Units.mul_inv, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have f3 : dag B (adc C) ((includeLeftAdeleUnits (B := B) z * x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B)).val = W * ((C.c z) ⊗ₜ[k] (1 : B)) := by
    rw [Units.val_mul, adjointInvolution_mul, includeLeftAdeleUnits_val, dagger_tmul₂, star_one]
    rfl
  change (1 : Ad k) ⊗ₜ[k] (h : B) = dag B (adc C) ((includeLeftAdeleUnits (B := B) z * x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B)).val *
    ((includeLeftAdeleUnits (B := B) z * x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B)).val
  rw [f3, hh, f2, Units.val_mul, includeLeftAdeleUnits_val, ← mul_assoc, ← mul_assoc, cen, mul_assoc W, cen, ← mul_assoc,
    mul_assoc W, mul_assoc W, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm n a, hs,
    mul_assoc W _ (_ * _), ← mul_assoc ((C.c z) ⊗ₜ[k] (1 : B)) _ _, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]

lemma star_ratCast_inv (c : ℚ) : star (((c : k))⁻¹) = ((c : k))⁻¹ := by
  have : star (c : k) = (c : k) := map_ratCast (starRingEnd k) c
  rw [star_inv₀, this]

lemma ker_a (hL : UnitaryBaseChange.LandherrDivisionAlgebra) (C : AdConj k)
    (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ)
    (hc : Algebra.IsCentral k B) (hdim : Module.finrank k B = N ^ 2) (hodd : Odd N) (hU : UnitaryLift.Unr k)
    (hsp : ∀ w : Pl k, conjPlace k w = w → Nonempty (Spl B N w)) (β : Bˣ) (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (ν : (RationalFiniteAdeles k)ˣ)
    (hh : star (β : B) = β) (hp : UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsTotallyPosDef k N (β : B)) (hs : Sim C (β : B) x ν) :
    ∃ (c : ℚ) (b : Bˣ), 0 < c ∧ (β : B) = algebraMap k B c * (star (b : B) * b) := by
  let n : (Ad k)ˣ := Units.map (RationalFiniteAdeles k).subtype.toMonoidHom ν
  have hn : n.val ∈ RationalFiniteAdeles k := (ν.val).2
  obtain ⟨c, c0, hv⟩ := val_c n hn
  have ck : (c : k) ≠ 0 := by exact_mod_cast c0.ne'
  let a : Ad k := algebraMap k (Ad k) ((c : k)⁻¹)
  let s : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ (inv_ne_zero ck)) * n
  have sv : s.val = a * n.val := rfl
  obtain ⟨z, hz⟩ := UnitaryTraceComparison.CMClassFieldTheory.ad_norm C hU s (by
    change C.c (a * n.val) = a * n.val
    rw [map_mul, conj_eq_self_of_mem_rationalFiniteAdeles C hn, C.ext]
    exact congrArg (· * n.val) (congrArg _ (star_ratCast_inv c))) fun u _ => by
    have : Valued.v (s.val u) = 1 := by
      rw [sv]
      change Valued.v (algebraMap k (Ew k u) ((c : k)⁻¹) * n.val u) = 1
      rw [map_mul, v_alg, hv, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 ck)]
    rw [this]; simp
  let h : Bˣ := Units.map (algebraMap k B).toMonoidHom (Units.mk0 _ (inv_ne_zero ck)) * β
  have hv' : (h : B) = algebraMap k B ((c : k)⁻¹) * β := rfl
  have nf := norm_form (h := h) C x n.val a z hs (by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hv', Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, TensorProduct.tmul_smul]
    change _ = (algebraMap k (Ad k) ((c : k)⁻¹)) ⊗ₜ[k] (β : B)
    rw [Algebra.algebraMap_eq_smul_one ((c : k)⁻¹), TensorProduct.smul_tmul']) hz
  have hh' : star (h : B) = h := by
    rw [hv', star_mul, hh, star_alg, star_ratCast_inv, ← Algebra.commutes]
  have hp' : UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.IsTotallyPosDef k N (h : B) := fun φ ψ hA => by
    have e : ψ (h : B) = ((c : ℂ)⁻¹) • ψ β := by
      rw [hv', map_mul, hA.1, map_inv₀, map_ratCast, Matrix.scalar_apply, ← smul_eq_diagonal_mul]
    rw [e]
    have : (0 : ℂ) < (c : ℂ)⁻¹ := by
      have : (0 : ℂ) < ((((c : ℝ))⁻¹ : ℝ) : ℂ) := Complex.zero_lt_real.2 (inv_pos.2 (by exact_mod_cast c0))
      simpa using this
    exact (hp φ ψ hA).smul this
  obtain ⟨b, hb⟩ := land' hL C hd hc hdim hodd hU hsp hh' _ nf hp'
  refine ⟨c, b, c0, ?_⟩
  have e : (h : B) = star (b : B) * b := by
    have := congrArg Units.val hb
    simpa [Units.coe_star] using this
  rw [← e, hv', ← mul_assoc, ← map_mul, mul_inv_cancel₀ ck, map_one, one_mul]
end UnitarySimilitudeShimura.Tw
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [FiniteDimensional k B]

lemma nontrivial_finiteAdeles₂ : Nontrivial (Ad k) := by
  obtain ⟨w⟩ : Nonempty (Pl k) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 k)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField k)⟩⟩
  exact (DefiniteUnitaryGroup.ev w).toRingHom.domain_nontrivial

def AdelicLinearFormExtension (f : B →ₗ[k] k) : Ad k ⊗[k] B →ₗ[k] Ad k :=
  (TensorProduct.rid k (Ad k)).toLinearMap ∘ₗ (LinearMap.lTensor (Ad k) f)
lemma Lf_apply_tmul (f : B →ₗ[k] k) (a : Ad k) (b : B) : AdelicLinearFormExtension f (a ⊗ₜ[k] b) = f b • a := by
  simp [AdelicLinearFormExtension]

lemma tens {y : B} {n : Ad k} (h : (1 : Ad k) ⊗ₜ[k] y = n ⊗ₜ[k] (1 : B)) :
    ∃ a : k, y = algebraMap k B a ∧ n = algebraMap k (Ad k) a := by
  obtain ⟨f₀, hf₀⟩ : ∃ f : Module.Dual k B, f 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff k (1 : B)).1 hn)
  let g : B →ₗ[k] k := (f₀ 1)⁻¹ • f₀
  have g1 : g 1 = 1 := by simp [g, hf₀]
  have hn : n = algebraMap k (Ad k) (g y) := by
    have := congrArg (AdelicLinearFormExtension g) h
    rw [Lf_apply_tmul, Lf_apply_tmul, g1, one_smul] at this
    rw [← this, Algebra.algebraMap_eq_smul_one]
  refine ⟨g y, ?_, hn⟩
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_)
  have := nontrivial_finiteAdeles₂ (k := k)
  have := congrArg (AdelicLinearFormExtension f) h
  rw [Lf_apply_tmul, Lf_apply_tmul, hn, ← Algebra.algebraMap_eq_smul_one, Algebra.smul_def, ← map_mul] at this
  have e := (algebraMap k (Ad k)).injective this
  rw [map_sub, e, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm, sub_self]

lemma ker_b (hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ) (hN : 0 < N)
    (C : AdConj k) (b : Bˣ) (ν : (RationalFiniteAdeles k)ˣ) (hs : Sim C (1 : B) (UnitaryTraceComparison.rationalToFiniteAdelicUnits b) ν) :
    ∃ c : ℚ, 0 < c ∧ star (b : B) * b = algebraMap k B c := by
  have e : (1 : Ad k) ⊗ₜ[k] (star (b : B) * b) = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
    have h0 : dag B (adc C) ((1 : Ad k) ⊗ₜ[k] (b : B)) * ((1 : Ad k) ⊗ₜ[k] (1 : B)) *
        ((1 : Ad k) ⊗ₜ[k] (b : B)) = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := hs
    rw [dagger_tmul₂, show (adc C).c (1 : Ad k) = 1 from map_one C.c, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, mul_one] at h0
    exact h0
  obtain ⟨a, ha, hν⟩ := tens e
  have hq : algebraMap k (Ad k) a ∈ RationalFiniteAdeles k := hν ▸ (ν.val).2
  obtain ⟨r, rfl⟩ := exists_rat_of_mem_rationalFiniteAdeles hq
  refine ⟨r, ?_, ha⟩
  let φ₁ : k →+* ℂ := Classical.choice inferInstance
  obtain ⟨ψ, hA⟩ := hd φ₁
  let V : GL (Fin N) ℂ := Units.map ψ.toMonoidHom b
  have p := (Matrix.PosDef.one (n := Fin N) (R := ℂ)).conjTranspose_mul_mul_same (GL_mulVec_injective V)
  have eq : V.valᴴ * 1 * V.val = Matrix.scalar _ (r : ℂ) := by
    rw [mul_one]
    change (ψ b)ᴴ * ψ b = _
    rw [← hA.2, ← map_mul, ha, hA.1, map_ratCast]
  rw [eq] at p
  have := p.diag_pos (i := ⟨0, hN⟩)
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, show (r : ℂ) = ((r : ℝ) : ℂ) by simp,
    Complex.zero_lt_real] at this
  exact_mod_cast this
end UnitarySimilitudeShimura.Tw
namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
theorem kerOne_of_landherr (hL : UnitaryBaseChange.LandherrDivisionAlgebra) : LandherrTotallyPositiveSimilitude := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S hH
  have hd : ∀ φ : k →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ, IsArch φ ψ := fun φ => hH.dat.definite φ
  exact ⟨fun β x ν hh hp hs => UnitarySimilitudeShimura.Tw.ker_a hL C hd hH.dat.central hH.dat.dim hH.odd hH.unr
      (fun w hw => hH.dat.split w fun m => (hH.dat.spl w m).1 hw) β x ν hh hp hs,
    fun b ν hs => UnitarySimilitudeShimura.Tw.ker_b hd (by have := hH.one; omega) C b ν hs⟩
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
end
end
section
namespace UnitarySimilitudeShimura
theorem ordinaryFixedPointsDefiniteComparison_holds : OrdinaryFixedPointsDefiniteComparison := OrdinaryPointsDefiniteGroup.stB2' stSoft OrdinaryPointsDefiniteGroup.tw OrdinaryPointsDefiniteGroup.eig OrdinaryPointsDefiniteGroup.root (OrdinaryPointsDefiniteGroup.kerOne_of_landherr UnitaryBaseChange.landB) (OrdinaryPointsDefiniteGroup.loc stSoft) OrdinaryPointsDefiniteGroup.trCnt
theorem galoisRepWeightZeroUnitary_of_parahoricToSpherical (cn : ParahoricToSphericalLevelPos) (ex : ExtensionToSimilitudeGroup) (hc : HasCoh) (hs : ShVar) : GaloisRepWeightZeroUnitary :=
  galoisRepWeightZeroUnitary_of_shimuraVariety stSoft crystallineSemisimplificationTwist_holds stA (stD stSoft stC (stB1 stSoft) ordinaryFixedPointsDefiniteComparison_holds cn crystallineSemisimplificationTwist_holds) hc hs ex eHk (eEig stSoft) eSph eDual
end UnitarySimilitudeShimura
end
