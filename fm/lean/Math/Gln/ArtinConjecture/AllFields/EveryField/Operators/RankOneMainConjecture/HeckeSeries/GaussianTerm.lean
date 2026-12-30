import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.UnitCube
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.RayClassCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle
noncomputable section
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.HeckeSeriesUnfolding
open Matrix NumberField Function
open ArtinSoluble.Z.K (gauss herm Frac)
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.C.Zeta.MixedLevelCochains (IsFund GlobalUnits)
open ArtinSoluble.C.Zeta.Cones
local notation:10000 n "!" => Nat.factorial n
variable {k K J : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype J] [DecidableEq J] {r : ℕ} {u : Fin r → Kˣ}

theorem unfolds (hu : IsFund u) (σ : Fin (r + 1) → K →+* ℂ) (su : Surjective fun i => InfinitePlace.mk (σ i)) (nm : ∀ g ∈ GlobalUnits K, ‖∏ i, σ i g‖ = 1) :
    ∃ (l : _) (s : ℤˣ), (∀ m i, unit l m i = (‖σ i (∏ j, u j ^ m j : Kˣ).val‖ ^ 2)⁻¹) ∧ ∀ (w : ℕ) (f : K → ℂ), (∀ g ∈ GlobalUnits K, ∀ x, f (g * x) = f x) →
      (Summable fun x : Kˣ ⧸ GlobalUnits K => f x.out) → kuhnInt l (fun h => ∑' x, f x * (∏ i, σ i x) ^ (w + 1) * term w (σ · x) h) =
        (s : ℤ) * (Units.torsionOrder K * (w ! : ℂ) ^ (r + 1) * ∑' x : Kˣ ⧸ GlobalUnits K, f x.out) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin r → Fin (r + 1) → ℝ, ∀ j i, l j i = Real.log ‖σ i (u j)‖ * -2 := ⟨_, fun _ _ => rfl⟩
  have un (m : Fin r → ℤ) : ∏ j, u j ^ m j ∈ GlobalUnits K := prod_mem fun j _ => zpow_mem (hu.un j) _
  have eq (m i) : unit l m i = (‖σ i (∏ j, u j ^ m j : Kˣ).val‖ ^ 2)⁻¹ := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (inv_pos.2 (pow_pos (norm_pos_iff.2 ((map_ne_zero _).2 (Units.ne_zero _))) _)))
    rw [Real.log_inv, Real.log_pow, Units.coe_prod, map_prod, norm_prod, Real.log_prod fun _ _ => norm_ne_zero_iff.2 ((map_ne_zero _).2 (Units.ne_zero _)),
      ← neg_mul, Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun j => by simp [hl]; ring
  have one (m) : ∏ i, unit l m i = 1 := by simp only [eq, Finset.prod_inv_distrib, Finset.prod_pow, ← norm_prod, nm _ (un m), one_pow, inv_one]
  have ind : LinearIndependent ℝ (vecCons 1 l) := by
    refine linearIndependent_finCons.2 ⟨Fintype.linearIndependent_iff.2 fun c e => hu.indep c fun τ => ?_, fun h => ?_⟩
    · obtain ⟨i, h⟩ := su (.mk τ)
      obtain rfl | rfl := InfinitePlace.mk_eq_iff.1 h <;> simpa [hl, ← mul_assoc, ← Finset.sum_mul] using congrFun e i
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    have z (j) : ∑ i, l j i = 0 := by simpa [unit, ← Real.exp_sum, Pi.single_apply] using one (Pi.single j 1)
    have := congrArg (∑ i, · i) e
    simp only [Finset.sum_apply] at this
    rw [Finset.sum_comm] at this
    exact r.cast_add_one_ne_zero (R := ℝ) (by simpa [← Finset.mul_sum, z] using this.symm)
  obtain ⟨s, H⟩ := exists_unfolds ind one
  refine ⟨l, s, eq, fun w f inv sm => ?_⟩
  obtain ⟨G, le, idx, mem⟩ : ∃ G ≤ GlobalUnits K, G.relIndex (GlobalUnits K) = Units.torsionOrder K ∧ ∀ x, x ∈ G ↔ ∃ m : Fin r → ℤ, x = ∏ j, u j ^ m j :=
    ⟨_, hu.le 1, (hu.index 1).trans (by simp), fun x => by simp only [pow_one, Subgroup.mem_closure_range_iff_of_fintype]⟩
  obtain ⟨η, hη⟩ : ∃ η : (Fin r → ℤ) → Kˣ, ∀ m, ∏ j, u j ^ m j = η m := ⟨_, fun _ => rfl⟩
  simp only [hη] at un eq mem
  have sum := (ArtinSoluble.C.Zeta.MixedLevelCochains.hasSum_sub (f := fun x : Kˣ => f x) le (idx.trans_ne (Units.torsionOrder_ne_zero K)) (fun g m x => by simpa [mul_comm] using inv g m x) sm).mul_left ((w ! : ℂ) ^ (r + 1))
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Kˣ ⧸ G) := (Units.val_injective.comp Quotient.out_injective).countable
  obtain ⟨φ, hφ⟩ : ∃ φ : K → ℂ, ∀ x, f x * (∏ i, σ i x) ^ (w + 1) = φ x := ⟨_, fun _ => rfl⟩
  simp only [hφ]
  have int (x : Kˣ) : φ x * ∫ h in orth _, term w (σ · x) h = (w ! : ℂ) ^ (r + 1) * f x := by
    rw [(integral_term w _).2.1, ← hφ, mul_assoc, mul_div_cancel₀ _ (by simp [Finset.prod_eq_zero_iff]), mul_comm]
  refine (congrArg (kuhnInt l) (funext fun h => ?_)).trans ((H (fun (x : Kˣ ⧸ G) h => φ x.out * term w (σ · x.out) h)
    (fun x => (integral_term w _).1.const_mul _) (sum.summable.norm.congr fun x => ?_)).trans ?_)
  rotate_left
  · simp only [← int, norm_mul, MeasureTheory.integral_const_mul, (integral_term w _).2.2]
  · simp only [MeasureTheory.integral_const_mul, int]; rw [sum.tsum_eq, idx]; ring
  have inj : Injective fun z : (Kˣ ⧸ G) × (Fin r → ℤ) => ((η z.2)⁻¹ * z.1.out).1 := fun ⟨x, m⟩ ⟨y, n⟩ e => by
    replace e := Units.val_injective e
    obtain rfl : x = y := by
      simpa [fun m => (QuotientGroup.eq_one_iff _).2 ((mem _).2 ⟨m, rfl⟩)] using congrArg (QuotientGroup.mk (s := G)) e
    exact congrArg _ (unit_injective ind (funext fun i => by rw [eq, eq, show η m = η n by simpa using e]))
  rw [← inj.tsum_eq fun x hx => ?_]
  swap
  · have x0 : x ≠ 0 := fun e => hx (by simp [e, term])
    obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul G (.mk0 x x0)
    obtain ⟨m, k⟩ := (mem g).1 g.2
    exact ⟨(QuotientGroup.mk (.mk0 x x0), m), by simp only [e, k, inv_mul_cancel_comm_assoc]; rfl⟩
  refine tsum_congr fun ⟨x, m⟩ => ?_
  have a := inv_mem (un m)
  have b (i) : unit l m i = ‖σ i (η m)⁻¹.1‖ ^ 2 := by simp [eq]
  dsimp only
  generalize (η m)⁻¹ = g at a b
  have c := congrArg (· ^ (w + 1)) (Complex.mul_conj' (∏ i, σ i g))
  simp only [nm g a, Complex.ofReal_one, one_pow] at c
  refine .trans ?_ (one_mul _)
  rw [← c]
  simp only [← hφ, term, Units.val_mul, inv g a, Complex.star_def, _root_.map_mul, map_prod, Pi.mul_apply, b, Finset.prod_mul_distrib, mul_pow, Finset.prod_pow, ← norm_prod, nm g a,
    one_pow, one_mul, norm_mul]
  simp only [mul_assoc, mul_left_comm (‖σ _ g‖ ^ 2)]; ring

variable (k K J) in
structure Coord where
  τ : k →+* ℂ
  rank : Module.finrank ℚ k = 2
  imag : ¬ ComplexEmbedding.IsReal τ
  e : K ≃ₗ[k] J → k
  σ : J → K →+* ℂ
  inj : Injective σ
  A : Matrix J J ℂ
  un : IsUnit A.det
  eq : ∀ l, A *ᵥ τ ∘ e l = (σ · l)

namespace Coord
variable (C : Coord k K J) (w : ℕ)

theorem base (i) : (C.σ i).comp (algebraMap k K) = C.τ := RingHom.ext fun a => by
  have : C.τ ∘ C.e (algebraMap k K a) = C.τ a • C.τ ∘ C.e 1 := by ext; simp [Algebra.algebraMap_eq_smul_one]
  simpa [mulVec_smul, C.eq] using congrArg (fun z => (C.A *ᵥ z) i) this

theorem complex (i) : (InfinitePlace.mk (C.σ i)).IsComplex := InfinitePlace.isComplex_mk_iff.2 fun h => C.imag (C.base i ▸ h.comp _)

open scoped Classical in
theorem bij : Bijective fun i => InfinitePlace.mk (C.σ i) := by
  have inj : Injective fun i => InfinitePlace.mk (C.σ i) := fun i j h => C.inj <| (InfinitePlace.mk_eq_iff.1 h).resolve_right fun e => C.imag <| ComplexEmbedding.isReal_iff.2 <| by
    conv_rhs => rw [← C.base j, ← e]
    rw [← C.base i]; rfl
  have a : _ ≤ InfinitePlace.nrComplexPlaces K := @Fintype.card_le_of_injective J _ _ (_) (fun i => ⟨_, C.complex i⟩) fun _ _ h => inj (congrArg Subtype.val h)
  have b := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [← Module.finrank_mul_finrank ℚ k K, C.rank, C.e.finrank_eq, Module.finrank_pi] at b
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]; omega⟩

include C in
theorem card : Fintype.card J = Units.rank K + 1 := (Fintype.card_of_bijective C.bij).trans (Nat.sub_add_cancel Fintype.card_pos).symm

def nm (x : K) : ℂ := ∏ i, C.σ i x
theorem heckeNorm_mul (x y) : C.nm (x * y) = C.nm x * C.nm y := by simp [nm, Finset.prod_mul_distrib]

theorem abs_norm (x) : |(Algebra.norm ℚ x : ℝ)| = ‖C.nm x‖ ^ 2 := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← C.bij.prod_comp]
  simp [nm, InfinitePlace.mult, fun i => InfinitePlace.not_isReal_iff_isComplex.2 (C.complex i), Finset.prod_pow]

def poly : MvPolynomial J ℂ := .C C.A.det⁻¹ * (∏ i, ∑ j, .X j * .C (C.A⁻¹ j i)) ^ w
theorem eval_poly (u) : (C.poly w).eval u = C.A.det⁻¹ * (∏ i, (u ᵥ* C.A⁻¹) i) ^ w := by simp [poly, vecMul, dotProduct]

def ext : (K → ℂ) →ₗ[ℂ] (J → ℂ) → ℂ := ExtendByZero.linearMap ℂ (C.τ ∘ ·) ∘ₗ LinearMap.funLeft ℂ ℂ C.e.symm
theorem ext_at (f l) : C.ext f (C.τ ∘ C.e l) = f l := (C.τ.injective.comp_left.extend_apply (f ∘ C.e.symm) 0 _).trans (by simp)
theorem ext_off (f) {z} (h : ¬ ∃ l, C.τ ∘ C.e l = z) : C.ext f z = 0 := extend_apply' (f := (C.τ ∘ ·)) (f ∘ C.e.symm) 0 z (by rwa [C.e.surjective.exists])

def fr : (K → ℂ) →ₗ[ℂ] Frac J := ⟨⟨fun f z u => C.ext f z * (C.poly w).eval u, fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp [mul_assoc]⟩
theorem fr_apply (f z u) : C.fr w f z u = C.ext f z * (C.A.det⁻¹ * (∏ i, (u ᵥ* C.A⁻¹) i) ^ w) := congrArg (_ * ·) (C.eval_poly w u)
theorem fr_eq (f) : C.fr w f = frac C.τ (f ∘ C.e.symm) (C.poly w) 1 := by ext; rw [frac, _root_.map_one, mul_one]; rfl

def gaussianMetricMatrix (a : Kˣ) : Matrix J J ℂ := C.Aᵀ * diagonal (fun i => ((‖C.σ i a‖ ^ 2)⁻¹ : ℝ) : J → ℂ) * C.Aᵀᴴ

theorem herm_metric_eq_sum (a z y) : herm (C.gaussianMetricMatrix a) z y = ∑ i, ((‖C.σ i a‖ ^ 2)⁻¹ : ℝ) * (C.A *ᵥ z) i * star ((C.A *ᵥ y) i) := by
  rw [herm, gaussianMetricMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_vecMul, vecMul_transpose, vecMul_transpose]
  exact Fintype.sum_congr _ _ fun i => by rw [mulVec_diagonal, Pi.star_apply]; ring

open scoped ComplexOrder in
theorem isForm (a) : IsForm C.τ ⊥ (C.gaussianMetricMatrix a) := by
  have h : (C.gaussianMetricMatrix a).PosDef := (PosDef.diagonal fun i => Complex.zero_lt_real.2 (by simp)).mul_mul_conjTranspose_same
    (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact C.un)))
  refine ⟨h.posSemidef, fun z => ?_⟩
  rw [Submodule.bot_coe, Set.image_singleton, show C.τ ∘ (0 : J → k) = 0 by ext; simp, Submodule.span_zero_singleton, Submodule.mem_bot]
  exact ⟨fun e => by_contra fun n => (h.dotProduct_mulVec_pos (star_ne_zero.2 n)).ne' (by rwa [star_star]), fun e => by simp [e, herm]⟩

section
variable {g : Kˣ} {M : GL J ℂ} (h : ∀ l, M.1 *ᵥ C.τ ∘ C.e l = C.τ ∘ C.e (g * l))
include h

theorem diag : C.A * M = diagonal (C.σ · g) * C.A := ext_of_mulVec_single fun j => by
  rw [show Pi.single j 1 = C.τ ∘ C.e (C.e.symm (Pi.single j 1)) by ext; simp [Pi.single_apply], ← mulVec_mulVec, ← mulVec_mulVec, h, C.eq, C.eq]
  ext; simp [mulVec_diagonal]

theorem herm_met_mul_mulVec (a z y) : herm (C.gaussianMetricMatrix (g * a)) (M.1 *ᵥ z) (M.1 *ᵥ y) = herm (C.gaussianMetricMatrix a) z y := by
  simp only [herm_metric_eq_sum, mulVec_mulVec, C.diag h]
  refine Fintype.sum_congr _ _ fun i => ?_
  have : C.σ i g ≠ 0 := by simp
  have : starRingEnd ℂ (C.σ i g) ≠ 0 := by simp
  push_cast
  simp only [← mulVec_mulVec, mulVec_diagonal, ← Complex.mul_conj', Complex.star_def, _root_.map_mul]; field_simp

theorem push_fr {f : K → ℂ} (inv : ∀ l, f (g * l) = C.nm g ^ (w + 1) * f l) : ArtinSoluble.Z.K.push M (C.fr w f) = C.fr w f := by
  have dt := congrArg det (C.diag h)
  rw [det_mul, det_mul, mul_comm, C.un.mul_left_inj, det_diagonal] at dt
  have e := congrArg (C.A⁻¹ * · * C.A⁻¹) (C.diag h)
  beta_reduce at e
  rw [nonsing_inv_mul_cancel_left _ _ C.un, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ C.un] at e
  ext z u
  have : C.ext f z = C.nm g ^ (w + 1) * C.ext f (M⁻¹.1 *ᵥ z) := by
    obtain ⟨l, rfl⟩ | n := em (∃ l, C.τ ∘ C.e l = z)
    · rw [← g.mul_inv_cancel_left l, ext_at, inv, ← h, mulVec_mulVec, M.inv_mul, one_mulVec, ext_at]
    rw [C.ext_off f n, C.ext_off f fun ⟨l, e⟩ => n ⟨g * l, by rw [← h, e, mulVec_mulVec, M.mul_inv, one_mulVec]⟩, mul_zero]
  change M.1.det * C.fr w f _ _ = _
  rw [fr_apply, fr_apply, this, dt, vecMul_vecMul, e, ← vecMul_vecMul]
  simp only [vecMul_diagonal, Finset.prod_mul_distrib, nm]; ring
end

def IsAdmissibleInCoordinates (f : K → ℂ) : Prop := IsThetaAdmissible 1 (.range fun _ : J => (⊥ : Submodule k (J → k))) (f ∘ C.e.symm)

theorem gauss_lin {f g} (a : C.IsAdmissibleInCoordinates f) (b : C.IsAdmissibleInCoordinates g) (u : J → Kˣ) (x y : ℂ) :
    gauss (C.gaussianMetricMatrix ∘ u) (C.fr w (x • f + y • g)) = x * gauss (C.gaussianMetricMatrix ∘ u) (C.fr w f) + y * gauss (C.gaussianMetricMatrix ∘ u) (C.fr w g) := by
  have := C.bij.2.nonempty
  simp only [_root_.map_add, _root_.map_smul]
  simpa [fr_eq] using ArtinSoluble.L.Op.gauss_sum C.rank C.imag (H := C.gaussianMetricMatrix ∘ u) (fun i => C.isForm (u i)) (ϕ := ![f ∘ C.e.symm, g ∘ C.e.symm]) (Fin.forall_fin_two.2 ⟨a, b⟩) ![x, y] (fun _ => C.poly w) fun _ => 1

theorem summable (big : 3 ≤ w) {f : K → ℂ} (h : C.IsAdmissibleInCoordinates fun x => f x * C.nm x ^ w) : Summable fun x : Kˣ ⧸ GlobalUnits K => f x.out := by
  classical
  obtain ⟨B, b⟩ := (h.tame.finite_range one_ne_zero).isBounded.exists_norm_le
  obtain ⟨_, ⟨⟨s, rfl⟩, -⟩, su⟩ := h.tame.supp
  obtain ⟨c, ne, int⟩ := exists_integral_multiples ℤ ℚ (s.image C.e.symm)
  refine (ArtinSoluble.C.Zeta.MixedLevelCochains.summable le_rfl (by simp) (f := fun x => f x * C.nm x ^ w / C.nm x ^ w) (c := (c : K)) (B := B) (s := w / 2) (by simpa)
    (by linarith [show (3 : ℝ) ≤ w from mod_cast big]) (fun x n => ?_) fun x => ?_).congr fun x => mul_div_cancel_right₀ _ (by simp [nm, Finset.prod_eq_zero_iff])
  · obtain ⟨_, m⟩ := su (C.e x) (by rw [Function.comp_apply, C.e.symm_apply_apply]; exact (div_ne_zero_iff.1 n).1)
    simpa using AddSubgroup.closure_induction (p := fun y _ => IsIntegral ℤ (c * C.e.symm y)) (fun y m => by simpa using int _ (Finset.mem_image_of_mem _ m))
      (by simp [isIntegral_zero]) (fun _ _ _ _ a b => by simpa [mul_add] using a.add b) (fun _ _ a => by simpa using a.neg) m
  rw [C.abs_norm, ← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, norm_div, norm_pow]
  exact div_le_div_of_nonneg_right (b _ ⟨C.e x, by simp⟩) (by positivity)

theorem cube (hu : IsFund u) (o : Fin (r + 1) ≃ J) (big : 2 ≤ w) : ∃ s : ℤˣ, ∀ f : K → ℂ, (∀ g ∈ GlobalUnits K, ∀ x, f (g * x) = f x) → (C.IsAdmissibleInCoordinates fun x => f x * C.nm x ^ (w + 1)) →
    ∑ π : Equiv.Perm (Fin r), (π.sign : ℤ) * gauss (fun a => C.gaussianMetricMatrix (∏ j, u j ^ ArtinSoluble.C.Zeta.kuhn 0 π (o.symm a) j)) (C.fr w fun x => f x * C.nm x ^ (w + 1)) =
      (s : ℤ) * (Units.torsionOrder K * (w ! : ℂ) ^ (r + 1) * ∑' x : Kˣ ⧸ GlobalUnits K, f x.out) := by
  have nm (x) : ∏ i, C.σ (o i) x = C.nm x := o.prod_comp (C.σ · x)
  obtain ⟨l, s, hl, H⟩ := unfolds hu (fun i => C.σ (o i)) (C.bij.2.comp o.surjective) fun g m => by
    rw [nm]; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((C.abs_norm _).symm.trans (ArtinSoluble.C.Zeta.MixedLevelCochains.abs_norm_unit_eq_one m))
  obtain ⟨v, v2⟩ : ∃ v : Module.Basis (Fin (r + 1)) ℂ (J → ℂ), ∀ z i, v.repr z i = (C.A *ᵥ z) (o i) :=
    ⟨.ofEquivFun (C.A.toLinearEquiv' (C.A.invertibleOfIsUnitDet C.un) ≪≫ₗ .funCongrLeft ℂ ℂ o), fun _ _ => rfl⟩
  have v1 (i j) : v i j = C.A⁻¹ j (o i) := by
    have : C.A *ᵥ v i = Pi.single (o i) 1 := funext (o.surjective.forall.2 fun j => by simp [← v2, Pi.single_apply, Finsupp.single_apply, eq_comm])
    simpa [nonsing_inv_mul _ C.un] using congrArg (fun z => (C.A⁻¹ *ᵥ z) j) this
  have vd : ArtinSoluble.C.Zeta.EisensteinKronecker.basisDeterminant o v = C.A.det⁻¹ := by
    simp only [ArtinSoluble.C.Zeta.EisensteinKronecker.basisDeterminant, v1]; exact (det_submatrix_equiv_self o C.A⁻¹ᵀ).trans (by simp)
  refine ⟨s, fun f inv fair => ?_⟩
  rw [← H w f inv (C.summable _ (by omega) fair)]
  have := ArtinSoluble.C.Zeta.EisensteinKronecker.sum_gauss_eq o v (u := l) (H := fun m => C.gaussianMetricMatrix (∏ j, u j ^ m j)) (by simp only [herm_metric_eq_sum, hl, v2, ← o.sum_comp, implies_true])
    fun l t => C.ext (fun x => f x * C.nm x ^ (w + 1)) l * (∏ i, t i) ^ w
  rw [vd, Finset.mul_sum] at this
  refine ((Fintype.sum_congr _ _ fun π => ?_).trans this).trans (congrArg _ (funext fun h => ?_))
  · have := o.nonempty_congr.1 inferInstance
    rw [mul_left_comm, ← Kron.KroneckerKatzMeasure.gauss_smul _ C.A.det⁻¹]
    refine congrArg _ (congrArg (gauss _) (funext₂ fun l t => ?_))
    rw [fr_apply, ← o.prod_comp, mul_left_comm]; simp only [vecMul, dotProduct, v1, Pi.smul_apply, smul_eq_mul]
  have inj : Injective fun l => C.τ ∘ C.e l := C.τ.injective.comp_left.comp C.e.injective
  rw [← inj.tsum_eq (support_subset_iff'.2 fun l hl => by simp [C.ext_off _ hl])]
  refine tsum_congr fun x => ?_
  simp only [ext_at, v2, C.eq, ← nm, term, Finset.prod_mul_distrib, Finset.prod_pow, star_prod]
  push_cast; ring

end Coord
end ArtinAllFields.EF.MC.RankOneMainConjecture.HeckeSeriesUnfolding
