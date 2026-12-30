import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ExtensionOfPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.HolomorphicIntegrals
section
open MvPolynomial Filter Topology CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels (AbS evalAt)
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
def Osgood : Prop := ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (g : (Fin n → ℂ) → Fin n → ℂ), IsOpen U →
  DifferentiableOn ℂ g U → Set.InjOn g U → ∀ z ∈ U, LinearMap.det (fderiv ℂ g z : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) ≠ 0
abbrev pointCoordinates₂ {n : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B)
    (σ : B →ₐ[ℂ] ℂ) : Fin n → ℂ := fun i => σ (P (X i))
def LineReg : Prop := ∀ (n : ℕ) (B : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra ℂ B]
  (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (f : (B →ₐ[ℂ] ℂ) → ℂ) (η : MvPolynomial (Fin n) ℂ) (M : ℕ),
  Function.Injective P → P.toRingHom.Finite → η ≠ 0 →
  (∀ (U : Set (Fin n → ℂ)) (s : (Fin n → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U → (∀ a ∈ U, eval a η ≠ 0) →
    (∀ a ∈ U, pointCoordinates₂ P (s a) = a) → (∀ b, DifferentiableOn ℂ (fun a => s a b) U) → DifferentiableOn ℂ (fun a => f (s a)) U) →
  (∀ (i : Fin n) (c : Fin n → ℂ), ∃ C : ℝ, ∀ σ : B →ₐ[ℂ] ℂ, (∀ j, j ≠ i → pointCoordinates₂ P σ j = c j) → eval (pointCoordinates₂ P σ) η ≠ 0 →
    ‖f σ‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ i‖) ^ M) →
  ∃ b c : B, c ≠ 0 ∧ ∀ σ : B →ₐ[ℂ] ℂ, σ c ≠ 0 → f σ = σ b / σ c
def OdePathEscapeBound : Prop := ∀ (N g : ℕ) (A : (Fin N → ℂ) → (Fin g → ℂ) →L[ℂ] (Fin N → ℂ)) (K L μ : ℝ) (v : Fin g → ℂ)
  (x : ℝ → Fin N → ℂ), 0 < K → 0 < μ → 0 ≤ L → (∀ z, ‖z‖ ≤ 1 → ‖A z‖ ≤ K) → (∀ z, ‖z‖ ≤ 1 → ‖A z - A 0‖ ≤ L * ‖z‖) →
  (∀ w, μ * ‖w‖ ≤ ‖A 0 w‖) → x 0 = 0 →
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ ≤ 1 → HasDerivWithinAt x (A (x t) v) (Set.Icc 0 1) t) →
  ContinuousOn x (Set.Icc 0 1) → x 1 = 0 → v ≠ 0 → min (1 / K) (μ / (2 * L * K + 1)) ≤ ‖v‖
def HodgeBoundVector : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (g : ℕ) (X : AbS T g)
  (d : X.Lie) (bs : Module.Basis (Fin g) T d.V), ∃ (c₀ : T) (S : Finset T) (N : ℕ) (C : ℝ), c₀ ∈ nonZeroDivisors T ∧
  ∀ (σ : T →ₐ[ℂ] ℂ) (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie) (b' : Fin g → d'.V) Λ e ℓ,
    UnitaryShimuraModels.AbS.IsBC σ.toRingHom X Y gA →
    (∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ.toRingHom).toAlgebra
      (d'.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ b' j)).1 ≫ gA =
      (d.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ bs j)).1) →
    UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e → UnitaryShimuraModels.IsLieDifferentialOfUniformization d' Λ e ℓ → (∀ j, ℓ (b' j) = Pi.single j 1) →
    ∀ v ∈ Λ, v ≠ 0 → ‖σ c₀‖ ≤ C * (1 + ∑ s ∈ S, ‖σ s‖) ^ N * ‖v‖
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification
open Classical in
def evZ {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
    (u : Unif F f ω a) (j : u.J) (U : Y.Opens) (t : Γ(Y, U)) (Z : Frame₃ F) : ℂ :=
  if h : ⊤ ≤ u.π j Z ⁻¹ᵁ U then evalAt _ _ h t else 0
def PiHol : Prop := ForAllUniformisations fun F _ _ _ _ Y _ ω a u => ∀ (j : u.J) (i : ω.I) (ζ₀ : PlacewiseMatrixTwo F), InDom ζ₀ →
  ⊤ ≤ u.π j (standardFrame₂ ζ₀) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i) → ∃ U : Set (PlacewiseMatrixTwo F), IsOpen U ∧ ζ₀ ∈ U ∧
    (∀ ζ ∈ U, InDom ζ ∧ ⊤ ≤ u.π j (standardFrame₂ ζ) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) ∧
    DifferentiableOn ℂ (fun ζ => u.φ i j (standardFrame₂ ζ)) U ∧
    ∀ t : Γ(Y, a ⁻¹ᵁ ω.U i), DifferentiableOn ℂ (fun ζ => evZ u j _ t (standardFrame₂ ζ)) U
end UniformisedCompactification
end
end
section
open MvPolynomial Filter Topology
noncomputable section
namespace UniformisedCompactification
def LineReg2 : Prop := ∀ (n : ℕ) (B : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra ℂ B]
  (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (f : (B →ₐ[ℂ] ℂ) → ℂ) (η : MvPolynomial (Fin n) ℂ) (M M' : ℕ),
  Function.Injective P → P.toRingHom.Finite → η ≠ 0 →
  (∀ (U : Set (Fin n → ℂ)) (s : (Fin n → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U → (∀ a ∈ U, eval a η ≠ 0) →
    (∀ a ∈ U, pointCoordinates₂ P (s a) = a) → (∀ b, DifferentiableOn ℂ (fun a => s a b) U) → DifferentiableOn ℂ (fun a => f (s a)) U) →
  (∀ (i : Fin n) (c : Fin n → ℂ), ∃ C : ℝ, ∀ σ : B →ₐ[ℂ] ℂ, (∀ j, j ≠ i → pointCoordinates₂ P σ j = c j) → eval (pointCoordinates₂ P σ) η ≠ 0 →
    ‖f σ‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ i‖) ^ M') →
  ∃ b c : B, c ≠ 0 ∧ ∀ σ : B →ₐ[ℂ] ℂ, σ c ≠ 0 → f σ = σ b / σ c
end UniformisedCompactification
end
end
section
open Filter Topology Set MvPolynomial
namespace UniformisedCompactification.RootInterpolation

theorem line_poly (D : ℕ) (m : ℕ) : ∀ (c : MvPolynomial (Fin m) ℂ) (p : (Fin m → ℂ) → ℂ),
    c ≠ 0 → DifferentiableOn ℂ p {a | eval a c ≠ 0} →
    (∀ (i : Fin m) (a : Fin m → ℂ), ∃ C : ℝ, ∀ z : ℂ, eval (Function.update a i z) c ≠ 0 →
      ‖p (Function.update a i z)‖ ≤ C * (1 + ‖z‖) ^ D) →
    ∃ q : MvPolynomial (Fin m) ℂ, ∀ a, eval a c ≠ 0 → p a = eval a q := by
  classical
  induction m with
  | zero =>
    intro c p _ _ _
    exact ⟨MvPolynomial.C (p 0), fun a _ => by rw [Subsingleton.elim a 0]; simp⟩
  | succ m ih =>
    intro c p hc hp hb
    set F := finSuccEquiv ℂ m c with hF
    have hF0 : F ≠ 0 := by simpa [hF] using hc
    have hev : ∀ (z : ℂ) (a : Fin m → ℂ), eval (Fin.cons z a : Fin (m + 1) → ℂ) c
        = (F.map (eval a)).eval z := fun z a => eval_eq_eval_mv_eval' a z c
    have hev' : ∀ (z : ℂ) (a : Fin m → ℂ), eval (Fin.cons z a : Fin (m + 1) → ℂ) c
        = eval a (F.eval (MvPolynomial.C z)) := fun z a => by
      rw [hev, Polynomial.eval_map, ← Polynomial.eval₂_at_apply]; simp
    have hinf : {z : ℂ | F.eval (MvPolynomial.C z) ≠ 0}.Infinite := by
      have : {z : ℂ | F.eval (MvPolynomial.C z) = 0}.Finite :=
        (Polynomial.finite_setOfPred_isRoot hF0).preimage
          (f := (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ)) (C_injective _ _).injOn
      exact this.infinite_compl
    obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq (D + 1)
    have hdc : ∀ z : ℂ, Differentiable ℂ fun a : Fin m → ℂ => (Fin.cons z a : Fin (m + 1) → ℂ) :=
      fun z => differentiable_pi.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.cons_succ]; fun_prop
    have hdc' : ∀ a : Fin m → ℂ, Differentiable ℂ fun z : ℂ => (Fin.cons z a : Fin (m + 1) → ℂ) :=
      fun a => differentiable_pi.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
    have hq : ∀ z : ℂ, ∃ q : MvPolynomial (Fin m) ℂ, z ∈ s → ∀ a,
        eval a (F.eval (MvPolynomial.C z)) ≠ 0 → p (Fin.cons z a) = eval a q := fun z => by
      by_cases hz : z ∈ s
      · obtain ⟨q, hq⟩ := ih (F.eval (MvPolynomial.C z)) (fun a => p (Fin.cons z a)) (hs hz)
          (hp.comp (hdc z).differentiableOn fun a ha => by simpa [hev'] using ha)
          (fun j a => by
            obtain ⟨C, hC⟩ := hb j.succ (Fin.cons z a)
            refine ⟨C, fun w hw => ?_⟩
            have h1 := hC w (by rw [← Fin.cons_update, hev']; exact hw)
            rwa [← Fin.cons_update] at h1)
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose q hq using hq
    refine ⟨∑ z ∈ s, rename Fin.succ (q z) * Polynomial.aeval (X 0) (Lagrange.basis s id z), ?_⟩
    refine UnitarySimilitudeShimura.ExtensionOfPoints.eq_of_dense c (rename Fin.succ (∏ z ∈ s, F.eval (MvPolynomial.C z))) ?_ _ _
      hp.continuousOn (UnitarySimilitudeShimura.ExtensionOfPoints.diff_eval _).continuous ?_
    · rw [Ne, rename_eq_zero_iff_of_injective _ (Fin.succ_injective m), Finset.prod_eq_zero_iff]
      rintro ⟨z, hz, h⟩
      exact hs hz h
    intro b hb1 hb2
    obtain ⟨w, a, rfl⟩ : ∃ w a, b = Fin.cons w a := ⟨b 0, Fin.tail b, by simp⟩
    have hcs : (Fin.cons w a : Fin (m + 1) → ℂ) ∘ Fin.succ = a := by ext; simp
    rw [eval_rename, hcs, map_prod, Finset.prod_ne_zero_iff] at hb2
    obtain ⟨z0, hz0⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    have hG : F.map (eval a) ≠ 0 := fun h => hb2 z0 hz0 (by rw [← hev', hev, h]; simp)
    obtain ⟨C0, hC0⟩ := hb 0 (Fin.cons 0 a)
    obtain ⟨P, hP, hPe⟩ := UnitarySimilitudeShimura.ExtensionOfPoints.punct_poly D C0 _ (Polynomial.finite_setOfPred_isRoot hG)
      (fun z => p (Fin.cons z a))
      (hp.comp (hdc' a).differentiableOn fun z hz => by simpa [hev] using hz)
      (fun z hz => by
        have h1 := hC0 z (by rw [Fin.update_cons_zero, hev]; simpa using hz)
        rwa [Fin.update_cons_zero] at h1)
    rw [hPe w (by simpa [hev] using hb1)]
    have hI := Lagrange.eq_interpolate (s := s) (v := id) (f := P) (Set.injOn_id _)
      (Polynomial.degree_le_natDegree.trans_lt (by rw [hcard]; exact_mod_cast Nat.lt_succ_of_le hP))
    rw [hI, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h1 : eval (Fin.cons z a : Fin (m + 1) → ℂ) c ≠ 0 := by rw [hev']; exact hb2 z hz
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, eval_rename, hcs, ← hq z hz a (hb2 z hz),
      id, ← hPe z (by simpa [hev] using h1)]
    congr 1
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply]
    simp

end UniformisedCompactification.RootInterpolation
end
section
open Filter Topology Set MvPolynomial
namespace UniformisedCompactification.RootInterpolation

theorem norm_update_le {m : ℕ} (a : Fin m → ℂ) (i : Fin m) (z : ℂ) :
    ‖Function.update a i z‖ ≤ ‖a‖ + ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  by_cases h : k = i
  · subst h; rw [Function.update_self]; linarith [norm_nonneg a]
  · rw [Function.update_of_ne h]; linarith [norm_le_pi_norm a k, norm_nonneg z]

section
variable {m : ℕ} (P : Polynomial (MvPolynomial (Fin m) ℂ)) (hP : P.Monic)
  (c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0)
  (hsep : ∀ a, eval a c ≠ 0 → ∀ t, (P.map (eval a)).eval t = 0 →
    (P.map (eval a)).derivative.eval t ≠ 0)
  (F : (Fin m → ℂ) → ℂ → ℂ) (D : ℕ)
  (hF : ∀ (i : Fin m) (a : Fin m → ℂ), ∃ C : ℝ, ∀ z t, eval (Function.update a i z) c ≠ 0 →
    (P.map (eval (Function.update a i z))).eval t = 0 → ‖F (Function.update a i z) t‖ ≤ C * (1 + ‖z‖) ^ D)
  (hol : ∀ (U : Set (Fin m → ℂ)) (τ : (Fin m → ℂ) → ℂ), IsOpen U → (∀ a ∈ U, eval a c ≠ 0) →
    (∀ a ∈ U, (P.map (eval a)).eval (τ a) = 0) → DifferentiableOn ℂ τ U →
    DifferentiableOn ℂ (fun a => F a (τ a)) U)
include hP hsep hol hc hF

theorem sum_poly' (j : ℕ) : ∃ Q : MvPolynomial (Fin m) ℂ, ∀ a, eval a c ≠ 0 →
    ∑ t ∈ (P.map (eval a)).roots.toFinset, F a t * t ^ j = eval a Q := by
  classical
  let ι := {u : (Fin m → ℂ) × ℂ // (P.map (eval u.1)).eval u.2 = 0}
  obtain ⟨C', D', h0, hr⟩ := UnitarySimilitudeShimura.ExtensionOfPoints.HasPolynomialGrowth₄.root (fun u : ι => u.1.1) P hP (fun u => u.1.2) fun u => u.2
  refine line_poly (D + D' * j) m c _ hc (UnitarySimilitudeShimura.ExtensionOfPoints.diff_sum P hP c hsep F hol j) fun i a => ?_
  obtain ⟨C, hC⟩ := hF i a
  set K := |C| * (C' * (1 + ‖a‖) ^ D') ^ j with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨P.natDegree * K, fun z hz => ?_⟩
  set x := Function.update a i z with hxd
  have hx : 1 + ‖x‖ ≤ (1 + ‖a‖) * (1 + ‖z‖) := by
    nlinarith [norm_update_le a i z, norm_nonneg a, norm_nonneg z]
  have hne := (hP.map (eval x)).ne_zero
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * (1 + ‖z‖) ^ (D + D' * j))
    fun t ht => ?_).trans ?_)
  · have ht' : (P.map (eval x)).eval t = 0 := by simpa [hne] using ht
    have h1 : ‖F x t‖ ≤ |C| * (1 + ‖z‖) ^ D :=
      (hC z t hz ht').trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : ‖t‖ ≤ C' * (1 + ‖x‖) ^ D' := hr ⟨(x, t), ht'⟩
    have h3 : ‖t‖ ^ j ≤ (C' * (1 + ‖a‖) ^ D') ^ j * (1 + ‖z‖) ^ (D' * j) := by
      rw [pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (h2.trans ?_) j
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx D') h0
    rw [norm_mul, norm_pow]
    calc ‖F x t‖ * ‖t‖ ^ j ≤ (|C| * (1 + ‖z‖) ^ D) * ((C' * (1 + ‖a‖) ^ D') ^ j * (1 + ‖z‖) ^ (D' * j)) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = K * (1 + ‖z‖) ^ (D + D' * j) := by rw [hK, pow_add]; ring
  · rw [nsmul_eq_mul, ← mul_assoc]
    have hcard : ((P.map (eval x)).roots.toFinset.card : ℝ) ≤ P.natDegree := by
      have := (Multiset.toFinset_card_le (P.map (eval x)).roots).trans (Polynomial.card_roots' _)
      rw [hP.natDegree_map] at this; exact_mod_cast this
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hK0) (by positivity)

theorem interp' : ∃ G : Polynomial (MvPolynomial (Fin m) ℂ), ∀ a, eval a c ≠ 0 → ∀ u,
    (P.map (eval a)).eval u = 0 →
    (G.map (eval a)).eval u = F a u * (P.map (eval a)).derivative.eval u := by
  classical
  choose Q hQ using sum_poly' P hP c hc hsep F D hF hol
  set n := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range n, ∑ k ∈ Finset.range i,
    Polynomial.C (P.coeff i * Q (i - 1 - k)) * Polynomial.X ^ k, fun a ha u hu => ?_⟩
  set p := P.map (eval a) with hp
  have hpn : p ≠ 0 := (hP.map _).ne_zero
  have hpe : ∀ t, p.eval t = ∑ i ∈ Finset.range n, p.coeff i * t ^ i := fun t => by
    rw [Polynomial.eval_eq_sum_range, hp, hP.natDegree_map]
  set Δ : ℂ → ℂ := fun t => ∑ i ∈ Finset.range n, p.coeff i *
    ∑ k ∈ Finset.range i, u ^ k * t ^ (i - 1 - k) with hΔ
  have h1 : ∀ t, Δ t * (u - t) = p.eval u - p.eval t := fun t => by
    rw [hpe, hpe, hΔ, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  have h2 : Δ u = p.derivative.eval u := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) n
      (by rw [hp, hP.natDegree_map]; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [geom_sum₂_self, mul_assoc]
  have h3 : ∑ t ∈ p.roots.toFinset, F a t * Δ t = F a u * Δ u := by
    refine Finset.sum_eq_single_of_mem u (by simpa [hpn] using hu) fun t ht htu => ?_
    have ht' : p.eval t = 0 := by simpa [hpn] using ht
    have := h1 t
    rw [hu, ht', sub_zero, mul_eq_zero, sub_eq_zero] at this
    rw [this.resolve_right (Ne.symm htu), mul_zero]
  rw [← h2, ← h3]
  simp only [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, ← hQ _ a ha, hΔ, Finset.mul_sum,
    Finset.sum_mul, ← hp]
  rw [Finset.sum_comm (s := p.roots.toFinset)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := p.roots.toFinset)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  rw [hp, Polynomial.coeff_map]; ring
end
end UniformisedCompactification.RootInterpolation
end
section
open Filter Topology Set MvPolynomial
open UnitarySimilitudeShimura.ExtensionOfPoints (pt pt_eval pt_aeval exists_pt differentiableOn_eval_map_eval)
namespace UniformisedCompactification.RootInterpolation
section
variable {m : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] [Algebra (MvPolynomial (Fin m) ℂ) B]
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) B] [IsDomain B] [FaithfulSMul (MvPolynomial (Fin m) ℂ) B]
  [Algebra.IsIntegral (MvPolynomial (Fin m) ℂ) B]

theorem key_interp' (θ : B) (d c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0)
    (hdc : ∀ a, eval a c ≠ 0 → eval a d ≠ 0)
    (hd : ∀ b, ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), algebraMap _ B d * b = Polynomial.aeval θ Q)
    (hδ : ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 →
      y (Polynomial.aeval θ (minpoly (MvPolynomial (Fin m) ℂ) θ).derivative) ≠ 0)
    (f : (B →ₐ[ℂ] ℂ) → ℂ) (D : ℕ)
    (hb : ∀ (i : Fin m) (a : Fin m → ℂ), ∃ C : ℝ, ∀ (y : B →ₐ[ℂ] ℂ) (z : ℂ),
      pt m y = Function.update a i z → eval (pt m y) c ≠ 0 → ‖f y‖ ≤ C * (1 + ‖z‖) ^ D)
    (hol : ∀ (U : Set (Fin m → ℂ)) (s : (Fin m → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U → (∀ a ∈ U, eval a c ≠ 0) →
      (∀ a ∈ U, pt m (s a) = a) → (∀ b, DifferentiableOn ℂ (fun a => s a b) U) →
      DifferentiableOn ℂ (fun a => f (s a)) U) :
    ∃ G : B, ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 →
      y G = f y * y (Polynomial.aeval θ (minpoly (MvPolynomial (Fin m) ℂ) θ).derivative) := by
  classical
  set P := minpoly (MvPolynomial (Fin m) ℂ) θ with hP
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
  choose Q hQ using hd
  have hval : ∀ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 → ∀ b,
      y b = ((Q b).map (eval (pt m y))).eval (y θ) / eval (pt m y) d := fun y hy b => by
    rw [← pt_aeval, ← hQ, map_mul, pt_eval, mul_div_cancel_left₀ _ (hdc _ hy)]
  by_cases hne : IsEmpty (B →ₐ[ℂ] ℂ)
  · exact ⟨0, fun y => hne.elim y⟩
  obtain ⟨y0⟩ := not_isEmpty_iff.1 hne
  have : ∀ a t, ∃ y : B →ₐ[ℂ] ℂ, (P.map (eval a)).eval t = 0 → pt m y = a ∧ y θ = t := fun a t => by
    by_cases h : (P.map (eval a)).eval t = 0
    · obtain ⟨y, hy⟩ := exists_pt θ a t h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨y0, fun h' => absurd h' h⟩
  choose Y hY using this
  obtain ⟨G, hG⟩ := interp' P hPm c hc (fun a ha t ht => by
      have := hδ (Y a t) (by rwa [(hY a t ht).1])
      rwa [pt_aeval, (hY a t ht).1, (hY a t ht).2, ← Polynomial.derivative_map] at this)
    (fun a t => f (Y a t)) D (fun i a => by
      obtain ⟨C, hC⟩ := hb i a
      exact ⟨C, fun z t hz ht => hC (Y _ t) z (hY _ t ht).1 (by rw [(hY _ t ht).1]; exact hz)⟩)
    (fun U τ hU h1 h2 h3 => hol U (fun a => Y a (τ a)) hU h1 (fun a ha => (hY a _ (h2 a ha)).1)
      fun b => by
        refine ((differentiableOn_eval_map_eval (Q b) h3).mul ((UnitarySimilitudeShimura.ExtensionOfPoints.diff_eval d).differentiableOn.inv
          fun a ha => hdc a (h1 a ha))).congr fun a ha => ?_
        have h4 := hY a _ (h2 a ha)
        rw [hval _ (by rw [h4.1]; exact h1 a ha), h4.1, h4.2]; rfl)
  refine ⟨Polynomial.aeval θ G, fun y hy => ?_⟩
  have hr : (P.map (eval (pt m y))).eval (y θ) = 0 := by
    rw [← pt_aeval, hP, minpoly.aeval, map_zero]
  have h4 := hY _ _ hr
  have h5 : Y (pt m y) (y θ) = y := AlgHom.ext fun b => by
    rw [hval _ (by rwa [h4.1]), h4.1, h4.2, ← hval y hy]
  rw [pt_aeval, hG _ hy _ hr, h5, pt_aeval, Polynomial.derivative_map]
end
end UniformisedCompactification.RootInterpolation
end
section
open Filter Topology Set MvPolynomial
open UnitarySimilitudeShimura.ExtensionOfPoints (pt pt_eval)
namespace UniformisedCompactification

theorem lineReg2 : LineReg2 := by
  intro n B _ _ _ _ P f η M M' hinj hfin hη hhol hgr
  let : Algebra (MvPolynomial (Fin n) ℂ) B := P.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun z => (P.commutes z).symm
  have : FaithfulSMul (MvPolynomial (Fin n) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite (MvPolynomial (Fin n) ℂ) B := hfin
  have hcrd : ∀ σ : B →ₐ[ℂ] ℂ, pointCoordinates₂ P σ = pt n σ := fun σ => rfl
  obtain ⟨θ, d, hd0, hd⟩ := UnitarySimilitudeShimura.ExtensionOfPoints.prim (MvPolynomial (Fin n) ℂ) B
  have hδ0 := UnitarySimilitudeShimura.ExtensionOfPoints.deriv_minpoly_ne (A := MvPolynomial (Fin n) ℂ) (Algebra.IsIntegral.isIntegral θ)
  obtain ⟨e, h, he, hh⟩ := UnitarySimilitudeShimura.ExtensionOfPoints.exists_mul_eq (A := MvPolynomial (Fin n) ℂ) hδ0
  set δ := Polynomial.aeval θ (minpoly (MvPolynomial (Fin n) ℂ) θ).derivative with hδd
  set c := d * e * η with hcd
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hd0 he) hη
  have hev : ∀ a, eval a c ≠ 0 → eval a d ≠ 0 ∧ eval a e ≠ 0 ∧ eval a η ≠ 0 := fun a ha => by
    simp only [hcd, map_mul, ne_eq, mul_eq_zero, not_or] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2⟩
  have hδ : ∀ y : B →ₐ[ℂ] ℂ, eval (pt n y) c ≠ 0 → y δ ≠ 0 := fun y hy h0 =>
    (hev _ hy).2.1 (by rw [← pt_eval y e, ← hh, map_mul, h0, mul_zero])
  obtain ⟨G, hG⟩ := RootInterpolation.key_interp' θ d c hc (fun a ha => (hev a ha).1) hd hδ
    (fun σ => f σ * eval (pt n σ) η ^ M) M'
    (fun i a => by
      obtain ⟨C, hC⟩ := hgr i a
      refine ⟨C, fun y z hy hyc => ?_⟩
      have h1 := hC y (fun j hj => by rw [hcrd, hy, Function.update_of_ne hj])
        (by rw [hcrd]; exact (hev _ hyc).2.2)
      rw [hcrd] at h1
      rw [show pt n y i = z by rw [hy, Function.update_self]] at h1
      rw [norm_mul, norm_pow]
      exact h1)
    (fun U s hU h1 h2 h3 => by
      refine ((hhol U s hU (fun a ha => (hev a (h1 a ha)).2.2) h2 h3).mul
        ((UnitarySimilitudeShimura.ExtensionOfPoints.diff_eval η).differentiableOn.pow M)).congr fun a ha => ?_
      show f (s a) * eval (pt n (s a)) η ^ M = _
      rw [h2 a ha]; rfl)
  have hA : ∀ r : MvPolynomial (Fin n) ℂ, r ≠ 0 → algebraMap (MvPolynomial (Fin n) ℂ) B r ≠ 0 :=
    fun r hr h0 => hr ((FaithfulSMul.algebraMap_eq_zero_iff _ B).1 h0)
  refine ⟨G * algebraMap (MvPolynomial (Fin n) ℂ) B (d * e * η),
    δ * algebraMap (MvPolynomial (Fin n) ℂ) B (d * e * η ^ (M + 1)),
    mul_ne_zero hδ0 (hA _ (mul_ne_zero (mul_ne_zero hd0 he) (pow_ne_zero _ hη))), fun σ hσ => ?_⟩
  have hσc : eval (pt n σ) c ≠ 0 := by
    rw [map_mul, pt_eval] at hσ
    have := right_ne_zero_of_mul hσ
    simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff', not_and] at this
    simp only [hcd, map_mul, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨this.1.1, this.1.2⟩, fun h0 => this.2 h0 (Nat.succ_ne_zero M)⟩
  refine eq_div_of_mul_eq hσ ?_
  rw [map_mul σ δ, map_mul σ G, hG σ hσc, pt_eval, pt_eval]
  simp only [map_mul, map_pow]
  ring

end UniformisedCompactification
end
section
open CategoryTheory AlgebraicGeometry Filter Topology NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification
namespace AlgebraicBranchLifting
def HolomorphicBranchSections : Prop := ∀ (e D : ℕ) (T : Type) [CommRing T] [Algebra ℂ T]
  (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T) (η : MvPolynomial (Fin (e + 1)) ℂ) (hη : IsUnit (P η)),
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Finite →
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Etale →
  (∀ c : Fin (e + 1) → ℂ, {χ : T →ₐ[ℂ] ℂ | ∀ i, χ (P (MvPolynomial.X i)) = c i}.ncard ≤ D) →
  ∀ (c : Fin (e + 1) → ℂ) (ε : ℝ), 0 < ε →
  (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → MvPolynomial.eval (c + Pi.single 0 s) η ≠ 0) →
  ∃ (B : Type) (_ : Finite B) (s : B → ℂ → (T →ₐ[ℂ] ℂ)) (σ : B → B), Nat.card B ≤ D ∧
    (∀ b (t : T), DifferentiableOn ℂ (fun v => s b v t) {v | 0 < v.im}) ∧
    (∀ b (v : ℂ), 0 < v.im → ∀ i, s b v (P (MvPolynomial.X i)) =
      (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (e + 1) → ℂ) i) ∧
    (∀ b b' (v : ℂ), 0 < v.im → s b v = s b' v → b = b') ∧
    (∀ b (v : ℂ), 0 < v.im → s b (v + 1) = s (σ b) v) ∧
    ∀ (χ : T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
      (∀ i, χ (P (MvPolynomial.X i)) = (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (e + 1) → ℂ) i) →
      ∃ b, χ = s b v
def HolomorphicCurveLift : Prop := ForAllUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (T : Type) [CommRing T] [Algebra ℂ T] (y : Sp T ⟶ Y)
  (s : ℂ → (T →ₐ[ℂ] ℂ)), y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) →
  (∀ t : T, DifferentiableOn ℂ (fun v => s v t) {v | 0 < v.im}) →
  ∃ (j : u.J) (Z : ℂ → Frame₃ F), DifferentiableOn ℂ Z {v | 0 < v.im} ∧
    ∀ v : ℂ, 0 < v.im → IsNeg (Z v) ∧ u.π j (Z v) = specMapOfRingHom₂ (s v).toRingHom ≫ y
def LiftsDifferByDeck : Prop := ForAllUniformisations fun F _ _ _ _ _ _ _ _ u => ∀ (j : u.J) (Z Z' : ℂ → Frame₃ F),
  ContinuousOn Z {v | 0 < v.im} → ContinuousOn Z' {v | 0 < v.im} →
  (∀ v : ℂ, 0 < v.im → IsNeg (Z v) ∧ IsNeg (Z' v) ∧ u.π j (Z v) = u.π j (Z' v)) →
  ∃ γ ∈ u.Γ j, ∀ v : ℂ, 0 < v.im → ∃ h, detProd h ≠ 0 ∧ Z' v = changeFrame₃ (actF γ.val (Z v)) h
theorem iter_shift {B T : Type} [CommRing T] [Algebra ℂ T] {s : B → ℂ → (T →ₐ[ℂ] ℂ)} {σ : B → B}
    (hσ : ∀ b (v : ℂ), 0 < v.im → s b (v + 1) = s (σ b) v) (n : ℕ) :
    ∀ b (v : ℂ), 0 < v.im → s b (v + n) = s (σ^[n] b) v := by
  induction n with
  | zero => intro b v _; simp
  | succ n ih =>
    intro b v hv
    have h1 : (0 : ℝ) < (v + n).im := by simpa using hv
    rw [Function.iterate_succ_apply, ← ih (σ b) v hv, ← hσ b (v + n) h1]
    congr 1; push_cast; ring
theorem periodic {B T : Type} [Finite B] [CommRing T] [Algebra ℂ T] {s : B → ℂ → (T →ₐ[ℂ] ℂ)} {σ : B → B} {D : ℕ}
    (hB : Nat.card B ≤ D) (hinj : ∀ b b' (v : ℂ), 0 < v.im → s b v = s b' v → b = b')
    (hσ : ∀ b (v : ℂ), 0 < v.im → s b (v + 1) = s (σ b) v) :
    ∀ b (v : ℂ), 0 < v.im → s b (v + (D.factorial : ℝ)) = s b v := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have hσi : Function.Injective σ := by
    intro b b' h
    apply hinj b b' (Complex.I + 1) (by simp)
    rw [hσ b Complex.I (by simp), hσ b' Complex.I (by simp), h]
  let p : Equiv.Perm B := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσi)
  have hpow : p ^ D.factorial = 1 := by
    have h1 : p ^ Fintype.card (Equiv.Perm B) = 1 := pow_card_eq_one
    rw [Fintype.card_perm] at h1
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (show Fintype.card B ≤ D by rwa [← Nat.card_eq_fintype_card])
    rw [hk, pow_mul, h1, one_pow]
  intro b v hv
  have hc : ((D.factorial : ℝ) : ℂ) = ((D.factorial : ℕ) : ℂ) := Complex.ofReal_natCast _
  rw [hc, iter_shift hσ D.factorial b v hv]
  have h3 : (⇑p)^[D.factorial] = ⇑(p ^ D.factorial) := Equiv.Perm.iterate_eq_pow p _
  have h4 : (⇑p : B → B) = σ := rfl
  rw [h4] at h3
  rw [h3, hpow]
  rfl
theorem branchLiftsWithMonodromy_of_lifts (hs : HolomorphicBranchSections) (hl : HolomorphicCurveLift) (hd : LiftsDifferByDeck) : BranchLiftsWithMonodromy := by
  unfold BranchLiftsWithMonodromy ForAllUniformisations
  intro F _ _ _ X Y _ f _ ω a _ u e D T _ _ P η hη y hy hfin het hD c ε hε hc
  obtain ⟨B, hB, s, σ, hcard, hhol, -, hinj, hσ, hcov⟩ := hs e D T P η hη hfin het hD c ε hε hc
  have hper := periodic hcard hinj hσ
  have hL := fun b => hl F X Y f ω a u T y (s b) hy (hhol b)
  choose j Z hZ using hL
  have hdk : ∀ b, ∃ γ ∈ u.Γ (j b), ∀ v : ℂ, 0 < v.im →
      ∃ h, detProd h ≠ 0 ∧ Z b (v + (D.factorial : ℝ)) = changeFrame₃ (actF γ.val (Z b v)) h := by
    intro b
    have hsh : ContinuousOn (fun v : ℂ => v + ((D.factorial : ℝ) : ℂ)) {v | 0 < v.im} :=
      (continuous_id.add continuous_const).continuousOn
    apply hd F X Y f ω a u (j b) (Z b) (fun v => Z b (v + (D.factorial : ℝ))) (hZ b).1.continuousOn
    · refine (hZ b).1.continuousOn.comp hsh ?_
      intro v hv
      simpa using hv
    · intro v hv
      have hv' : 0 < (v + ((D.factorial : ℝ) : ℂ)).im := by simpa using hv
      refine ⟨((hZ b).2 v hv).1, ((hZ b).2 _ hv').1, ?_⟩
      rw [((hZ b).2 v hv).2, ((hZ b).2 _ hv').2, hper b v hv]
  choose γ hγ hγZ using hdk
  refine ⟨B, hB, j, Z, γ, fun b => ⟨(hZ b).1, hγ b, fun v hv => ⟨((hZ b).2 v hv).1, hγZ b v hv⟩⟩, ?_⟩
  intro χ v hv hχ
  obtain ⟨b, rfl⟩ := hcov χ v hv hχ
  exact ⟨b, ((hZ b).2 v hv).2⟩
end AlgebraicBranchLifting
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology NumberField
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification
namespace AlgebraicBranchLifting
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem actF_mul (g g' : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) : actF (g * g') Z = actF g (actF g' Z) := by
  funext w
  simp only [actF]
  rw [Matrix.map_mul, Matrix.mul_assoc]
theorem actF_one (Z : Frame₃ F) : actF 1 Z = Z := by
  funext w
  simp only [actF]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem actF_changeFrame (g : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) : actF g (changeFrame₃ Z h) = changeFrame₃ (actF g Z) h := by
  funext w
  simp only [actF, changeFrame₃, Matrix.mul_assoc]
theorem changeFrame_changeFrame (Z : Frame₃ F) (h h' : PlacewiseMatrixTwo F) : changeFrame₃ (changeFrame₃ Z h) h' = changeFrame₃ Z (h * h') := by
  funext w
  simp only [changeFrame₃, Pi.mul_apply, Matrix.mul_assoc]
theorem det_ne {k : PlacewiseMatrixTwo F} (hk : detProd k ≠ 0) (w : InfinitePlace F) : (k w).det ≠ 0 :=
  Finset.prod_ne_zero_iff.mp hk w (Finset.mem_univ w)
theorem changeFrame_changeFrame_inv {k : PlacewiseMatrixTwo F} (hk : detProd k ≠ 0) (A : Frame₃ F) : changeFrame₃ (changeFrame₃ A k) k⁻¹ = A := by
  funext w
  simp only [changeFrame₃, Pi.inv_apply]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne hk w)), Matrix.mul_one]
theorem changeFrame_inv_changeFrame {k : PlacewiseMatrixTwo F} (hk : detProd k ≠ 0) (A : Frame₃ F) : changeFrame₃ (changeFrame₃ A k⁻¹) k = A := by
  funext w
  simp only [changeFrame₃, Pi.inv_apply]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne hk w)), Matrix.mul_one]
theorem actF_inv_actF₃ (γ : GL RankFourIndex F) (Z : Frame₃ F) : actF (γ⁻¹).val (actF γ.val Z) = Z := by
  rw [← actF_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, actF_one]
theorem cont_act (M : Matrix RankFourIndex RankFourIndex F) (k : PlacewiseMatrixTwo F) : Continuous fun Z : Frame₃ F => changeFrame₃ (actF M Z) k :=
  continuous_pi fun w => (continuous_const.matrix_mul (continuous_apply w)).matrix_mul continuous_const
abbrev RelAt (Z Z' : ℂ → Frame₃ F) (γ : GL RankFourIndex F) (v : ℂ) : Prop := ∃ h, detProd h ≠ 0 ∧ Z' v = changeFrame₃ (actF γ.val (Z v)) h
theorem loc {Γ : Subgroup (GL RankFourIndex F)}
    (hfree : ∀ Z, IsNeg Z → ∃ U ∈ 𝓝 Z, ∀ γ ∈ Γ, ∀ Z' ∈ U, IsNeg Z' → ∀ Z'' ∈ U, ∀ h, actF γ.val Z' = changeFrame₃ Z'' h → γ = 1)
    {Z Z' : ℂ → Frame₃ F} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hZ : ContinuousOn Z Ω) (hZ' : ContinuousOn Z' Ω)
    (hneg : ∀ v ∈ Ω, IsNeg (Z v)) {v₀ : ℂ} (hv₀ : v₀ ∈ Ω) {γ₁ : GL RankFourIndex F} (hγ₁ : γ₁ ∈ Γ) {h₁ : PlacewiseMatrixTwo F}
    (hd₁ : detProd h₁ ≠ 0) (he₁ : Z' v₀ = changeFrame₃ (actF γ₁.val (Z v₀)) h₁) :
    ∀ᶠ v in 𝓝 v₀, v ∈ Ω ∧ ∀ γ ∈ Γ, ∀ h, detProd h ≠ 0 → Z' v = changeFrame₃ (actF γ.val (Z v)) h → γ = γ₁ := by
  obtain ⟨U, hU, hUp⟩ := hfree (Z v₀) (hneg v₀ hv₀)
  obtain ⟨W, hW⟩ : ∃ W : ℂ → Frame₃ F, W = fun v => changeFrame₃ (actF (γ₁⁻¹).val (Z' v)) h₁⁻¹ := ⟨_, rfl⟩
  have hW0 : W v₀ = Z v₀ := by
    rw [hW]
    simp only
    rw [he₁, actF_changeFrame, actF_inv_actF₃, changeFrame_changeFrame_inv hd₁]
  have hWc : ContinuousAt W v₀ := by
    rw [hW]
    exact (cont_act _ _).continuousAt.comp (hZ'.continuousAt (hΩ.mem_nhds hv₀))
  have e1 : ∀ᶠ v in 𝓝 v₀, Z v ∈ U := hZ.continuousAt (hΩ.mem_nhds hv₀) hU
  have e2 : ∀ᶠ v in 𝓝 v₀, W v ∈ U := hWc (by rw [hW0]; exact hU)
  filter_upwards [e1, e2, hΩ.mem_nhds hv₀] with v hv1 hv2 hv3
  refine ⟨hv3, fun γ hγ h hd he => ?_⟩
  have hWv : W v = changeFrame₃ (changeFrame₃ (actF (γ₁⁻¹ * γ).val (Z v)) h) h₁⁻¹ := by
    rw [hW]
    simp only
    rw [he, actF_changeFrame, Units.val_mul, actF_mul]
  have key : actF (γ₁⁻¹ * γ).val (Z v) = changeFrame₃ (W v) (h₁ * h⁻¹) := by
    rw [← changeFrame_changeFrame, hWv, changeFrame_inv_changeFrame hd₁, changeFrame_changeFrame_inv hd]
  have := hUp (γ₁⁻¹ * γ) (Γ.mul_mem (Γ.inv_mem hγ₁) hγ) (Z v) hv1 (hneg v hv3) (W v) hv2 _ key
  exact (inv_mul_eq_one.mp this).symm
theorem brDeck (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuous F) : LiftsDifferByDeck := by
  unfold LiftsDifferByDeck ForAllUniformisations
  intro F _ _ _ X Y _ f _ ω a _ u j Z Z' hZ hZ' hpt
  have hΩ : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  have hfree := ((hf F) (u.Γ j) (u.Λ j) u.n (u.ari j)).2
  have hneg : ∀ v ∈ {v : ℂ | 0 < v.im}, IsNeg (Z v) := fun v hv => (hpt v hv).1
  have hex : ∀ v : ℂ, 0 < v.im → ∃ γ ∈ u.Γ j, ∃ h, detProd h ≠ 0 ∧ Z' v = changeFrame₃ (actF γ.val (Z v)) h := fun v hv =>
    ((u.eq_iff j j (Z v) (Z' v) (hpt v hv).1 (hpt v hv).2.1).mp (hpt v hv).2.2).2
  have hI : (0 : ℝ) < Complex.I.im := by simp
  obtain ⟨γ₀, hγ₀, h₀, hd₀, he₀⟩ := hex Complex.I hI
  refine ⟨γ₀, hγ₀, fun v hv => (show RelAt Z Z' γ₀ v from ?_)⟩
  have hop1 : ∀ v : ℂ, 0 < v.im → RelAt Z Z' γ₀ v → ∀ᶠ x in 𝓝 v, x ∈ {v : ℂ | 0 < v.im} → RelAt Z Z' γ₀ x := by
    rintro v hv ⟨h, hd, he⟩
    filter_upwards [loc hfree hΩ hZ hZ' hneg hv hγ₀ hd he] with x hx _
    obtain ⟨γ, hγ, h', hd', he'⟩ := hex x hx.1
    have e : γ = γ₀ := hx.2 γ hγ h' hd' he'
    rw [e] at he'
    exact ⟨h', hd', he'⟩
  have hop2 : ∀ v : ℂ, 0 < v.im → ¬ RelAt Z Z' γ₀ v → ∀ᶠ x in 𝓝 v, x ∈ {v : ℂ | 0 < v.im} → ¬ RelAt Z Z' γ₀ x := by
    intro v hv hn
    obtain ⟨γ₁, hγ₁, h₁, hd₁, he₁⟩ := hex v hv
    filter_upwards [loc hfree hΩ hZ hZ' hneg hv hγ₁ hd₁ he₁] with x hx _ hr
    obtain ⟨h', hd', he'⟩ := hr
    have e : γ₀ = γ₁ := hx.2 γ₀ hγ₀ h' hd' he'
    rw [← e] at he₁
    exact hn ⟨h₁, hd₁, he₁⟩
  have hpc : IsPreconnected {v : ℂ | 0 < v.im} := (convex_halfSpace_im_gt 0).isPreconnected
  by_contra hn
  obtain ⟨x, hxΩ, hx1, hx2⟩ := hpc (interior {x | x ∈ {v : ℂ | 0 < v.im} → RelAt Z Z' γ₀ x})
    (interior {x | x ∈ {v : ℂ | 0 < v.im} → ¬ RelAt Z Z' γ₀ x}) isOpen_interior isOpen_interior
    (fun x hx => by
      by_cases hp : RelAt Z Z' γ₀ x
      · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hop1 x hx hp))
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr (hop2 x hx hp)))
    ⟨Complex.I, hI, mem_interior_iff_mem_nhds.mpr (hop1 _ hI ⟨h₀, hd₀, he₀⟩)⟩
    ⟨v, hv, mem_interior_iff_mem_nhds.mpr (hop2 v hv hn)⟩
  exact interior_subset hx2 hxΩ (interior_subset hx1 hxΩ)
theorem branchLifts_of_sections_lift (hs : HolomorphicBranchSections) (hl : HolomorphicCurveLift) (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuous F) :
    BranchLiftsWithMonodromy :=
  branchLiftsWithMonodromy_of_lifts hs hl (brDeck hf)
end AlgebraicBranchLifting
end UniformisedCompactification
end
end
section
open Filter Topology NumberField
noncomputable section
namespace UniformisedCompactification
namespace AlgebraicBranchLifting
def FiberOverExpCurve {e : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T)
    (c : Fin (e + 1) → ℂ) (ε : ℝ) (v : ℂ) : Set (T →ₐ[ℂ] ℂ) :=
  {χ | ∀ i, χ (P (MvPolynomial.X i)) = (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (e + 1) → ℂ) i}
def FiniteCoverSections : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] (Fib : ℂ → Set X),
  (∀ v₀ : ℂ, 0 < v₀.im → (Fib v₀).Finite ∧ ∃ U ∈ 𝓝 v₀, ∃ σ : X → ℂ → X,
    (∀ x ∈ Fib v₀, ContinuousOn (σ x) U ∧ σ x v₀ = x ∧ ∀ v ∈ U, σ x v ∈ Fib v) ∧
    ∀ v ∈ U, ∀ y ∈ Fib v, ∃ x ∈ Fib v₀, y = σ x v) →
  (∀ v₀ : ℂ, 0 < v₀.im → ∀ x ∈ Fib v₀, ∃ S : ℂ → X, ContinuousOn S {v | 0 < v.im} ∧ S v₀ = x ∧
    ∀ v : ℂ, 0 < v.im → S v ∈ Fib v) ∧
  ∀ (W : Set ℂ) (S S' : ℂ → X), IsOpen W → IsPreconnected W → W ⊆ {v | 0 < v.im} → ContinuousOn S W →
    ContinuousOn S' W → (∀ v ∈ W, S v ∈ Fib v ∧ S' v ∈ Fib v) → ∀ v₀ ∈ W, S v₀ = S' v₀ → ∀ v ∈ W, S v = S' v
def LocalBranchFibres : Prop := ∀ (e D : ℕ) (T : Type) [CommRing T] [Algebra ℂ T]
  (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T) (η : MvPolynomial (Fin (e + 1)) ℂ) (hη : IsUnit (P η)),
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Finite →
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Etale →
  (∀ c : Fin (e + 1) → ℂ, {χ : T →ₐ[ℂ] ℂ | ∀ i, χ (P (MvPolynomial.X i)) = c i}.ncard ≤ D) →
  ∀ (c : Fin (e + 1) → ℂ) (ε : ℝ), 0 < ε →
  (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → MvPolynomial.eval (c + Pi.single 0 s) η ≠ 0) →
  ∀ v₀ : ℂ, 0 < v₀.im → (FiberOverExpCurve P c ε v₀).Finite ∧ ∃ U : Set ℂ, IsOpen U ∧ v₀ ∈ U ∧
    ∃ σ : (T →ₐ[ℂ] ℂ) → ℂ → (T →ₐ[ℂ] ℂ), (∀ x ∈ FiberOverExpCurve P c ε v₀, (∀ t : T, DifferentiableOn ℂ (fun v => σ x v t) U) ∧
      σ x v₀ = x ∧ ∀ v ∈ U, σ x v ∈ FiberOverExpCurve P c ε v) ∧ ∀ v ∈ U, ∀ y ∈ FiberOverExpCurve P c ε v, ∃ x ∈ FiberOverExpCurve P c ε v₀, y = σ x v
theorem fiberOverExpCurve_add_one {e : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T)
    (c : Fin (e + 1) → ℂ) (ε : ℝ) (v : ℂ) : FiberOverExpCurve P c ε (v + 1) = FiberOverExpCurve P c ε v := by
  have h : Complex.exp (2 * Real.pi * Complex.I * (v + 1)) = Complex.exp (2 * Real.pi * Complex.I * v) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [FiberOverExpCurve, h]
theorem holomorphicBranchSections_of (hloc : LocalBranchFibres) (hmono : FiniteCoverSections) : HolomorphicBranchSections := by
  intro e D T _ _ P η hη hfin het hD c ε hε hc
  let tX : TopologicalSpace (T →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ : T →ₐ[ℂ] ℂ => (χ : T → ℂ)) inferInstance
  have hind : Topology.IsInducing (fun χ : T →ₐ[ℂ] ℂ => (χ : T → ℂ)) := ⟨rfl⟩
  have : T2Space (T →ₐ[ℂ] ℂ) := T2Space.of_injective_continuous DFunLike.coe_injective hind.continuous
  have hL := hloc e D T P η hη hfin het hD c ε hε hc
  have hcont : ∀ (U : Set ℂ) (σ : ℂ → (T →ₐ[ℂ] ℂ)), (∀ t : T, DifferentiableOn ℂ (fun v => σ v t) U) →
      ContinuousOn σ U := fun U σ h =>
    hind.continuousOn_iff.mpr (continuousOn_pi.mpr fun t => (h t).continuousOn)
  obtain ⟨hex, huniq⟩ := hmono (T →ₐ[ℂ] ℂ) (FiberOverExpCurve P c ε) (fun v₀ hv₀ => by
    obtain ⟨hfin0, U, hU, hvU, σ, hσ, hcov⟩ := hL v₀ hv₀
    exact ⟨hfin0, U, hU.mem_nhds hvU, σ, fun x hx => ⟨hcont U _ (hσ x hx).1, (hσ x hx).2⟩, hcov⟩)
  have hΩo : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  have hΩc : IsPreconnected {v : ℂ | 0 < v.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have uΩ : ∀ S S' : ℂ → (T →ₐ[ℂ] ℂ), ContinuousOn S {v | 0 < v.im} → ContinuousOn S' {v | 0 < v.im} →
      (∀ v : ℂ, 0 < v.im → S v ∈ FiberOverExpCurve P c ε v) → (∀ v : ℂ, 0 < v.im → S' v ∈ FiberOverExpCurve P c ε v) →
      ∀ v₀ : ℂ, 0 < v₀.im → S v₀ = S' v₀ → ∀ v : ℂ, 0 < v.im → S v = S' v :=
    fun S S' h1 h2 h3 h4 v₀ hv₀ he v hv =>
      huniq _ S S' hΩo hΩc subset_rfl h1 h2 (fun w hw => ⟨h3 w hw, h4 w hw⟩) v₀ hv₀ he v hv
  choose S hSc hS0 hSf using fun (b : FiberOverExpCurve P c ε Complex.I) => hex Complex.I hI b.1 b.2
  have : Finite (FiberOverExpCurve P c ε Complex.I) := (hL Complex.I hI).1.to_subtype
  have hshc : ∀ b, ContinuousOn (fun v => S b (v + 1)) {v | 0 < v.im} := fun b =>
    (hSc b).comp (continuous_id.add continuous_const).continuousOn (fun v hv => by simpa using hv)
  have hshf : ∀ b (v : ℂ), 0 < v.im → S b (v + 1) ∈ FiberOverExpCurve P c ε v := fun b v hv => by
    have := hSf b (v + 1) (by simpa using hv)
    rwa [fiberOverExpCurve_add_one] at this
  refine ⟨FiberOverExpCurve P c ε Complex.I, inferInstance, S, fun b => ⟨S b (Complex.I + 1), hshf b Complex.I hI⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    exact hD _
  · intro b t v hv
    obtain ⟨-, U, hU, hvU, σl, hσl, -⟩ := hL v hv
    have hx : S b v ∈ FiberOverExpCurve P c ε v := hSf b v hv
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.inter hΩo) v ⟨hvU, hv⟩
    have heq : ∀ w ∈ Metric.ball v r, S b w = σl (S b v) w := fun w hw =>
      huniq (Metric.ball v r) (S b) (σl (S b v)) Metric.isOpen_ball (convex_ball v r).isPreconnected
        (fun w hw => (hball hw).2) ((hSc b).mono fun w hw => (hball hw).2)
        ((hcont U _ (hσl _ hx).1).mono fun w hw => (hball hw).1)
        (fun w hw => ⟨hSf b w (hball hw).2, (hσl _ hx).2.2 w (hball hw).1⟩) v (Metric.mem_ball_self hr)
        (hσl _ hx).2.1.symm w hw
    have hda : DifferentiableAt ℂ (fun w => σl (S b v) w t) v := ((hσl _ hx).1 t).differentiableAt (hU.mem_nhds hvU)
    have hev : (fun w => S b w t) =ᶠ[𝓝 v] (fun w => σl (S b v) w t) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds v hr) fun w hw => by simp only [heq w hw]
    exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
  · exact fun b v hv i => hSf b v hv i
  · intro b b' v hv he
    apply Subtype.ext
    have := uΩ (S b) (S b') (hSc b) (hSc b') (hSf b) (hSf b') v hv he Complex.I hI
    rwa [hS0, hS0] at this
  · intro b v hv
    exact uΩ (fun w => S b (w + 1)) (S ⟨S b (Complex.I + 1), hshf b Complex.I hI⟩) (hshc b) (hSc _) (hshf b) (hSf _) Complex.I hI (by rw [hS0]) v hv
  · intro χ v hv hχ
    obtain ⟨S', hS'c, hS'0, hS'f⟩ := hex v hv χ hχ
    refine ⟨⟨S' Complex.I, hS'f Complex.I hI⟩, ?_⟩
    have := uΩ S' (S ⟨S' Complex.I, hS'f Complex.I hI⟩) hS'c (hSc _) hS'f (hSf _) Complex.I hI (by rw [hS0]) v hv
    rw [← this, hS'0]
theorem branchLifts_of_local_cover_lift (hloc : LocalBranchFibres) (hmono : FiniteCoverSections) (hl : HolomorphicCurveLift)
    (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuous F) : BranchLiftsWithMonodromy :=
  branchLifts_of_sections_lift (holomorphicBranchSections_of hloc hmono) hl hf
end AlgebraicBranchLifting
end UniformisedCompactification
end
end
section
open Filter Topology Set
noncomputable section
namespace UniformisedCompactification
namespace AlgebraicBranchLifting
abbrev UpHalf : Set ℂ := {v : ℂ | 0 < v.im}
def LocHyp {X : Type} [TopologicalSpace X] (Fib : ℂ → Set X) : Prop :=
  ∀ v₀ : ℂ, 0 < v₀.im → (Fib v₀).Finite ∧ ∃ U ∈ 𝓝 v₀, ∃ σ : X → ℂ → X,
    (∀ x ∈ Fib v₀, ContinuousOn (σ x) U ∧ σ x v₀ = x ∧ ∀ v ∈ U, σ x v ∈ Fib v) ∧
    ∀ v ∈ U, ∀ y ∈ Fib v, ∃ x ∈ Fib v₀, y = σ x v
variable {X : Type} [TopologicalSpace X] [T2Space X] {Fib : ℂ → Set X}
theorem sheets (h : LocHyp Fib) {v₀ : ℂ} (hv₀ : 0 < v₀.im) : ∃ U ∈ 𝓝 v₀, ∃ σ : X → ℂ → X, ∃ N : X → Set X,
    (∀ x ∈ Fib v₀, ContinuousOn (σ x) U ∧ σ x v₀ = x ∧ IsOpen (N x) ∧ x ∈ N x ∧
      ∀ v ∈ U, σ x v ∈ Fib v ∧ σ x v ∈ N x) ∧ (∀ v ∈ U, ∀ y ∈ Fib v, ∃ x ∈ Fib v₀, y = σ x v) ∧
    ∀ v ∈ U, ∀ x ∈ Fib v₀, ∀ y ∈ Fib v, y ∈ N x → y = σ x v := by
  obtain ⟨hfin, U, hU, σ, hσ, hcov⟩ := h v₀ hv₀
  obtain ⟨N, hN, hdisj⟩ := hfin.t2_separation
  have hpre : ∀ x ∈ Fib v₀, σ x ⁻¹' N x ∈ 𝓝 v₀ := fun x hx => by
    have h1 : N x ∈ 𝓝 (σ x v₀) := by rw [(hσ x hx).2.1]; exact (hN x).2.mem_nhds (hN x).1
    exact (hσ x hx).1.continuousAt hU h1
  refine ⟨U ∩ ⋂ x ∈ Fib v₀, σ x ⁻¹' N x, inter_mem hU ((biInter_mem hfin).mpr hpre), σ, N,
    fun x hx => ⟨(hσ x hx).1.mono inter_subset_left, (hσ x hx).2.1, (hN x).2, (hN x).1,
      fun v hv => ⟨(hσ x hx).2.2 v hv.1, mem_iInter₂.mp hv.2 x hx⟩⟩, fun v hv => hcov v hv.1, ?_⟩
  intro v hv x hx y hy hyN
  obtain ⟨x', hx', rfl⟩ := hcov v hv.1 y hy
  have h2 : σ x' v ∈ N x' := mem_iInter₂.mp hv.2 x' hx'
  rcases eq_or_ne x x' with rfl | hxx
  · rfl
  · exact absurd h2 (disjoint_left.mp (hdisj hx hx' hxx) hyN)
theorem uniq (h : LocHyp Fib) (W : Set ℂ) (S S' : ℂ → X) (hWo : IsOpen W) (hWc : IsPreconnected W)
    (hWΩ : W ⊆ {v | 0 < v.im}) (hS : ContinuousOn S W) (hS' : ContinuousOn S' W)
    (hf : ∀ v ∈ W, S v ∈ Fib v ∧ S' v ∈ Fib v) (v₀ : ℂ) (hv₀ : v₀ ∈ W) (he : S v₀ = S' v₀) :
    ∀ v ∈ W, S v = S' v := by
  have near : ∀ w ∈ W, S w = S' w → ∀ᶠ v in 𝓝 w, v ∈ W → S v = S' v := by
    intro w hw hew
    obtain ⟨U, hU, σ, N, hσ, -, hsheet⟩ := sheets h (hWΩ hw)
    have hx := (hf w hw).1
    have e1 : ∀ᶠ v in 𝓝 w, S v ∈ N (S w) :=
      hS.continuousAt (hWo.mem_nhds hw) ((hσ _ hx).2.2.1.mem_nhds (hσ _ hx).2.2.2.1)
    have e2 : ∀ᶠ v in 𝓝 w, S' v ∈ N (S w) := by
      have h3 : N (S w) ∈ 𝓝 (S' w) := by rw [← hew]; exact (hσ _ hx).2.2.1.mem_nhds (hσ _ hx).2.2.2.1
      exact hS'.continuousAt (hWo.mem_nhds hw) h3
    filter_upwards [e1, e2, hU] with v h1 h2 h3 h4
    rw [hsheet v h3 _ hx (S v) (hf v h4).1 h1, hsheet v h3 _ hx (S' v) (hf v h4).2 h2]
  have far : ∀ w ∈ W, S w ≠ S' w → ∀ᶠ v in 𝓝 w, v ∈ W → S v ≠ S' v := by
    intro w hw hne
    obtain ⟨u, u', hu, hu', hd⟩ := t2_separation_nhds hne
    filter_upwards [hS.continuousAt (hWo.mem_nhds hw) hu, hS'.continuousAt (hWo.mem_nhds hw) hu'] with v h1 h2 _ heq
    exact disjoint_left.mp hd h1 (by rw [heq]; exact h2)
  intro v hv
  by_contra hn
  obtain ⟨x, hxW, hx1, hx2⟩ := hWc (interior {x | x ∈ W → S x = S' x}) (interior {x | x ∈ W → S x ≠ S' x})
    isOpen_interior isOpen_interior
    (fun x hx => by
      by_cases hp : S x = S' x
      · exact Or.inl (mem_interior_iff_mem_nhds.mpr (near x hx hp))
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr (far x hx hp)))
    ⟨v₀, hv₀, mem_interior_iff_mem_nhds.mpr (near v₀ hv₀ he)⟩
    ⟨v, hv, mem_interior_iff_mem_nhds.mpr (far v hv hn)⟩
  exact interior_subset hx2 hxW (interior_subset hx1 hxW)
end AlgebraicBranchLifting
end UniformisedCompactification
end
end
section
open Filter Topology Set NumberField
noncomputable section
namespace UniformisedCompactification
namespace AlgebraicBranchLifting
variable {X : Type} [TopologicalSpace X] [T2Space X] {Fib : ℂ → Set X}
abbrev FiberTotalSpace (Fib : ℂ → Set X) : Type := {p : UpHalf × X // p.2 ∈ Fib p.1.1}
def totalSpaceProj₂ (Fib : ℂ → Set X) : FiberTotalSpace Fib → UpHalf := fun p => p.1.1
theorem continuous_totalSpaceProj₂ : Continuous (totalSpaceProj₂ Fib) := continuous_fst.comp continuous_subtype_val
theorem isClosedMap_totalSpaceProj₂ (h : LocHyp Fib) : IsClosedMap (totalSpaceProj₂ Fib) := by
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨U, hU, σ, N, hσ, hcovU, -⟩ := sheets h z.2
  have key : ∀ x ∈ Fib z.1, ∀ᶠ w in 𝓝 z, ∀ hy : σ x w.1 ∈ Fib w.1, (⟨(w, σ x w.1), hy⟩ : FiberTotalSpace Fib) ∉ C := by
    intro x hx
    have hxC : (⟨(z, x), hx⟩ : FiberTotalSpace Fib) ∉ C := fun hC' => hz ⟨_, hC', rfl⟩
    have hnb : Cᶜ ∈ 𝓝 (⟨(z, x), hx⟩ : FiberTotalSpace Fib) := hC.isOpen_compl.mem_nhds hxC
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnb
    obtain ⟨t, ht, hts⟩ := hnb
    rw [nhds_prod_eq, Filter.mem_prod_iff] at ht
    obtain ⟨A, hA, B, hB, hAB⟩ := ht
    have hca : ContinuousAt (fun w : UpHalf => σ x w.1) z :=
      ((hσ x hx).1.continuousAt hU).comp continuous_subtype_val.continuousAt
    have hB' : B ∈ 𝓝 (σ x z.1) := by rw [(hσ x hx).2.1]; exact hB
    filter_upwards [hA, hca hB'] with w h1 h2 hy hwC
    have hmem : ((w, σ x w.1) : UpHalf × X) ∈ A ×ˢ B := ⟨h1, h2⟩
    exact @hts ⟨(w, σ x w.1), hy⟩ (hAB hmem) hwC
  have hall := ((h z.1 z.2).1.eventually_all).mpr key
  have hU' : ∀ᶠ w in 𝓝 z, w.1 ∈ U := continuous_subtype_val.continuousAt hU
  filter_upwards [hall, hU'] with w hw1 hw2
  rintro ⟨⟨⟨w', y⟩, hy⟩, hpC, hpw⟩
  change w' = w at hpw
  subst hpw
  obtain ⟨x, hx, rfl⟩ := hcovU w'.1 hw2 y hy
  exact hw1 x hx hy hpC
theorem finite_totalSpaceProj_preimage_singleton (h : LocHyp Fib) (z : UpHalf) : (totalSpaceProj₂ Fib ⁻¹' {z}).Finite := by
  have : Finite (Fib z.1) := (h z.1 z.2).1.to_subtype
  refine (Set.finite_range (fun x : Fib z.1 => (⟨(z, x.1), x.2⟩ : FiberTotalSpace Fib))).subset ?_
  rintro ⟨⟨w, y⟩, hy⟩ hp
  change w = z at hp
  subst hp
  exact ⟨⟨y, hy⟩, rfl⟩
theorem isLocalHomeomorphOn_totalSpaceProj₂ (h : LocHyp Fib) : IsLocalHomeomorphOn (totalSpaceProj₂ Fib) (totalSpaceProj₂ Fib ⁻¹' univ) := by
  classical
  intro e _
  obtain ⟨⟨z₀, x₀⟩, hx₀⟩ := e
  obtain ⟨U, hU, σ, N, hσ, -, hsheet⟩ := sheets h z₀.2
  have hsrc : IsOpen {p : FiberTotalSpace Fib | p.1.1.1 ∈ interior U ∧ p.1.2 ∈ N x₀} :=
    (isOpen_interior.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).inter
      ((hσ x₀ hx₀).2.2.1.preimage (continuous_snd.comp continuous_subtype_val))
  have htgt : IsOpen (Subtype.val ⁻¹' interior U : Set UpHalf) := isOpen_interior.preimage continuous_subtype_val
  have hmem : ∀ z : UpHalf, z.1 ∈ interior U → σ x₀ z.1 ∈ Fib z.1 ∧ σ x₀ z.1 ∈ N x₀ := fun z hz =>
    (hσ x₀ hx₀).2.2.2.2 z.1 (interior_subset hz)
  let inv : UpHalf → FiberTotalSpace Fib := fun z =>
    if hz : z.1 ∈ interior U then ⟨(z, σ x₀ z.1), (hmem z hz).1⟩ else ⟨(z₀, x₀), hx₀⟩
  have hinv : ∀ z : UpHalf, ∀ hz : z.1 ∈ interior U, inv z = ⟨(z, σ x₀ z.1), (hmem z hz).1⟩ := fun z hz => by
    simp only [inv, dif_pos hz]
  refine ⟨
    { toFun := totalSpaceProj₂ Fib
      invFun := inv
      source := {p : FiberTotalSpace Fib | p.1.1.1 ∈ interior U ∧ p.1.2 ∈ N x₀}
      target := Subtype.val ⁻¹' interior U
      map_source' := fun p hp => hp.1
      map_target' := fun z hz => by
        rw [hinv z hz]
        exact ⟨hz, (hmem z hz).2⟩
      left_inv' := fun p hp => by
        change inv p.1.1 = p
        rw [hinv p.1.1 hp.1]
        apply Subtype.ext
        show ((p.1.1, σ x₀ p.1.1.1) : UpHalf × X) = p.1
        refine Prod.ext rfl ?_
        exact (hsheet p.1.1.1 (interior_subset hp.1) x₀ hx₀ p.1.2 p.2 hp.2).symm
      right_inv' := fun z hz => by
        change totalSpaceProj₂ Fib (inv z) = z
        rw [hinv z hz]
        rfl
      open_source := hsrc
      open_target := htgt
      continuousOn_toFun := continuous_totalSpaceProj₂.continuousOn
      continuousOn_invFun := by
        refine (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : FiberTotalSpace Fib → UpHalf × X)).continuousOn_iff.mpr ?_
        have hc : ContinuousOn (fun z : UpHalf => ((z, σ x₀ z.1) : UpHalf × X)) (Subtype.val ⁻¹' interior U) :=
          continuousOn_id.prodMk ((hσ x₀ hx₀).1.comp continuous_subtype_val.continuousOn
            fun z hz => interior_subset hz)
        refine hc.congr fun z hz => ?_
        simp only [Function.comp_apply, hinv z hz] }, ⟨mem_interior_iff_mem_nhds.mpr hU, (hσ x₀ hx₀).2.2.2.1⟩, rfl⟩
theorem isCoveringMap_totalSpaceProj₂ (h : LocHyp Fib) : IsCoveringMap (totalSpaceProj₂ Fib) := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact (isClosedMap_totalSpaceProj₂ h).isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ => finite_totalSpaceProj_preimage_singleton h z) (isLocalHomeomorphOn_totalSpaceProj₂ h)
theorem exists_sec (h : LocHyp Fib) (v₀ : ℂ) (hv₀ : 0 < v₀.im) (x₀ : X) (hx₀ : x₀ ∈ Fib v₀) :
    ∃ S : ℂ → X, ContinuousOn S {v | 0 < v.im} ∧ S v₀ = x₀ ∧ ∀ v : ℂ, 0 < v.im → S v ∈ Fib v := by
  have : ContractibleSpace UpHalf := (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
  have : LocallyPathConnectedSpace UpHalf :=
    (isOpen_lt continuous_const Complex.continuous_im).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := (isCoveringMap_totalSpaceProj₂ h).existsUnique_continuousMap_lifts (ContinuousMap.id UpHalf)
    ⟨v₀, hv₀⟩ (⟨(⟨v₀, hv₀⟩, x₀), hx₀⟩ : FiberTotalSpace Fib) rfl
  have hFz : ∀ z : UpHalf, (F z).1.1 = z := fun z => congrFun hFp z
  refine ⟨fun v => if hv : 0 < v.im then (F ⟨v, hv⟩).1.2 else x₀, ?_, ?_, ?_⟩
  · refine continuousOn_iff_continuous_restrict.mpr ?_
    refine (continuous_snd.comp (continuous_subtype_val.comp F.continuous)).congr fun z => ?_
    show (F z).1.2 = (if hv : 0 < z.1.im then (F ⟨z.1, hv⟩).1.2 else x₀)
    rw [dif_pos (show 0 < z.1.im from z.2)]
  · simp only [dif_pos hv₀, hF0]
  · intro v hv
    simp only [dif_pos hv]
    have h2 := (F ⟨v, hv⟩).2
    rwa [hFz] at h2
theorem brMono : FiniteCoverSections := fun _ _ _ _ h => ⟨fun v₀ hv₀ x hx => exists_sec h v₀ hv₀ x hx, uniq h⟩
theorem branchLifts_of_local_lift (hloc : LocalBranchFibres) (hl : HolomorphicCurveLift)
    (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuous F) : BranchLiftsWithMonodromy :=
  branchLifts_of_local_cover_lift hloc brMono hl hf
end AlgebraicBranchLifting
end UniformisedCompactification
end
end
section
open MvPolynomial Filter Topology CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels (AbS evalAt)
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace ChartPeriodGap
def matCLM {T : Type} [CommRing T] {Nx g : ℕ} (A : Fin Nx → Fin g → MvPolynomial (Fin Nx) T) (σ : T →+* ℂ)
    (z : Fin Nx → ℂ) : (Fin g → ℂ) →L[ℂ] (Fin Nx → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of fun k j => eval₂ σ z (A k j)))
end ChartPeriodGap
def HodgeBoundChart : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (g : ℕ) (X : AbS T g)
  (d : X.Lie) (bs : Module.Basis (Fin g) T d.V) (m : Ideal T), m.IsMaximal →
  ∃ (f : T) (r Nx : ℕ) (A : Fin Nx → Fin g → MvPolynomial (Fin Nx) T) (B : Fin g → Fin Nx → T), f ∉ m ∧
    (∀ i j, ∑ k, B i k * constantCoeff (A k j) = if i = j then f ^ r else 0) ∧
    ∀ (σ : T →ₐ[ℂ] ℂ) (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie) (b' : Fin g → d'.V) Λ e ℓ,
      UnitaryShimuraModels.AbS.IsBC σ.toRingHom X Y gA →
      (∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ.toRingHom).toAlgebra
        (d'.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ b' j)).1 ≫ gA =
        (d.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ bs j)).1) →
      UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e → UnitaryShimuraModels.IsLieDifferentialOfUniformization d' Λ e ℓ → (∀ j, ℓ (b' j) = Pi.single j 1) → σ f ≠ 0 →
      ∃ (U : Set (Fin g → ℂ)) (co : (Fin g → ℂ) → Fin Nx → ℂ), IsOpen U ∧ (∀ v ∈ Λ, v ∈ U ∧ co v = 0) ∧
        (∀ w ∈ U, HasFDerivAt co (ChartPeriodGap.matCLM A σ.toRingHom (co w)) w) ∧
        ∀ R : ℝ, IsClosed {w | w ∈ U ∧ ‖co w‖ ≤ R}
namespace ChartPeriodGap
def HodgeBoundChartSmooth : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (g : ℕ) (X : AbS T g)
  (d : X.Lie) (bs : Module.Basis (Fin g) T d.V) (m : Ideal T), m.IsMaximal →
  ∃ (f : T) (r s Nx : ℕ) (A : Fin Nx → Fin g → MvPolynomial (Fin Nx) T) (B : Fin g → Fin Nx → T), f ∉ m ∧
    (∀ i j, ∑ k, B i k * constantCoeff (A k j) = if i = j then f ^ r else 0) ∧
    ∀ (σ : T →ₐ[ℂ] ℂ) (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie) (b' : Fin g → d'.V) Λ e ℓ,
      UnitaryShimuraModels.AbS.IsBC σ.toRingHom X Y gA →
      (∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ.toRingHom).toAlgebra
        (d'.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ b' j)).1 ≫ gA =
        (d.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ bs j)).1) →
      UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e → UnitaryShimuraModels.IsLieDifferentialOfUniformization d' Λ e ℓ → (∀ j, ℓ (b' j) = Pi.single j 1) → σ f ≠ 0 →
      ∃ (U : Set (Fin g → ℂ)) (co : (Fin g → ℂ) → Fin Nx → ℂ), IsOpen U ∧ (∀ v ∈ Λ, v ∈ U ∧ co v = 0) ∧
        (∀ w ∈ U, HasFDerivAt co ((σ f ^ s)⁻¹ • ChartPeriodGap.matCLM A σ.toRingHom (co w)) w) ∧
        ∀ R : ℝ, IsClosed {w | w ∈ U ∧ ‖co w‖ ≤ R}
end ChartPeriodGap
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace ChartPeriodGap

theorem monomial_norm_le {n : ℕ} (z : Fin n → ℂ) (hz : ‖z‖ ≤ 1) (m : Fin n →₀ ℕ) :
    ‖∏ i, z i ^ m i‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz)

theorem monomial_sub_norm_le {n : ℕ} (z : Fin n → ℂ) (hz : ‖z‖ ≤ 1) (m : Fin n →₀ ℕ) :
    ‖∏ i, z i ^ m i - ∏ i, (0 : Fin n → ℂ) i ^ m i‖ ≤ ‖z‖ := by
  by_cases hm : m = 0
  · subst hm; simp
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h; exact hm (Finsupp.ext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have h0 : ∏ j, (0 : Fin n → ℂ) j ^ m j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [h0, sub_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), norm_mul]
  have h1 : ‖∏ j ∈ Finset.univ.erase i, z j ^ m j‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => ?_)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z j).trans hz)
  have h2 : ‖z i ^ m i‖ ≤ ‖z‖ := by
    rw [norm_pow]
    have hzi := norm_le_pi_norm z i
    calc ‖z i‖ ^ m i ≤ ‖z i‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) (hzi.trans hz) (Nat.one_le_iff_ne_zero.mpr hi)
      _ ≤ ‖z‖ := by rw [pow_one]; exact hzi
  calc ‖z i ^ m i‖ * ‖∏ j ∈ Finset.univ.erase i, z j ^ m j‖ ≤ ‖z‖ * 1 :=
        mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)
    _ = ‖z‖ := mul_one _

def cnorm {T : Type} [CommRing T] {n : ℕ} (σ : T →+* ℂ) (p : MvPolynomial (Fin n) T) : ℝ :=
  ∑ m ∈ p.support, ‖σ (p.coeff m)‖

theorem eval_norm_le {T : Type} [CommRing T] {n : ℕ} (σ : T →+* ℂ) (p : MvPolynomial (Fin n) T)
    (z : Fin n → ℂ) (hz : ‖z‖ ≤ 1) : ‖eval₂ σ z p‖ ≤ cnorm σ p := by
  rw [eval₂_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  calc ‖σ (p.coeff m)‖ * ‖∏ i, z i ^ m i‖ ≤ ‖σ (p.coeff m)‖ * 1 :=
        mul_le_mul_of_nonneg_left (monomial_norm_le z hz m) (norm_nonneg _)
    _ = _ := mul_one _

theorem eval_sub_norm_le {T : Type} [CommRing T] {n : ℕ} (σ : T →+* ℂ) (p : MvPolynomial (Fin n) T)
    (z : Fin n → ℂ) (hz : ‖z‖ ≤ 1) : ‖eval₂ σ z p - eval₂ σ 0 p‖ ≤ cnorm σ p * ‖z‖ := by
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib, cnorm, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (monomial_sub_norm_le z hz m) (norm_nonneg _)

theorem eval_zero_eq {T : Type} [CommRing T] {n : ℕ} (σ : T →+* ℂ) (p : MvPolynomial (Fin n) T) :
    eval₂ σ 0 p = σ (constantCoeff p) := by
  rw [eval₂_eq_eval_map, ← constantCoeff_map, ← eval_zero]

theorem mulVec_norm_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (c : ℝ) (c0 : 0 ≤ c) (hc : ∀ i j, ‖M i j‖ ≤ c)
    (w : Fin b → ℂ) : ‖M.mulVec w‖ ≤ b * c * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖M i j * w j‖ ≤ ∑ _j : Fin b, c * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hc i j) (norm_le_pi_norm w j) (norm_nonneg _) c0
    _ = b * c * ‖w‖ := by simp [mul_assoc]

end ChartPeriodGap
end UniformisedCompactification
end
end
section
open Set Filter Topology
noncomputable section
namespace UniformisedCompactification
namespace ChartPeriodGap

theorem exitGap (ho : OdePathEscapeBound) {N g : ℕ} (A : (Fin N → ℂ) → (Fin g → ℂ) →L[ℂ] (Fin N → ℂ)) (K L μ : ℝ)
    (v : Fin g → ℂ) (U : Set (Fin g → ℂ)) (co : (Fin g → ℂ) → Fin N → ℂ) (hK : 0 < K) (hμ : 0 < μ) (hL : 0 ≤ L)
    (hA : ∀ z, ‖z‖ ≤ 1 → ‖A z‖ ≤ K) (hLip : ∀ z, ‖z‖ ≤ 1 → ‖A z - A 0‖ ≤ L * ‖z‖)
    (hlow : ∀ w, μ * ‖w‖ ≤ ‖A 0 w‖) (hU : IsOpen U) (h0 : (0 : Fin g → ℂ) ∈ U ∧ co 0 = 0)
    (hv : v ∈ U ∧ co v = 0) (hd : ∀ w ∈ U, HasFDerivAt co (A (co w)) w)
    (hcl : IsClosed {w | w ∈ U ∧ ‖co w‖ ≤ 1}) (hv0 : v ≠ 0) :
    min (1 / K) (μ / (2 * L * K + 1)) ≤ ‖v‖ := by
  set x : ℝ → Fin N → ℂ := fun t => co (t • v) with hx
  have hder : ∀ t : ℝ, t • v ∈ U → HasDerivAt x (A (x t) v) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by simpa using (hasDerivAt_id t).smul_const v
    have h2 := ((hd _ ht).restrictScalars ℝ).comp_hasDerivAt t h1
    exact h2
  have hsm : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  set G : Set ℝ := {t | t • v ∈ U ∧ ‖x t‖ ≤ 1} with hG
  have hGc : IsClosed G := hcl.preimage hsm
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ G
  · refine ho N g A K L μ v x hK hμ hL hA hLip hlow (by simpa [hx] using h0.2) ?_ ?_ (by simpa [hx] using hv.2) hv0
    · intro t ht _; exact (hder t (hall t ht).1).hasDerivWithinAt
    · intro t ht; exact (hder t (hall t ht).1).continuousAt.continuousWithinAt
  simp only [not_forall] at hall
  obtain ⟨t₀, ht₀, hbad⟩ := hall
  set B := Icc (0 : ℝ) 1 \ G with hB
  have hBne : B.Nonempty := ⟨t₀, ht₀, hbad⟩
  have hBbdd : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  set s := sInf B with hsdef
  have hs0 : 0 ≤ s := le_csInf hBne (fun t ht => ht.1.1)
  have hst0 : s ≤ t₀ := csInf_le hBbdd ⟨ht₀, hbad⟩
  have hbelow : ∀ t, 0 ≤ t → t < s → t ∈ G := fun t h0' hts => by
    by_contra hn
    exact absurd (csInf_le hBbdd ⟨⟨h0', by linarith [ht₀.2]⟩, hn⟩) (not_le.2 hts)
  have hsG : s ∈ G := by
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]; simp [hG, hx, h0.1, h0.2]
    · have : s ∈ closure (Ico 0 s) := by rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩
      exact closure_minimal (fun t ht => hbelow t ht.1 ht.2) hGc this
  have hxs : 1 ≤ ‖x s‖ := by
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hev : ∀ᶠ t in 𝓝 s, t ∈ G := by
      have hc : ContinuousAt x s := (hder s hsG.1).continuousAt
      have hU' : ∀ᶠ t in 𝓝 s, t • v ∈ U := hsm.continuousAt.preimage_mem_nhds (hU.mem_nhds hsG.1)
      have hn : ∀ᶠ t in 𝓝 s, ‖x t‖ < 1 := hc.norm.eventually (gt_mem_nhds hlt')
      filter_upwards [hU', hn] with t h1 h2 using ⟨h1, h2.le⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨b, hbB, hb⟩ := exists_lt_of_csInf_lt hBne (by linarith : s < s + ε)
    have hsb : s ≤ b := csInf_le hBbdd hbB
    exact hbB.2 (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  have memG : ∀ t ∈ Icc 0 s, t ∈ G := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact hsG
    · exact hbelow t ht.1 h
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := x) (f' := fun t => A (x t) v) (C := K * ‖v‖)
    (fun t ht => (hder t (memG t ht).1).hasDerivWithinAt)
    (fun t ht => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hA _ (memG t (Ico_subset_Icc_self ht)).2) (norm_nonneg _))) s ⟨hs0, le_rfl⟩
  have hx0 : x 0 = 0 := by simp [hx, h0.2]
  rw [hx0, sub_zero] at hmv
  have hs1 : s ≤ 1 := hst0.trans ht₀.2
  have hKv : 1 ≤ K * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hK.le (norm_nonneg v))
    nlinarith
  refine (min_le_left _ _).trans ?_
  rw [div_le_iff₀ hK]; linarith

end ChartPeriodGap
end UniformisedCompactification
end
end
section
noncomputable section
namespace UniformisedCompactification
namespace ChartPeriodGap
variable {T : Type} [CommRing T] [Algebra ℂ T]

def pw (σ : T →ₐ[ℂ] ℂ) (S : Finset T) : ℝ := 1 + ∑ s ∈ S, ‖σ s‖

theorem one_le_pointWeight (σ : T →ₐ[ℂ] ℂ) (S : Finset T) : 1 ≤ pw σ S :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_le_pointWeight (σ : T →ₐ[ℂ] ℂ) {S : Finset T} {s : T} (hs : s ∈ S) : ‖σ s‖ ≤ pw σ S :=
  (Finset.single_le_sum (f := fun s => ‖σ s‖) (fun _ _ => norm_nonneg _) hs).trans (le_add_of_nonneg_left zero_le_one)

theorem pw_pow_le_pow_of_subset_of_le (σ : T →ₐ[ℂ] ℂ) {S S' : Finset T} {N N' : ℕ} (h : S ⊆ S') (hN : N ≤ N') :
    pw σ S ^ N ≤ pw σ S' ^ N' := by
  have hle : pw σ S ≤ pw σ S' := by
    unfold pw
    linarith [Finset.sum_le_sum_of_subset_of_nonneg h (f := fun s => ‖σ s‖) fun _ _ _ => norm_nonneg _]
  calc pw σ S ^ N ≤ pw σ S' ^ N := pow_le_pow_left₀ (zero_le_one.trans (one_le_pointWeight σ S)) hle N
    _ ≤ pw σ S' ^ N' := pow_le_pow_right₀ (one_le_pointWeight σ S') hN

def GoodFor (Per : (T →ₐ[ℂ] ℂ) → Set ℝ) (c : T) : Prop :=
  ∃ (S : Finset T) (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ σ, ∀ r ∈ Per σ, ‖σ c‖ ≤ C * pw σ S ^ N * r

def goodIdeal (Per : (T →ₐ[ℂ] ℂ) → Set ℝ) (hP : ∀ σ, ∀ r ∈ Per σ, 0 ≤ r) : Ideal T where
  carrier := {c | GoodFor Per c}
  zero_mem' := ⟨∅, 0, 0, le_rfl, fun σ r _ => by simp⟩
  add_mem' := by
    classical
    rintro a b ⟨S, N, C, hC, ha⟩ ⟨S', N', C', hC', hb⟩
    refine ⟨S ∪ S', max N N', C + C', by positivity, fun σ r hr => ?_⟩
    have hr0 := hP σ r hr
    have h1 := pw_pow_le_pow_of_subset_of_le σ (S := S) (S' := S ∪ S') Finset.subset_union_left (le_max_left N N')
    have h2 := pw_pow_le_pow_of_subset_of_le σ (S := S') (S' := S ∪ S') Finset.subset_union_right (le_max_right N N')
    calc ‖σ (a + b)‖ ≤ ‖σ a‖ + ‖σ b‖ := by rw [map_add]; exact norm_add_le _ _
      _ ≤ C * pw σ S ^ N * r + C' * pw σ S' ^ N' * r := add_le_add (ha σ r hr) (hb σ r hr)
      _ ≤ C * pw σ (S ∪ S') ^ max N N' * r + C' * pw σ (S ∪ S') ^ max N N' * r := by gcongr
      _ = (C + C') * pw σ (S ∪ S') ^ max N N' * r := by ring
  smul_mem' := by
    classical
    rintro t c ⟨S, N, C, hC, hc⟩
    refine ⟨insert t S, N + 1, C, hC, fun σ r hr => ?_⟩
    have hr0 := hP σ r hr
    have h1 := pw_pow_le_pow_of_subset_of_le σ (Finset.subset_insert t S) (le_refl N)
    have h0 : 0 ≤ pw σ (insert t S) := zero_le_one.trans (one_le_pointWeight σ _)
    calc ‖σ (t • c)‖ = ‖σ t‖ * ‖σ c‖ := by rw [smul_eq_mul, map_mul, norm_mul]
      _ ≤ pw σ (insert t S) * (C * pw σ S ^ N * r) :=
          mul_le_mul (norm_le_pointWeight σ (Finset.mem_insert_self t S)) (hc σ r hr) (norm_nonneg _) h0
      _ ≤ pw σ (insert t S) * (C * pw σ (insert t S) ^ N * r) := by gcongr
      _ = C * pw σ (insert t S) ^ (N + 1) * r := by ring

theorem good_one (Per : (T →ₐ[ℂ] ℂ) → Set ℝ) (hP : ∀ σ, ∀ r ∈ Per σ, 0 ≤ r)
    (hloc : ∀ m : Ideal T, m.IsMaximal → ∃ c, GoodFor Per c ∧ c ∉ m) : GoodFor Per 1 := by
  have h : goodIdeal Per hP = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨c, hc, hcm⟩ := hloc m hm
    exact hcm (hIm hc)
  have : (1 : T) ∈ goodIdeal Per hP := h ▸ Submodule.mem_top
  exact this

end ChartPeriodGap
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace ChartPeriodGap
variable {T : Type} [CommRing T] [Algebra ℂ T]

theorem arithGap (a P q M c₁ E : ℝ) (r s : ℕ) (ha0 : 0 < a) (haP : a ≤ P) (hP1 : 1 ≤ P) (hc1 : 1 ≤ c₁)
    (hM : M = c₁ * P) (hE : 0 ≤ E) (hq : q = a ^ s)
    (gap : min (1 / (M / q)) (a ^ r / (M * q) / (2 * (M / q) * (M / q) + 1)) ≤ E) :
    a ^ (r + s + 1) ≤ 3 * c₁ ^ 3 * P ^ (r + 2 * s + 4) * E := by
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hM0 : 0 < M := by linarith
  have hq0 : 0 < q := hq ▸ pow_pos ha0 s
  have hqP : q ≤ P ^ s := hq ▸ pow_le_pow_left₀ ha0.le haP s
  have hcc : c₁ ≤ 3 * c₁ ^ 3 := by
    have : c₁ ≤ c₁ ^ 3 := le_self_pow₀ hc1 (by norm_num)
    have : 0 ≤ c₁ ^ 3 := by positivity
    linarith
  rcases min_le_iff.1 gap with h | h
  · have hq1 : q ≤ M * E := by
      rw [one_div_div, div_le_iff₀ hM0] at h; linarith
    have h1 : a ^ (r + 1) ≤ P ^ (r + 1) := pow_le_pow_left₀ ha0.le haP _
    have hpp : P ^ (r + 2) ≤ P ^ (r + 2 * s + 4) := pow_le_pow_right₀ hP1 (by omega)
    calc a ^ (r + s + 1) = a ^ (r + 1) * q := by rw [hq]; ring
      _ ≤ P ^ (r + 1) * (M * E) := mul_le_mul h1 hq1 hq0.le (by positivity)
      _ = c₁ * P ^ (r + 2) * E := by rw [hM]; ring
      _ ≤ 3 * c₁ ^ 3 * P ^ (r + 2 * s + 4) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcc hpp (by positivity) (by positivity)) hE
  · have hden : 0 < 2 * (M / q) * (M / q) + 1 := by positivity
    rw [div_le_iff₀ hden] at h
    have key : a ^ r * q ≤ M * (2 * M ^ 2 + q ^ 2) * E := by
      have h2 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ M * q ^ 2)
      have e1 : a ^ r / (M * q) * (M * q ^ 2) = a ^ r * q := by field_simp
      have e2 : E * (2 * (M / q) * (M / q) + 1) * (M * q ^ 2) = M * (2 * M ^ 2 + q ^ 2) * E := by
        field_simp
      linarith
    have hq2 : q ^ 2 ≤ P ^ (2 * s) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ hq0.le hqP 2
    have hP2 : 1 ≤ P ^ (2 * s) := one_le_pow₀ hP1
    have hm2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
    have hX : 2 * M ^ 2 + q ^ 2 ≤ 3 * M ^ 2 * P ^ (2 * s) := by
      have t1 : P ^ (2 * s) ≤ M ^ 2 * P ^ (2 * s) := le_mul_of_one_le_left (by positivity) hm2
      have t2 : 2 * M ^ 2 ≤ 2 * M ^ 2 * P ^ (2 * s) := le_mul_of_one_le_right (by positivity) hP2
      linarith
    have hpp : P ^ (2 * s + 4) ≤ P ^ (r + 2 * s + 4) := pow_le_pow_right₀ hP1 (by omega)
    calc a ^ (r + s + 1) = a * (a ^ r * q) := by rw [hq]; ring
      _ ≤ P * (M * (2 * M ^ 2 + q ^ 2) * E) := mul_le_mul haP key (by positivity) (by linarith)
      _ ≤ P * (M * (3 * M ^ 2 * P ^ (2 * s)) * E) := by gcongr
      _ = 3 * c₁ ^ 3 * P ^ (2 * s + 4) * E := by rw [hM]; ring
      _ ≤ 3 * c₁ ^ 3 * P ^ (r + 2 * s + 4) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp (by positivity)) hE


theorem chartGap (ho : OdePathEscapeBound) {Nx g : ℕ} (A : Fin Nx → Fin g → MvPolynomial (Fin Nx) T)
    (B : Fin g → Fin Nx → T) (f : T) (r s : ℕ)
    (hB : ∀ i j, ∑ k, B i k * constantCoeff (A k j) = if i = j then f ^ r else 0) (S : Finset T) (hfS : f ∈ S)
    (hAS : ∀ k j m, m ∈ (A k j).support → (A k j).coeff m ∈ S) (hBS : ∀ i k, B i k ∈ S) (D : ℕ)
    (hD : ∀ k j, (A k j).support.card ≤ D) (σ : T →ₐ[ℂ] ℂ) (hσ : σ f ≠ 0) (v : Fin g → ℂ)
    (U : Set (Fin g → ℂ)) (co : (Fin g → ℂ) → Fin Nx → ℂ) (hU : IsOpen U)
    (h0 : (0 : Fin g → ℂ) ∈ U ∧ co 0 = 0) (hv : v ∈ U ∧ co v = 0)
    (hd : ∀ w ∈ U, HasFDerivAt co ((σ f ^ s)⁻¹ • matCLM A σ.toRingHom (co w)) w)
    (hcl : IsClosed {w | w ∈ U ∧ ‖co w‖ ≤ 1}) (hv0 : v ≠ 0) :
    ‖σ (f ^ (r + s + 1))‖ ≤ 3 * (((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1)) ^ 3 * pw σ S ^ (r + 2 * s + 4) * ‖v‖ := by
  set P := pw σ S with hPdef
  have hP1 : 1 ≤ P := one_le_pointWeight σ S
  set c₁ : ℝ := ((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1) with hc₁
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ Nx := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hc1 : 1 ≤ c₁ := by
    have h1 : 1 ≤ ((g : ℝ) + 1) * ((Nx : ℝ) + 1) := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1) := mul_le_mul h1 (by linarith) zero_le_one (by linarith)
  set M := c₁ * P with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hM0 : 0 < M := by linarith
  have hgD : (g : ℝ) * (D * P) ≤ M := by
    have : (g : ℝ) * D ≤ c₁ := by
      have e1 : (g : ℝ) * D ≤ ((g : ℝ) + 1) * ((D : ℝ) + 1) := by nlinarith
      have e2 : ((g : ℝ) + 1) * ((D : ℝ) + 1) ≤ c₁ := by
        rw [hc₁]; nlinarith [mul_nonneg (add_nonneg hg0 zero_le_one) (add_nonneg hD0 zero_le_one)]
      linarith
    calc (g : ℝ) * (D * P) = (g * D) * P := by ring
      _ ≤ c₁ * P := mul_le_mul_of_nonneg_right this (by linarith)
  have hNP : (Nx : ℝ) * P ≤ M := by
    have : (Nx : ℝ) ≤ c₁ := by
      rw [hc₁]
      have e1 : (Nx : ℝ) + 1 ≤ ((g : ℝ) + 1) * ((Nx : ℝ) + 1) := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hent : ∀ k j, cnorm σ.toRingHom (A k j) ≤ D * P := fun k j => by
    unfold cnorm
    calc ∑ m ∈ (A k j).support, ‖σ.toRingHom ((A k j).coeff m)‖ ≤ ∑ _m ∈ (A k j).support, P :=
          Finset.sum_le_sum fun m hm => norm_le_pointWeight σ (hAS k j m hm)
      _ = (A k j).support.card * P := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * P := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD k j)) (by linarith)
  have hmat : ∀ z w, matCLM A σ.toRingHom z w = (Matrix.of fun k j => eval₂ σ.toRingHom z (A k j)).mulVec w :=
    fun z w => rfl
  have hA : ∀ z, ‖z‖ ≤ 1 → ‖matCLM A σ.toRingHom z‖ ≤ M := fun z hz =>
    ContinuousLinearMap.opNorm_le_bound _ hM0.le fun w => by
      rw [hmat]
      refine (mulVec_norm_le _ (D * P) (by positivity) (fun k j => (eval_norm_le _ _ z hz).trans (hent k j)) w).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
  have hLip : ∀ z, ‖z‖ ≤ 1 → ‖matCLM A σ.toRingHom z - matCLM A σ.toRingHom 0‖ ≤ M * ‖z‖ := fun z hz =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
      rw [ContinuousLinearMap.sub_apply, hmat, hmat, ← Matrix.sub_mulVec]
      refine (mulVec_norm_le _ (D * P * ‖z‖) (by positivity) (fun k j => ?_) w).trans ?_
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact (eval_sub_norm_le _ _ z hz).trans (mul_le_mul_of_nonneg_right (hent k j) (norm_nonneg z))
      · have : (g : ℝ) * (D * P * ‖z‖) ≤ M * ‖z‖ := by
          rw [← mul_assoc, ← mul_assoc]
          have := mul_le_mul_of_nonneg_right hgD (norm_nonneg z)
          linarith [show (g : ℝ) * D * P * ‖z‖ = g * (D * P) * ‖z‖ by ring]
        exact mul_le_mul_of_nonneg_right this (norm_nonneg w)
  set a := ‖σ f‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hσ
  have haP : a ≤ P := norm_le_pointWeight σ hfS
  set q := a ^ s with hq
  have hq0 : 0 < q := pow_pos ha0 s
  have hqP : q ≤ P ^ s := pow_le_pow_left₀ ha0.le haP s
  have hBσ : ∀ y, ‖(Matrix.of fun i k => σ (B i k)).mulVec y‖ ≤ Nx * P * ‖y‖ := fun y =>
    mulVec_norm_le _ P (by linarith) (fun i k => by simp only [Matrix.of_apply]; exact norm_le_pointWeight σ (hBS i k)) y
  have hBA : (Matrix.of fun i k => σ (B i k)) * (Matrix.of fun k j => eval₂ σ.toRingHom 0 (A k j)) =
      (σ f ^ r) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
    ext i j
    have e := congrArg σ (hB i j)
    simp only [map_sum, map_mul] at e
    simp only [Matrix.mul_apply, Matrix.of_apply, eval_zero_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, e]
    split_ifs <;> simp
  have hlow0 : ∀ w, a ^ r * ‖w‖ ≤ M * ‖matCLM A σ.toRingHom 0 w‖ := fun w => by
    have key : (σ f ^ r) • w = (Matrix.of fun i k => σ (B i k)).mulVec
        ((Matrix.of fun k j => eval₂ σ.toRingHom 0 (A k j)).mulVec w) := by
      rw [Matrix.mulVec_mulVec, hBA, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 := hBσ ((Matrix.of fun k j => eval₂ σ.toRingHom 0 (A k j)).mulVec w)
    rw [← key, norm_smul, norm_pow] at h1
    rw [hmat]
    exact h1.trans (mul_le_mul_of_nonneg_right hNP (norm_nonneg _))
  have hcn : ‖(σ f ^ s)⁻¹‖ = q⁻¹ := by rw [norm_inv, norm_pow]
  have gap := exitGap ho (fun z => (σ f ^ s)⁻¹ • matCLM A σ.toRingHom z) (M / q) (M / q) (a ^ r / (M * q)) v U co
    (div_pos hM0 hq0) (div_pos (pow_pos ha0 r) (mul_pos hM0 hq0)) (div_pos hM0 hq0).le
    (fun z hz => by
      rw [norm_smul, hcn, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hA z hz) (inv_nonneg.2 hq0.le))
    (fun z hz => by
      rw [show (σ f ^ s)⁻¹ • matCLM A σ.toRingHom z - (σ f ^ s)⁻¹ • matCLM A σ.toRingHom 0 = (σ f ^ s)⁻¹ • (matCLM A σ.toRingHom z - matCLM A σ.toRingHom 0) from (smul_sub _ _ _).symm, norm_smul, hcn, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLip z hz) (inv_nonneg.2 hq0.le))
    (fun w => by
      rw [ContinuousLinearMap.smul_apply, norm_smul, hcn]
      have := hlow0 w
      rw [show a ^ r / (M * q) * ‖w‖ = q⁻¹ * (a ^ r * ‖w‖ / M) by field_simp]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hq0.le)
      rw [div_le_iff₀ hM0]; linarith)
    hU h0 hv hd hcl hv0
  have hE : 0 ≤ ‖v‖ := norm_nonneg v
  have hnorm : ‖σ (f ^ (r + s + 1))‖ = a ^ (r + s + 1) := by rw [map_pow, norm_pow]
  rw [hnorm]
  exact arithGap a P q M c₁ ‖v‖ r s ha0 haP hP1 hc1 rfl hE rfl gap

end ChartPeriodGap
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Metric
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification.FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def eqvIdx (F : Type) [Field F] [NumberField F] [IsCMField F] : Fin (domainDim F) ≃ InfinitePlace F × Fin 2 × Fin 2 :=
  Fintype.equivOfCardEq (by simp [domainDim, Fintype.card_prod]; ring)

def flatTauCoord₂ (Z : Frame₃ F) : Fin (domainDim F) → ℂ := fun k => matrixTauCoord₂ (Z (eqvIdx F k).1) (eqvIdx F k).2.1 (eqvIdx F k).2.2

def IsBottomBlockInvertible (Z : Frame₃ F) : Prop := ∀ w, (Z w).toRows₂.det ≠ 0

theorem matrixTauCoord_eq_of_flatTauCoord_eq₂ {Z Z' : Frame₃ F} (h : flatTauCoord₂ Z = flatTauCoord₂ Z') (w : InfinitePlace F) : matrixTauCoord₂ (Z w) = matrixTauCoord₂ (Z' w) := by
  ext a b
  have := congrFun h ((eqvIdx F).symm (w, a, b))
  simpa [flatTauCoord₂] using this

theorem exists_changeFrame_of_flatTauCoord_eq {Z Z' : Frame₃ F} (h1 : IsBottomBlockInvertible Z) (h2 : IsBottomBlockInvertible Z') (e : flatTauCoord₂ Z = flatTauCoord₂ Z') :
    ∃ h : PlacewiseMatrixTwo F, detProd h ≠ 0 ∧ Z' = changeFrame₃ Z h := by
  refine ⟨fun w => (Z w).toRows₂⁻¹ * (Z' w).toRows₂, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun w _ => det_inv_mul_ne _ _ (h1 w) (h2 w)
  · funext w
    exact eq_mul_of_matrixTauCoord_eq₂ _ _ (h1 w) (h2 w) (matrixTauCoord_eq_of_flatTauCoord_eq₂ e w)

theorem flatTauCoord_changeFrame (Z : Frame₃ F) {h : PlacewiseMatrixTwo F} (hh : ∀ w, (h w).det ≠ 0) : flatTauCoord₂ (changeFrame₃ Z h) = flatTauCoord₂ Z := by
  funext k
  simp only [flatTauCoord₂, changeFrame₃]
  rw [matrixTauCoord_mul₂ _ _ (hh _)]

theorem toRows₂_mul (z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) : (z * h).toRows₂ = z.toRows₂ * h := by
  ext a b; simp [Matrix.mul_apply, toRows₂]

theorem isBottomBlockInvertible_of_chg {Z : Frame₃ F} {h : PlacewiseMatrixTwo F} (hZ : IsBottomBlockInvertible (changeFrame₃ Z h)) : IsBottomBlockInvertible Z := by
  intro w hw
  apply hZ w
  simp only [changeFrame₃, toRows₂_mul, det_mul, hw, zero_mul]

theorem isBottomBlockInvertible_of_neg {Z : Frame₃ F} (hZ : IsNeg Z) : IsBottomBlockInvertible Z := fun w => det_ne_of_neg _ (hZ w)

theorem matrixTauCoord_apply (z : Matrix RankFourIndex (Fin 2) ℂ) (a b : Fin 2) : matrixTauCoord₂ z a b =
    ∑ c, z (Sum.inl a) c * ((z (Sum.inr 0) 0 * z (Sum.inr 1) 1 - z (Sum.inr 0) 1 * z (Sum.inr 1) 0)⁻¹ *
      !![z (Sum.inr 1) 1, -z (Sum.inr 0) 1; -z (Sum.inr 1) 0, z (Sum.inr 0) 0] c b) := by
  simp only [matrixTauCoord₂, Matrix.mul_apply, inv_def, adjugate_fin_two, det_fin_two, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul]
  rfl

theorem differentiableAt_matrixTauCoord₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Matrix RankFourIndex (Fin 2) ℂ) (x : E)
    (hV : ∀ i j, DifferentiableAt ℂ (fun p => V p i j) x) (hd : (V x).toRows₂.det ≠ 0) (a b : Fin 2) :
    DifferentiableAt ℂ (fun p => matrixTauCoord₂ (V p) a b) x := by
  rw [det_fin_two] at hd
  simp only [toRows₂] at hd
  simp only [matrixTauCoord_apply, Fin.sum_univ_two]
  have h0 : DifferentiableAt ℂ (fun p => (V p (Sum.inr 0) 0 * V p (Sum.inr 1) 1 -
      V p (Sum.inr 0) 1 * V p (Sum.inr 1) 0)⁻¹) x :=
    (((hV _ _).mul (hV _ _)).sub ((hV _ _).mul (hV _ _))).inv hd
  fin_cases b <;> simp only [of_apply, cons_val', cons_val_zero, cons_val_one, head_cons, empty_val',
    cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first | exact h0 | exact hV _ _ | apply DifferentiableAt.add | apply DifferentiableAt.mul |
      apply DifferentiableAt.neg)

def frameEntryCLM₃ (w : InfinitePlace F) (i : RankFourIndex) (j : Fin 2) : Frame₃ F →L[ℂ] ℂ :=
  { toFun := fun Z => Z w i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

theorem differentiableAt_flatTauCoord₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Frame₃ F) (x : E)
    (hV : DifferentiableAt ℂ V x) (hd : IsBottomBlockInvertible (V x)) : DifferentiableAt ℂ (fun p => flatTauCoord₂ (V p)) x := by
  rw [differentiableAt_pi]
  intro k
  exact differentiableAt_matrixTauCoord₂ (fun p => V p (eqvIdx F k).1) x (fun i j => (frameEntryCLM₃ (eqvIdx F k).1 i j).differentiableAt.comp x hV) (hd _) _ _

end UniformisedCompactification.FlatFrameCoordinates
end
end
section
open NumberField Matrix Filter Topology Metric
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification.FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem locInv (ho : Osgood) {n : ℕ} (g : (Fin n → ℂ) → (Fin n → ℂ)) {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hi : Set.InjOn g (ball 0 r)) :
    ∃ (O : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (Fin n → ℂ)), IsOpen O ∧ g 0 ∈ O ∧ ψ (g 0) = 0 ∧
      DifferentiableOn ℂ ψ O ∧ ∀ x ∈ O, ψ x ∈ ball (0 : Fin n → ℂ) r ∧ g (ψ x) = x := by
  have hdet := ho n (ball 0 r) g isOpen_ball hg hi
  have hc := UnitarySimilitudeShimura.HolomorphicSmoothness.hol_contDiffOn isOpen_ball hg
  have hs : ∀ z (hz : z ∈ ball (0 : Fin n → ℂ) r), HasStrictFDerivAt g
      ((LinearMap.equivOfDetNeZero _ (hdet z hz)).toContinuousLinearEquiv : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) z :=
    fun z hz => by
      have := (hc.contDiffAt (isOpen_ball.mem_nhds hz)).hasStrictFDerivAt (by simp)
      have e : ((LinearMap.equivOfDetNeZero _ (hdet z hz)).toContinuousLinearEquiv :
          (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = fderiv ℂ g z := ContinuousLinearMap.ext fun v => rfl
      rw [e]; exact this
  have h0 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r := mem_ball_self hr
  set P := (hs 0 h0).toOpenPartialHomeomorph g with hP
  have hPc : ⇑P = g := (hs 0 h0).toOpenPartialHomeomorph_coe
  have hsrc : (0 : Fin n → ℂ) ∈ P.source := (hs 0 h0).mem_toOpenPartialHomeomorph_source
  have htg : g 0 ∈ P.target := (hs 0 h0).image_mem_toOpenPartialHomeomorph_target
  have hl : P.symm (g 0) = 0 := by
    have := P.left_inv hsrc
    rwa [hPc] at this
  refine ⟨P.target ∩ P.symm ⁻¹' ball 0 r, P.symm, P.isOpen_inter_preimage_symm isOpen_ball,
    ⟨htg, by simp only [Set.mem_preimage, hl, h0]⟩, hl, ?_, fun x hx => ⟨hx.2, ?_⟩⟩
  · intro x hx
    have hz := hx.2
    have hd := (hs _ hz).hasFDerivAt
    have hd' : HasFDerivAt (⇑P) ((LinearMap.equivOfDetNeZero _ (hdet _ hz)).toContinuousLinearEquiv :
        (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (P.symm x) := by rw [hPc]; exact hd
    exact (P.hasFDerivAt_symm hx.1 hd').differentiableAt.differentiableWithinAt
  · have := P.right_inv hx.1
    rwa [hPc] at this

theorem differentiableAt_frame_of_entries₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Frame₃ F) (x : E)
    (h : ∀ w i j, DifferentiableAt ℂ (fun p => V p w i j) x) : DifferentiableAt ℂ V x := by
  have : DifferentiableAt ℂ (fun p => (fun w i j => V p w i j : InfinitePlace F → RankFourIndex → Fin 2 → ℂ)) x :=
    differentiableAt_pi.2 fun w => differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => h w i j
  exact this

def placewiseMatrixEntryCLM (w : InfinitePlace F) (a b : Fin 2) : PlacewiseMatrixTwo F →L[ℂ] ℂ :=
  { toFun := fun ζ => ζ w a b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

theorem act_diff (g : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) : DifferentiableAt ℂ (fun Z' : Frame₃ F => actF g Z') Z := by
  refine differentiableAt_frame_of_entries₂ _ _ fun w i j => ?_
  simp only [actF, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (frameEntryCLM₃ w k j).differentiableAt.const_mul _

theorem actStd_diff (g : Matrix RankFourIndex RankFourIndex F) (ζ : PlacewiseMatrixTwo F) :
    DifferentiableAt ℂ (fun ζ' : PlacewiseMatrixTwo F => actF g (standardFrame₂ ζ')) ζ := by
  refine differentiableAt_frame_of_entries₂ _ _ fun w i j => ?_
  simp only [actF, standardFrame₂, Matrix.mul_apply, Fintype.sum_sum_type, fromRows_apply_inl, fromRows_apply_inr]
  exact (DifferentiableAt.fun_sum fun k _ => (placewiseMatrixEntryCLM w k j).differentiableAt.const_mul _).add
    (differentiableAt_const _)

end UniformisedCompactification.FlatFrameCoordinates
end
end
