import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open NumberField IsDedekindDomain Polynomial
open scoped Pointwise

namespace Decomposition

section extension
variable {L A K κ : Type} [Field L] [Field A] [Algebra L A] [NontriviallyNormedField K]
  [Algebra L K] [NormedField κ] [NormedAlgebra K κ] {θ φ : A →+* κ}
  (hL : DenseRange (algebraMap L K))
  (hθ : ∀ x : L, θ (algebraMap L A x) = algebraMap K κ (algebraMap L K x))
include hL hθ

theorem denseRange [IsAlgClosed A] [Algebra.IsAlgebraic K κ] : DenseRange θ := by
  refine Metric.denseRange_iff.2 fun a δ hδ => ?_
  have ha := Algebra.IsIntegral.isIntegral (R := K) a
  have hε : 0 < (δ / max ‖a‖ 1) ^ (minpoly K a).natDegree / ((minpoly K a).natDegree + 1) := by
    positivity
  obtain ⟨g, hg, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hL (minpoly.monic ha) hε
  have hmap : (g.map (algebraMap L K)).map (algebraMap K κ) = (g.map (algebraMap L A)).map θ := by
    ext n
    simp [hθ]
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval K a)
    (minpoly.monic ha) (hg.map _) (hdeg ▸ g.natDegree_map _) hcoeff
    (hmap ▸ (IsAlgClosed.splits _).map θ)
  rw [aroots_def, hmap, (IsAlgClosed.splits _).roots_map, Multiset.mem_map] at hb
  obtain ⟨y, -, rfl⟩ := hb
  rw [mul_div_cancel₀ _ (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) (minpoly.natDegree_pos ha).ne',
    div_mul_cancel₀ _ (by positivity)] at hab
  exact ⟨y, by rwa [dist_eq_norm]⟩

theorem exists_algEquiv [IsAlgClosed A] [Normal K κ]
    (hφ : ∀ x : L, φ (algebraMap L A x) = algebraMap K κ (algebraMap L K x))
    (h : ∀ y, ‖θ y‖ < 1 → ‖φ y‖ < 1) : ∃ g : κ ≃ₐ[K] κ, ∀ y, g (θ y) = φ y := by
  let _ := NormedField.induced A κ θ θ.injective
  have hind : IsUniformInducing θ := ⟨rfl⟩
  have hdense := denseRange hL hθ
  have hcont : UniformContinuous φ := by
    refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    obtain ⟨c, hpos, hlt⟩ : ∃ c, ‖algebraMap L K c‖ ∈ Set.Ioo 0 ε :=
      hL.exists_mem_open (isOpen_Ioo.preimage continuous_norm) (NormedField.exists_norm_lt K hε)
    refine ⟨_, hpos, fun {x y} (hxy : dist (θ x) (θ y) < _) => lt_trans ?_ hlt⟩
    have := h ((x - y) / algebraMap L A c)
    simp only [map_div₀, hθ, hφ, norm_div, norm_algebraMap', div_lt_one hpos, map_sub,
      ← dist_eq_norm] at this
    exact this hxy
  have hf : UniformContinuous (UniformSpace.Completion.coeRingHom.comp φ) :=
    (UniformSpace.Completion.uniformContinuous_coe κ).comp hcont
  obtain ⟨f, hfc, hfθ⟩ : ∃ f : κ →+* UniformSpace.Completion κ, Continuous f ∧ ∀ y, f (θ y) = φ y :=
    ⟨IsDenseInducing.extendRingHom hind hdense hf,
      (uniformContinuous_uniformly_extend hind hdense hf).continuous,
      uniformly_extend_of_ind hind hdense hf⟩
  have hK (c : K) : f (algebraMap K κ c) = (algebraMap K κ c : κ) :=
    hL.induction_on c (isClosed_eq (hfc.comp (continuous_algebraMap K κ))
      ((UniformSpace.Completion.continuous_coe κ).comp (continuous_algebraMap K κ)))
      fun x => by rw [← hθ, hfθ, hθ, hφ]
  let f' : κ →ₐ[K] UniformSpace.Completion κ := ⟨f, hK⟩
  exact ⟨f'.restrictNormal' κ, fun y => (algebraMap κ (UniformSpace.Completion κ)).injective
    ((f'.restrictNormal_commutes κ (θ y)).trans (hfθ y))⟩

omit hL in
theorem exists_restrict [Normal L A] (g : κ ≃ₐ[K] κ) : ∃ σ : A ≃ₐ[L] A, ∀ y, θ (σ y) = g (θ y) := by
  let _ := θ.toAlgebra
  let _ := ((algebraMap K κ).comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L K κ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L A κ := .of_algebraMap_eq fun x => (hθ x).symm
  exact ⟨_, (g.restrictScalars L).restrictNormal_commutes A⟩

end extension

section prime
variable {A κ : Type} [Field A] [NormedField κ] [IsUltrametricDist κ] (θ : A →+* κ)

variable (κ) in
def integers : ValuationSubring κ := NormedField.valuation.valuationSubring

theorem mem_integers {x : κ} : x ∈ integers κ ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem actsAsPower_iff_norm {q : ℕ} {g : κ → κ} :
    ActsAsPower (integers κ) q g ↔ ∀ x, ‖x‖ ≤ 1 → ‖g x - x ^ q‖ < 1 :=
  forall₂_congr fun _ _ =>
    (NormedField.valuation (K := κ)).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm

theorem norm_add_lt_one {x y : κ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

omit [IsUltrametricDist κ] in
theorem norm_mul_lt_one {x y : κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 :=
  (norm_mul x y).trans_lt ((mul_le_of_le_one_left (norm_nonneg y) hx).trans_lt hy)

theorem norm_le_one (x : 𝓞 A) : ‖θ x‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := κ))).mem_of_integral
    (map_isIntegral_int θ x.isIntegral_coe).tower_top

def prime : Ideal (𝓞 A) where
  carrier := {x | ‖θ x‖ < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by simpa using norm_add_lt_one (x := θ x) (y := θ y) hx hy
  smul_mem' c x hx := by simpa using norm_mul_lt_one (y := θ x) (norm_le_one θ c) hx

variable {θ}

theorem mem_prime {x : 𝓞 A} : x ∈ prime θ ↔ ‖θ x‖ < 1 := Iff.rfl

theorem norm_eq_one {x : 𝓞 A} (h : x ∉ prime θ) : ‖θ x‖ = 1 :=
  (norm_le_one θ x).antisymm (not_lt.1 h)

instance isPrime_prime : (prime θ).IsPrime where
  ne_top' := by simp [Ideal.eq_top_iff_one, mem_prime]
  mem_or_mem' h := or_iff_not_imp_left.2 fun hx => by simpa [mem_prime, norm_eq_one hx] using h

theorem exists_fraction [CharZero A] [Algebra.IsAlgebraic ℚ A] {y : A} (hy : ‖θ y‖ ≤ 1) :
    ∃ a b : 𝓞 A, b ∉ prime θ ∧ y * b = a := by
  obtain ⟨M, _, _, i, y, rfl⟩ :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (i : M →+* A) (z : M), i z = y :=
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) y)
    ⟨IntermediateField.adjoin ℚ {y}, inferInstance, ⟨⟩, algebraMap _ _,
      IntermediateField.AdjoinSimple.gen ℚ y, rfl⟩
  suffices ∃ a b : 𝓞 M, b ∉ prime (θ.comp i) ∧ y * b = a by
    obtain ⟨a, b, hb, h⟩ := this
    exact ⟨RingOfIntegers.mapRingHom i a, RingOfIntegers.mapRingHom i b, hb,
      (map_mul i _ _).symm.trans (congrArg i h)⟩
  by_cases hbot : prime (θ.comp i) = ⊥
  · obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 M)) y
    exact ⟨a, b, by simp [hbot], h⟩
  obtain ⟨a, b, h | h⟩ :=
    HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨_, isPrime_prime, hbot⟩ y
  · exact ⟨a, b, b.2, h⟩
  · refine ⟨b, a, fun ha => b.2 (mem_prime.2 ?_), h⟩
    rw [RingOfIntegers.coe_eq_algebraMap, ← h, map_mul]
    exact norm_mul_lt_one hy ha

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem norm_lt_one_of_prime_eq {φ : A →+* κ} (h : prime θ = prime φ) (y : A) (hy : ‖θ y‖ < 1) :
    ‖φ y‖ < 1 := by
  obtain ⟨a, b, hb, hab⟩ := exists_fraction hy.le
  have ha : a ∈ prime θ := by rwa [mem_prime, ← hab, map_mul, norm_mul, norm_eq_one hb, mul_one]
  rw [h] at ha hb
  rwa [mem_prime, ← hab, map_mul, norm_mul, norm_eq_one hb, mul_one] at ha

theorem exists_norm_sub_lt_one (hθ : DenseRange θ) (hmax : (prime θ).IsMaximal) {x : κ}
    (hx : ‖x‖ ≤ 1) : ∃ c : 𝓞 A, ‖x - θ c‖ < 1 := by
  obtain ⟨y, hxy⟩ := hθ.exists_dist_lt x one_pos
  rw [dist_eq_norm] at hxy
  have hy : ‖θ y‖ ≤ 1 := by
    simpa [mem_integers] using sub_mem (mem_integers.2 hx) (mem_integers.2 hxy.le)
  obtain ⟨a, b, hb, hab⟩ := exists_fraction hy
  obtain ⟨b', m, hm, h⟩ := hmax.exists_inv hb
  refine ⟨a * b', ?_⟩
  convert norm_add_lt_one hxy (norm_mul_lt_one hy (mem_prime.1 hm)) using 2
  simp only [eq_sub_of_add_eq' h, map_mul, map_sub, map_one]
  simp only [← RingOfIntegers.coe_eq_algebraMap, ← hab, map_mul]
  ring

theorem actsAsPower_iff (hθ : DenseRange θ) (hmax : (prime θ).IsMaximal) (g : κ →+* κ)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (q : ℕ) :
    ActsAsPower (integers κ) q g ↔ ∀ c : 𝓞 A, ‖g (θ c) - θ c ^ q‖ < 1 := by
  refine actsAsPower_iff_norm.trans ⟨fun h c => h _ (norm_le_one θ c), fun h x hx => ?_⟩
  obtain ⟨c, hc⟩ := exists_norm_sub_lt_one hθ hmax hx
  have hpow : ‖θ c ^ q - x ^ q‖ < 1 := by
    rw [norm_sub_rev, ← geom_sum₂_mul]
    exact norm_mul_lt_one (mem_integers.1 <| sum_mem fun _ _ => mul_mem
      (pow_mem (mem_integers.2 hx) _) (pow_mem (mem_integers.2 (norm_le_one θ c)) _)) hc
  simpa using norm_add_lt_one (norm_add_lt_one ((hg _).trans_lt hc) (h c)) hpow

end prime

theorem exists_restriction {L K κ : Type} [Field L] [NumberField L] [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra L K] [NormedField κ] [NormedAlgebra K κ]
    [IsUltrametricDist κ] [Normal K κ] (w : Place L) (θ : AlgebraicClosure L →+* κ)
    (hL : DenseRange (algebraMap L K)) (hw : ∀ x : 𝓞 L, ‖algebraMap L K x‖ < 1 ↔ x ∈ w.asIdeal)
    (hθ : ∀ x : L, θ (algebraMap L _ x) = algebraMap K κ (algebraMap L K x)) :
    ∃ res : (κ ≃ₐ[K] κ) → GaloisGroup L, (∀ g y, θ (res g y) = g (θ y)) ∧
      (∀ g : κ ≃ₐ[K] κ, ActsAsPower (integers κ) 1 g → IsInertia w (res g)) ∧
      ∀ (q : ℕ) (σ : GaloisGroup L) (𝔓 : Ideal (𝓞 (AlgebraicClosure L))), 0 < q → 𝔓.IsPrime →
        𝔓.LiesOver w.asIdeal → (∀ x, σ • x - x ^ q ∈ 𝔓) →
        ∃ g, IsConj (res g) σ ∧ ActsAsPower (integers κ) q g := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure L) := .trans ℚ L _
  have hover : (prime θ).LiesOver w.asIdeal := ⟨Ideal.ext fun x => by
    rw [← hw, ← norm_algebraMap' κ, ← hθ]
    rfl⟩
  choose res hres using exists_restrict hθ
  have key (g : κ ≃ₐ[K] κ) (q : ℕ) :
      ActsAsPower (integers κ) q g ↔ ∀ x, res g • x - x ^ q ∈ prime θ := by
    refine (actsAsPower_iff (denseRange hL hθ) (.of_liesOver_isMaximal _ w.asIdeal) g
      (fun x => ?_) q).trans (forall_congr' fun x => ?_)
    · simp only [NormedAlgebra.norm_eq_spectralNorm K (L := κ)]
      exact (spectralNorm_eq_of_equiv g x).symm
    · rw [RingHom.coe_coe, ← hres, ← map_pow θ, ← map_sub θ]
      rfl
  refine ⟨res, hres, fun g hg => ⟨_, isPrime_prime, hover, by simpa using (key g 1).1 hg⟩,
    fun q σ 𝔓 hq _ _ hσ => ?_⟩
  obtain ⟨σ', hconj, hσ'⟩ : ∃ σ', IsConj σ σ' ∧ ∀ x, σ' • x - x ^ q ∈ prime θ := by
    obtain ⟨τ, hτ⟩ := Galois.exists_smul_eq_of_liesOver w 𝔓 (prime θ)
    refine ⟨_, isConj_iff.2 ⟨τ, rfl⟩, fun x => ?_⟩
    rw [hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul, mul_smul,
      inv_smul_smul]
    exact hσ _
  have hprime : prime θ = prime (θ.comp (σ' : AlgebraicClosure L →+* AlgebraicClosure L)) := by
    ext x
    rw [← isPrime_prime.pow_mem_iff_mem q hq, ← (prime θ).add_mem_iff_right (hσ' x), sub_add_cancel]
    rfl
  obtain ⟨g, hg⟩ := exists_algEquiv hL hθ (fun x => by simp [hθ]) (norm_lt_one_of_prime_eq hprime)
  obtain rfl : res g = σ' := AlgEquiv.ext fun y => θ.injective ((hres g y).trans (hg y))
  exact ⟨g, hconj.symm, (key g q).2 hσ'⟩

end Decomposition

theorem decompositionGroup : DecompositionGroup := by
  intro L κ _ _ w _ _ _ θ hθ
  let _ := Valued.toNontriviallyNormedField (w.adicCompletion L) (WithZero (Multiplicative ℤ))
  let _ := spectralNorm.normedField (w.adicCompletion L) κ
  let _ := spectralNorm.normedAlgebra (w.adicCompletion L) κ
  have : IsUltrametricDist κ := .of_normedAlgebra (w.adicCompletion L)
  obtain ⟨res, hres, hinertia, hconj⟩ := Decomposition.exists_restriction (K := w.adicCompletion L)
    w θ (w.denseRange_algebraMap L) (FinitePlace.norm_lt_one_iff_mem L w) hθ
  refine ⟨Decomposition.integers κ, res, ?_, hres, hinertia,
    fun σ ⟨𝔓, hp, hw, h⟩ => hconj 1 σ 𝔓 one_pos hp hw (by simpa using h),
    fun σ ⟨𝔓, hp, hw, h⟩ => hconj _ σ 𝔓 (NumberField.HeightOneSpectrum.one_lt_absNorm w).le hp hw h⟩
  ext x
  rw [ValuationSubring.mem_comap, Decomposition.mem_integers, norm_algebraMap']
  exact Valued.toNormedField.norm_le_one_iff

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
