import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RealPresentations
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComplexStructure
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.AnalyticData
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ExponentialNaturality
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
section
open NumberField Matrix Complex
open scoped Real
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace Pres
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ}
  {d : o.X.Lie} {ex : d.V →+ o.X.P ℂ} {x x' : GUa F} {K K' : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d.V} {q q' : ℚ}
theorem infinitePlaceEmbedding_injective₂ : Function.Injective (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) := fun a b h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  funext j
  exact w.embedding.injective (congrFun (congrFun h w) j)
def kEmb (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d.V) : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ d.V := K.toAddMonoidHom.comp UnIff.archimedeanEmbeddingAddHom
theorem kEmb_apply (y : UnitaryLift.EvenUnitaryIndex 2 → F) : kEmb K y = K (archimedeanEmbeddingVector₂ y) := rfl
theorem k_nsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : K (archimedeanEmbeddingVector₂ (n • y)) = n • K (archimedeanEmbeddingVector₂ y) := map_nsmul (kEmb K) n y
theorem k_add (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : K (archimedeanEmbeddingVector₂ (y + y')) = K (archimedeanEmbeddingVector₂ y) + K (archimedeanEmbeddingVector₂ y') := map_add (kEmb K) y y'
theorem k_sub (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : K (archimedeanEmbeddingVector₂ (y - y')) = K (archimedeanEmbeddingVector₂ y) - K (archimedeanEmbeddingVector₂ y') := map_sub (kEmb K) y y'
theorem k_inj (hP : Pres c o d ex x K q) {a b : UnitaryLift.EvenUnitaryIndex 2 → F} (h : K (archimedeanEmbeddingVector₂ a) = K (archimedeanEmbeddingVector₂ b)) : a = b :=
  infinitePlaceEmbedding_injective₂ (hP.bij.1 h)
theorem div_nat {n : ℕ} (hn : 0 < n) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : n • ((n : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem cancel_nat {n : ℕ} (hn : 0 < n) {a b : UnitaryLift.EvenUnitaryIndex 2 → F} (h : n • a = n • b) : a = b := by
  have e : ∀ z : UnitaryLift.EvenUnitaryIndex 2 → F, (n : ℚ)⁻¹ • n • z = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [← e a, h, e]
theorem exLift (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') (y : UnitaryLift.EvenUnitaryIndex 2 → F) :
    ∃ y₂, K (archimedeanEmbeddingVector₂ y₂) = K' (archimedeanEmbeddingVector₂ y) := by
  obtain ⟨n, hn, h⟩ := UnIff.torsion_exists_nsmul_mem_adelicPointLattice c x' y
  obtain ⟨y₁, h1⟩ := hP.onto _ ((hP'.ker _).2 h)
  refine ⟨(n : ℚ)⁻¹ • y₁, ?_⟩
  have e : n • K (archimedeanEmbeddingVector₂ ((n : ℚ)⁻¹ • y₁)) = n • K' (archimedeanEmbeddingVector₂ y) := by rw [← k_nsmul, div_nat hn, h1, k_nsmul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at e
  exact smul_right_injective _ hn' e
theorem vanish (hP : Pres c o d ex x K q) (φ : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F)) (h : ∀ y, ex (K (archimedeanEmbeddingVector₂ (φ y))) = 0)
    (y : UnitaryLift.EvenUnitaryIndex 2 → F) : φ y = 0 := by
  have := UnitaryShimuraModels.PeriodMap₃.exp_zero hP.exp (v := K (archimedeanEmbeddingVector₂ (φ y))) fun n hn => by
    have e : φ y = n • φ ((n : ℚ)⁻¹ • y) := by rw [← map_nsmul, div_nat hn]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [e, k_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    exact h _
  refine infinitePlaceEmbedding_injective₂ (hP.bij.1 ?_)
  rw [this, show archimedeanEmbeddingVector₂ (0 : UnitaryLift.EvenUnitaryIndex 2 → F) = UnIff.archimedeanEmbeddingAddHom 0 from rfl, map_zero, map_zero]
theorem exG (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') :
    ∃ G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F, ∀ y, K (archimedeanEmbeddingVector₂ (G *ᵥ y)) = K' (archimedeanEmbeddingVector₂ y) := by
  choose g hg using exLift hP hP'
  have gadd : ∀ a b, g (a + b) = g a + g b := fun a b => k_inj hP (by rw [hg, k_add, k_add, hg, hg])
  let gA : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F) := AddMonoidHom.mk' g gadd
  have lin : ∀ (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex 2 → F), ex (K (archimedeanEmbeddingVector₂ (((c.eO b : 𝓞 F) : F) • y))) =
    UnitaryShimuraModels.orderActionOnPoints o.ι b (ex (K (archimedeanEmbeddingVector₂ y))) := hP.lin
  have lin' : ∀ (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex 2 → F), ex (K' (archimedeanEmbeddingVector₂ (((c.eO b : 𝓞 F) : F) • y))) =
    UnitaryShimuraModels.orderActionOnPoints o.ι b (ex (K' (archimedeanEmbeddingVector₂ y))) := hP'.lin
  have hO : ∀ (b : c.D.O) y, g (((c.eO b : 𝓞 F) : F) • y) = ((c.eO b : 𝓞 F) : F) • g y := fun b y => by
    let m : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F) := DistribSMul.toAddMonoidHom _ (((c.eO b : 𝓞 F) : F))
    have := vanish hP (gA.comp m - m.comp gA) (fun y => by
      change ex (K (archimedeanEmbeddingVector₂ (g (((c.eO b : 𝓞 F) : F) • y) - ((c.eO b : 𝓞 F) : F) • g y))) = 0
      rw [k_sub, map_sub, hg, lin', lin, hg, sub_self]) y
    exact sub_eq_zero.1 this
  have hF : ∀ (a : F) y, g (a • y) = a • g y := fun a y => by
    obtain ⟨n, o', hn, ho⟩ := UniformisationExists₃.int_mult a
    have hs : ∀ (z : UnitaryLift.EvenUnitaryIndex 2 → F), n • a • z = ((c.eO (c.eO.symm o') : 𝓞 F) : F) • z := fun z => by
      rw [RingEquiv.apply_symm_apply, ← ho, smul_assoc]
    refine cancel_nat hn ?_
    rw [show n • g (a • y) = gA (n • a • y) by rw [map_nsmul]; rfl, hs, hs]
    exact hO _ y
  let gL : (UnitaryLift.EvenUnitaryIndex 2 → F) →ₗ[F] (UnitaryLift.EvenUnitaryIndex 2 → F) := { toFun := g, map_add' := gadd, map_smul' := hF }
  exact ⟨LinearMap.toMatrix' gL, fun y => by rw [LinearMap.toMatrix'_mulVec]; exact hg y⟩
end Pres
namespace Pres
open _root_.UnitaryShimuraModels.Lvc
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ}
  {d : o.X.Lie} {ex : d.V →+ o.X.P ℂ} {x x' : GUa F} {K K' : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d.V} {q q' : ℚ}
theorem traceForm_cast_real (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : ((trS c y y' : ℚ) : ℝ) = UnIff.archimedeanRiemannForm c (archimedeanEmbeddingVector₂ y) (archimedeanEmbeddingVector₂ y') :=
  (UnIff.archimedeanRiemannForm_embedding_eq_trace c y y').symm
theorem traceForm_smul_smul (r r' : ℚ) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : trS c (r • y) (r' • y') = r * r' * trS c y y' := by
  have : ((trS c (r • y) (r' • y') : ℚ) : ℝ) = ((r * r' * trS c y y' : ℚ) : ℝ) := by
    rw [traceForm_cast_real, UnIff.archimedeanEmbeddingVector_smul, UnIff.archimedeanEmbeddingVector_smul, map_smul, map_smul]
    push_cast
    rw [traceForm_cast_real, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  exact_mod_cast this
theorem presentationEmbedding_nsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : twistedRationalEmbedding c x (n • y) = n • twistedRationalEmbedding c x y := map_nsmul (UnIff.thetaX c x) n y
theorem rat_zero {r : ℚ} (h : ∀ k : ℕ, 0 < k → ∃ z : ℤ, r / k = z) : r = 0 := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  simp only [Nat.cast_one, div_one] at hN
  subst hN
  obtain ⟨z, hz⟩ := h (N.natAbs + 1) (Nat.succ_pos _)
  have hk : ((N.natAbs + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have e : N = z * ((N.natAbs + 1 : ℕ) : ℤ) := by
    have : (N : ℚ) = ((z * ((N.natAbs + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_natCast]; exact (div_eq_iff hk).1 hz
    exact Int.cast_injective this
  have : N = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left z e.symm) (by rw [Int.abs_eq_natAbs]; omega)
  simp [this]
theorem pairStep (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') {G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F}
    (hG : ∀ y, K (archimedeanEmbeddingVector₂ (G *ᵥ y)) = K' (archimedeanEmbeddingVector₂ y)) {m : ℕ} (hm : 0 < m) {y y' : UnitaryLift.EvenUnitaryIndex 2 → F}
    (h : m • twistedRationalEmbedding c x' y ∈ c.D.Λ) (h' : m • twistedRationalEmbedding c x' y' ∈ c.D.Λ) :
    ∃ z : ℤ, (m : ℚ) * (q * trS c (G *ᵥ y) (G *ᵥ y') - q' * trS c y y') = z := by
  have mem : ∀ {t : UnitaryLift.EvenUnitaryIndex 2 → F}, m • twistedRationalEmbedding c x' t ∈ c.D.Λ → m • twistedRationalEmbedding c x (G *ᵥ t) ∈ c.D.Λ := fun {t} ht => by
    rw [← presentationEmbedding_nsmul] at ht ⊢
    have e : m • (G *ᵥ t) = G *ᵥ (m • t) := (mulVec_smul G m t).symm
    rw [e]
    exact (hP.ker _).1 (by rw [hG]; exact (hP'.ker _).2 ht)
  have tor : ∀ {t : UnitaryLift.EvenUnitaryIndex 2 → F}, m • twistedRationalEmbedding c x' t ∈ c.D.Λ → m • ex (K' (archimedeanEmbeddingVector₂ t)) = 0 := fun {t} ht => by
    rw [← presentationEmbedding_nsmul] at ht
    rw [← map_nsmul, ← k_nsmul]; exact (hP'.ker _).2 ht
  have w1 := hP.weil m _ _ hm (mem h) (mem h')
  have w2 := hP'.weil m _ _ hm h h'
  rw [hG, hG] at w1
  have := (W.existsUnique_weilPairing_value o.u.pol_isInvertible hm (tor h) (tor h')).unique w1 w2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
  refine ⟨n, ?_⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : (((m * (q * trS c (G *ᵥ y) (G *ᵥ y')) : ℚ) : ℂ)) = ((m * (q' * trS c y y') : ℚ) : ℂ) + n := by
    apply mul_left_cancel₀ h2
    rw [hn]; ring
  have e' : (m * (q * trS c (G *ᵥ y) (G *ᵥ y')) : ℚ) = (m * (q' * trS c y y') : ℚ) + n := by exact_mod_cast e
  rw [mul_sub, e']; ring
theorem simStep (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') {G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F}
    (hG : ∀ y, K (archimedeanEmbeddingVector₂ (G *ᵥ y)) = K' (archimedeanEmbeddingVector₂ y)) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) :
    q * trS c (G *ᵥ y) (G *ᵥ y') = q' * trS c y y' := by
  obtain ⟨n, hn, h⟩ := UnIff.torsion_exists_nsmul_mem_adelicPointLattice c x' y
  obtain ⟨n', hn', h'⟩ := UnIff.torsion_exists_nsmul_mem_adelicPointLattice c x' y'
  have hm := Nat.mul_pos hn hn'
  have key := rat_zero (r := ((n * n' : ℕ) : ℚ) * (q * trS c (G *ᵥ y) (G *ᵥ y') - q' * trS c y y')) fun k hk => by
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have sc : ∀ t : UnitaryLift.EvenUnitaryIndex 2 → F, (n * n' * k) • twistedRationalEmbedding c x' ((k : ℚ)⁻¹ • t) = (n * n') • twistedRationalEmbedding c x' t := fun t => by
      rw [mul_smul, ← presentationEmbedding_nsmul k, div_nat hk]
    obtain ⟨z, hz⟩ := pairStep hP hP' hG (Nat.mul_pos hm hk) (y := (k : ℚ)⁻¹ • y) (y' := (k : ℚ)⁻¹ • y')
      (by rw [sc, mul_comm n, mul_smul, ← presentationEmbedding_nsmul]; exact c.D.Λ.nsmul_mem h _)
      (by rw [sc, mul_smul, ← presentationEmbedding_nsmul]; exact c.D.Λ.nsmul_mem h' _)
    refine ⟨z, ?_⟩
    rw [← hz, mulVec_smul, mulVec_smul, traceForm_smul_smul, traceForm_smul_smul]
    push_cast
    field_simp
  have hn0 : ((n * n' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hn0)
theorem xi_ne : c.ξ ≠ 0 := fun h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := c.ξ_im w
  simp [h] at this
theorem form_zero {N : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F}
    (h : ∀ y y' : UnitaryLift.EvenUnitaryIndex 2 → F, Algebra.trace ℚ F (c.ξ * (star y ⬝ᵥ (N *ᵥ y'))) = 0) : N = 0 := by
  ext a b
  by_contra hab
  have h1 := h (Pi.single a 1) (Pi.single b (c.ξ * N a b)⁻¹)
  have e : star (Pi.single a 1 : UnitaryLift.EvenUnitaryIndex 2 → F) ⬝ᵥ (N *ᵥ Pi.single b (c.ξ * N a b)⁻¹) = N a b * (c.ξ * N a b)⁻¹ := by
    have hs : star (Pi.single a 1 : UnitaryLift.EvenUnitaryIndex 2 → F) = Pi.single a 1 := by
      funext j; by_cases hj : j = a
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    rw [hs, single_one_dotProduct]
    simp [mulVec, dotProduct, Pi.single_apply]
  have hN : N a b ≠ 0 := hab
  rw [e, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero xi_ne hN), ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap] at h1
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  simp at h1
  omega
theorem simMat {G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} (hq : q ≠ 0)
    (h : ∀ y y', q * trS c (G *ᵥ y) (G *ᵥ y') = q' * trS c y y') :
    Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G = ((q' / q : ℚ) : F) • UnitaryLift.EvenFormMatrix 2 F := by
  have e0 : ∀ y y' : UnitaryLift.EvenUnitaryIndex 2 → F, star (G *ᵥ y) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ (G *ᵥ y')) =
      star y ⬝ᵥ ((Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G) *ᵥ y') := fun y y' => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have key := form_zero (c := c) (N := q • (Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G) - q' • UnitaryLift.EvenFormMatrix 2 F) fun y y' => by
    have := h y y'
    simp only [trS, e0] at this
    rw [sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, mul_sub,
      mul_smul_comm, mul_smul_comm, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, this, sub_self]
  have hq' : (q : F) ≠ 0 := by exact_mod_cast hq
  have e1 : q • (Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G) = q' • UnitaryLift.EvenFormMatrix 2 F := sub_eq_zero.1 key
  calc _ = q⁻¹ • (q • (Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G)) := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
    _ = _ := by
      rw [e1, smul_smul, show q⁻¹ * q' = q' / q by ring]; ext a b
      simp only [Matrix.smul_apply, Rat.smul_def, smul_eq_mul]
end Pres
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
noncomputable section
namespace MiddleDegreeVanishing.UniformisationPointEquality
open UniformisedCompactification MiddleDegreeVanishing.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup in
theorem adele_div {a : Ad F} (h : ∀ n : ℕ, 0 < n → ∃ r ∈ finiteIntegralAdeles F, a = n • r) : a = 0 := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  by_contra c
  have p0 : 0 < Ideal.absNorm u.asIdeal := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have p1 : Valued.v ((Ideal.absNorm u.asIdeal : ℕ) : Ew F u) < 1 := by
    rw [← map_natCast (algebraMap F (Ew F u)), v_alg, ← map_natCast (algebraMap (𝓞 F) F),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  obtain ⟨n, hn⟩ := exists_pow_lt₀ p1 (Units.mk0 (Valued.v (a u)) ((Valuation.ne_zero_iff _).2 c))
  obtain ⟨r, hr, rfl⟩ := h _ (pow_pos p0 n)
  refine hn.not_ge ?_
  rw [Units.val_mk0, ← ev_apply, map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_pow, map_pow]
  exact mul_le_of_le_one_right' (hr u)
theorem lam_div (c : UnitarySimilitudeSetting F) {a : c.D.V} (h : ∀ n : ℕ, 0 < n → ∃ l ∈ c.D.Λ, a = n • l) : a = 0 := by
  obtain ⟨M, hM, hK⟩ := DefiniteUnitaryGroup.den_cpt (omH F) isOpen_integralAdelicVectors₃ exists_nsmul_mem_integralAdelicVectors₂ c.Λ_cpt
  have e : c.eV (M • a) = 0 := by
    rw [map_nsmul]
    funext i
    refine adele_div fun n hn => ?_
    obtain ⟨l, hl, rfl⟩ := h n hn
    refine ⟨(M • c.eV l) i, hK _ ⟨l, hl, rfl⟩ i (Set.mem_univ _), ?_⟩
    rw [map_nsmul, smul_comm]; rfl
  have e' : M • a = 0 := c.eV.injective (by rw [e, map_zero])
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e'
  exact (smul_eq_zero.1 e').resolve_left (Nat.cast_ne_zero.2 hM.ne')
theorem add_lam (c : UnitarySimilitudeSetting F) (f : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ c.D.V) (h : ∀ y, f y ∈ c.D.Λ) (y) : f y = 0 :=
  lam_div c fun n hn => ⟨f ((n : F)⁻¹ • y), h _, by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]⟩
theorem xi_ne (c : UnitarySimilitudeSetting F) : c.ξ ≠ 0 := fun h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  simpa [h] using c.ξ_im w
theorem trace_one {b : F} (hb : b ≠ 0) : ∃ a : F, Algebra.trace ℚ F (b * a) = 1 := by
  refine ⟨b⁻¹ * algebraMap ℚ F (Module.finrank ℚ F : ℚ)⁻¹, ?_⟩
  rw [mul_inv_cancel_left₀ hb, Algebra.trace_algebraMap, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
theorem dot_single (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (a : F) (i j) :
    star (Pi.single i (star a) : UnitaryLift.EvenUnitaryIndex 2 → F) ⬝ᵥ (M *ᵥ Pi.single j 1) = a * M i j := by
  have : star (Pi.single i (star a) : UnitaryLift.EvenUnitaryIndex 2 → F) = Pi.single i a := by
    funext k; rcases eq_or_ne k i with rfl | hk <;> simp [*]
  rw [this, Matrix.mulVec_single_one, single_dotProduct]; rfl
theorem trace_form_zero {ξ : F} (hξ : ξ ≠ 0) {M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F}
    (h : ∀ y y', Algebra.trace ℚ F (ξ * (star y ⬝ᵥ (M *ᵥ y'))) = 0) : M = 0 := by
  ext i j
  by_contra n
  obtain ⟨a, ha⟩ := trace_one (mul_ne_zero hξ n)
  have := h (Pi.single i (star a)) (Pi.single j 1)
  rw [dot_single, show ξ * (a * M i j) = ξ * M i j * a by ring, ha] at this
  exact one_ne_zero this
theorem form_one (c : UnitarySimilitudeSetting F) : ∃ y y', Algebra.trace ℚ F (skewHermitianForm c y y') = 1 := by
  have n : (UnitaryLift.EvenFormMatrix 2 F) (Sum.inl 0) (Sum.inr 0) ≠ 0 := by simp [UnitaryLift.EvenFormMatrix]
  obtain ⟨a, ha⟩ := trace_one (mul_ne_zero (xi_ne c) n)
  refine ⟨Pi.single (Sum.inl 0) (star a), Pi.single (Sum.inr 0) 1, ?_⟩
  rw [skewHermitianForm, dot_single, ← ha]; congr 1; ring
theorem sim_map {γ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} {t : ℚ} (h : γᴴ * UnitaryLift.EvenFormMatrix 2 F * γ = (t : F) • UnitaryLift.EvenFormMatrix 2 F)
    (w : InfinitePlace F) : (γ.map w.embedding)ᴴ * Sfm ℂ * γ.map w.embedding = (t : ℂ) • Sfm ℂ := by
  have := congrArg (fun M => M.map w.embedding) h
  simp only [Matrix.map_mul, UniformisationExists₃.conjTranspose_map_embedding, sh_map, Matrix.map_smul' _ _ _ (map_mul _)] at this
  rw [this, map_ratCast]
theorem orthogonalProjection_mul_self {z : Matrix RankFourIndex (Fin 2) ℂ} (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : planeOrthogonalProjection z * z = z := by
  have : (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z) = 1 := Matrix.nonsing_inv_mul _ hN
  calc planeOrthogonalProjection z * z = z * ((zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z)) := by simp only [planeOrthogonalProjection, Matrix.mul_assoc]
    _ = z := by rw [this, Matrix.mul_one]
theorem proj_of_J {z z' : Matrix RankFourIndex (Fin 2) ℂ} {D : Matrix RankFourIndex RankFourIndex ℂ} (hJ : D * planeComplexStructure z = planeComplexStructure z' * D) :
    D * planeOrthogonalProjection z = planeOrthogonalProjection z' * D := by
  unfold planeComplexStructure at hJ
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul] at hJ
  have h1 := smul_right_injective _ I_ne_zero hJ
  have h2 := sub_left_injective h1
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2
theorem frame_of_J {z z' : Matrix RankFourIndex (Fin 2) ℂ} {D G : Matrix RankFourIndex RankFourIndex ℂ} (hDG : D * G = 1)
    (hN' : IsUnit (z'ᴴ * Sfm ℂ * z').det) (hJ : D * planeComplexStructure z = planeComplexStructure z' * D) :
    ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h.det ≠ 0 ∧ z' = D * z * h := by
  have e : z' = D * z * ((zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * G * z') := by
    calc z' = planeOrthogonalProjection z' * D * G * z' := by rw [Matrix.mul_assoc _ D, hDG, Matrix.mul_one, orthogonalProjection_mul_self hN']
      _ = D * planeOrthogonalProjection z * G * z' := by rw [proj_of_J hJ]
      _ = _ := by simp only [planeOrthogonalProjection, Matrix.mul_assoc]
  refine ⟨_, fun h0 => ?_, e⟩
  have : z'ᴴ * Sfm ℂ * z' = z'ᴴ * Sfm ℂ * (D * z) * ((zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * G * z') := by
    rw [Matrix.mul_assoc _ (D * z)]; exact congrArg _ e
  rw [this, det_mul, h0, mul_zero] at hN'
  exact not_isUnit_zero hN'
theorem proj_frame {z : Matrix RankFourIndex (Fin 2) ℂ} {D : Matrix RankFourIndex RankFourIndex ℂ} {h : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ}
    (hc : c ≠ 0) (hD : Dᴴ * Sfm ℂ * D = c • Sfm ℂ) (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (hh : IsUnit h.det) :
    planeOrthogonalProjection (D * z * h) * D = D * planeOrthogonalProjection z := by
  set N := zᴴ * Sfm ℂ * z with hNd
  have e0 : (D * z * h)ᴴ * Sfm ℂ * D = c • (hᴴ * (zᴴ * Sfm ℂ)) := by
    rw [conjTranspose_mul, conjTranspose_mul]
    calc _ = hᴴ * (zᴴ * (Dᴴ * Sfm ℂ * D)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD, Matrix.mul_smul, Matrix.mul_smul]
  have e1 : (D * z * h)ᴴ * Sfm ℂ * (D * z * h) = c • (hᴴ * N * h) := by
    calc _ = ((D * z * h)ᴴ * Sfm ℂ * D) * z * h := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e0]; simp only [Matrix.smul_mul, Matrix.mul_assoc, hNd]
  have hh' : IsUnit (hᴴ).det := by rw [det_conjTranspose]; exact hh.star
  have i1 : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul _ hh
  have i2 : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv _ hh
  have i3 : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul _ hN
  have i4 : (hᴴ)⁻¹ * hᴴ = 1 := Matrix.nonsing_inv_mul _ hh'
  have e2 : (c • (hᴴ * N * h))⁻¹ = c⁻¹ • (h⁻¹ * N⁻¹ * (hᴴ)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    calc _ = h⁻¹ * (N⁻¹ * (((hᴴ)⁻¹ * hᴴ) * N)) * h := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [i4, Matrix.one_mul, i3, Matrix.mul_one, i1]
  calc planeOrthogonalProjection (D * z * h) * D = D * z * h * (c⁻¹ • (h⁻¹ * N⁻¹ * (hᴴ)⁻¹)) * ((D * z * h)ᴴ * Sfm ℂ * D) := by
        rw [planeOrthogonalProjection, e1, e2]; simp only [Matrix.mul_assoc]
    _ = D * z * (h * h⁻¹) * N⁻¹ * ((hᴴ)⁻¹ * hᴴ) * (zᴴ * Sfm ℂ) := by
        rw [e0]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_assoc]
    _ = D * planeOrthogonalProjection z := by rw [i2, i4, Matrix.mul_one, Matrix.mul_one, planeOrthogonalProjection, ← hNd]; simp only [Matrix.mul_assoc]
theorem J_frame {z : Matrix RankFourIndex (Fin 2) ℂ} {D : Matrix RankFourIndex RankFourIndex ℂ} {h : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ}
    (hc : c ≠ 0) (hD : Dᴴ * Sfm ℂ * D = c • Sfm ℂ) (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (hh : IsUnit h.det) :
    planeComplexStructure (D * z * h) * D = D * planeComplexStructure z := by
  unfold planeComplexStructure
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    proj_frame hc hD hN hh]
theorem realForm_similitude_action (c : UnitarySimilitudeSetting F) {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} {t : ℚ} (h : γ.valᴴ * UnitaryLift.EvenFormMatrix 2 F * γ.val = (t : F) • UnitaryLift.EvenFormMatrix 2 F)
    (v v' : HSp F) : archimedeanRiemannForm c (UniformisationExists₃.gR γ v) (UniformisationExists₃.gR γ v') = t * archimedeanRiemannForm c v v' := by
  rw [archimedeanRiemannForm_apply, archimedeanRiemannForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : star (UniformisationExists₃.gR γ v w) ⬝ᵥ (Sfm ℂ *ᵥ UniformisationExists₃.gR γ v' w) = (t : ℂ) * (star (v w) ⬝ᵥ (Sfm ℂ *ᵥ v' w)) := by
    change star (γ.val.map w.embedding *ᵥ v w) ⬝ᵥ (Sfm ℂ *ᵥ (γ.val.map w.embedding *ᵥ v' w)) = _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, sim_map h, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  set X := star (v w) ⬝ᵥ (Sfm ℂ *ᵥ v' w)
  have e2 : w.embedding c.ξ * ((t : ℂ) * X) = ((t : ℝ) : ℂ) * (w.embedding c.ξ * X) := by push_cast; ring
  rw [localPairing₂, localPairing₂, e, e2, re_ofReal_mul]; ring
end MiddleDegreeVanishing.UniformisationPointEquality
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Multiplicative
noncomputable section
namespace MiddleDegreeVanishing.UniformisationPointEquality
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Lvc UniformisedCompactification MiddleDegreeVanishing.UnIff MiddleDegreeVanishing.UniformisationExists₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
structure PtData (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (s : ℝ) where
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)
  h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e
  jR : HSp F ≃ₗ[ℝ] (Fin c.D.g → ℂ)
  hJ : ∀ v, jR (frameComplexStructure Z v) = -(I • jR v)
  mem : ∀ y, jR (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ thetaX c x y ∈ c.D.Λ
  all : ∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector₂ y) = z
  eta : ∀ y, p.μ.η (thetaX c x y) = pt h (jR (archimedeanEmbeddingVector₂ y))
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  rf : UnitarySimilitudeShimura.RForm Γ E
  pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E
  r : ℚ
  r_pos : 0 < r
  form : ∀ v v', E (jR v) (jR v') = r * archimedeanRiemannForm c v v'
theorem form_ext {B B' : HSp F →ₗ[ℝ] HSp F →ₗ[ℝ] ℝ} (h : ∀ y y', B (archimedeanEmbeddingVector₂ y) (archimedeanEmbeddingVector₂ y') = B' (archimedeanEmbeddingVector₂ y) (archimedeanEmbeddingVector₂ y')) :
    B = B' :=
  LinearMap.ext_on span_range_archimedeanEmbeddingVector (by
    rintro _ ⟨y, rfl⟩
    exact LinearMap.ext_on span_range_archimedeanEmbeddingVector (by rintro _ ⟨y', rfl⟩; exact h y y'))
theorem zero_of_rat {b : ℝ} (h : ∀ t : ℚ, ∃ k : ℤ, (t : ℝ) * b = k) : b = 0 := by
  obtain ⟨k, hk⟩ := h 1
  rw [Rat.cast_one, one_mul] at hk
  by_contra n
  have k0 : (k : ℝ) ≠ 0 := hk ▸ n
  obtain ⟨l, hl⟩ := h (1 / (2 * k))
  rw [hk] at hl
  push_cast at hl
  have : (1 : ℝ) = 2 * l := by field_simp at hl; linarith
  have : (1 : ℤ) = 2 * l := by exact_mod_cast this
  omega
section
variable {c : UnitarySimilitudeSetting F} {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {x : GUa F} {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
theorem weil_theta (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e) {s : ℝ} {E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ}
    {ζ : Multiplicative RatModInt →* ℂˣ}
    (hz : ∀ (a a' : c.D.V) (z z' : Fin c.D.g → ℂ), p.μ.η a = pt h z → p.μ.η a' = pt h z' →
      ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (ofAdd (c.D.ψ (n • a) a')) : ℂ) = exp (2 * Real.pi * I * (s * (n * E z z') : ℝ)))
    (jm : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ)) (tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • jm y ∈ Γ)
    (eta : ∀ y, p.μ.η (thetaX c x y) = pt h (jm y)) (y y') :
    (ζ (ofAdd (c.D.ψ (thetaX c x y) (thetaX c x y'))) : ℂ) = exp (2 * Real.pi * I * (s * E (jm y) (jm y') : ℝ)) := by
  obtain ⟨n, hn, k⟩ := tor y
  obtain ⟨n', hn', k'⟩ := tor y'
  have hm := Nat.mul_pos hn hn'
  replace k : (n * n') • jm y ∈ Γ := by rw [mul_comm, mul_smul]; exact Γ.nsmul_mem k _
  replace k' : (n * n') • jm y' ∈ Γ := by rw [mul_smul]; exact Γ.nsmul_mem k' _
  generalize n * n' = m at *
  have dv : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, ∃ y₁, m • y₁ = y := fun y =>
    ⟨(m : F)⁻¹ • y, by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩
  obtain ⟨y, rfl⟩ := dv y
  obtain ⟨y', rfl⟩ := dv y'
  rw [map_nsmul, ← mul_smul] at k k'
  have := hz _ _ _ _ (eta y) (eta y') _ (Nat.mul_pos hm hm) k k'
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, LinearMap.smul_apply, mul_smul] at this ⊢
  rw [this]; congr 1; simp only [nsmul_eq_mul]; push_cast; ring
end
theorem form_mult (A : (UnitaryLift.EvenUnitaryIndex 2 → F) → (UnitaryLift.EvenUnitaryIndex 2 → F) → ℚ) (B : (UnitaryLift.EvenUnitaryIndex 2 → F) → (UnitaryLift.EvenUnitaryIndex 2 → F) → ℝ)
    (sA : ∀ (t : ℚ) y y', A (t • y) y' = t * A y y') (sB : ∀ (t : ℚ) y y', B (t • y) y' = t * B y y')
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (P : ∀ y y' y₂ y₂', A y y' = A y₂ y₂' → ∃ k : ℤ, s * B y y' = s * B y₂ y₂' + k)
    {y₀ y₀' : UnitaryLift.EvenUnitaryIndex 2 → F} (h1 : A y₀ y₀' = 1) (y y') : B y y' = B y₀ y₀' * A y y' := by
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have : s * (B y y' - B y₀ y₀' * A y y') = 0 := zero_of_rat fun t => by
    obtain ⟨k, hk⟩ := P (t • y) y' ((t * A y y') • y₀) y₀' (by rw [sA, sA, h1, mul_one])
    refine ⟨k, ?_⟩
    rw [sB, sB] at hk
    push_cast at hk
    linear_combination hk
  have := (mul_eq_zero.1 this).resolve_left s0
  linarith
theorem ex_data (un0 : DifferentialInducesHom) {s : ℝ} (hs : s = 1 ∨ s = -1) (un1 : UnitarySimilitudeShimura.WeilPairingFromForm s) (ent : MiddleDegreeVanishing.SG.Entry) {c : UnitarySimilitudeSetting F}
    {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} (hZ : IsNeg Z) (hU : IsUniformisedBy₄ c p Z x) :
    Nonempty (PtData c p Z x s) := by
  obtain ⟨Γ, e, jR, h, hJ, mem, all, eta⟩ := hU
  have hJ' : ∀ v, jR (frameComplexStructure Z v) = -(I • jR v) := fun v => by
    rw [← hJ]; congr 1
  have eta' : ∀ y, p.μ.η (thetaX c x y) = pt h (jR (archimedeanEmbeddingVector₂ y)) := fun y =>
    Subtype.ext ((eta y).trans (pt_val h _).symm)
  obtain ⟨E, rf, pe⟩ := exists_riemannForm₂ c p h un0 hs un1 ent
  obtain ⟨ζ, hζ, hz⟩ := exists_weil_pairing_eq_exp_riemannForm c p h pe
  let jm : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ) := jR.toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingAddHom
  have jacquetMap_equivariant : ∀ y, jm y = jR (archimedeanEmbeddingVector₂ y) := fun y => rfl
  have tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • jm y ∈ Γ := fun y => by
    obtain ⟨n, hn, k⟩ := torsion_exists_nsmul_mem_adelicPointLattice c x y
    exact ⟨n, hn, by rw [← map_nsmul]; exact (mem _).2 k⟩
  have W := weil_theta (x := x) h hz jm tor eta'
  obtain ⟨q, u, hq, hu⟩ := form_split c x
  let A : (UnitaryLift.EvenUnitaryIndex 2 → F) → (UnitaryLift.EvenUnitaryIndex 2 → F) → ℚ := fun y y' => q * Algebra.trace ℚ F (skewHermitianForm c y y')
  let B : (UnitaryLift.EvenUnitaryIndex 2 → F) → (UnitaryLift.EvenUnitaryIndex 2 → F) → ℝ := fun y y' => E (jm y) (jm y')
  have hA : ∀ y y', (A y y' : ℝ) = q * archimedeanRiemannForm c (archimedeanEmbeddingVector₂ y) (archimedeanEmbeddingVector₂ y') := fun y y' => by
    simp only [A]; push_cast; rw [archimedeanRiemannForm_embedding_eq_trace]
  have sA : ∀ (t : ℚ) y y', A (t • y) y' = t * A y y' := fun t y y' => by
    have : ((A (t • y) y' : ℚ) : ℝ) = ((t * A y y' : ℚ) : ℝ) := by
      push_cast; rw [hA, hA, archimedeanEmbeddingVector_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    exact_mod_cast this
  have sB : ∀ (t : ℚ) y y', B (t • y) y' = t * B y y' := fun t y y' => by
    simp only [B, jacquetMap_equivariant]
    rw [archimedeanEmbeddingVector_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have P : ∀ y y' y₂ y₂', A y y' = A y₂ y₂' → ∃ k : ℤ, s * B y y' = s * B y₂ y₂' + k := fun y y' y₂ y₂' hh => by
    have e1 : c.D.ψ (thetaX c x y) (thetaX c x y') = c.D.ψ (thetaX c x y₂) (thetaX c x y₂') := by
      rw [hu, hu]; exact congrArg _ (congrArg _ hh)
    have e2 := (W y y').symm.trans ((congrArg (fun a => (ζ (ofAdd a) : ℂ)) e1).trans (W y₂ y₂'))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2
    refine ⟨k, ?_⟩
    have n0 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have : ((s * B y y' : ℝ) : ℂ) = ((s * B y₂ y₂' + k : ℝ) : ℂ) := by
      apply mul_left_cancel₀ n0
      push_cast at hk ⊢
      linear_combination hk
    exact_mod_cast this
  obtain ⟨y₀, y₀', h1⟩ := form_one c
  have h2 : A ((q⁻¹ : ℚ) • y₀) y₀' = 1 := by
    rw [sA]; simp only [A]; rw [h1, mul_one, inv_mul_cancel₀ hq.ne']
  set y₁ := (q⁻¹ : ℚ) • y₀ with hy₁
  have key := form_mult A B sA sB hs P h2
  set r₀ := B y₁ y₀' with hr₀
  have hf := form_ext (B := E.compl₁₂ jR.toLinearMap jR.toLinearMap) (B' := (r₀ * q) • archimedeanRiemannForm c) fun y y' => by
    have := key y y'
    rw [hA] at this
    simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul, LinearEquiv.coe_coe]
    rw [← jacquetMap_equivariant, ← jacquetMap_equivariant]
    exact this.trans (by ring)
  have hform : ∀ v v', E (jR v) (jR v') = r₀ * q * archimedeanRiemannForm c v v' := fun v v' => by
    simpa using LinearMap.congr_fun₂ hf v v'
  have hv : archimedeanEmbeddingVector₂ y₁ ≠ 0 := fun e0 => by
    have := hA y₁ y₀'
    rw [h2, e0] at this
    simp at this
  have pos := archimedeanRiemannForm_pos hZ c hv
  have a := rf.2 (jR (archimedeanEmbeddingVector₂ y₁)) (by simpa using hv)
  rw [show I • jR (archimedeanEmbeddingVector₂ y₁) = jR (-(frameComplexStructure Z (archimedeanEmbeddingVector₂ y₁))) by rw [map_neg, hJ', neg_neg], hform] at a
  have rq : 0 < r₀ * q := pos_of_mul_pos_left a pos.le
  obtain ⟨n, hn, k⟩ := tor y₁
  obtain ⟨n', hn', k'⟩ := tor y₀'
  obtain ⟨z, hzz⟩ := rf.1.int _ k _ k'
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have n0' : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn'.ne'
  have e3 : r₀ = z / (n * n') := by
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hzz
    rw [eq_div_iff (mul_ne_zero n0 n0')]
    rw [hr₀]; simp only [B]
    linear_combination hzz
  have e4 : (((z / (n * n') * q : ℚ)) : ℝ) = r₀ * q := by rw [e3]; push_cast; ring
  exact ⟨⟨Γ, e, h, jR, hJ', mem, all, eta', E, rf, pe, z / (n * n') * q, by
    have : (0 : ℝ) < ((z / (n * n') * q : ℚ) : ℝ) := e4 ▸ rq
    exact_mod_cast this, fun v v' => by rw [hform, e4]⟩⟩
end MiddleDegreeVanishing.UniformisationPointEquality
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Matrix
noncomputable section
namespace MiddleDegreeVanishing.UniformisationPointEquality
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl UniformisedCompactification MiddleDegreeVanishing.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC}
  {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F} {s : ℝ}
theorem realSpaceEmbedding_injective : Function.Injective (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → HSp F) := fun a b h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  funext i
  exact w.embedding.injective (congrFun (congrFun h w) i)
theorem nontrivial_finiteAdeles₃ : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨P, h1, h2⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField F)
  exact (DefiniteUnitaryGroup.ev (E := F) ⟨P, h2, h1⟩).toRingHom.domain_nontrivial
theorem rationalVectorToAdeles_injective : Function.Injective (rationalToAdelicVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fun a b h => by
  have := nontrivial_finiteAdeles₃ (F := F)
  funext i
  exact (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).injective (congrFun h i)
def PtData.toComplexCoordinates (u : PtData c p Z x s) : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ) :=
  u.jR.toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingAddHom
theorem PtData.toComplexCoordinates_apply (u : PtData c p Z x s) (y) : u.toComplexCoordinates y = u.jR (archimedeanEmbeddingVector₂ y) := rfl
theorem PtData.toComplexCoordinates_injective (u : PtData c p Z x s) : Function.Injective u.toComplexCoordinates := u.jR.injective.comp realSpaceEmbedding_injective
theorem PtData.torsion (u : PtData c p Z x s) (y) : ∃ n : ℕ, 0 < n ∧ n • u.toComplexCoordinates y ∈ u.Γ := by
  obtain ⟨n, hn, k⟩ := torsion_exists_nsmul_mem_adelicPointLattice c x y
  exact ⟨n, hn, by rw [← map_nsmul]; exact (u.mem _).2 k⟩
theorem ex_map {u : PtData c p Z x s} {u' : PtData c p' Z' x' s} {T φ} (i : Ind u.h u'.h T φ) :
    ∃ G : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F), ∀ y, T (u.toComplexCoordinates y) = u'.toComplexCoordinates (G y) := by
  have ex : ∀ y, ∃ y', T (u.toComplexCoordinates y) = u'.toComplexCoordinates y' := fun y => by
    obtain ⟨n, hn, k⟩ := u.torsion y
    obtain ⟨y₁, e⟩ := u'.all _ (i.mem k)
    have n0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨(n : F)⁻¹ • y₁, smul_right_injective _ n1 ?_⟩
    change (n : ℂ) • _ = (n : ℂ) • _
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul T, ← e, ← u'.toComplexCoordinates_apply, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ n0, one_smul]
  choose G hG using ex
  refine ⟨AddMonoidHom.mk' G fun a b => u'.toComplexCoordinates_injective ?_, hG⟩
  rw [← hG, map_add, map_add, map_add, hG, hG]
theorem theta_of_rel {u : PtData c p Z x s} {u' : PtData c p' Z' x' s} {T φ} (i : Ind u.h u'.h T φ)
    {G : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F)} (hG : ∀ y, T (u.toComplexCoordinates y) = u'.toComplexCoordinates (G y)) {δ : c.D.G} {m : ℕ}
    (hφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) (y) :
    thetaX c x' (G y) = m • δ⁻¹ • thetaX c x y := by
  let f : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ c.D.V := (thetaX c x').comp G -
    m • (DistribSMul.toAddMonoidHom c.D.V δ⁻¹).comp (thetaX c x)
  have hf : ∀ y, f y ∈ c.D.Λ := fun y => by
    rw [← p'.μ.ker]
    have a := hφ (δ⁻¹ • thetaX c x y)
    rw [smul_inv_smul, u.eta, i] at a
    change p'.μ.η (thetaX c x' (G y) - m • δ⁻¹ • thetaX c x y) = 0
    rw [map_sub, u'.eta, ← a, sub_eq_zero]
    exact congrArg _ (hG y).symm
  exact sub_eq_zero.1 (add_lam c f hf y)
theorem rat_of_theta {G : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F)} {δ : c.D.G} {m : ℕ}
    (h : ∀ y, thetaX c x' (G y) = m • δ⁻¹ • thetaX c x y) (y) :
    rationalToAdelicVector₂ (G y) = m • ((x' * (c.eG δ)⁻¹ * x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y) := by
  have := congrArg c.eV (h y)
  rw [map_nsmul, c.groupEquiv_smul] at this
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply] at this
  calc rationalToAdelicVector₂ (G y) = x'.1.val *ᵥ ((x'⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ (G y)) := by
        rw [mulVec_mulVec, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; simp
    _ = _ := by
        rw [this, mulVec_smul, map_inv]
        simp only [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec, Matrix.mul_assoc]
theorem rat_matrix {G : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F)} {M : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {m : ℕ} (hm : 0 < m)
    (h : ∀ y, rationalToAdelicVector₂ (G y) = m • (M.val *ᵥ rationalToAdelicVector₂ y)) :
    ∃ γ : GL (UnitaryLift.EvenUnitaryIndex 2) F, rationalToAdelicGL₆ γ = M ∧ ∀ y, G y = m • (γ.val *ᵥ y) := by
  have m0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1 : ∀ y, rationalToAdelicVector₂ ((m : F)⁻¹ • G y) = M.val *ᵥ rationalToAdelicVector₂ y := fun y => by
    rw [rationalToAdelicVector_smul, h, ← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F), smul_smul, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      ← map_mul, inv_mul_cancel₀ m0, map_one, one_smul]
  have lin : ∀ (a : F) y, (m : F)⁻¹ • G (a • y) = a • (m : F)⁻¹ • G y := fun a y => rationalVectorToAdeles_injective (by
    rw [h1, rationalToAdelicVector_smul a y, rationalToAdelicVector_smul a ((m : F)⁻¹ • G y), h1, mulVec_smul])
  let γ₀ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F := Matrix.of fun i j => ((m : F)⁻¹ • G (Pi.single j 1)) i
  have hg : ∀ y, (m : F)⁻¹ • G y = γ₀ *ᵥ y := fun y => by
    have e : y = ∑ j, y j • (Pi.single j (1 : F) : UnitaryLift.EvenUnitaryIndex 2 → F) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e, map_sum, Finset.smul_sum]
    funext i
    simp only [Finset.sum_apply, lin, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, γ₀, Matrix.of_apply, mul_comm]
  have hM : γ₀.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = M.val := by
    refine Matrix.ext fun i j => ?_
    have a := congrFun (h1 (Pi.single j 1)) i
    have b : rationalToAdelicVector₂ (Pi.single j (1 : F) : UnitaryLift.EvenUnitaryIndex 2 → F) = Pi.single j 1 := by
      funext k; rcases eq_or_ne k j with rfl | hk <;> simp [rationalToAdelicVector₂, *]
    rw [b, Matrix.mulVec_single_one] at a
    exact a
  have d : IsUnit (γ₀.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).det := by
    rw [hM]; exact (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  have d0 : γ₀.det ≠ 0 := fun e => by
    have := nontrivial_finiteAdeles₃ (F := F)
    have := RingHom.map_det (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ₀
    rw [e, map_zero] at this
    have z : (γ₀.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).det = 0 := this.symm
    rw [z] at d
    exact not_isUnit_zero d
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero γ₀ d0, Units.ext hM, fun y => ?_⟩
  change _ = m • (γ₀ *ᵥ y)
  rw [← hg, ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ m0, one_smul]
theorem trace_rat (t : ℚ) (b : F) : Algebra.trace ℚ F ((t : F) * b) = t * Algebra.trace ℚ F b := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem sim_of_form (c : UnitarySimilitudeSetting F) {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} {a b : ℚ} (ha : a ≠ 0)
    (h : ∀ y y', a * Algebra.trace ℚ F (skewHermitianForm c (γ.val *ᵥ y) (γ.val *ᵥ y')) = b * Algebra.trace ℚ F (skewHermitianForm c y y')) :
    γ.valᴴ * UnitaryLift.EvenFormMatrix 2 F * γ.val = ((b / a : ℚ) : F) • UnitaryLift.EvenFormMatrix 2 F := by
  set A := γ.valᴴ * UnitaryLift.EvenFormMatrix 2 F * γ.val with hA
  have e : ∀ y y', star (γ.val *ᵥ y) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ (γ.val *ᵥ y')) = star y ⬝ᵥ (A *ᵥ y') := fun y y' => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hA]
  have z : (a : F) • A - (b : F) • UnitaryLift.EvenFormMatrix 2 F = 0 := trace_form_zero (xi_ne c) fun y y' => by
    have := h y y'
    rw [skewHermitianForm, skewHermitianForm, e] at this
    rw [sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mul_sub, show c.ξ * ((a : F) * (star y ⬝ᵥ (A *ᵥ y'))) = (a : F) * (c.ξ * (star y ⬝ᵥ (A *ᵥ y'))) by ring,
      show c.ξ * ((b : F) * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y'))) = (b : F) * (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y'))) by ring,
      map_sub, trace_rat, trace_rat, this, sub_self]
  have a0 : (a : F) ≠ 0 := by exact_mod_cast ha
  rw [sub_eq_zero] at z
  calc A = (a : F)⁻¹ • (a : F) • A := by rw [smul_smul, inv_mul_cancel₀ a0, one_smul]
    _ = _ := by rw [z, smul_smul]; push_cast; rw [div_eq_inv_mul]
theorem rel_fwd (un0 : DifferentialInducesHom) (hs : s = 1 ∨ s = -1) (u : PtData c p Z x s) (u' : PtData c p' Z' x' s) (hZ' : IsNeg Z')
    {δ : c.D.G} (H : MiddleDegreeVanishing.SG.Rel δ p p') :
    ∃ γ ∈ GUq F, (∃ h : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) ∧
      x'.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1 := by
  obtain ⟨m, n, n', φ, hm, hn, hn', ol, cl, hφ⟩ := H
  obtain ⟨T, i⟩ := ex_ind u.h u'.h un0 φ
  have hE : ∀ z w, (n' : ℝ) * u'.E (T z) (T w) = n * u.E z w := fun z w =>
    form_of_cl u.h hs p.inv (invertible_pullback _ p'.inv) u.pe (pairing_pullback p'.inv u'.pe i) hn hn' cl z w
  obtain ⟨G, hG⟩ := ex_map i
  obtain ⟨γ, hγ, hy⟩ := rat_matrix hm (rat_of_theta (theta_of_rel i hG hφ))
  have hTj : ∀ y, T (u.toComplexCoordinates y) = m • u'.toComplexCoordinates (γ.val *ᵥ y) := fun y => by rw [hG, hy, map_nsmul]
  have q0 := u.r_pos
  have q0' := u'.r_pos
  have hf : ∀ y y', ((n' * u'.r * m ^ 2 : ℚ)) * Algebra.trace ℚ F (skewHermitianForm c (γ.val *ᵥ y) (γ.val *ᵥ y')) =
      (n * u.r) * Algebra.trace ℚ F (skewHermitianForm c y y') := fun y y' => by
    have a := hE (u.toComplexCoordinates y) (u.toComplexCoordinates y')
    rw [hTj, hTj, map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, PtData.toComplexCoordinates_apply,
      PtData.toComplexCoordinates_apply, PtData.toComplexCoordinates_apply, PtData.toComplexCoordinates_apply, u'.form, u.form, archimedeanRiemannForm_embedding_eq_trace, archimedeanRiemannForm_embedding_eq_trace] at a
    have : (((n' * u'.r * m ^ 2 : ℚ) * Algebra.trace ℚ F (skewHermitianForm c (γ.val *ᵥ y) (γ.val *ᵥ y')) : ℚ) : ℝ) =
        (((n * u.r) * Algebra.trace ℚ F (skewHermitianForm c y y') : ℚ) : ℝ) := by
      push_cast; linear_combination a
    exact_mod_cast this
  have hTR : ∀ v, T (u.jR v) = m • u'.jR (UniformisationExists₃.gR γ v) := fun v => by
    have := LinearMap.ext_on span_range_archimedeanEmbeddingVector (f := T.restrictScalars ℝ ∘ₗ u.jR.toLinearMap)
      (g := (m : ℝ) • (u'.jR.toLinearMap ∘ₗ (UniformisationExists₃.gR γ).toLinearMap)) (by
        rintro _ ⟨y, rfl⟩
        change T (u.toComplexCoordinates y) = (m : ℝ) • u'.jR (UniformisationExists₃.gR γ (archimedeanEmbeddingVector₂ y))
        rw [hTj, UniformisationExists₃.realAction_archimedeanEmbeddingVector, Nat.cast_smul_eq_nsmul]; rfl)
    have := LinearMap.congr_fun this v
    change T (u.jR v) = (m : ℝ) • u'.jR (UniformisationExists₃.gR γ v) at this
    rwa [Nat.cast_smul_eq_nsmul] at this
  have m1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hJ : ∀ v, UniformisationExists₃.gR γ (frameComplexStructure Z v) = frameComplexStructure Z' (UniformisationExists₃.gR γ v) := fun v => by
    apply u'.jR.injective
    have a := hTR (frameComplexStructure Z v)
    rw [u.hJ, map_neg, map_smul, hTR] at a
    rw [u'.hJ]
    apply smul_right_injective _ m1
    change (m : ℂ) • _ = (m : ℂ) • _
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← a, smul_neg, smul_comm]
  have hw : ∀ w, γ.val.map w.embedding * planeComplexStructure (Z w) = planeComplexStructure (Z' w) * γ.val.map w.embedding := fun w => by
    classical
    refine Matrix.mulVec_injective (funext fun t => ?_)
    have := congrFun (hJ (Pi.single w t)) w
    change γ.val.map w.embedding *ᵥ (planeComplexStructure (Z w) *ᵥ (Pi.single w t : HSp F) w) =
      planeComplexStructure (Z' w) *ᵥ (γ.val.map w.embedding *ᵥ (Pi.single w t : HSp F) w) at this
    rw [Pi.single_eq_same] at this
    rwa [← mulVec_mulVec, ← mulVec_mulVec]
  have fr := fun w => frame_of_J (D := γ.val.map w.embedding) (G := (γ⁻¹).val.map w.embedding) (z := Z w) (z' := Z' w)
    (by rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel]; simp) (det_unit (hZ' w)) (hw w)
  choose h h0 h1 using fr
  have a0 : (n' * u'.r * m ^ 2 : ℚ) ≠ 0 := by
    have : (0 : ℚ) < n' := Nat.cast_pos.2 hn'
    have : (0 : ℚ) < m := Nat.cast_pos.2 hm
    positivity
  have n0 : (0 : ℚ) < n := Nat.cast_pos.2 hn
  have n0' : (0 : ℚ) < n' := Nat.cast_pos.2 hn'
  have m0 : (0 : ℚ) < m := Nat.cast_pos.2 hm
  refine ⟨γ, ⟨(n * u.r) / (n' * u'.r * m ^ 2), by positivity, sim_of_form c a0 hf⟩,
    ⟨h, Finset.prod_ne_zero_iff.2 fun w _ => h0 w, funext h1⟩, ?_⟩
  rw [hγ]
  change x'.1 = ((x' * (c.eG δ)⁻¹ * x⁻¹) * x * c.eG δ : GUa F).1
  congr 1; group
end MiddleDegreeVanishing.UniformisationPointEquality
end
end
section
open NumberField Matrix Complex
open scoped Real
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace Pres
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F}
theorem presentationEmbedding_sub (x : GUa F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : twistedRationalEmbedding c x (y - y') = twistedRationalEmbedding c x y - twistedRationalEmbedding c x y' :=
  map_sub (UnIff.thetaX c x) y y'
theorem dense1 (x : GUa F) (v : c.D.V) : ∃ y, v - twistedRationalEmbedding c x y ∈ c.D.Λ := UnIff.exists_sub_mem_lattice_of_isOpen c x c.Λ_open v
theorem dense2 (x : GUa F) (v : c.D.V) {n : ℕ} (hn : 0 < n) : ∃ y, ∃ l ∈ c.D.Λ, v = twistedRationalEmbedding c x y + n • l := by
  obtain ⟨y, h⟩ := dense1 (c := c) x ((n : ℚ)⁻¹ • v)
  refine ⟨n • y, _, h, ?_⟩
  rw [presentationEmbedding_nsmul, smul_sub, sub_eq_add_neg, add_comm (n • _), add_assoc, neg_add_cancel, _root_.add_zero,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem smul_nat (δ : c.D.G) (n : ℕ) (l : c.D.V) : δ • (n • l) = n • δ • l :=
  map_nsmul (DistribSMul.toAddMonoidHom c.D.V δ) n l
theorem lamPres (δ : c.D.G) (A B : (UnitaryLift.EvenUnitaryIndex 2 → F) → c.D.V)
    (dn : ∀ (v : c.D.V) (n : ℕ), 0 < n → ∃ y, ∃ l ∈ c.D.Λ, v = A y + n • l)
    (h1 : ∀ y, δ • A y = B y) (h2 : ∀ y, A y ∈ c.D.Λ → B y ∈ c.D.Λ) {l : c.D.V} (hl : l ∈ c.D.Λ) : δ • l ∈ c.D.Λ := by
  obtain ⟨n, hn, hδ⟩ := c.D.G_commensurable δ
  obtain ⟨y, l', hl', e⟩ := dn l n hn
  have hA : A y ∈ c.D.Λ := by
    have : A y = l - n • l' := by rw [e]; abel
    rw [this]; exact c.D.Λ.sub_mem hl (c.D.Λ.nsmul_mem hl' _)
  rw [e, smul_add, h1, smul_nat]
  exact c.D.Λ.add_mem (h2 y hA) (hδ _ hl')
theorem keyAd (x x' a : GUa F) (v : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    (x'⁻¹ * a⁻¹ * x : GUa F).1.val *ᵥ ((x⁻¹ : GUa F).1.val *ᵥ (a.1.val *ᵥ v)) = (x'⁻¹ : GUa F).1.val *ᵥ v := by
  have g : (x'⁻¹ * a⁻¹ * x) * (x⁻¹ * a) = x'⁻¹ := by group
  have := congrArg (fun t : GUa F => t.1.val *ᵥ v) g
  simpa only [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec, Matrix.mul_assoc] using this
end Pres
theorem presCmp : PresCmp := by
  intro F _ _ _ c i o d ex x x' K K' q q' hP hP' hq
  obtain ⟨G, hG⟩ := Pres.exG hP hP'
  obtain ⟨G', hG'⟩ := Pres.exG hP' hP
  have e1 : ∀ y, G *ᵥ (G' *ᵥ y) = y := fun y => Pres.k_inj hP (by rw [hG, hG'])
  have m1 : G * G' = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_one, ← mulVec_mulVec, e1]; rfl
  obtain ⟨γ, hγv⟩ : ∃ γ : GL (UnitaryLift.EvenUnitaryIndex 2) F, γ.val = G := ⟨⟨G, G', m1, mul_eq_one_comm.1 m1⟩, rfl⟩
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hq.ne'
  have hS := Pres.simMat hq0 (Pres.simStep hP hP' hG)
  have hγ : γ ∈ GUq F := ⟨q' / q, by
    rw [show q' / q = q * q' / (q * q) by field_simp]; exact div_pos hq (mul_self_pos.2 hq0), by rw [hγv]; exact hS⟩
  obtain ⟨a, ha⟩ : ∃ a : GUa F, a.1 = rationalToAdelicGL₆ γ := ⟨⟨_, NegativeFrameRationalAction.rat_mem ⟨γ, hγ⟩⟩, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, c.eG δ = x'⁻¹ * a⁻¹ * x := c.eG.surjective _
  have key : ∀ y, δ • twistedRationalEmbedding c x (G *ᵥ y) = twistedRationalEmbedding c x' y := fun y => by
    apply c.eV.injective
    rw [c.groupEquiv_smul, hδ]
    simp only [twistedRationalEmbedding, AddEquiv.apply_symm_apply]
    have r : rationalToAdelicVector₂ (G *ᵥ y) = a.1.val *ᵥ rationalToAdelicVector₂ y := by rw [ha, UniformisationExists₃.rat_mulVec, hγv]
    rw [r]; exact Pres.keyAd x x' a _
  have key' : ∀ y, δ⁻¹ • twistedRationalEmbedding c x' y = twistedRationalEmbedding c x (G *ᵥ y) := fun y => by rw [← key, inv_smul_smul]
  have memI : ∀ y, twistedRationalEmbedding c x (G *ᵥ y) ∈ c.D.Λ ↔ twistedRationalEmbedding c x' y ∈ c.D.Λ := fun y => by
    rw [← hP.ker, hG, hP'.ker]
  have l1 : ∀ l ∈ c.D.Λ, δ • l ∈ c.D.Λ := fun l hl => Pres.lamPres δ (fun y => twistedRationalEmbedding c x (G *ᵥ y)) (twistedRationalEmbedding c x')
    (fun v n hn => by
      obtain ⟨y, l', hl', e⟩ := Pres.dense2 (c := c) x v hn
      exact ⟨G' *ᵥ y, l', hl', by rw [e1]; exact e⟩) key (fun y => (memI y).1) hl
  have l2 : ∀ l ∈ c.D.Λ, δ⁻¹ • l ∈ c.D.Λ := fun l hl => Pres.lamPres δ⁻¹ (twistedRationalEmbedding c x') (fun y => twistedRationalEmbedding c x (G *ᵥ y))
    (fun v n hn => Pres.dense2 (c := c) x' v hn) key' (fun y => (memI y).2) hl
  have pres : ∀ v, δ • v ∈ c.D.Λ ↔ v ∈ c.D.Λ := fun v =>
    ⟨fun h => by simpa using l2 _ h, l1 v⟩
  have lev : ∀ v, (∀ y₂ y, twistedRationalEmbedding c x y₂ - v ∈ c.D.Λ → twistedRationalEmbedding c x' y - v ∈ c.D.Λ →
      (ex (K (archimedeanEmbeddingVector₂ y₂))).1 = (ex (K' (archimedeanEmbeddingVector₂ y))).1) → δ • v - v ∈ c.D.Λ := fun v hv => by
    obtain ⟨y, hy⟩ := Pres.dense1 (c := c) x' v
    obtain ⟨y₂, hy₂⟩ := Pres.dense1 (c := c) x v
    have neg : ∀ {a b : c.D.V}, a - b ∈ c.D.Λ → b - a ∈ c.D.Λ := fun {a b} h => by
      rw [← neg_sub]; exact c.D.Λ.neg_mem h
    have ha := hv y₂ y (neg hy₂) (neg hy)
    have hz : ex (K (archimedeanEmbeddingVector₂ (y₂ - G *ᵥ y))) = 0 := by
      rw [Pres.k_sub, map_sub, hG, Subtype.ext ha, sub_self]
    have m := (hP.ker _).1 hz
    rw [Pres.presentationEmbedding_sub] at m
    have b : v - twistedRationalEmbedding c x (G *ᵥ y) ∈ c.D.Λ := by
      have := c.D.Λ.add_mem hy₂ m
      rwa [sub_add_sub_cancel] at this
    have b2 := l1 _ b
    rw [smul_sub, key] at b2
    have := c.D.Λ.sub_mem b2 hy
    rwa [sub_sub_sub_cancel_right] at this
  refine ⟨γ, hγ, δ, ⟨pres, fun j => lev _ fun y₂ y h h' => (hP.P j y₂ h).trans (hP'.P j y h').symm,
    fun s => lev _ fun y₂ y h h' => (hP.Q s y₂ h).trans (hP'.Q s y h').symm⟩, ?_, fun u => ?_⟩
  · have g : a * x' * (x'⁻¹ * a⁻¹ * x) = x := by group
    rw [hδ, ← ha]
    exact (congrArg Subtype.val g).symm
  · have : K ∘ₗ (UniformisationExists₃.gR γ).toLinearMap = K' := LinearMap.ext_on UnIff.span_range_archimedeanEmbeddingVector (by
      rintro _ ⟨y, rfl⟩
      show K (UniformisationExists₃.gR γ (archimedeanEmbeddingVector₂ y)) = _
      rw [UniformisationExists₃.realAction_archimedeanEmbeddingVector, hγv]; exact hG y)
    exact LinearMap.congr_fun this u
namespace Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Un
theorem sq_add {A : Type} [AddCommGroup A] (f g : A →+ ℝ) (h : ∀ v, f v ^ 2 = g v ^ 2) : f = g ∨ f = -g := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ g a := by
    by_contra hh; exact h1 (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  obtain ⟨b, hb⟩ : ∃ b, f b ≠ -g b := by
    by_contra hh; exact h2 (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  have ea : f a = -g a := by
    have : (f a - g a) * (f a + g a) = 0 := by linear_combination h a
    rcases mul_eq_zero.1 this with e | e
    · exact absurd (sub_eq_zero.1 e) ha
    · linarith
  have eb : f b = g b := by
    have : (f b - g b) * (f b + g b) = 0 := by linear_combination h b
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · exact absurd (by linarith) hb
  have a0 : f a ≠ 0 := fun e => ha (by linarith)
  have b0 : f b ≠ 0 := fun e => hb (by linarith)
  have := h (a + b)
  rw [map_add, map_add] at this
  have e : 4 * (f a * f b) = 0 := by
    rw [show g a = -f a by linarith, show g b = f b by linarith] at this
    linear_combination this
  exact mul_ne_zero a0 b0 (by linarith)
theorem sq_bil {A : Type} [AddCommGroup A] (B T : A →+ A →+ ℝ) (h : ∀ a b, B a b ^ 2 = T a b ^ 2) : B = T ∨ B = -T := by
  by_cases hBT : B = T
  · exact Or.inl hBT
  right
  obtain ⟨a₁, ha⟩ : ∃ a, B a ≠ T a := by
    by_contra hh; exact hBT (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  have e₁ : B a₁ = -T a₁ := (sq_add _ _ (h a₁)).resolve_left ha
  obtain ⟨b₁, hb⟩ : ∃ b, B a₁ b ≠ T a₁ b := by
    by_contra hh; exact ha (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  have t0 : T a₁ b₁ ≠ 0 := fun e => hb (by rw [e₁]; simp [e])
  have fl : ∀ a, B a b₁ = -T a b₁ := by
    have := sq_add (B.flip b₁) (T.flip b₁) fun a => h a b₁
    rcases this with e | e
    · exact absurd (by simpa using DFunLike.congr_fun e a₁) hb
    · exact fun a => by simpa using DFunLike.congr_fun e a
  have nz : ∀ a, T a b₁ ≠ 0 → B a = -T a := fun a ha => (sq_add _ _ (h a)).resolve_left fun e => ha (by
    have e1 := fl a
    rw [e] at e1
    linarith)
  refine AddMonoidHom.ext fun a => ?_
  by_cases h0 : T a b₁ = 0
  · have := nz (a + a₁) (by simpa [h0] using t0)
    rw [map_add, map_add, e₁, neg_add] at this
    exact add_right_cancel this
  · exact nz a h0
theorem sq_form {H A : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup A] (e : A → H)
    (he : ∀ a b, e (a + b) = e a + e b)
    (hs : Submodule.span ℝ (Set.range e) = ⊤) (B T : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (h : ∀ a b, B (e a) (e b) ^ 2 = T (e a) (e b) ^ 2) : B = T ∨ B = -T := by
  let eA : A →+ H := AddMonoidHom.mk' e he
  let ad : (H →ₗ[ℝ] H →ₗ[ℝ] ℝ) → (A →+ A →+ ℝ) := fun C =>
    AddMonoidHom.mk' (fun a => (C (e a)).toAddMonoidHom.comp eA) fun a b => by ext t; simp [he]
  have ext2 : ∀ C D : H →ₗ[ℝ] H →ₗ[ℝ] ℝ, ad C = ad D → C = D := fun C D hCD =>
    LinearMap.ext_on hs (by
      rintro _ ⟨a, rfl⟩
      exact LinearMap.ext_on hs (by
        rintro _ ⟨b, rfl⟩
        exact DFunLike.congr_fun (DFunLike.congr_fun hCD a) b))
  rcases sq_bil (ad B) (ad T) h with e1 | e1
  · exact Or.inl (ext2 _ _ e1)
  · exact Or.inr (ext2 _ _ (by rw [e1]; ext a b; simp [ad]))
theorem sq_emb {F : Type} [Field F] [NumberField F] [IsCMField F]
    (B T : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] ℝ)
    (h : ∀ a b : UnitaryLift.EvenUnitaryIndex 2 → F, B (archimedeanEmbeddingVector₂ a) (archimedeanEmbeddingVector₂ b) ^ 2 = T (archimedeanEmbeddingVector₂ a) (archimedeanEmbeddingVector₂ b) ^ 2) : B = T ∨ B = -T :=
  sq_form archimedeanEmbeddingVector₂ UnIff.archimedeanEmbeddingVector_map_add UnIff.span_range_archimedeanEmbeddingVector B T h
theorem nat_eq {a b : ℕ} (h : ∀ m, 0 < m → (m ∣ a ↔ m ∣ b)) : a = b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have := (h (b + 1) (Nat.succ_pos _)).1 (dvd_zero _)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact hb.symm
    · have := Nat.le_of_dvd hb this; omega
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := (h (a + 1) (Nat.succ_pos _)).2 (dvd_zero _)
    have := Nat.le_of_dvd ha this; omega
  exact Nat.dvd_antisymm ((h a ha).1 dvd_rfl) ((h b hb).2 dvd_rfl)
theorem int_sq {M : ℚ} {N : ℤ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ∀ m : ℕ, 0 < m → (((M / m : ℚ) : RatModInt) = 0 ↔ Complex.exp (2 * π * I * ((s * (N / m) : ℝ) : ℂ)) = 1)) :
    (N : ℝ) ^ 2 = (M : ℝ) ^ 2 := by
  have ee : ∀ m : ℕ, 0 < m → (Complex.exp (2 * π * I * ((s * (N / m) : ℝ) : ℂ)) = 1 ↔ (m : ℤ) ∣ N) := fun m hm => by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      have e1 : ((s * (N / m) : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2; rw [hn]; ring
      have e2 : s * (N / m) = n := by exact_mod_cast e1
      have e3 : (N : ℝ) = (s * n) * m := by
        rcases hs with rfl | rfl <;> field_simp at e2 ⊢ <;> linarith
      rcases hs with rfl | rfl
      · exact ⟨n, by rw [one_mul] at e3; rw [mul_comm]; exact_mod_cast e3⟩
      · exact ⟨-n, by
          have : (N : ℝ) = m * (-n : ℤ) := by rw [e3]; push_cast; ring
          exact_mod_cast this⟩
    · rintro ⟨k, rfl⟩
      refine ⟨(if s = 1 then k else -k), ?_⟩
      rcases hs with rfl | rfl
      · simp; field_simp
      · have : ((-1 : ℝ) = 1) = False := by norm_num
        simp [this]; field_simp
  have dz : ∀ m : ℕ, 0 < m → (((M / m : ℚ) : RatModInt) = 0 ↔ ∃ n : ℤ, M = n * m) := fun m hm => by
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have := hn.symm
      rw [div_eq_iff hm'] at this
      simpa using this
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hn]; field_simp; simp
  obtain ⟨M', rfl⟩ : ∃ M' : ℤ, M = M' := by
    obtain ⟨n, hn⟩ := (dz 1 one_pos).1 ((h 1 one_pos).2 ((ee 1 one_pos).2 (by simp)))
    exact ⟨n, by simpa using hn⟩
  have dv : ∀ m : ℕ, 0 < m → (m ∣ M'.natAbs ↔ m ∣ N.natAbs) := fun m hm => by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, ← ee m hm, ← h m hm, dz m hm]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
    · rintro ⟨k, hk⟩
      have : (M' : ℚ) = ((k * m : ℤ) : ℚ) := by rw [← Int.cast_natCast m, ← Int.cast_mul] at hk; exact hk
      exact ⟨k, by rw [mul_comm]; exact_mod_cast this⟩
  have e := nat_eq dv
  have : M' ^ 2 = N ^ 2 := by rw [← Int.natAbs_sq M', ← Int.natAbs_sq N, e]
  have : (M' : ℝ) ^ 2 = (N : ℝ) ^ 2 := by exact_mod_cast this
  simpa using this.symm
end Pres
end MiddleDegreeVanishing
end
end
