import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.IdealOfRationalPoint
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

section
variable (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] {ρ : ℕ} (t : L) (ω : Fin ρ → L)
def PolynomialCoordMap : (Fin ρ → F[X]) →ₗ[F] L where
  toFun f := ∑ i, aeval t (f i) * ω i
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]
def PolynomialCoordVectorMap (k : ℕ) : (Fin (k * ρ) → F[X]) →+ Fin k → L where
  toFun y j := PolynomialCoordMap F t ω fun l => y (finProdFinEquiv (j, l))
  map_zero' := funext fun _ => map_zero (PolynomialCoordMap F t ω)
  map_add' _ _ := funext fun _ => map_add (PolynomialCoordMap F t ω) _ _
variable {F t ω}
theorem polynomialCoordMap_smul (p : F[X]) (f) : PolynomialCoordMap F t ω (p • f) = aeval t p * PolynomialCoordMap F t ω f := by
  simp [PolynomialCoordMap, Finset.mul_sum, mul_assoc]
theorem polynomialCoordVectorMap_smul {k} (p : F[X]) (f) : PolynomialCoordVectorMap F t ω k (p • f) = aeval t p • PolynomialCoordVectorMap F t ω k f := funext fun _ => polynomialCoordMap_smul p _
theorem polynomialCoordMap_single (i) (p : F[X]) : PolynomialCoordMap F t ω (Pi.single i p) = aeval t p * ω i := by
  simp only [PolynomialCoordMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]; simp
theorem polynomialCoordVectorMap_mulVec {k} (A : Matrix (Fin (k * ρ)) (Fin (k * ρ)) F[X]) (Y) :
    PolynomialCoordVectorMap F t ω k (A *ᵥ Y) = ∑ j, aeval t (Y j) • PolynomialCoordVectorMap F t ω k fun i => A i j := by
  simp only [← polynomialCoordVectorMap_smul, ← map_sum]
  congr 1; ext1 i; simp [mulVec, dotProduct, mul_comm]

theorem valuation_aeval_monic_of_not_mem (V : ValuationSubring L) (hV : ∀ c : F, algebraMap F L c ∈ V) (ht : t ∉ V) {p : F[X]} (hp : p.Monic) :
    V.valuation (aeval t p) = V.valuation (t ^ p.natDegree) := by
  have h1 : 1 < V.valuation t := not_le.1 fun h => ht ((V.valuation_le_one_iff _).1 h)
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul]
  refine Valuation.map_add_eq_of_lt_right _ (Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ (zero_lt_one.trans h1).ne') fun i hi => ?_)
  rw [Algebra.smul_def, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hV _))).trans_lt (pow_lt_pow_right₀ h1 (Finset.mem_range.1 hi))

variable {R : Subring L} (h : ∀ a, a ∈ R ↔ ∃! f : Fin ρ → F[X], a = ∑ i, aeval t (f i) * ω i)
include h
theorem polynomialCoordMap_injective : Function.Injective (PolynomialCoordMap F t ω) := (injective_iff_map_eq_zero _).2 fun _ e =>
  ((h 0).1 R.zero_mem).unique e.symm (map_zero (PolynomialCoordMap F t ω)).symm
theorem mem_iff_exists_polynomialCoordMap {a} : a ∈ R ↔ ∃ f, PolynomialCoordMap F t ω f = a :=
  ⟨fun e => ((h a).1 e).exists.imp fun _ e => e.symm, fun ⟨f, e⟩ => (h a).2 ⟨f, e.symm, fun _ e' => polynomialCoordMap_injective h (e.trans e').symm⟩⟩
theorem aeval_mem_coordinateRing (p : F[X]) : aeval t p ∈ R := by
  obtain ⟨f, e⟩ := (mem_iff_exists_polynomialCoordMap h).1 R.one_mem
  exact (mem_iff_exists_polynomialCoordMap h).2 ⟨p • f, by rw [polynomialCoordMap_smul, e, mul_one]⟩
theorem omega_apply_mem (i) : ω i ∈ R := (mem_iff_exists_polynomialCoordMap h).2 ⟨Pi.single i 1, by simp [polynomialCoordMap_single]⟩
theorem polynomialCoordVectorMap_injective {k} : Function.Injective (PolynomialCoordVectorMap F t ω k) := fun y z e => funext fun i => by
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact congrFun (polynomialCoordMap_injective h (congrFun e j)) l
theorem forall_mem_iff_exists_polynomialCoordVectorMap {k} {v : Fin k → L} : (∀ i, v i ∈ R) ↔ ∃ y, PolynomialCoordVectorMap F t ω k y = v := by
  refine ⟨fun e => ?_, fun ⟨y, e⟩ i => (mem_iff_exists_polynomialCoordMap h).2 ⟨_, congrFun e i⟩⟩
  choose f hf using fun i => (mem_iff_exists_polynomialCoordMap h).1 (e i)
  exact ⟨fun u => f (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2, funext fun j => by
    rw [← hf]; simp only [PolynomialCoordVectorMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply]⟩

theorem mem_span_iff_exists_polynomialCoordVectorMap {k} {A : Matrix (Fin (k * ρ)) (Fin (k * ρ)) F[X]}
    (hs : ∀ l j, ∃ Y, PolynomialCoordVectorMap F t ω k (A *ᵥ Y) = ω l • PolynomialCoordVectorMap F t ω k fun i => A i j) (v : Fin k → L) :
    v ∈ Submodule.span R (Set.range fun j => PolynomialCoordVectorMap F t ω k fun i => A i j) ↔ ∃ Y, PolynomialCoordVectorMap F t ω k (A *ᵥ Y) = v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, e⟩ => ?_, fun ⟨Y, e⟩ => ⟨fun j => ⟨_, aeval_mem_coordinateRing h (Y j)⟩, by rw [← e, polynomialCoordVectorMap_mulVec]; rfl⟩⟩
  choose Z hZ using hs
  choose f hf using fun j => (mem_iff_exists_polynomialCoordMap h).1 (c j).2
  refine ⟨∑ j, ∑ l, f j l • Z l j, ?_⟩
  rw [← e]
  simp only [mulVec_sum, map_sum, mulVec_smul, polynomialCoordVectorMap_smul, hZ, smul_smul, ← Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (· • _) (hf j)
end

theorem exists_extension_linearForm_algebraMap (h : E0) {X : Ce ka K} (hX : X.IsValidConstantExtension) (φ : K →ₗ[ka] ka) :
    ∃ ψ : X.L →ₗ[X.kb] X.kb, ∀ y, ψ (algebraMap K X.L y) = algebraMap ka _ (φ y) := by
  let b := Module.Basis.ofVectorSpace ka K
  have hb := (h ka K X ℚ 1 hX le_rfl).2.2.2.2.1 _ b b.linearIndependent
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hb)
  refine ⟨Finsupp.linearCombination _ (fun i => algebraMap ka X.kb (φ (b i))) ∘ₗ g, fun y => ?_⟩
  induction b.mem_span y using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i, rfl⟩ := e
    have := LinearMap.congr_fun hg (Finsupp.single i 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at this ⊢
    rw [this, Finsupp.linearCombination_single, one_smul]
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add, a, b]
  | smul c y _ a => rw [φ.map_smul, Algebra.smul_def c y, map_mul (algebraMap K X.L), ← hX.2.2.2.2.1, ← Algebra.smul_def, map_smul, a]; simp

theorem exists_degree_bound_polynomialCoordMap (h : E0) {ρ : ℕ} (t : K) (ω : Fin ρ → K) (hi : (one ka K).IsValidConstantExtension → Function.Injective (PolynomialCoordMap ka t ω)) {e : ℕ} (b : Fin e → K) :
    ∃ N : ℕ, ∀ X : Ce ka K, X.IsValidConstantExtension → ∀ (a : Fin e → X.kb) f, PolynomialCoordMap X.kb (algebraMap K X.L t) (fun i => algebraMap K X.L (ω i)) f = ∑ u, a u • algebraMap K X.L (b u) →
      ∀ i, (f i).degree < N := by
  by_cases h1 : (one ka K).IsValidConstantExtension
  swap
  · exact ⟨0, fun X hX => absurd (h ka K X ℚ 1 hX le_rfl).1 h1⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (hi h1))
  obtain ⟨N, hN⟩ := Finite.exists_le fun u : Fin e × Fin ρ => (g (b u.1) u.2).natDegree + 1
  refine ⟨N, fun X hX a f hf i => (degree_lt_iff_coeff_zero _ _).2 fun n hn => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_extension_linearForm_algebraMap h hX (lcoeff ka n ∘ₗ LinearMap.proj i ∘ₗ g)
  have k1 : ψ ∘ₗ PolynomialCoordMap X.kb (algebraMap K X.L t) (fun i => algebraMap K X.L (ω i)) = lcoeff _ n ∘ₗ LinearMap.proj i := by
    ext j m
    have := LinearMap.congr_fun hg (Pi.single j (monomial m 1))
    have e2 := hψ (t ^ m * ω j)
    simp only [LinearMap.comp_apply, polynomialCoordMap_single, aeval_monomial, map_one, one_mul, LinearMap.id_apply, LinearMap.coe_single] at this e2 ⊢
    rw [this, map_mul, map_pow] at e2
    rw [e2]
    by_cases e : i = j
    · subst e; simp [coeff_monomial]
    · simp [e]
  have := LinearMap.congr_fun k1 f
  simp only [LinearMap.comp_apply, hf, map_sum, map_smul, hψ, LinearMap.proj_apply, lcoeff_apply] at this
  rw [← this]
  exact Finset.sum_eq_zero fun u _ => by rw [coeff_eq_zero_of_natDegree_lt ((hN (u, i)).trans hn)]; simp
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
