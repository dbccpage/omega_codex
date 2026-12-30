import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.GoodPlaceRelation
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalFactorsTheory
def GoodPlaceLFactorBounds : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (v : V E) (𝔉 : FamilyOverPlaces n v)
  (χ y : ZZ 𝔉) (b0 : ℝ), 0 ≤ b0 → IsUnramifiedFamily 𝔉 → IsSat 𝔉 χ → (∀ j, ‖χ j‖ = 1) → (∀ j, |(y j).re| ≤ b0) →
  (DifferentiableOn ℂ (fun s => (invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s))⁻¹) {s | b0 + 1 < s.re} ∧
    ∀ s : ℂ, b0 + 1 < s.re → (invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s))⁻¹ ≠ 0 ∧
      ‖(invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s))⁻¹ - 1‖ ≤ C * residueCardAbove v ^ (-3 / 2 : ℝ)) ∧
  (DifferentiableOn ℂ (fun s => (invAsaiLValueAtOne (yD (yV 𝔉 χ fun j => y j + s)))⁻¹) {s | b0 + 1 < -s.re} ∧
    ∀ s : ℂ, b0 + 1 < -s.re → (invAsaiLValueAtOne (yD (yV 𝔉 χ fun j => y j + s)))⁻¹ ≠ 0 ∧
      ‖(invAsaiLValueAtOne (yD (yV 𝔉 χ fun j => y j + s)))⁻¹ - 1‖ ≤ C * residueCardAbove v ^ (-3 / 2 : ℝ))
def GoodPlaceSphericalSections : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v)
  (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (χ : ZZ 𝔉) (mn md : ZZ 𝔉 → ℂ) (b0 : ℝ) (y : ZZ 𝔉), 1 ≤ n → IsUnramifiedAdditiveDatum ψ → Odd ψ → IsUnramifiedFamily 𝔉 →
  IsSat 𝔉 χ → (∀ j, ‖χ j‖ = 1) → IwasawaProperties n v → IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → FlatFamilyAndSectionProperties ψ 𝔉 Λ → CasselmanShalikaFamilies ψ 𝔉 → UnramifiedZetaComputation n ψ →
  IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md → 0 ≤ b0 → (∀ j, |(y j).re| ≤ b0) → (∀ w, Antitone fun i => (zc y w i).re) →
  ∃ W0 : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ,
    (∀ w, IsNormalizedSphericalGL (W0 w) ∧ W0 w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w) ∧
      ∀ W ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w), IsNormalizedSphericalGL W → W = W0 w) ∧
    WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ (Set.range fun a : LocalSiegelLevi n v => rt a (tensorOverPlaces W0)) ∧
    ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
      HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = ((abA a : ℂ) ^ s) • rt a (tensorOverPlaces W0)) ∧
      (a = 1 → SphSec b0 1 fA ∧ SphSec b0 (-1) fB) ∧
      ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ (fun z => mn z * invAsaiLValueAtOne (yV 𝔉 χ z)) (fun z => md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) 𝒲 ℓ c →
        ZetaIntegralSphericalSection ψ 𝔉 𝒲 → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
        ZId 𝔉 ℓ y b0 c⁻¹ (fun s => (invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s))⁻¹)
          (fun s => (invAsaiLValueAtOne (yD (yV 𝔉 χ fun j => y j + s)))⁻¹) fA fB W R ∧
        (a = 1 → c = 1 → IsNormalizedSphericalOddUnitary W → ∀ t, UnitaryCasselmanShalikaFormula t W → IsUnramifiedLocalFactor ℓ t → (∀ w i, ‖t w i‖ ≤ residueCardAbove v ^ (1 / 2 : ℝ)) → R = 1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def XX {S : Finset (Pl E)} {n : ℕ} (gen : ∀ v : RealSubfieldPlacesOutside S, Set (∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ)) :
    Set (LocalFunctionFamilies S n) :=
  {ξ | ∃ (g : ∀ v : RealSubfieldPlacesOutside S, ∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ) (a : ∀ v : RealSubfieldPlacesOutside S, LocalSiegelLevi n v.1),
    (∀ v, g v ∈ gen v) ∧ (∀ᶠ v in cofinite, a v = 1) ∧ ∀ (v : RealSubfieldPlacesOutside S) (w : Ov v.1), ξ (v.pf w) = rt (gw w (a v)) (g v w)}
def GeneratingFamilySpanPurity : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E)) (n : ℕ) (b0 : ℝ)
  (φ : Datum S n b0) (ψ : UnramifiedTraceCharacter E) (T : Finset (RealSubfieldPlacesOutside S)) (gen : ∀ v : RealSubfieldPlacesOutside S, Set (∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ))
  (W0 : ∀ v : RealSubfieldPlacesOutside S, ∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ), (∀ w ∈ S, cP w ∈ S) →
  (∀ v, ∀ g ∈ gen v, ∀ w, g w ∈ φ.P ψ (v.pf w)) →
  (∀ v, φ.DatumWhittakerModel ψ false v ≤ Submodule.span ℂ {W | ∃ g ∈ gen v, ∃ a : LocalSiegelLevi n v.1, W = rt a (tensorOverPlaces g)}) →
  (∀ v ∉ T, gen v = {W0 v} ∧ ∀ w, IsNormalizedSphericalGL (W0 v w) ∧ ∀ W ∈ φ.P ψ (v.pf w), IsNormalizedSphericalGL W → W = W0 v w) →
  Submodule.span ℂ (UnitaryConverseTheorem.productOutside '' XX gen) = UnitaryConverseTheorem.Pif (φ.P ψ) ∧ ∀ ξ ∈ XX gen, UnitaryConverseTheorem.Pure (φ.P ψ) ξ
def IsGammaProportionalityConstant {n : ℕ} (m : BorelRadicalQuotientMeasure E n) {κ : ℝ} {ψ : UnramifiedTraceCharacter E} (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) (σ : Rep E n) (𝒲 : WMs E n)
    (σ' : Rep E n) (𝒲' : WMs E n) (c : V E → ℂ) : Prop := (∀ v, c v ≠ 0) ∧
  ∀ v (𝔉 : FamilyOverPlaces n v) Λ a b a' b', IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ → IsGamma 𝔉 Λ (𝒲 v) a b → IsGamma 𝔉 Λ (𝒲' v) a' b' →
    ∀ y, a y * gN 𝔉 (ℒ.at σ v) y * (b' y * gD 𝔉 (ℒ.at σ' v) y) =
      c v * (a' y * gN 𝔉 (ℒ.at σ' v) y) * (b y * gD 𝔉 (ℒ.at σ v) y)
def ConstantsFromUnramifiedTwist : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n)
  (σ0 : Sigma0 ψ n κ) (ℒ : LT E n), 1 ≤ n → Unr E → Lift m σ0 ℒ → UnramifiedAdditiveDatumAll → FlatFamiliesAll → ExistsGammaFactorAll → TTw →
  ∀ σ' 𝒲' z', InT m σ0 σ' 𝒲' z' → ∃ k : Pl E → ℤ, ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ c, IsGammaProportionalityConstant m σ0 ℒ σ 𝒲 σ' 𝒲' c →
    ∏ w ∈ σ0.S1, c (orb w) = monomialTwistFactor σ0 k z * (monomialTwistFactor σ0 k z')⁻¹
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalFactorsTheory
namespace L
def Near (ε m : ℝ) (x : ℂ) : Prop := 1 ≤ m ∧ x ≠ 0 ∧ ‖x⁻¹ - 1‖ ≤ (m - 1) * ε
variable {ε m m' : ℝ} {x x' : ℂ}
theorem Near.mono (h0 : 0 ≤ ε) (h : Near ε m x) (l : m ≤ m') : Near ε m' x :=
  ⟨h.1.trans l, h.2.1, h.2.2.trans (by gcongr)⟩
theorem Near.mul (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (h : Near ε m x) (h' : Near ε m' x') : Near ε (m * m') (x * x') := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨a', b', c'⟩ := h'
  refine ⟨by nlinarith, mul_ne_zero b b', ?_⟩
  rw [show (x * x')⁻¹ - 1 = (x⁻¹ - 1) * (x'⁻¹ - 1) + (x⁻¹ - 1) + (x'⁻¹ - 1) by rw [mul_inv]; ring]
  have e : ‖(x⁻¹ - 1) * (x'⁻¹ - 1)‖ ≤ (m - 1) * ε * ((m' - 1) * 1) := by
    rw [norm_mul]; exact mul_le_mul c (c'.trans (by gcongr)) (norm_nonneg _) (by nlinarith)
  refine (norm_add₃_le).trans ?_
  nlinarith
theorem near_one {a : ℂ} (h1 : ε ≤ 1 / 2) (h : ‖a‖ ≤ ε) : Near ε 3 (1 - a) := by
  have l : 1 / 2 ≤ ‖1 - a‖ := by have := norm_sub_norm_le 1 a; rw [norm_one] at this; linarith
  have n0 : 1 - a ≠ 0 := fun e => by rw [e, norm_zero] at l; linarith
  refine ⟨by norm_num, n0, ?_⟩
  rw [show (1 - a)⁻¹ - 1 = a / (1 - a) by field_simp; ring, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg a]
theorem near_prod {ι : Type} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hm : 1 ≤ m) (s : Finset ι) {f : ι → ℂ} (h : ∀ i, Near ε m (f i))
    {N : ℕ} (hN : s.card ≤ N) : Near ε (m ^ N) (∏ i ∈ s, f i) := by
  classical
  refine Near.mono h0 ?_ (pow_le_pow_right₀ hm hN)
  clear hN
  induction s using Finset.induction_on with
  | empty => simp [Near]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']; exact (h i).mul h0 h1 ih
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem near_As {y : Ov v → Fin n → ℂ} (hy : ∀ w i, ‖y w i‖ ≤ (residueCardAbove v)⁻¹) :
    Near (residueCardAbove v ^ (-3 / 2 : ℝ)) (3 ^ n * (3 ^ n) ^ n) (invAsaiLValueAtOne y) := by
  have q := two_le_residueCardAbove v
  have q0 : 0 < residueCardAbove v := by linarith
  have h0 : 0 ≤ residueCardAbove v ^ (-3 / 2 : ℝ) := by positivity
  have e1 : (residueCardAbove v)⁻¹ = residueCardAbove v ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
  have h2 : residueCardAbove v ^ (-3 / 2 : ℝ) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (-3 / 2 : ℝ) ≤ -1)).trans ?_
    rw [← e1, ← one_div]; exact one_div_le_one_div_of_le two_pos q
  have h1 : residueCardAbove v ^ (-3 / 2 : ℝ) ≤ 1 := by linarith
  have b : ∀ w w' i j, Near (residueCardAbove v ^ (-3 / 2 : ℝ)) 3 (1 - y w i * y w' j / residueCardAbove v) := fun w w' i j => near_one h2 (by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg q0.le, div_eq_mul_inv]
    calc _ ≤ (residueCardAbove v)⁻¹ * (residueCardAbove v)⁻¹ * (residueCardAbove v)⁻¹ := by gcongr <;> exact hy _ _
      _ = residueCardAbove v ^ (-3 : ℝ) := by rw [e1, ← Real.rpow_add q0, ← Real.rpow_add q0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have c : ∀ w i, Near (residueCardAbove v ^ (-3 / 2 : ℝ)) 3 (1 - y w i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) := fun w i => near_one h2 (by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]
    calc _ ≤ (residueCardAbove v)⁻¹ * residueCardAbove v ^ (-1 / 2 : ℂ).re := by gcongr; exact hy _ _
      _ = _ := by rw [e1, ← Real.rpow_add q0]; norm_num)
  have t : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have cd : ∀ s : Finset (Fin n), s.card ≤ n := fun s => by simpa using s.card_le_univ
  unfold invAsaiLValueAtOne; split_ifs
  · exact (near_prod h0 h1 t _ (fun i => near_prod h0 h1 (by norm_num) _ (b _ _ i) (cd _)) (cd _)).mono h0
      (le_mul_of_one_le_left (by positivity) t)
  · exact (near_prod h0 h1 (by norm_num) _ (c _) (cd _)).mul h0 h1
      (near_prod h0 h1 t _ (fun i => near_prod h0 h1 (by norm_num) _ (b _ _ i) (cd _)) (cd _))
theorem iAs_diff {y : ℂ → Ov v → Fin n → ℂ} (h : ∀ w i, Differentiable ℂ fun s => y s w i) :
    Differentiable ℂ fun s => invAsaiLValueAtOne (y s) := by
  unfold invAsaiLValueAtOne; split_ifs
  · exact Differentiable.fun_finsetProd fun i _ => Differentiable.fun_finsetProd fun j _ =>
      (((h _ i).mul (h _ j)).div_const _).const_sub 1
  · exact (Differentiable.fun_finsetProd fun i _ => ((h _ i).mul_const _).const_sub 1).mul
      (Differentiable.fun_finsetProd fun i _ => Differentiable.fun_finsetProd fun j _ =>
        (((h _ i).mul (h _ j)).div_const _).const_sub 1)
theorem fin {y : ℂ → Ov v → Fin n → ℂ} (h : ∀ w i, Differentiable ℂ fun s => y s w i) {U : Set ℂ}
    (hy : ∀ s ∈ U, ∀ w i, ‖y s w i‖ ≤ (residueCardAbove v)⁻¹) : DifferentiableOn ℂ (fun s => (invAsaiLValueAtOne (y s))⁻¹) U ∧ ∀ s ∈ U,
    (invAsaiLValueAtOne (y s))⁻¹ ≠ 0 ∧ ‖(invAsaiLValueAtOne (y s))⁻¹ - 1‖ ≤ 3 ^ n * (3 ^ n) ^ n * residueCardAbove v ^ (-3 / 2 : ℝ) :=
  ⟨(iAs_diff h).differentiableOn.inv fun s hs => (near_As (hy s hs)).2.1, fun s hs =>
    ⟨inv_ne_zero (near_As (hy s hs)).2.1, (near_As (hy s hs)).2.2.trans (by
      have : 0 ≤ residueCardAbove v ^ (-3 / 2 : ℝ) := Real.rpow_nonneg (by linarith [two_le_residueCardAbove v]) _
      nlinarith)⟩⟩
end L
theorem goodPlaceLFactorBounds_holds : GoodPlaceLFactorBounds := fun n => ⟨3 ^ n * (3 ^ n) ^ n, fun E _ _ _ v 𝔉 χ y b0 hb hu hs hχ hy => by
  have nm : ∀ (s : ℂ) w i, ‖yV 𝔉 χ (fun j => y j + s) w i‖ = residueCardAbove v ^ (-((y ⟨w, (𝔉 w).β.blk i⟩).re + s.re)) := fun s w i => by
    rw [yV, SymplecticTransfer.LF.norm_y (χ := zc χ w) (fun i => hχ ⟨w, i⟩), qv_placeOver_eq_qE]; simp [zc]
  have df : ∀ w i, Differentiable ℂ fun s => yV 𝔉 χ (fun j => y j + s) w i := fun w i =>
    SymplecticTransfer.LF.y_diff (𝔣 := 𝔉 w) (zc χ w) (zc y w) i
  have q1 := (one_lt_placeResidueCard v).le
  refine ⟨L.fin df (U := {s | b0 + 1 < s.re}) fun s h w i => ?_,
    L.fin (y := fun s => yD (yV 𝔉 χ fun j => y j + s)) (U := {s | b0 + 1 < -s.re}) (fun w i => (df _ i).inv fun s => ?_)
      fun s h w i => ?_⟩
  · rw [nm, ← Real.rpow_neg_one]
    have := (abs_le.1 (hy ⟨w, (𝔉 w).β.blk i⟩)).1
    exact Real.rpow_le_rpow_of_exponent_le q1 (by simp only [Set.mem_ofPred_eq] at h; linarith)
  · rw [← norm_pos_iff, nm]; positivity
  · rw [yD, norm_inv, nm, ← Real.rpow_neg (by linarith), ← Real.rpow_neg_one]
    have := (abs_le.1 (hy ⟨cO w, (𝔉 _).β.blk i⟩)).2
    exact Real.rpow_le_rpow_of_exponent_le q1 (by simp only [Set.mem_ofPred_eq] at h; linarith)⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalFactorsTheory
def ProductInvOutsideEqProductInside : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E)
  (σ0 : Sigma0 ψ n κ) (c : V E → ℂ), (Function.mulSupport c).Finite → ∏ᶠ v, c v = 1 →
  ∏ᶠ v : RealSubfieldPlacesOutside σ0.S, (c v.1)⁻¹ = ∏ w ∈ σ0.S1, c (orb w)
def CofinitelyOddUnramified : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E)) (n : ℕ) (b0 : ℝ)
  (φ : Datum S n b0) (ψ : UnramifiedTraceCharacter E), (∀ w ∈ S, cP w ∈ S) →
  (∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v)) ∧
  (∀ Q : V E → Prop, (∀ᶠ v in cofinite, Q v) → ∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, Q v.1) ∧ Infinite (RealSubfieldPlacesOutside S)
def SatakeParameterTrivialBound : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (𝔉 : FamilyOverPlaces n v)
  (χ : ZZ 𝔉) (ℓ : LTv n v) (t : Ov v → Fin (2 * n + 1) → ℂ), 1 ≤ n → IsUnramifiedFamily 𝔉 → IsSat 𝔉 χ → (∀ j, ‖χ j‖ = 1) →
  IsUnramifiedLocalFactor ℓ t → (∀ j : FamilyBlockIndex 𝔉, ∀ x, (lf 𝔉 ℓ j).P.eval x = 0 → qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖) →
  ∀ w a, ‖t w a‖ ≤ residueCardAbove v ^ (1 / 2 : ℝ)
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {S : Finset (Pl E)}
abbrev prW (x : UnitaryConverseTheorem.GLFiniteAdeles E n) (u : Pf E S) : GL (Fin n) (Fv E u.1) := GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u.1) x
abbrev prV (v : V E) (x : UnitaryConverseTheorem.GLFiniteAdeles E n) : LocalSiegelLevi n v := GeneralLinearGroup.map (prf v) x
theorem gw_prV_eq_prW (v : RealSubfieldPlacesOutside S) (w : Ov v.1) (x : UnitaryConverseTheorem.GLFiniteAdeles E n) : gw w (prV v.1 x) = prW x (v.pf w) := by
  ext i j
  rfl
theorem sph_K {u : Pl E} {W : GL (Fin n) (Fv E u) → ℂ} (h : IsNormalizedSphericalGL W) {k} (hk : k ∈ IntegralGLSubgroup u (Fin n)) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  rw [rightTranslate_apply₂, one_mul] at this
  rw [this, h.1]
theorem fin_supp {W : LocalFunctionFamilies S n} (h : ∀ᶠ u in cofinite, IsNormalizedSphericalGL (W u)) (x : UnitaryConverseTheorem.GLFiniteAdeles E n) :
    (Function.mulSupport fun u => W u (prW x u)).Finite := by
  have h2 : ∀ᶠ u : Pf E S in cofinite, prW x u ∈ IntegralGLSubgroup u.1 (Fin n) :=
    (Subtype.val_injective.tendsto_cofinite).eventually (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ x)
  exact (h.and h2).mono fun u hu => sph_K hu.1 hu.2
open Classical in
def prodAwayFromPlace (v : RealSubfieldPlacesOutside S) (W : LocalFunctionFamilies S n) (x : UnitaryConverseTheorem.GLFiniteAdeles E n) : ℂ := ∏ᶠ u : Pf E S, if u.1 ∈ v.1.1 then 1 else W u (prW x u)
open Classical in
theorem prodWhittaker_eq_tensorOverPlaces_mul (v : RealSubfieldPlacesOutside S) {W : LocalFunctionFamilies S n} (h : ∀ᶠ u in cofinite, IsNormalizedSphericalGL (W u)) (x : UnitaryConverseTheorem.GLFiniteAdeles E n) :
    UnitaryConverseTheorem.productOutside W x = tensorOverPlaces (fun w : Ov v.1 => W (v.pf w)) (prV v.1 x) * prodAwayFromPlace v W x := by
  have hf := fin_supp h x
  have e : ∀ u : Pf E S, W u (prW x u) = (if u.1 ∈ v.1.1 then W u (prW x u) else 1) *
      (if u.1 ∈ v.1.1 then 1 else W u (prW x u)) := fun u => by
    split_ifs <;> simp
  have hA : (Function.mulSupport fun u : Pf E S => if u.1 ∈ v.1.1 then W u (prW x u) else 1).Finite :=
    hf.subset fun u hu => by
      by_cases c : u.1 ∈ v.1.1
      · simpa [Function.mem_mulSupport, c] using hu
      · simp [Function.mem_mulSupport, c] at hu
  have hB : (Function.mulSupport fun u : Pf E S => if u.1 ∈ v.1.1 then 1 else W u (prW x u)).Finite :=
    hf.subset fun u hu => by
      by_cases c : u.1 ∈ v.1.1
      · simp [Function.mem_mulSupport, c] at hu
      · simpa [Function.mem_mulSupport, c] using hu
  have inj : Function.Injective fun w : Ov v.1 => v.pf w := fun a b h =>
    Subtype.ext (congrArg (fun u : Pf E S => u.1) h)
  have e2 : ∏ᶠ u : Pf E S, (if u.1 ∈ v.1.1 then W u (prW x u) else 1) =
      tensorOverPlaces (fun w : Ov v.1 => W (v.pf w)) (prV v.1 x) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := Finset.univ.image fun w : Ov v.1 => v.pf w), Finset.prod_image
      (fun a _ b _ h => inj h), tensorOverPlaces]
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [if_pos w.2, gw_prV_eq_prW]
    · intro u hu
      have c : u.1 ∈ v.1.1 := by
        by_contra c
        simp [Function.mem_mulSupport, c] at hu
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨⟨u.1, c⟩, rfl⟩
  rw [UnitaryConverseTheorem.productOutside, finprod_congr e, finprod_mul_distrib hA hB, e2, prodAwayFromPlace]
def TT (v : V E) (R : UnitaryConverseTheorem.GLFiniteAdeles E n → ℂ) : FnL n v →ₗ[ℂ] (UnitaryConverseTheorem.GLFiniteAdeles E n → ℂ) where
  toFun Φ x := Φ (prV v x) * R x
  map_add' a b := by funext x; simp [add_mul]
  map_smul' c a := by funext x; simp [mul_assoc]
open Classical in
def upd (v : RealSubfieldPlacesOutside S) (W : LocalFunctionFamilies S n) (g : ∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ) : LocalFunctionFamilies S n :=
  fun u => if h : u.1 ∈ v.1.1 then g ⟨u.1, h⟩ else W u
theorem update_apply_placeOver (v : RealSubfieldPlacesOutside S) (W : LocalFunctionFamilies S n) (g) (w : Ov v.1) : upd v W g (v.pf w) = g w := by
  simp only [upd]
  rw [dif_pos w.2]
theorem upd_apply_of_notMem (v : RealSubfieldPlacesOutside S) (W : LocalFunctionFamilies S n) (g) {u : Pf E S} (h : u.1 ∉ v.1.1) : upd v W g u = W u := by
  simp only [upd]
  rw [dif_neg h]
open Classical in
theorem restP_upd (v : RealSubfieldPlacesOutside S) (W : LocalFunctionFamilies S n) (g) : prodAwayFromPlace v (upd v W g) = prodAwayFromPlace v W := by
  funext x
  refine finprod_congr fun u => ?_
  by_cases c : u.1 ∈ v.1.1
  · simp [c]
  · simp [c, upd_apply_of_notMem v W g c]
theorem fin_over (v : RealSubfieldPlacesOutside S) : {u : Pf E S | u.1 ∈ v.1.1}.Finite :=
  (v.1.1.finite_toSet).preimage Subtype.val_injective.injOn
theorem eventually_sphGL_upd (v : RealSubfieldPlacesOutside S) {W : LocalFunctionFamilies S n} (h : ∀ᶠ u in cofinite, IsNormalizedSphericalGL (W u)) (g) :
    ∀ᶠ u in cofinite, IsNormalizedSphericalGL (upd v W g u) := by
  filter_upwards [h, (fin_over (S := S) v).compl_mem_cofinite] with u hu hc
  rwa [upd_apply_of_notMem v W g hc]
theorem rt_tensorOverPlaces₃ {v : V E} (a : LocalSiegelLevi n v) (g : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ) :
    rt a (tensorOverPlaces g) = tensorOverPlaces fun w => rt (gw w a) (g w) := by
  funext x
  simp [tensorOverPlaces, map_mul]
theorem sph_of (v : RealSubfieldPlacesOutside S) (w : Ov v.1) {a : LocalSiegelLevi n v.1} (ha : a = 1) {f : GL (Fin n) (Fv E w.1) → ℂ} (h : IsNormalizedSphericalGL f) :
    IsNormalizedSphericalGL (rt (gw w a) f) := by
  subst ha
  rw [map_one, rightTranslate_one₃]
  exact h
theorem orbit_placeAbove_eq (v : RealSubfieldPlacesOutside S) (w : Ov v.1) : orb (v.pf w).1 = v.1 := orb_val w
variable {b0 : ℝ} (φ : Datum S n b0) (ψ : UnramifiedTraceCharacter E)
theorem tensorOverPlaces_mem_placeTensorSpan {v : RealSubfieldPlacesOutside S} {g : ∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ} (h : ∀ w, g w ∈ φ.P ψ (v.pf w)) :
    tensorOverPlaces g ∈ φ.DatumWhittakerModel ψ false v := by
  unfold Datum.DatumWhittakerModel WhittakerModelOverPlaces
  simp only [Bool.false_eq_true, if_false]
  exact Submodule.subset_span ⟨g, h, rfl⟩
theorem rightInvariant_localWhittakerSpace (u : Pf E S) : IsRightInvariantSpace (φ.P ψ u) := Fam.rInv_whittakerModel _ _
theorem span_main {T : Finset (RealSubfieldPlacesOutside S)} {gen : ∀ v : RealSubfieldPlacesOutside S, Set (∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ)}
    (h2 : ∀ v, ∀ g ∈ gen v, ∀ w, g w ∈ φ.P ψ (v.pf w))
    (h3 : ∀ v, φ.DatumWhittakerModel ψ false v ≤ Submodule.span ℂ {W | ∃ g ∈ gen v, ∃ a : LocalSiegelLevi n v.1, W = rt a (tensorOverPlaces g)})
    (B0 : Finset (RealSubfieldPlacesOutside S)) (B : Finset (RealSubfieldPlacesOutside S)) : B ⊆ B0 → ∀ W : LocalFunctionFamilies S n, UnitaryConverseTheorem.Pure (φ.P ψ) W →
    (∀ v ∉ B, ∃ g ∈ gen v, ∃ a : LocalSiegelLevi n v.1, (v ∉ B0 → a = 1) ∧ ∀ w, W (v.pf w) = rt (gw w a) (g w)) →
    UnitaryConverseTheorem.productOutside W ∈ Submodule.span ℂ (UnitaryConverseTheorem.productOutside '' XX gen) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro _ W _ hW
    choose g hg a ha hWg using fun v => hW v (Finset.notMem_empty v)
    refine Submodule.subset_span ⟨W, ⟨g, a, hg, ?_, hWg⟩, rfl⟩
    exact (B0.finite_toSet).subset fun v hv => by
      by_contra c
      exact hv (ha v c)
  | insert v0 B hv0 ih =>
    intro hB W hP hW
    have hmem := h3 v0 (tensorOverPlaces_mem_placeTensorSpan φ ψ (g := fun w => W (v0.pf w)) fun w => hP.1 _)
    have hle : Submodule.span ℂ {W' | ∃ g ∈ gen v0, ∃ a : LocalSiegelLevi n v0.1, W' = rt a (tensorOverPlaces g)} ≤
        (Submodule.span ℂ (UnitaryConverseTheorem.productOutside '' XX gen)).comap (TT v0.1 (prodAwayFromPlace v0 W)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, a, rfl⟩
      set g' : ∀ w : Ov v0.1, GL (Fin n) (Fv E w.1) → ℂ := fun w => rt (gw w a) (g w) with hg'
      have hs := eventually_sphGL_upd v0 hP.2 g'
      have e : TT v0.1 (prodAwayFromPlace v0 W) (rt a (tensorOverPlaces g)) = UnitaryConverseTheorem.productOutside (upd v0 W g') := by
        funext x
        rw [prodWhittaker_eq_tensorOverPlaces_mul v0 hs x, restP_upd, rt_tensorOverPlaces₃]
        simp only [update_apply_placeOver]
        rfl
      show TT v0.1 (prodAwayFromPlace v0 W) (rt a (tensorOverPlaces g)) ∈ Submodule.span ℂ (UnitaryConverseTheorem.productOutside '' XX gen)
      rw [e]
      refine ih (fun x hx => hB (Finset.mem_insert_of_mem hx)) _ ⟨fun u => ?_, hs⟩ fun v hv => ?_
      · by_cases c : u.1 ∈ v0.1.1
        · have := rightInvariant_localWhittakerSpace φ ψ u (gw (⟨u.1, c⟩ : Ov v0.1) a) _ (h2 v0 g hg ⟨u.1, c⟩)
          simpa [upd, c, hg'] using this
        · rw [upd_apply_of_notMem v0 W g' c]; exact hP.1 u
      · by_cases e' : v = v0
        · subst e'
          exact ⟨g, hg, a, fun c => absurd (hB (Finset.mem_insert_self _ _)) c, fun w => update_apply_placeOver _ _ _ w⟩
        · obtain ⟨g1, h1, a1, ha1, hw1⟩ := hW v (by simp [e', hv])
          refine ⟨g1, h1, a1, ha1, fun w => ?_⟩
          rw [upd_apply_of_notMem v0 W g' fun c => e' (Subtype.ext ?_)]
          · exact hw1 w
          · exact (orbit_placeAbove_eq v w).symm.trans (mem_iff_orb.1 c)
    have := hle hmem
    have e : TT v0.1 (prodAwayFromPlace v0 W) (tensorOverPlaces fun w => W (v0.pf w)) = UnitaryConverseTheorem.productOutside W := by
      funext x
      rw [prodWhittaker_eq_tensorOverPlaces_mul v0 hP.2 x]
      rfl
    rw [← e]
    exact this
theorem pkSpan : GeneratingFamilySpanPurity := by
  intro E _ _ _ S n b0 φ ψ T gen W0 hS h2 h3 h4
  have hpure : ∀ ξ ∈ XX gen, UnitaryConverseTheorem.Pure (φ.P ψ) ξ := by
    rintro ξ ⟨g, a, hg, ha, hξ⟩
    have hu : ∀ u : Pf E S, ξ u = rt (gw (atO u.1) (a (realSubfieldPlaceBelow hS u))) (g (realSubfieldPlaceBelow hS u) (atO u.1)) := fun u =>
      hξ (realSubfieldPlaceBelow hS u) (atO u.1)
    refine ⟨fun u => ?_, ?_⟩
    · rw [hu u]
      exact rightInvariant_localWhittakerSpace φ ψ u _ _ (h2 (realSubfieldPlaceBelow hS u) _ (hg _) (atO u.1))
    · have hF : ((T : Set (RealSubfieldPlacesOutside S)) ∪ {v | a v ≠ 1}).Finite := T.finite_toSet.union ha
      refine (hF.preimage' (f := realSubfieldPlaceBelow hS) fun v _ => ?_).subset fun u hu' => ?_
      · refine (fin_over v).subset fun u hu => ?_
        have : realSubfieldPlaceBelow hS u = v := hu
        show u.1 ∈ v.1.1
        rw [← this]
        exact (atO u.1).2
      · by_contra c
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at c
        apply hu'
        have e4 := h4 (realSubfieldPlaceBelow hS u) c.1
        have : g (realSubfieldPlaceBelow hS u) = W0 (realSubfieldPlaceBelow hS u) := by
          have := hg (realSubfieldPlaceBelow hS u)
          rwa [e4.1] at this
        have hs : IsNormalizedSphericalGL (g (realSubfieldPlaceBelow hS u) (atO u.1 : Ov (realSubfieldPlaceBelow hS u).1)) := by
          have e5 := congrFun this (atO u.1 : Ov (realSubfieldPlaceBelow hS u).1)
          rw [e5]
          exact (e4.2 _).1
        show IsNormalizedSphericalGL (ξ u)
        rw [hu u]
        exact sph_of (realSubfieldPlaceBelow hS u) (atO u.1 : Ov (realSubfieldPlaceBelow hS u).1) c.2 hs
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), hpure⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact Submodule.subset_span ⟨ξ, hpure ξ hξ, rfl⟩
  · rintro _ ⟨W, hW, rfl⟩
    classical
    have hbad : {v : RealSubfieldPlacesOutside S | v ∈ T ∨ ∃ w, ¬ IsNormalizedSphericalGL (W (v.pf w))}.Finite := by
      have h1 : {u : Pf E S | ¬ IsNormalizedSphericalGL (W u)}.Finite := hW.2
      have h5 := (h1.image fun u => orb u.1).preimage (f := fun v : RealSubfieldPlacesOutside S => v.1) Subtype.val_injective.injOn
      refine (T.finite_toSet.union h5).subset ?_
      rintro v (hv | ⟨w, hw⟩)
      · exact .inl hv
      · exact .inr ⟨v.pf w, hw, orbit_placeAbove_eq v w⟩
    refine span_main φ ψ (T := T) h2 h3 hbad.toFinset hbad.toFinset subset_rfl W hW fun v hv => ?_
    have hv' : v ∉ T ∧ ∀ w, IsNormalizedSphericalGL (W (v.pf w)) := by
      simpa using hv
    have e4 := h4 v hv'.1
    refine ⟨W0 v, by rw [e4.1]; rfl, 1, fun _ => rfl, fun w => ?_⟩
    rw [map_one, rightTranslate_one₃]
    exact (e4.2 w).2 _ (hW.1 _) (hv'.2 w)
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalFactorsTheory
theorem pkFin : ProductInvOutsideEqProductInside := by
  classical
  intro E _ _ _ n κ ψ σ0 c hc h1
  have inj : Set.InjOn (orb : Pl E → V E) (σ0.S1 : Set (Pl E)) := fun w hw u hu e => by
    have hm : u ∈ (orb w).1 := mem_iff_orb.2 e.symm
    rcases placeOver_eq_or_eq_conj (atO w) ⟨u, hm⟩ with e' | e'
    · exact (Subtype.ext_iff.1 e').symm
    · have e2 : u = cP w := Subtype.ext_iff.1 e'
      exact absurd (e2 ▸ hu) (σ0.sp w hw)
  set T : Finset (V E) := σ0.S1.image orb with hT
  have hmem : ∀ v : V E, (∀ w ∈ v.1, w ∉ σ0.S) ↔ v ∈ (Set.univ \ (T : Set (V E))) := fun v => by
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, hT, Finset.mem_image, not_exists, not_and]
    constructor
    · intro h w hw e
      exact h w (mem_iff_orb.2 e) (Finset.mem_union_left _ hw)
    · intro h w hw hs
      rcases Finset.mem_union.1 hs with h2 | h2
      · exact h w h2 (mem_iff_orb.1 hw)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
        exact h u hu ((orbit_conjPlace₂ u).symm.trans (mem_iff_orb.1 hw))
  have hsplit := finprod_mem_inter_mul_sdiff' (f := c) (s := Set.univ) (T : Set (V E))
    (hc.subset Set.inter_subset_right)
  rw [Set.univ_inter, finprod_mem_coe_finset, finprod_mem_univ, h1] at hsplit
  have hA : ∏ᶠ v : RealSubfieldPlacesOutside σ0.S, c v.1 = ∏ᶠ v ∈ (Set.univ \ (T : Set (V E))), c v :=
    (finprod_comp_equiv (Equiv.subtypeEquivRight hmem) (f := fun j : ↥(Set.univ \ (T : Set (V E))) => c j.1)).trans
      (finprod_set_coe_eq_finprod_mem _)
  have hinv : ∏ᶠ v : RealSubfieldPlacesOutside σ0.S, (c v.1)⁻¹ = (∏ᶠ v : RealSubfieldPlacesOutside σ0.S, c v.1)⁻¹ := finprod_inv_distrib _
  have hprod : ∏ w ∈ σ0.S1, c (orb w) = ∏ v ∈ T, c v := (Finset.prod_image inj).symm
  rw [hinv, hA, hprod]
  exact (eq_inv_of_mul_eq_one_left hsplit).symm
theorem pkCof : CofinitelyOddUnramified := by
  intro E _ _ _ S n b0 φ ψ hS
  exact ⟨(eventually_placesOutside_of_eventually ψ.ev_odd).and (eventually_forall_placeAbove_of_eventually φ.unr), fun Q h => eventually_placesOutside_of_eventually h, inferInstance⟩
theorem satakeParameterTrivialBound_holds : SatakeParameterTrivialBound := by
  intro E _ _ _ n v 𝔉 χ ℓ t hn hU hS hχ hL hP w a
  have hq : (0 : ℝ) < residueCardAbove v := by rw [← qv_placeOver_eq_qE w]; exact residueCard_pos₃ _
  by_cases h0 : t w a = 0
  · rw [h0, norm_zero]; exact (Real.rpow_pos_of_pos hq _).le
  let j : FamilyBlockIndex 𝔉 := ⟨w, (𝔉 w).β.blk ⟨0, hn⟩⟩
  have hj : χ j ≠ 0 := fun e => by simpa [e] using hχ j
  have hroot : (lf 𝔉 ℓ j).P.eval (t w a * χ j)⁻¹ = 0 := by
    rw [((hL 𝔉 χ hU hS j).2.2 _).1]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    show 1 - t w a * χ j * (t w a * χ j)⁻¹ = 0
    rw [mul_inv_cancel₀ (mul_ne_zero h0 hj), sub_self]
  have h1 := hP j _ hroot
  have e1 : (j.1.1 : Pl E) = w.1 := rfl
  rw [e1, qv_placeOver_eq_qE w, norm_inv, norm_mul, hχ j, mul_one] at h1
  have hpos : 0 < ‖t w a‖ := norm_pos_iff.2 h0
  have e2 : residueCardAbove v ^ (-1 / 2 : ℝ) = (residueCardAbove v ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hq.le]; norm_num
  rw [e2] at h1
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hq _) hpos).1 h1 |> fun h => by simpa using h
end UnitaryLift.Pk
end
end
