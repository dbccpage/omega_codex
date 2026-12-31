import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.LevelsAndExponents
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Statement
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
section
variable {k : Fld} [NumberField k]
def IsEntirePartialLFunction₂ (S : Finset (AutomorphicTensorProduct.Pl k)) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (e : ℕ) (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ Poly f ∧ ∀ s : ℂ, 1 < s.re →
  ∃ L, HasProd (fun v : {v // v ∉ S} => (dF (t v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) L ∧ f s = (s - 1) ^ e * L
def pt2 (a b : CF k) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := tn (satI {a} v) (satI {b} v)
def HasControlledRamification (S : Finset (AutomorphicTensorProduct.Pl k)) (lv : AutomorphicTensorProduct.Pl k → ℕ) (μ : (k →+* ℂ) → ℝ) (a : CF k) : Prop := a.f.Unitary ∧ (∀ v ∉ S, (a.f.loc v).Sph) ∧
  (∀ v ∈ S, AllHaveCongruenceFixedVector (isobaricSupport {a} v) (lv v)) ∧ ∀ τ, ∀ z ∈ a.f.inf τ, ‖z‖ ≤ μ τ
def sz (S : Finset (AutomorphicTensorProduct.Pl k)) (lv : AutomorphicTensorProduct.Pl k → ℕ) (μ : (k →+* ℂ) → ℝ) : ℝ :=
  (∏ v ∈ S, SymplecticTransfer.qv v ^ (lv v + cψ (ψv v) + 1)) * ∏ τ, (3 + μ τ)
def AdditiveCharacterUnramifiedOutside (S : Finset (AutomorphicTensorProduct.Pl k)) : Prop := ∀ v ∉ S, nPsi _ (ψv v) = 0
def TpO (S : Finset (AutomorphicTensorProduct.Pl k)) (a : CF k) : Prop := ∀ v ∉ S, ∀ α ∈ satI {a} v, ‖α‖ = 1
def du (a : CF k) : CF k := cf a.f.dual a.2
end
def AllK (P : ∀ (k : Fld) [NumberField k], Prop) : Prop := ∀ (k : Fld) [NumberField k], P k
def PartialFunctionalEquation : Prop := AllK fun k _ => ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (a b : CF k) (e : ℕ) (f x y : ℂ → ℂ), a.f.Unitary → b.f.Unitary → AdditiveCharacterUnramifiedOutside S →
  (∀ v ∉ S, (a.f.loc v).Sph ∧ (b.f.loc v).Sph) → IsEntirePartialLFunction₂ S (pt2 a b) e f → RankinSelbergTheory.Gam a.f b.f x y →
  MeromorphicEq (fun s => f s * (-s) ^ e) fun s => (s - 1) ^ e * (x s / y s) * (∏ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) s) *
    conj (f (1 - conj s))
def ArR : Prop := ∀ N R : ℕ, ∃ A : ℕ, AllK fun k _ => ∀ (a b : CF k) (μ : (k →+* ℂ) → ℝ), a.f.Unitary → b.f.Unitary → a.rk ≤ N → b.rk ≤ N →
  (∀ τ, 0 ≤ μ τ) → (∀ τ, ∀ z ∈ a.f.inf τ + b.f.inf τ, ‖z‖ ≤ μ τ) → ∃ x y W : ℂ → ℂ, RankinSelbergTheory.Gam a.f b.f x y ∧ Continuous W ∧
    MeromorphicEq (fun s => x s / y s) (fun s => x (s + 2 * R) / y (s + 2 * R) * W s) ∧
    ∀ s : ℂ, |s.re| ≤ R + 1 → ‖W s‖ ≤ (∏ τ, (3 + μ τ)) ^ A * (1 + |s.im|) ^ (A * Module.finrank ℚ k)
def FiR : Prop := ∀ N : ℕ, ∃ R₀ : ℕ, ∀ R ≥ R₀, ∃ A : ℕ, AllK fun k _ => ∀ (a b : CF k) (v : AutomorphicTensorProduct.Pl k) (l : ℕ), a.f.Unitary → b.f.Unitary →
  a.rk ≤ N → b.rk ≤ N → AllHaveCongruenceFixedVector (isobaricSupport {a} v) l → AllHaveCongruenceFixedVector (isobaricSupport {b} v) l → ∃ W : ℂ → ℂ,
    MeromorphicEq (multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v)) (fun s => multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (s + 2 * R) * W s) ∧
    ∀ s : ℂ, s.re = 1 / 2 - R → ContinuousAt W s ∧ ‖W s‖ ≤ (SymplecticTransfer.qv v ^ (l + cψ (ψv v) + 1)) ^ A
def LeftRightLineBound : Prop := ∀ N : ℕ, ∃ R A : ℕ, 7 ≤ R ∧ AllK fun k _ => ∀ S lv μ (a b : CF k) (e : ℕ) (f : ℂ → ℂ), a.rk ≤ N → b.rk ≤ N →
  (∀ τ, 0 ≤ μ τ) → HasControlledRamification S lv μ a → HasControlledRamification S lv μ b → AdditiveCharacterUnramifiedOutside S → e ≤ 1 → IsEntirePartialLFunction₂ S (pt2 a b) e f →
  ∀ s : ℂ, s.re = 1 / 2 - R → ‖f s‖ ≤ sz S lv μ ^ A * (1 + |s.im|) ^ (A * Module.finrank ℚ k) * ‖f (s + 2 * R)‖
def RankinSelbergFunctionsExist : Prop := AllK fun k _ => ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (a b : CF k), a.f.Unitary → b.f.Unitary →
  (∀ v ∉ S, (a.f.loc v).Sph ∧ (b.f.loc v).Sph) → (a = b ∨ ∀ t, ¬ RankinSelbergTheory.Du a.f b.f.dual t) →
  (∀ v ∉ S, pt2 a (du b) v = tn (satI {a} v) ((satI {b} v).map (·⁻¹))) ∧
  ∃ f, IsEntirePartialLFunction₂ S (pt2 a (du b)) (if a = b then 1 else 0) f ∧ ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0
def ConductorControlBasic : Prop := ∀ n : ℕ, ∃ C : ℕ, AllK fun k _ => ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (l : AutomorphicTensorProduct.Pl k → ℕ) μ (π : CF k), π.rk = n → (∀ τ, 0 ≤ μ τ) →
  (π.f.Unitary → (∀ v ∉ S, (π.f.loc v).Sph) → (∀ v ∈ S, HasCongruenceFixedVector (x := ptV k v) (π.f.loc v) (l v)) → (∀ τ, ∀ z ∈ π.f.inf τ, ‖z‖ ≤ μ τ) →
    HasControlledRamification S (fun v => C * (l v + cψ (ψv v) + 1)) μ π) ∧ (HasControlledRamification S l μ π → HasControlledRamification S l μ (du π)) ∧ HasControlledRamification S l μ (TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)) ∧
  (∀ l' μ', (∀ v, l v ≤ l' v) → (∀ τ, μ τ ≤ μ' τ) → HasControlledRamification S l μ π → HasControlledRamification S l' μ' π) ∧
  ∀ v, π.f.Unitary → (π.f.loc v).Sph → HasCongruenceFixedVector (x := ptV k v) (π.f.loc v) 0
def Pick : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C : ℕ, AllK fun k _ => TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ S l μ (π : CF k), π.rk = n → (∀ τ, 0 ≤ μ τ) → HasControlledRamification S l μ π → TpO S π →
  ∑ τ, (π.f.inf τ).sum = 0 → let o := TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)
  ∃ π' : CF k, π'.rk ≤ n ^ 2 ∧ HasControlledRamification S (fun v => C * (l v + cψ (ψv v) + 1)) (fun τ => 2 * μ τ) π' ∧ TpO S π' ∧
    o ≠ π ∧ o ≠ π' ∧ π ≠ π' ∧ (∀ a ∈ [o, π, π'], ∀ b ∈ [o, π, π'], a ≠ b → ∀ t, ¬ RankinSelbergTheory.Du a.f b.f.dual t) ∧
    (π' = du π ∨ du π = π ∧ ∃ E E' : ℂ → ℂ, ∃ Y Y' : AutomorphicTensorProduct.Pl k → Multiset ℂ, IsEntirePartialLFunction₂ S Y 0 E ∧ IsEntirePartialLFunction₂ S Y' 0 E' ∧
      ∀ v ∉ S, pt2 π (du π') v = satI {π} v + Y v ∧ pt2 π' (du π) v = satI {π} v + Y' v)
def Disc : Prop := AllK fun k _ => ∃ T : Finset (AutomorphicTensorProduct.Pl k), AdditiveCharacterUnramifiedOutside T ∧ (∀ v ∈ T, 0 < cψ (ψv v)) ∧
  ∏ v ∈ T, SymplecticTransfer.qv v ^ cψ (ψv v) ≤ |(discr k : ℝ)|
def NSk : Prop := ∀ n : ℕ, 2 ≤ n → ∃ c > (0 : ℝ), AllK fun k _ => TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (l : AutomorphicTensorProduct.Pl k → ℕ) (π : CF k),
  π.rk = n → π.f.Unitary → (∀ v ∉ S, (π.f.loc v).Sph) → TpO S π → (∀ v ∈ S, HasCongruenceFixedVector (x := ptV k v) (π.f.loc v) (l v)) →
  ∑ τ, (π.f.inf τ).sum = 0 → ∃ L, IsEntirePartialLFunction₂ S (satI {π}) 0 L ∧ ∀ β : ℝ,
    1 - c / Real.log (|(discr k : ℝ)| * (∏ v ∈ S, SymplecticTransfer.qv v ^ (l v + 1)) * ∏ τ, ((π.f.inf τ).map fun z => 3 + ‖z‖).prod) < β → L β ≠ 0
end CyclicBaseChange.L
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace LocalParameterBounds
open Complex in
theorem line_le {P : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, P s) {L U : ℂ → ℝ} (cL : Continuous L) (cU : Continuous U)
    {c : ℝ} (H : ∀ s : ℂ, s.re = c → P s → L s ≤ U s) (s : ℂ) (hs : s.re = c) : L s ≤ U s := by
  have hn : ∀ᶠ z in 𝓝[≠] s, P z := by
    have := disjoint_principal_right.1 (mem_codiscrete.1 h s)
    simpa [Filter.Eventually] using this
  have cγ : Continuous fun t : ℝ => s + t * I := by fun_prop
  have t0 : Tendsto (fun t : ℝ => s + t * I) (𝓝[≠] 0) (𝓝 s) :=
    (cγ.tendsto' 0 s (by simp)).mono_left nhdsWithin_le_nhds
  have tγ : Tendsto (fun t : ℝ => s + t * I) (𝓝[≠] 0) (𝓝[≠] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ t0
      (eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht)
  have t1 : Tendsto (fun t : ℝ => L (s + t * I)) (𝓝[≠] 0) (𝓝 (L s)) := (cL.tendsto s).comp t0
  have t2 : Tendsto (fun t : ℝ => U (s + t * I)) (𝓝[≠] 0) (𝓝 (U s)) := (cU.tendsto s).comp t0
  exact le_of_tendsto_of_tendsto t1 t2 ((tγ.eventually hn).mono fun t ht => H _ (by simp [hs]) ht)
theorem key {fs fs' s s' G W : ℂ} {e : ℕ} {B : ℝ} (he : e ≤ 1) (h1 : fs * (-s) ^ e = (s - 1) ^ e * (G * W) * conj fs')
    (h2 : fs' * (-s') ^ e = (s' - 1) ^ e * G * conj fs) (n1 : ‖s'‖ = ‖s - 1‖) (n2 : ‖s' - 1‖ = ‖s‖) (ns : 1 ≤ ‖s‖)
    (hB : ‖W‖ ≤ B) : ‖fs‖ ^ 2 ≤ 4 * B * ‖fs'‖ ^ 2 := by
  have E1 := congrArg norm h1
  have E2 := congrArg norm h2
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_conj, n1, n2] at E1 E2
  set a := ‖fs‖
  set b := ‖fs'‖
  set u := ‖s‖ ^ e with hu
  set w := ‖s - 1‖ ^ e with hw
  set g := ‖G‖
  set V := ‖W‖
  have u1 : 1 ≤ u := one_le_pow₀ ns
  have w0 : 0 ≤ w := by positivity
  have wu : w ≤ 2 * u := by
    have t : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
    obtain h | h : e = 0 ∨ e = 1 := by omega
    · simp [hu, hw, h]
    · simp only [hu, hw, h, pow_one]; linarith
  have id : a ^ 2 * u ^ 2 = w ^ 2 * V * b ^ 2 := by linear_combination (a * u) * E1 - (w * V * b) * E2
  have V0 : 0 ≤ V := norm_nonneg _
  have w2 : w ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have up : 0 < u ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ up
  rw [id]
  calc w ^ 2 * V * b ^ 2 ≤ (4 * u ^ 2) * B * b ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul w2 hB V0 (by positivity)) (by positivity)
    _ = _ := by ring
theorem arith {M P T : ℝ} (A₁ A₂ d : ℕ) (hM : 3 ≤ M) (hP : 1 ≤ P) (hT : 1 ≤ T) :
    4 * (M ^ A₁ * T ^ (A₁ * d) * P ^ A₂) ≤ ((P * M) ^ (A₁ + A₂ + 1) * T ^ ((A₁ + A₂ + 1) * d)) ^ 2 := by
  have Y : 3 ≤ P * M := by nlinarith
  have Y1 : 1 ≤ P * M := by linarith
  have a1 : M ^ A₁ ≤ (P * M) ^ A₁ := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have a2 : P ^ A₂ ≤ (P * M) ^ A₂ := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have a3 : T ^ (A₁ * d) ≤ T ^ ((A₁ + A₂ + 1) * d) := pow_le_pow_right₀ hT (Nat.mul_le_mul_right _ (by omega))
  have a4 : 1 ≤ T ^ ((A₁ + A₂ + 1) * d) := one_le_pow₀ hT
  set Z := T ^ ((A₁ + A₂ + 1) * d)
  have a5 : M ^ A₁ * P ^ A₂ ≤ (P * M) ^ (A₁ + A₂) := by
    rw [pow_add]; exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have a6 : (3 : ℝ) ≤ (P * M) ^ (A₁ + A₂ + 1) := Y.trans (le_self_pow₀ Y1 (by omega))
  have a7 : (P * M) ^ (A₁ + A₂ + 1) = (P * M) ^ (A₁ + A₂) * (P * M) := pow_succ _ _
  set X := (P * M) ^ (A₁ + A₂ + 1)
  set X0 := (P * M) ^ (A₁ + A₂)
  have X01 : 1 ≤ X0 := one_le_pow₀ Y1
  have m1 : M ^ A₁ * T ^ (A₁ * d) * P ^ A₂ ≤ X0 * Z := by
    calc M ^ A₁ * T ^ (A₁ * d) * P ^ A₂ = (M ^ A₁ * P ^ A₂) * T ^ (A₁ * d) := by ring
      _ ≤ X0 * Z := mul_le_mul a5 a3 (by positivity) (by positivity)
  have m2 : 4 * X0 ≤ X ^ 2 := by rw [a7]; nlinarith [mul_le_mul a6 a6 (by norm_num) (by linarith)]
  have m3 : Z ≤ Z ^ 2 := by nlinarith
  calc 4 * (M ^ A₁ * T ^ (A₁ * d) * P ^ A₂) ≤ 4 * (X0 * Z) := by linarith
    _ = (4 * X0) * Z := by ring
    _ ≤ X ^ 2 * Z ^ 2 := mul_le_mul m2 m3 (by linarith) (by positivity)
    _ = _ := by ring
end LocalParameterBounds
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalParameterBounds
theorem pB0 (fe : PartialFunctionalEquation) (ar : ArR) (fi : FiR) : LeftRightLineBound := fun N => by
  obtain ⟨R₀, hR⟩ := fi N
  obtain ⟨A₂, h2⟩ := hR (max R₀ 7) (le_max_left _ _)
  obtain ⟨A₁, h1⟩ := ar N (max R₀ 7)
  have R7 : 7 ≤ max R₀ 7 := le_max_right _ _
  generalize max R₀ 7 = R at *
  refine ⟨R, A₁ + A₂ + 1, R7, fun k _ S lv μ a b e F ra rb hμ ca cb pu he hF => ?_⟩
  obtain ⟨ua, spa, sza, ba⟩ := ca
  obtain ⟨ub, spb, szb, bb⟩ := cb
  obtain ⟨x, y, W, hg, -, ex, bW⟩ := h1 k a b μ ua ub ra rb hμ (fun τ z hz => by
    rcases Multiset.mem_add.1 hz with m | m
    · exact ba τ z m
    · exact bb τ z m)
  have hv : ∀ v, ∃ Wv : ℂ → ℂ, v ∈ S → MeromorphicEq (multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v))
      (fun s => multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (s + 2 * R) * Wv s) ∧
      ∀ s : ℂ, s.re = 1 / 2 - R → ‖Wv s‖ ≤ (SymplecticTransfer.qv v ^ (lv v + cψ (ψv v) + 1)) ^ A₂ := fun v => by
    by_cases m : v ∈ S
    · obtain ⟨Wv, e1, e2⟩ := h2 k a b v (lv v) ua ub ra rb (sza v m) (szb v m)
      exact ⟨Wv, fun _ => ⟨e1, fun s hs => (e2 s hs).2⟩⟩
    · exact ⟨0, fun h => absurd h m⟩
  choose Wv hWv using hv
  have fe0 := fe k S a b e F x y ua ub pu (fun v m => ⟨spa v m, spb v m⟩) hF hg
  have ev : ∀ᶠ t in codiscrete ℂ,
      (F t * (-t) ^ e = (t - 1) ^ e * (x t / y t) * (∏ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) t) * conj (F (1 - conj t))) ∧
      (F (t + 2 * R) * (-(t + 2 * R)) ^ e = (t + 2 * R - 1) ^ e * (x (t + 2 * R) / y (t + 2 * R)) *
        (∏ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (t + 2 * R)) * conj (F (1 - conj (t + 2 * R)))) ∧
      (x t / y t = x (t + 2 * R) / y (t + 2 * R) * W t) ∧
      ∀ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) t = multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (t + 2 * R) * Wv v t := by
    have e4 : ∀ᶠ t in codiscrete ℂ, ∀ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) t =
        multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (t + 2 * R) * Wv v t :=
      (Filter.eventually_all_finset S).2 fun v m => (hWv v m).1
    filter_upwards [fe0, fe0.shift (2 * R), ex, e4] with t c1 c2 c3 c4
    exact ⟨c1, c2, c3, c4⟩
  have M3 : (3 : ℝ) ≤ ∏ τ, (3 + μ τ) := by
    have c : 0 < Fintype.card (k →+* ℂ) := Fintype.card_pos
    calc (3 : ℝ) ≤ 3 ^ Fintype.card (k →+* ℂ) := le_self_pow₀ (by norm_num) c.ne'
      _ = ∏ τ : k →+* ℂ, (3 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun τ _ => by linarith [hμ τ]
  have P1 : (1 : ℝ) ≤ ∏ v ∈ S, (SymplecticTransfer.qv v : ℝ) ^ (lv v + cψ (ψv v) + 1) :=
    by
    simpa using Finset.prod_le_prod₀ (s := S) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      fun v _ => one_le_pow₀ (n := lv v + cψ (ψv v) + 1) (by linarith [SymplecticTransfer.two_le_residueCard₃ v] : (1 : ℝ) ≤ SymplecticTransfer.qv v)
  have c0 : Continuous F := hF.1.continuous
  have cs : Continuous fun s : ℂ => F (s + 2 * R) := c0.comp (by fun_prop)
  refine line_le ev (L := fun s => ‖F s‖)
    (U := fun s => sz S lv μ ^ (A₁ + A₂ + 1) * (1 + |s.im|) ^ ((A₁ + A₂ + 1) * Module.finrank ℚ k) * ‖F (s + 2 * R)‖)
    c0.norm (by have := cs.norm; fun_prop) ?_
  rintro t ht ⟨c1, c2, c3, c4⟩
  have R7' : (7 : ℝ) ≤ R := by exact_mod_cast R7
  have hc1 : 1 - conj t = t + 2 * R := by
    apply Complex.ext
    · simp [ht]; ring
    · simp
  have hc2 : 1 - conj (t + 2 * R) = t := by
    rw [← hc1]; simp
  rw [hc1] at c1
  rw [hc2] at c2
  have hp : ∏ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) t =
      (∏ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (t + 2 * R)) * ∏ v ∈ S, Wv v t := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl c4
  set G := x (t + 2 * R) / y (t + 2 * R) * ∏ v ∈ S, multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (t + 2 * R) with hG
  have k1 : F t * (-t) ^ e = (t - 1) ^ e * (G * (W t * ∏ v ∈ S, Wv v t)) * conj (F (t + 2 * R)) := by
    rw [c1, c3, hp, hG]; ring
  have k2 : F (t + 2 * R) * (-(t + 2 * R)) ^ e = (t + 2 * R - 1) ^ e * G * conj (F t) := by
    rw [c2, hG]; ring
  have n1 : ‖t + 2 * R‖ = ‖t - 1‖ := by
    rw [← hc1, ← norm_neg (t - 1), ← Complex.norm_conj (-(t - 1))]; simp
  have n2 : ‖t + 2 * R - 1‖ = ‖t‖ := by
    rw [← hc1, show 1 - conj t - 1 = -conj t by ring, norm_neg, Complex.norm_conj]
  have ns : 1 ≤ ‖t‖ := by
    have := Complex.abs_re_le_norm t
    rw [ht, abs_sub_comm, abs_of_nonneg (by linarith)] at this
    linarith
  set T := 1 + |t.im| with hT
  have T1 : 1 ≤ T := by have := abs_nonneg t.im; linarith
  have bw : ‖W t * ∏ v ∈ S, Wv v t‖ ≤ (∏ τ, (3 + μ τ)) ^ A₁ * T ^ (A₁ * Module.finrank ℚ k) *
      (∏ v ∈ S, (SymplecticTransfer.qv v : ℝ) ^ (lv v + cψ (ψv v) + 1)) ^ A₂ := by
    rw [norm_mul, norm_prod, ← Finset.prod_pow S A₂ (fun v => (SymplecticTransfer.qv v : ℝ) ^ (lv v + cψ (ψv v) + 1))]
    refine mul_le_mul (bW t ?_) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v m => (hWv v m).2 t ht)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    rw [ht, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have kk := key he k1 k2 n1 n2 ns bw
  have ar := arith (M := ∏ τ, (3 + μ τ)) A₁ A₂ (Module.finrank ℚ k) M3 P1 T1
  have hsz : sz S lv μ = (∏ v ∈ S, (SymplecticTransfer.qv v : ℝ) ^ (lv v + cψ (ψv v) + 1)) * ∏ τ, (3 + μ τ) := rfl
  show ‖F t‖ ≤ sz S lv μ ^ (A₁ + A₂ + 1) * T ^ ((A₁ + A₂ + 1) * Module.finrank ℚ k) * ‖F (t + 2 * R)‖
  rw [← hsz] at ar
  set Q := sz S lv μ ^ (A₁ + A₂ + 1) * T ^ ((A₁ + A₂ + 1) * Module.finrank ℚ k)
  have Q0 : 0 ≤ Q := by
    have : 0 ≤ sz S lv μ := by rw [hsz]; nlinarith
    positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg Q0 (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]
  exact kk.trans (mul_le_mul_of_nonneg_right ar (by positivity))
end L
end CyclicBaseChange
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace TraceIntegralityDifferent
variable {k : Fld} [NumberField k]
theorem eul_eq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) :
    RankinSelbergTheory.eul α β x = dF (tn (ms α) (ms β)) x := by
  simp only [RankinSelbergTheory.eul, dF, tn, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def]
  rfl
theorem isobaricSatake_singleton₆ (a : CF k) (v : AutomorphicTensorProduct.Pl k) : satI {a} v = sat (a.f.loc v) := by simp [satI]
theorem hecke_data (I : AutomorphicTensorProduct.In) (S : Finset (AutomorphicTensorProduct.Pl k)) {n : ℕ} (hn : 0 < n) (π : Cusp k (Fin n))
    (h : ∀ v ∉ S, (π.loc v).Sph) : ∃ α : AutomorphicTensorProduct.Pl k → Fin n → ℂ, RankinSelbergTheory.Sat π S α := by
  have H : ∀ v, ∃ α : Fin n → ℂ, v ∉ S → HeckeM (π.loc v) α := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h' => absurd hv h'⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := I.glob k n π v hn
      obtain ⟨⟨α, ha, -⟩, -⟩ := hs (h v hv)
      exact ⟨α, fun _ => ha⟩
  choose α hα using H
  exact ⟨α, fun v hv => hα v hv⟩
theorem pairParameter_dual_eq_tensor_inv (I : AutomorphicTensorProduct.In) (a b : CF k) (hb : b.f.Unitary) (v : AutomorphicTensorProduct.Pl k) (s : (b.f.loc v).Sph) :
    pt2 a (du b) v = tn (satI {a} v) ((satI {b} v).map (·⁻¹)) := by
  have := (AutomorphicTensorProduct.sat_dual I.glob I.exp b.2 hb s).2
  simp only [pt2, isobaricSatake_singleton₆]
  rw [← this]
  rfl
theorem prod_of {a b : CF k} {S : Finset (AutomorphicTensorProduct.Pl k)} {α : AutomorphicTensorProduct.Pl k → Fin a.rk → ℂ} {β : AutomorphicTensorProduct.Pl k → Fin b.rk → ℂ} {L : ℂ → ℂ}
    (h1 : RankinSelbergTheory.Sat a.f S α) (h2 : RankinSelbergTheory.Sat b.f.dual S β) (h : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => (dF (pt2 a (du b) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (L s) := by
  convert h s hs using 2 with v
  rw [eul_eq]
  have e1 : satI {a} v.1 = ms (α v.1) := by rw [isobaricSatake_singleton₆]; exact AutomorphicTensorProduct.sat_of_hecke (h1 v.1 v.2)
  have e2 : satI {du b} v.1 = ms (β v.1) := by rw [isobaricSatake_singleton₆]; exact AutomorphicTensorProduct.sat_of_hecke (h2 v.1 v.2)
  rw [pt2, e1, e2]
end TraceIntegralityDifferent
end CyclicBaseChange.L
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace TraceIntegralityDifferent
theorem nPsi_psi_nonneg (x : Pt) : 0 ≤ nPsi x (psi x) :=
  (F.trivial_iff_le_conductor x (F.psi_good x) 0).1 (F.psi_std x).1
theorem tr_int (x : Pt) (a : x.k) (h1 : ∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k a ≤ 1)
    (h2 : x.v.valuation x.k a ≤ WithZero.exp (nPsi x (psi x))) : ∃ n : ℤ, Algebra.trace ℚ x.k a = n := by
  have e1 : psi x (algebraMap x.k x.K a) = 1 := (F.trivial_iff_le_conductor x (F.psi_good x) _).2 le_rfl _ (by
    rw [show (algebraMap x.k x.K a) = (a : x.K) from rfl, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact h2)
  have std : IsStd x (psi x) := F.psi_std x
  rw [std.2 a h1] at e1
  have e2 := congrArg (fun z : Circle => (z : ℂ)) e1
  simp only [Circle.coe_exp, Circle.coe_one] at e2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e2
  refine ⟨-n, ?_⟩
  have p0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e3 : ((Algebra.trace ℚ x.k a : ℚ) : ℂ) = ((-n : ℤ) : ℂ) := by
    have : ((Algebra.trace ℚ x.k a : ℚ) : ℂ) * (2 * Real.pi * Complex.I) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast at hn ⊢
      linear_combination -hn
    exact mul_right_cancel₀ p0 this
  exact_mod_cast e3
theorem dvd_diff (x : Pt) : x.v.asIdeal ^ cψ (psi x) ∣ differentIdeal ℤ (𝓞 x.k) := by
  set P := x.v.asIdeal with hP
  set c := cψ (psi x) with hc
  have hcn : (c : ℤ) = nPsi x (psi x) := by
    rw [hc, cψ]; exact Int.natAbs_of_nonneg (nPsi_psi_nonneg x)
  have P0 : (P ^ c) ≠ ⊥ := pow_ne_zero _ x.v.ne_bot
  let Jc : FractionalIdeal (𝓞 x.k)⁰ x.k := ((P ^ c : Ideal (𝓞 x.k)) : FractionalIdeal (𝓞 x.k)⁰ x.k)
  have J0 : Jc ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 P0
  have o0 : (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) ≠ 0 := @one_ne_zero (FractionalIdeal (𝓞 x.k)⁰ x.k) _ _ _
  have D0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) ≠ 0 :=
    FractionalIdeal.dual_ne_zero _ _ o0
  have key : Jc⁻¹ ≤ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) := by
    intro a ha
    have ha' := (FractionalIdeal.mem_inv_iff J0).1 ha
    have val : ∀ u : 𝓞 x.k, u ∈ P ^ c → ∀ w : HeightOneSpectrum (𝓞 x.k),
        w.valuation x.k a * w.valuation x.k (algebraMap _ _ u) ≤ 1 := fun u hu w => by
      obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 (ha' _ (FractionalIdeal.mem_coeIdeal_of_mem _ hu))
      rw [← map_mul, ← ho]
      exact w.valuation_le_one o
    rw [FractionalIdeal.mem_dual o0]
    intro b hb
    obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 hb
    subst ho
    have o1 : ∀ w : HeightOneSpectrum (𝓞 x.k), w.valuation x.k (algebraMap _ _ o) ≤ 1 := fun w => w.valuation_le_one o
    have v1 : ∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k (a * algebraMap _ _ o) ≤ 1 := fun w hw => by
      obtain ⟨t, tP, tw⟩ : ∃ t ∈ P, t ∉ w.asIdeal := by
        by_contra h
        push Not at h
        have := x.v.isMaximal.eq_of_le w.isPrime.ne_top h
        exact hw (HeightOneSpectrum.ext this.symm)
      have := val (t ^ c) (Ideal.pow_mem_pow tP c) w
      have w1 : w.valuation x.k (algebraMap _ _ (t ^ c)) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, map_pow, HeightOneSpectrum.intValuation_eq_one_iff.2 tw, one_pow]
      rw [w1, mul_one] at this
      rw [map_mul]
      exact mul_le_one' this (o1 w)
    have v2 : x.v.valuation x.k (a * algebraMap _ _ o) ≤ WithZero.exp (nPsi x (psi x)) := by
      obtain ⟨p, hp⟩ := x.v.intValuation_exists_uniformizer
      have pm : p ^ c ∈ P ^ c := (x.v.intValuation_le_pow_iff_mem _ _).1 (by
        rw [map_pow, hp, ← WithZero.exp_nsmul]; simp)
      have := val _ pm x.v
      have e : x.v.valuation x.k (algebraMap _ _ (p ^ c)) = WithZero.exp (-(c : ℤ)) := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, map_pow, hp, ← WithZero.exp_nsmul]; simp
      rw [e] at this
      rw [map_mul, ← hcn]
      have h3 : x.v.valuation x.k a ≤ WithZero.exp (c : ℤ) := by
        have := mul_le_mul_left this (WithZero.exp (c : ℤ))
        rwa [one_mul, mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one] at this
      exact (mul_le_mul' h3 (o1 x.v)).trans (by simp)
    obtain ⟨n, hn⟩ := tr_int x (a * algebraMap _ _ o) v1 v2
    exact ⟨n, by simp only [Algebra.traceForm_apply]; rw [hn]; simp⟩
  have e : ((differentIdeal ℤ (𝓞 x.k) : Ideal (𝓞 x.k)) : FractionalIdeal (𝓞 x.k)⁰ x.k) ≤ Jc := by
    rw [coeIdeal_differentIdeal ℤ ℚ x.k]
    have h1 : Jc * Jc⁻¹ ≤ Jc * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) := mul_le_mul_right key Jc
    rw [mul_inv_cancel₀ J0] at h1
    have h2 := mul_le_mul_right h1 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k))⁻¹
    rwa [mul_one, mul_comm Jc, ← mul_assoc, inv_mul_cancel₀ D0, one_mul] at h2
  exact Ideal.dvd_iff_le.2 ((FractionalIdeal.coeIdeal_le_coeIdeal x.k).1 e)
end TraceIntegralityDifferent
end CyclicBaseChange.L
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.L.GlobalFunctionalEquation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.SupportCharacterSeparation Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section abs
variable {ι : Type} {S : Finset ι}
theorem lp_out {A : ι → ℂ → ℂ} {e : ℕ} {f : ℂ → ℂ}
    (h : ∀ s : ℂ, 1 < s.re → ∃ L, HasProd (fun v : {v // v ∉ S} => (A v.1 s)⁻¹) L ∧ f s = (s - 1) ^ e * L) :
    IsEulerProductFarRight (fun v s => if v ∈ S then 1 else A v s) (fun s => (s - 1) ^ e) f := by
  refine ⟨1, fun s hs => ?_⟩
  obtain ⟨L, h1, h2⟩ := h s hs
  refine ⟨L, ?_, h2⟩
  refine (Function.Injective.hasProd_iff (g := Subtype.val (p := fun v => v ∉ S)) Subtype.val_injective fun v hv => ?_).1 ?_
  · have m : v ∈ S := by_contra fun m => hv ⟨⟨v, m⟩, rfl⟩
    simp [m]
  · refine (congrArg (HasProd · L) (funext fun v => ?_)).mp h1
    simp [Function.comp, v.2]
theorem ent_if {A : ι → ℂ → ℂ} (a : ∀ v, Ent (A v)) (v : ι) : Ent fun s => if v ∈ S then 1 else A v s := by
  by_cases m : v ∈ S
  · simpa [m] using ent_one
  · simpa [m] using a v
theorem core {A Ad ε : ι → ℂ → ℂ} {e : ℕ} {f f₀ g₀ Q x y : ℂ → ℂ}
    (a : ∀ v, Ent (A v)) (ad : ∀ v, Ent (Ad v)) (df : Differentiable ℂ f) (d0 : Differentiable ℂ f₀)
    (dg : Differentiable ℂ g₀) (q : Ent Q) (hy : IsMeromorphicNowhereLocallyZero y) (l1 : IsEulerProductFarRight A Q f₀) (l2 : IsEulerProductFarRight Ad (fun s => Q (1 - s)) g₀)
    (h1 : ∀ s : ℂ, 1 < s.re → ∃ L, HasProd (fun v : {v // v ∉ S} => (A v.1 s)⁻¹) L ∧ f s = (s - 1) ^ e * L)
    (h2 : ∀ s : ℂ, 1 < s.re → ∃ L, HasProd (fun v : {v // v ∉ S} => (Ad v.1 s)⁻¹) L ∧ conj (f (conj s)) = (s - 1) ^ e * L)
    (fe : ∀ s, f₀ s * y s = x s * (∏ v ∈ S, ε v s) * g₀ (1 - s)) :
    MeromorphicEq (fun s => f s * (-s) ^ e) fun s => (s - 1) ^ e * (x s / y s) * (∏ v ∈ S, ε v s * A v s / Ad v (1 - s)) *
      conj (f (1 - conj s)) := by
  have dc : Differentiable ℂ fun s => conj (f (conj s)) := fun s => by
    simpa [Function.comp_def] using (df (conj s)).conj_conj
  have dp : Differentiable ℂ fun s : ℂ => (s - 1) ^ e := by fun_prop
  have k1 := l1.cmp (S := S) (lp_out h1) a (ent_if a) d0 df q.1 dp fun v m => by simp [m]
  have k2 := l2.cmp (S := S) (lp_out h2) ad (ent_if ad) dg dc (q.refl 1).1 dp fun v m => by simp [m]
  filter_upwards [q.mer.ne, hy.ne, ((Ent.prod S fun v _ => ad v).refl 1).mer.ne] with s n1 n2 n3
  have k1 := k1 s
  have k2 := k2 (1 - s)
  have fe := fe s
  rw [Finset.prod_eq_one (s := S) (f := fun v => if v ∈ S then 1 else A v s) fun v m => if_pos m] at k1
  rw [Finset.prod_eq_one (s := S) (f := fun v => if v ∈ S then 1 else Ad v (1 - s)) fun v m => if_pos m] at k2
  simp only [sub_sub_cancel, map_sub, map_one, show (1 - s - 1 : ℂ) = -s by ring, mul_one] at k1 k2
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  generalize ∏ v ∈ S, A v s = PA at *
  generalize ∏ v ∈ S, Ad v (1 - s) = PD at *
  generalize ∏ v ∈ S, ε v s = PE at *
  generalize conj (f (1 - conj s)) = c at *
  generalize (s - 1) ^ e = p at *
  generalize (-s) ^ e = m at *
  rw [show p * (x s / y s) * (PE * PA / PD) * c = p * x s * PE * PA * c / (y s * PD) by
    field_simp, eq_div_iff (mul_ne_zero n2 n3)]
  apply mul_left_cancel₀ n1
  linear_combination (-(m * y s * PD)) * k1 + p * PA * m * PD * fe + x s * PE * p * PA * k2
end abs
theorem unram_of (x : Pt) (h : nPsi x (psi x) = 0) : SymplecticTransfer.Unram x.v (psi x) := by
  have k := LocalCoefficients.Loc.WeilGroupRankOne.psi.additiveCharacterLevel x _ (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2
  refine ⟨fun y hy => (k 0).2 h.ge y (Valued.toNormedField.norm_le_one_iff.1 hy), ?_⟩
  by_contra c
  push Not at c
  have q : (1 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
  have : (1 : ℤ) ≤ nPsi x (psi x) := (k 1).1 fun y hy => c y (by
    by_cases e : Valued.v y = 0
    · have : y = 0 := by simpa using e
      simp [this, q.le.trans' zero_le_one]
    · have e' := (WithZero.exp_log e).symm
      rw [SymplecticTransfer.norm_of_val x.v e']
      rw [e', WithZero.exp_le_exp] at hy
      simpa using zpow_le_zpow_right₀ q.le hy)
  omega
theorem conj_residueCard_cpow_neg_conj {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : conj ((SymplecticTransfer.qv v : ℂ) ^ (-(conj s))) = (SymplecticTransfer.qv v : ℂ) ^ (-s) := by
  have h := Complex.conj_cpow (SymplecticTransfer.qv v : ℂ) (-s) (by
    rw [Complex.arg_ofReal_of_nonneg (SymplecticTransfer.residueCard_pos₃ v).le]; exact Real.pi_pos.ne)
  rw [Complex.conj_ofReal, map_neg] at h
  exact h.symm
theorem conj_ev (M : Multiset ℂ) (X : ℂ) : conj (BaseChangeAndInduction.SupportCharacterSeparation.ev M X) = BaseChangeAndInduction.SupportCharacterSeparation.ev (M.map conj) (conj X) := by
  simp only [BaseChangeAndInduction.SupportCharacterSeparation.ev, map_multiset_prod, Multiset.map_map, Function.comp, map_sub, map_one, map_mul]
theorem tens_hom (g : ℂ → ℂ) (hg : ∀ a b, g (a * b) = g a * g b) (s t : Multiset ℂ) :
    (tens s t).map g = tens (s.map g) (t.map g) := by
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp, hg]
theorem tens_conj {s t : Multiset ℂ} (hs : s.map conj = s.map (·⁻¹)) (ht : t.map conj = t.map (·⁻¹)) :
    (tens s t).map conj = (tens s t).map (·⁻¹) := by
  rw [tens_hom conj (map_mul _), tens_hom (·⁻¹) (fun a b => mul_inv a b), hs, ht]
section aut
variable {k : Fld} [NumberField k]
theorem isobaricSatake_singleton_eq_local (a : CF k) (v) : satI {a} v = sat (a.f.loc v) := by simp [satI]
theorem isobaricSupport_singleton₂ (a : CF k) (v) : isobaricSupport {a} v = supp (localComponentClass a.f v) := by simp [isobaricSupport]
theorem fe0 (I : AutomorphicTensorProduct.In) : PartialFunctionalEquation := by
  intro k _ S a b e f x y ua ub hP hs hF hG
  have gl := I.glob
  have hn := a.2
  have hm := b.2
  have ex : ∀ w, ∃ P Pd ε, G.IsClassRankinSelbergData (ψv w) (localComponentClass a.f w) (localComponentClass b.f w) P Pd ε := fun w => by
    obtain ⟨-, -, g, d, c, -⟩ := gl _ _ a.f w hn
    obtain ⟨-, -, -, d', c', -⟩ := gl _ _ b.f w hm
    exact G.exists_classRankinSelbergData g (hn.trans_eq d.symm) (hm.trans_eq d'.symm) c c'
  choose P Pd ε d using ex
  have J : RankinSelbergTheory.AreFiniteLocalFactors a.f b.f P Pd ε := fun w => (LE_loc_iff_GD_localComponent gl hn hm).2 (d w)
  obtain ⟨α, ha⟩ := exists_heckeMatrix_satake gl a.f hn
  obtain ⟨β, hb⟩ := exists_heckeMatrix_satake gl b.f hm
  obtain ⟨x1, y1, x0, y0, H⟩ := hG
  obtain ⟨f₀, g₀, Q, f1, g1, q1, q0, l1, l2, fe⟩ := H P Pd ε J
  have E1 : ∀ v ∉ S, ∀ s, evq v (P v) s = dF (pt2 a b v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v m s => by
    obtain ⟨s1, s2⟩ := hs v m
    rw [evq, (lPolynomial_eq_eulerPolynomial_of_unramified gl hn hm (ha v s1).1 (hb v s2).1 (J v)).1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, (eul_ev _ _ _).1, ← (ha v s1).2,
      ← (hb v s2).2, pt2, isobaricSatake_singleton_eq_local, isobaricSatake_singleton_eq_local]
    rfl
  have E2 : ∀ v ∉ S, ∀ s, evq v (Pd v) s = conj (dF (pt2 a b v) ((SymplecticTransfer.qv v : ℂ) ^ (-(conj s)))) := fun v m s => by
    obtain ⟨s1, s2⟩ := hs v m
    rw [evq, (lPolynomial_eq_eulerPolynomial_of_unramified gl hn hm (ha v s1).1 (hb v s2).1 (J v)).2.1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, (eul_ev _ _ _).2, ← (ha v s1).2,
      ← (hb v s2).2, pt2, isobaricSatake_singleton_eq_local, isobaricSatake_singleton_eq_local, ← tens_conj (BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp a.f hn ua v s1) (BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp b.f hm ub v s2),
      ← conj_residueCard_cpow_neg_conj v s, ← conj_ev]
    rfl
  have E3 : ∀ v ∉ S, ε v = 1 := fun v m => by
    obtain ⟨s1, s2⟩ := hs v m
    exact (lPolynomial_eq_eulerPolynomial_of_unramified gl hn hm (ha v s1).1 (hb v s2).1 (J v)).2.2 (unram_of _ (hP v m))
  have h1 : ∀ s : ℂ, 1 < s.re → ∃ L, HasProd (fun v : {v // v ∉ S} => (evq v.1 (P v.1) s)⁻¹) L ∧ f s = (s - 1) ^ e * L := fun s hs' => by
    obtain ⟨L, p, q⟩ := hF.2.2 s hs'
    exact ⟨L, (congrArg (HasProd · L) (funext fun v => by rw [E1 v.1 v.2 s])).mpr p, q⟩
  have h2 : ∀ s : ℂ, 1 < s.re → ∃ L, HasProd (fun v : {v // v ∉ S} => (evq v.1 (Pd v.1) s)⁻¹) L ∧
      conj (f (conj s)) = (s - 1) ^ e * L := fun s hs' => by
    obtain ⟨L, p, q⟩ := hF.2.2 (conj s) (by simpa using hs')
    refine ⟨conj L, (congrArg (HasProd · (conj L)) (funext fun v => ?_)).mp (p.map (starRingEnd ℂ) Complex.continuous_conj), ?_⟩
    · rw [E2 v.1 v.2 s]; simp only [Function.comp, map_inv₀]
    · rw [q]; simp only [map_mul, map_pow, map_sub, map_one, Complex.conj_conj]
  have fe' : ∀ s, f₀ s * y s = x s * (∏ v ∈ S, ε v s) * g₀ (1 - s) := fun s => by
    rw [fe, finprod_eq_prod_of_mulSupport_subset]
    intro w hw
    by_contra c
    exact hw (congrFun (E3 w c) s)
  have c := core (A := fun v => evq v (P v)) (Ad := fun v => evq v (Pd v)) (ε := ε) (fun v => ent_evq_of_eval_zero_eq_one (d v).one.1) (fun v => ent_evq_of_eval_zero_eq_one (d v).one.2)
    hF.1 f1 g1 ⟨q1, q0⟩ (Ent.mer ⟨y1, y0⟩) l1 l2 h1 h2 fe'
  refine c.trans (MeromorphicEq.mul (MeromorphicEq.mul MeromorphicEq.rfl (MeromorphicEq.prod S fun v _ => ?_)) MeromorphicEq.rfl)
  rw [isobaricSupport_singleton₂, isobaricSupport_singleton₂]
  obtain ⟨-, -, g, dd, c, -⟩ := gl _ _ a.f v hn
  obtain ⟨-, -, -, dd', c', -⟩ := gl _ _ b.f v hm
  exact (MeromorphicEq.of_eq fun s => (congrFun ((d v).gam g) s).symm).trans
    (gam_supp g (hn.trans_eq dd.symm) (hm.trans_eq dd'.symm) c c')
end aut
end CyclicBaseChange.L.GlobalFunctionalEquation
end
end
section
noncomputable section
namespace CyclicBaseChange.L
theorem fE0 (I : AutomorphicTensorProduct.In) : PartialFunctionalEquation := GlobalFunctionalEquation.fe0 I
end CyclicBaseChange.L
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace LocalParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open CyclicBaseChange.L
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx unramifiedTwistClass nx_twc_eq_add)
open BaseChangeAndInduction.CuspFormLocalComponents₂ (psi_good allCuspidal_isobaricSupport isobaricSupport_singleton₅)
variable {k : Fld} [NumberField k]
theorem card_le_rk {x : Pt} {S : Multiset (Cl x)} (h : AllCuspidal S) : Multiset.card S ≤ rk S := by
  have := Multiset.card_nsmul_le_sum (s := S.map dm) (a := 1) fun d m => by
    obtain ⟨c, mc, rfl⟩ := Multiset.mem_map.1 m
    exact (h c mc).pos
  simpa [rk] using this
theorem rk_sing (π : CF k) (v : AutomorphicTensorProduct.Pl k) : rk (isobaricSupport {π} v) = π.rk := by
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_isobaricSupport]; simp [rank]
theorem abs_nx_le_rank_of_unitary (I : AutomorphicTensorProduct.In) (π : CF k) (v : AutomorphicTensorProduct.Pl k) (u : π.f.Unitary) {c : Cl (ptV k v)} (hc : c ∈ isobaricSupport {π} v) :
    |nx c| ≤ π.rk := by
  have hG := I.glob k π.rk π.f v π.2
  obtain ⟨M, hM, sm⟩ := AutomorphicTensorProduct.segment_global_statement_of_inputs I k π v u
  have dpos : 0 < dm (localComponentClass π.f v) := BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v
  have e : supp (localComponentClass π.f v) = M.bind AutomorphicTensorProduct.str := ((AutomorphicTensorProduct.segment_first_statement_holds _ (ψv v) _ (psi_good v) dpos hG.2.2.2.2.1).2.1 M hM).1
  have hc' := hc
  rw [isobaricSupport_singleton₅, e] at hc'
  obtain ⟨p, mp, hp⟩ := Multiset.mem_bind.1 hc'
  obtain ⟨i, hi, rfl⟩ := AutomorphicTensorProduct.mem_str.1 hp
  obtain ⟨cu, ab⟩ := AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm p mp
  have hcard : p.2 + 1 ≤ π.rk := by
    have l := Multiset.card_le_card (Multiset.le_bind (f := AutomorphicTensorProduct.str) M mp)
    have l2 := card_le_rk (allCuspidal_isobaricSupport {π} v)
    rw [rk_sing, isobaricSupport_singleton₅, e] at l2
    have l3 : Multiset.card (AutomorphicTensorProduct.str p) = p.2 + 1 := by simp [AutomorphicTensorProduct.str]
    omega
  rw [nx_twc_eq_add cu.pos]
  have r : (p.2 : ℝ) + 1 ≤ π.rk := by exact_mod_cast hcard
  have i' : (i : ℝ) ≤ p.2 := by exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i := by positivity
  rw [abs_lt] at ab
  rw [abs_le]
  constructor <;> linarith [ab.1, ab.2]
end LocalParameterBounds
namespace L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalParameterBounds
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.CuspFormLocalComponents₂ (psi_good allCuspidal_isobaricSupport)
theorem fiR_of_gammaFactor_locP (I : AutomorphicTensorProduct.In) (g : GamF) (p : CuspidalPairExponentBound) : FiR := fun N => by
  obtain ⟨C, hC⟩ := p N
  refine ⟨2 * N + 3, fun R hR => ⟨2 * R * C + N * N, fun k _ a b v l ua ub ra rb sa sb => ?_⟩⟩
  have G := psi_good v
  have cS := allCuspidal_isobaricSupport {a} v
  have cT := allCuspidal_isobaricSupport {b} v
  obtain ⟨f, A, hg, hc, hz⟩ := g _ (ψv v) _ _ G cS cT
  have hf := hC _ (ψv v) _ _ l f G cS cT (by rw [rk_sing]; exact ra) (by rw [rk_sing]; exact rb) sa sb ⟨A, hg⟩
  have hA : ∀ z ∈ A, |z.re| + 3 ≤ R := fun z m => by
    obtain ⟨-, c, mc, d, md, h⟩ := hz z m
    have h1 := abs_nx_le_rank_of_unitary I a v ua mc
    have h2 := abs_nx_le_rank_of_unitary I b v ub md
    have h3 : (a.rk : ℝ) ≤ N := by exact_mod_cast ra
    have h4 : (b.rk : ℝ) ≤ N := by exact_mod_cast rb
    have h5 : (2 * N + 3 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  obtain ⟨W, e, h⟩ := LocalParameterBounds.loc (x := ptV k v) R (C * (l + cψ (ψv v) + 1)) hg hA (by exact_mod_cast hf)
  refine ⟨W, e, fun s hs => ⟨(h s hs).1, (h s hs).2.trans ?_⟩⟩
  have q2 : (2 : ℝ) ≤ SymplecticTransfer.qv v := SymplecticTransfer.two_le_residueCard₃ v
  have q1 : (1 : ℝ) ≤ SymplecticTransfer.qv v := by linarith
  set m := l + cψ (ψv v) + 1 with hm
  have e1 : (SymplecticTransfer.qv v : ℝ) ^ (2 * R * (C * m)) = (SymplecticTransfer.qv v ^ m) ^ (2 * R * C) := by
    rw [← pow_mul]; congr 1; ring
  have cd : Multiset.card A ≤ N * N := by
    have r1 := rk_sing a v
    have r2 := rk_sing b v
    exact hc.trans (by rw [r1, r2]; exact Nat.mul_le_mul ra rb)
  have e2 : (2 : ℝ) ^ Multiset.card A ≤ (SymplecticTransfer.qv v ^ m) ^ (N * N) :=
    calc (2 : ℝ) ^ Multiset.card A ≤ 2 ^ (N * N) := pow_le_pow_right₀ (by norm_num) cd
      _ ≤ (SymplecticTransfer.qv v ^ m) ^ (N * N) := pow_le_pow_left₀ (by norm_num)
        (q2.trans (le_self_pow₀ q1 (by omega))) _
  show (SymplecticTransfer.qv v : ℝ) ^ (2 * R * (C * m)) * 2 ^ Multiset.card A ≤ ((SymplecticTransfer.qv v : ℝ) ^ m) ^ (2 * R * C + N * N)
  rw [e1, pow_add ((SymplecticTransfer.qv v : ℝ) ^ m) (2 * R * C) (N * N)]
  exact mul_le_mul_of_nonneg_left e2 (pow_nonneg (pow_nonneg (zero_le_two.trans q2) _) _)
end L
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
namespace L
theorem fiR (I : AutomorphicTensorProduct.In) (g : GamF) (p : CuspidalPairExponentBound) : FiR := fiR_of_gammaFactor_locP I g p
theorem pB (fe : PartialFunctionalEquation) (a : ArR) (f : FiR) : LeftRightLineBound := pB0 fe a f
end L
end CyclicBaseChange
end
