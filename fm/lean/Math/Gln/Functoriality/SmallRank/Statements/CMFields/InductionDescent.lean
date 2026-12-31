import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.Padding
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def UPq : Prop := Q2 fun k k' _ _ _ _ _ _ C => ∀ (n : ℕ) (hn : 0 < n) (ρ : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (l : ℂ),
  Odd n → ρ.Unitary → SplitIn C.le v → t.In (ρ.loc v) l →
  ∃ T : Cusp k' (Fin n), T.Unitary ∧ WBC C.le {cf ρ hn} {cf T hn} ∧ IsExactAtSplitPlaces C.le {cf ρ hn} {cf T hn}
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
def IsExactLiftWithConstants (h : k ≤ k') (η : Hecke k) (hn : 0 < n) (ρ : Cusp k (Fin n)) (T : Cusp k' (Fin n)) (c : AutomorphicTensorProduct.Pl k → ℂ) : Prop :=
  ρ.Unitary ∧ T.Unitary ∧ WBC h {cf ρ hn} {cf T hn} ∧ IsExactAtSplitPlaces h {cf ρ hn} {cf T hn} ∧
  (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧
  (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass T w) (ch (cN h w χ)) (ψv w) s)
     fun s => c v * ∏ j ∈ Finset.range 2, gam (localComponentClass ρ v) (ch (χ * lch η v ^ j)) (ψv v) s) ∧
  ∀ (x y : ℂ → ℂ) (x' y' : ℕ → ℂ → ℂ), RankinSelbergTheory.Gam T ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (Hecke.one k))) x y →
    (∀ j : ℕ, j < 2 → RankinSelbergTheory.Gam (ρ.tw (η.pow j)) ((Hecke.one k).cusp.tw (Hecke.one k)) (x' j) (y' j)) →
    ∀ s, (∏ᶠ v, c v) * x s * ∏ j ∈ Finset.range 2, y' j s = (∏ j ∈ Finset.range 2, x' j s) * y s
def GoodAt (h : k ≤ k') (b : CF k') (v : AutomorphicTensorProduct.Pl k) : Prop := SplitIn h v ∨ ∀ w ∈ ov h v, (b.f.loc w).Sph
end
def InductionGoodLocalFactors : Prop := Q2 fun k k' _ _ _ _ _ η C => ∀ (b : CF k') (n : ℕ) (hn : 0 < n) (ρ : Cusp k (Fin n)) T c, b.f.Unitary →
  IsExactLiftWithConstants C.le η hn ρ T c → ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors T b.f PK PdK εK → ∀ v, GoodAt C.le b v →
  ∀ (P Pd : Cl (ptV k v) → Polynomial ℂ) (ε : Cl (ptV k v) → ℂ → ℂ),
    (∀ a ∈ Ai.Dat C.le η 2 b v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ρ.loc v) a.out.2 (ψv v) (P a) (Pd a) (ε a)) → ∀ s,
      ((Ai.Dat C.le η 2 b v).map fun a => evq v (P a) s).prod = ∏ w ∈ ov C.le v, evq w (PK w) s ∧
      ((Ai.Dat C.le η 2 b v).map fun a => evq v (Pd a) s).prod = ∏ w ∈ ov C.le v, evq w (PdK w) s ∧
      c v ^ b.rk * ((Ai.Dat C.le η 2 b v).map fun a => ε a s).prod = ∏ w ∈ ov C.le v, εK w s
def InductionSupercuspidalFactors : Prop := Q2 fun k k' _ _ _ _ _ η C => ∀ (b : CF k') (n : ℕ) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n), b.f.Unitary →
  Odd n → b.rk < n → ∃ (C₀ : ℂ) (f : ℤ), C₀ ≠ 0 ∧ ∀ (ρ : Cusp k (Fin n)) T c l, IsExactLiftWithConstants C.le η hn ρ T c → t.In (ρ.loc v) l →
  ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors T b.f PK PdK εK → (∀ w ∈ ov C.le v, PK w = 1 ∧ PdK w = 1) ∧
    ∀ s, ∏ w ∈ ov C.le v, εK w s = c v ^ b.rk * C₀ * (l * (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ f
def InductionArchimedeanFactor : Prop := Q2 fun k k' _ _ _ _ _ η C => ∀ (b : CF k') (n : ℕ) (hn : 0 < n), b.f.Unitary → n + 1 = 2 * b.rk →
  ∃ (ω : Hecke k) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (α : ℝ) (C₀ : ℂ), UH ω ∧ WhittakerFamily ω 𝒲 ∧ 0 ≤ α ∧ α < 1 / 2 ∧ C₀ ≠ 0 ∧
    (∀ v, GoodAt C.le b v → ccM ((Ai.Dat C.le η 2 b v).bind supp) = lch ω v) ∧
    ∀ (ρ : Cusp k (Fin n)) T c x y, IsExactLiftWithConstants C.le η hn ρ T c → TpA ρ → RankinSelbergTheory.Gam T b.f x y → ∃ g, ArchFE 𝒲 ρ α g ∧
      ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s ∧ (∏ᶠ v, c v) ^ b.rk * x s = C₀ * g s * y s
def InductionDatumIrreducible : Prop := Q2 fun k k' _ _ _ _ _ η C => ∀ (b : CF k') (v : AutomorphicTensorProduct.Pl k), b.f.Unitary → GoodAt C.le b v →
  IrrM (ψv v) (Ai.Dat C.le η 2 b v)
def BCg : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] [IsCMField K] (h : F ≤ K), IsUnramifiedCMField K →
  (∀ τ : CF K, τ.f.Unitary → HasAutomorphicInduction h {τ}) → ∀ a : CF F, a.f.Unitary → (∀ v, SplitIn h v ∨ (a.f.loc v).Sph) → HasBaseChange h {a}
def BiquadraticInduction : Prop := ∀ (F : Fld) [NumberField F] (Q : QuadraticTowerSquare F), IsTotallyRealOrCM₂ F → ∀ B : Isob Q.k, AutomorphicTensorProduct.Unit B → HasAutomorphicInduction Q.le B
def Down : Prop := ∀ (F : Fld) [NumberField F] (t : AutomorphicTensorProduct.Pl F → Multiset ℂ) (R : ∀ Q : QuadraticTowerSquare F, Isob Q.k → Prop)
  (B₀ : Finset (AutomorphicTensorProduct.Pl F)), IsTotallyRealOrCM₂ F →
  (∀ Q : QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, R Q A ∧ ∀ᶠ x in cofinite, satI A x = (t (und Q.le x)).map (· ^ fd Q.le x)) →
  ∃ U : Isob F, ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : QuadraticTowerSquare F) (A : Isob Q.k), Q.Spl (B₀ ∪ B) ∧ R Q A ∧ rank U = rank A ∧ WBC Q.le U A ∧
    IsExactAtSplitPlaces Q.le U A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit U) ∧ ∀ v ∈ B, (∀ x, und Q.le x = v → SphI A x) → SphI U v
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open BaseChangeAndInduction
def fA (x : ℂ) : ℂ := cexp (Real.pi * I * x / 2) / Gammaℂ x
def fB (y : ℂ) : ℂ := cexp (-(Real.pi * I * y / 2)) * Gammaℂ (1 - y)
theorem complexGammaFactor_eq (l : ℤ) (u s : ℂ) : gC l u s =
    I ^ l.natAbs * (Gammaℂ (1 - s - u + (l.natAbs : ℂ) / 2) / Gammaℂ (s + u + (l.natAbs : ℂ) / 2)) := by
  simp only [gC, RankinSelbergTheory.iC, mul_div_assoc, inv_div_inv]
theorem complexGammaFactor_neg (l : ℤ) (u s : ℂ) : gC (-l) u s = gC l u s := by simp [complexGammaFactor_eq]
theorem exp_nat (m : ℕ) : cexp (Real.pi * I * (m : ℂ) / 2) = I ^ m := by
  rw [show (Real.pi * I * (m : ℂ) / 2) = (m : ℂ) * (Real.pi / 2 * I) by ring, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
theorem complexGammaFactor_natCast (m : ℕ) (u s : ℂ) : gC m u s = fA (s + u + (m : ℂ) / 2) * fB (s + u - (m : ℂ) / 2) := by
  have e : cexp (Real.pi * I * (s + u + (m : ℂ) / 2) / 2) * cexp (-(Real.pi * I * (s + u - (m : ℂ) / 2) / 2)) = I ^ m := by
    rw [← Complex.exp_add, ← exp_nat]; congr 1; ring
  rw [complexGammaFactor_eq, Int.natAbs_natCast, fA, fB, ← e, show 1 - (s + u - (m : ℂ) / 2) = 1 - s - u + (m : ℂ) / 2 by ring]
  ring
theorem sin_ev (c : ℂ) : ∀ᶠ s in codiscrete ℂ, Complex.sin (Real.pi * (s + c)) ≠ 0 := by
  have d : Differentiable ℂ fun s : ℂ => Complex.sin (Real.pi * (s + c)) := by fun_prop
  refine (isMeromorphicNowhereLocallyZero_of_entire d (z := 1 / 2 - c) ?_).ne
  have : ((Real.pi : ℂ) * (1 / 2 - c + c)) = Real.pi / 2 := by ring
  rw [this, Complex.sin_pi_div_two]; exact one_ne_zero
theorem gammaComplex_mul_gammaComplex_one_sub₂ (x : ℂ) : Gammaℂ x * Gammaℂ (1 - x) = 2 / Complex.sin (Real.pi * x) := by
  have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : (2 * (Real.pi : ℂ)) ^ (-x) * (2 * (Real.pi : ℂ)) ^ (-(1 - x)) = (2 * (Real.pi : ℂ))⁻¹ := by
    rw [← Complex.cpow_add _ _ h2, show -x + -(1 - x) = -1 by ring, Complex.cpow_neg_one]
  have hp : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Gammaℂ_def, Gammaℂ_def]
  calc _ = 4 * ((2 * (Real.pi : ℂ)) ^ (-x) * (2 * (Real.pi : ℂ)) ^ (-(1 - x))) * (Complex.Gamma x * Complex.Gamma (1 - x)) := by ring
    _ = _ := by
      rw [e, Complex.Gamma_mul_Gamma_one_sub]
      field_simp
      ring
theorem swap (m : ℕ) (t : ℂ) (h : Complex.sin (Real.pi * (t + (m : ℂ) / 2)) ≠ 0) :
    fA (t + (m : ℂ) / 2) * fB (t - (m : ℂ) / 2) = fA (t - (m : ℂ) / 2) * fB (t + (m : ℂ) / 2) := by
  set x := t + (m : ℂ) / 2 with hx
  set y := t - (m : ℂ) / 2 with hy
  have sy : Complex.sin (Real.pi * y) = (-1) ^ m * Complex.sin (Real.pi * x) := by
    rw [show (Real.pi : ℂ) * y = Real.pi * x - m * Real.pi by rw [hx, hy]; ring, Complex.sin_antiperiodic.sub_nat_mul_eq m]
  have h' : Complex.sin (Real.pi * y) ≠ 0 := by rw [sy]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h
  have gx := gammaComplex_mul_gammaComplex_one_sub₂ x
  have gy := gammaComplex_mul_gammaComplex_one_sub₂ y
  have nx : Gammaℂ x ≠ 0 := fun e => by
    rw [e, zero_mul] at gx; exact (div_ne_zero two_ne_zero h) gx.symm
  have ny : Gammaℂ y ≠ 0 := fun e => by
    rw [e, zero_mul] at gy; exact (div_ne_zero two_ne_zero h') gy.symm
  have em : cexp (Real.pi * I * x / 2) * cexp (-(Real.pi * I * y / 2)) =
      (-1) ^ m * (cexp (Real.pi * I * y / 2) * cexp (-(Real.pi * I * x / 2))) := by
    have : (-1 : ℂ) ^ m = cexp (m * (Real.pi * I)) := by rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [this, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [hx, hy]; ring
  have key : (-1 : ℂ) ^ m * (Gammaℂ y * Gammaℂ (1 - y)) = Gammaℂ x * Gammaℂ (1 - x) := by
    rw [gx, gy, sy]
    have : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    field_simp
  simp only [fA, fB]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff nx ny]
  linear_combination (Gammaℂ (1 - y) * Gammaℂ y) * em +
    (cexp (Real.pi * I * y / 2) * cexp (-(Real.pi * I * x / 2))) * key
theorem complexGammaFactor_eq_mul (l : ℤ) (u : ℂ) : MeromorphicEq (gC l u) fun s => fA (s + u + (l : ℂ) / 2) * fB (s + u - (l : ℂ) / 2) := by
  rcases Int.eq_nat_or_neg l with ⟨m, rfl | rfl⟩
  · exact MeromorphicEq.of_eq fun s => by simpa using complexGammaFactor_natCast m u s
  · filter_upwards [sin_ev (u + (m : ℂ) / 2)] with s hs
    rw [complexGammaFactor_neg, complexGammaFactor_natCast, swap m (s + u) (by rwa [add_assoc])]
    push_cast
    congr 2 <;> ring
def F (P Q : Multiset ℂ) (s : ℂ) : ℂ := (P.map fun p => fA (s + p)).prod * (Q.map fun q => fB (s + q)).prod
def pE {I : Type} [Fintype I] (l : I → ℤ) (z : I → ℂ) : Multiset ℂ := Finset.univ.val.map fun i => z i + (l i : ℂ) / 2
def parametersMinusHalfWeight {I : Type} [Fintype I] (l : I → ℤ) (z : I → ℂ) : Multiset ℂ := Finset.univ.val.map fun i => z i - (l i : ℂ) / 2
def sm (M N : Multiset ℂ) : Multiset ℂ := M.bind fun a => N.map (a + ·)
theorem prod_F {I : Type} [Fintype I] (l : I → ℤ) (z : I → ℂ) :
    MeromorphicEq (fun s => ∏ i, gC (l i) (z i) s) (F (pE l z) (parametersMinusHalfWeight l z)) := by
  refine (MeromorphicEq.prod Finset.univ fun i _ => complexGammaFactor_eq_mul (l i) (z i)).trans (MeromorphicEq.of_eq fun s => ?_)
  simp only [F, pE, parametersMinusHalfWeight, Multiset.map_map, Function.comp_def, Finset.prod_mul_distrib]
  simp only [add_assoc, sub_eq_add_neg, Finset.prod_eq_multiset_prod]
theorem pE_prod_add_eq_sm {I J : Type} [Fintype I] [Fintype J] (l : I → ℤ) (z : I → ℂ) (l' : J → ℤ) (z' : J → ℂ) :
    pE (fun x : I × J => l x.1 + l' x.2) (fun x => z x.1 + z' x.2) = sm (pE l z) (pE l' z') := by
  unfold pE sm
  rw [← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product]
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun i _ => ?_
  simp only [Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast; ring
theorem qE_prod_add_eq_sm {I J : Type} [Fintype I] [Fintype J] (l : I → ℤ) (z : I → ℂ) (l' : J → ℤ) (z' : J → ℂ) :
    parametersMinusHalfWeight (fun x : I × J => l x.1 + l' x.2) (fun x => z x.1 + z' x.2) = sm (parametersMinusHalfWeight l z) (parametersMinusHalfWeight l' z') := by
  unfold parametersMinusHalfWeight sm
  rw [← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product]
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun i _ => ?_
  simp only [Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast; ring
theorem prod_prod_complexGammaFactor {I J : Type} [Fintype I] [Fintype J] (l : I → ℤ) (z : I → ℂ) (l' : J → ℤ) (z' : J → ℂ) :
    MeromorphicEq (fun s => ∏ i, ∏ j, gC (l i + l' j) (z i + z' j) s) (F (sm (pE l z) (pE l' z')) (sm (parametersMinusHalfWeight l z) (parametersMinusHalfWeight l' z'))) := by
  rw [← pE_prod_add_eq_sm, ← qE_prod_add_eq_sm]
  refine (MeromorphicEq.of_eq fun s => ?_).trans (prod_F _ _)
  rw [Fintype.prod_prod_type]
theorem prod_prod_complexGammaFactor_swap {I J : Type} [Fintype I] [Fintype J] (l : I → ℤ) (z : I → ℂ) (l' : J → ℤ) (z' : J → ℂ) :
    MeromorphicEq (fun s => ∏ i, ∏ j, gC (l i + l' j) (z i + z' j) s) (F (sm (parametersMinusHalfWeight l z) (parametersMinusHalfWeight l' z')) (sm (pE l z) (pE l' z'))) := by
  have e1 : ∀ {I : Type} [Fintype I] (l : I → ℤ) (z : I → ℂ), pE (fun i => -l i) z = parametersMinusHalfWeight l z := fun l z => by
    simp [pE, parametersMinusHalfWeight, sub_eq_add_neg, neg_div]
  have e2 : ∀ {I : Type} [Fintype I] (l : I → ℤ) (z : I → ℂ), parametersMinusHalfWeight (fun i => -l i) z = pE l z := fun l z => by
    simp [pE, parametersMinusHalfWeight, sub_eq_add_neg, neg_div]
  have := prod_prod_complexGammaFactor (fun i => -l i) z (fun j => -l' j) z'
  rw [e1, e1, e2, e2] at this
  refine (MeromorphicEq.of_eq fun s => ?_).trans this
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [← neg_add, complexGammaFactor_neg]
theorem mer_iC_comp_of_differentiable (l : ℤ) (f : ℂ → ℂ) (a : ℂ) (h : f a = 1 - (l.natAbs : ℂ) / 2) (hf : Differentiable ℂ f) :
    IsMeromorphicNowhereLocallyZero fun s => RankinSelbergTheory.iC l (f s) := by
  refine isMeromorphicNowhereLocallyZero_of_entire (z := a) ?_ ?_
  · exact differentiable_Gammaℂ_inv.comp (hf.add_const _)
  · simp [RankinSelbergTheory.iC, h, Gammaℂ_def]
theorem meromorphic_complexGammaFactor (l : ℤ) (u : ℂ) : IsMeromorphicNowhereLocallyZero (gC l u) := by
  have c : I ^ l.natAbs ≠ 0 := pow_ne_zero _ I_ne_zero
  have := ((isMeromorphicNowhereLocallyZero_const c).mul (mer_iC_comp_of_differentiable l (fun s => s + u) (1 - (l.natAbs : ℂ) / 2 - u) (by ring) (by fun_prop))).div
    (mer_iC_comp_of_differentiable l (fun s => 1 - s - u) ((l.natAbs : ℂ) / 2 - u) (by ring) (by fun_prop))
  exact this
theorem continuousAt_complexGammaFactor (l : ℤ) (u s : ℂ) (h : (s + u).re < 1) : ContinuousAt (gC l u) s := by
  have n : RankinSelbergTheory.iC l (1 - s - u) ≠ 0 := by
    have hr : 0 < (1 - s - u + (l.natAbs : ℂ) / 2).re := by
      have : (0 : ℝ) ≤ |(l : ℝ)| / 2 := by positivity
      simp at h ⊢
      linarith
    refine inv_ne_zero ?_
    rw [Gammaℂ_def]
    have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto)) (Complex.Gamma_ne_zero_of_re_pos hr)
  have d1 : Differentiable ℂ fun s => RankinSelbergTheory.iC l (s + u) := differentiable_Gammaℂ_inv.comp (by fun_prop)
  have d2 : Differentiable ℂ fun s => RankinSelbergTheory.iC l (1 - s - u) := differentiable_Gammaℂ_inv.comp (by fun_prop)
  exact ((continuous_const.mul d1.continuous).continuousAt).div d2.continuous.continuousAt n
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
def DescentFromSplitSquares : Prop := ∀ (F : Fld) [NumberField F] (t : AutomorphicTensorProduct.Pl F → Multiset ℂ) (R : ∀ Q : QuadraticTowerSquare F, Isob Q.k → Prop), IsTotallyRealOrCM₂ F →
  (∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : QuadraticTowerSquare F) (A : Isob Q.k), Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂ ∧ R Q A ∧
    ∀ᶠ x in cofinite, satI A x = (t (und Q.le x)).map (· ^ fd Q.le x)) →
  ∃ U : Isob F, ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : QuadraticTowerSquare F) (A : Isob Q.k), Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂ ∧ R Q A ∧ rank U = rank A ∧
    WBC Q.le U A ∧ IsExactAtSplitPlaces Q.le U A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit U) ∧ ∀ v ∈ B, (∀ x, und Q.le x = v → SphI A x) → SphI U v
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace TotallyRealFunctoriality.Rx
open BaseChangeAndInduction SymmetricPowerDeduction
def T (e : ℕ) (x : ℂ) : ℂ := Complex.cos (Real.pi * (x - e) / 2)
theorem T_ev (m : ℕ) (x : ℂ) : T (2 * m) x = (-1) ^ m * Complex.cos (Real.pi * x / 2) := by
  rw [T, show (Real.pi : ℂ) * (x - ((2 * m : ℕ) : ℂ)) / 2 = Real.pi * x / 2 - m * Real.pi by push_cast; ring,
    Complex.cos_antiperiodic.sub_nat_mul_eq m]
theorem trigFactor_odd (m : ℕ) (x : ℂ) : T (2 * m + 1) x = (-1) ^ m * Complex.sin (Real.pi * x / 2) := by
  rw [T, show (Real.pi : ℂ) * (x - ((2 * m + 1 : ℕ) : ℂ)) / 2 = (Real.pi * x / 2 - Real.pi / 2) - m * Real.pi by push_cast; ring,
    Complex.cos_antiperiodic.sub_nat_mul_eq m, Complex.cos_sub_pi_div_two]
theorem not_int {x : ℂ} (h : Complex.sin (Real.pi * x) ≠ 0) (n : ℤ) : x ≠ n := fun e => h (by
  rw [e, Complex.sin_eq_zero_iff]; exact ⟨n, by ring⟩)
theorem realGammaFactor_mul_trigFactor_const (e : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (u s : ℂ), Complex.sin (Real.pi * (s + u)) ≠ 0 →
    gR e u s * (Gammaℂ (s + u) * T e (s + u)) = c := by
  have one : ∀ x : ℂ, Complex.sin (Real.pi * x) ≠ 0 → ∀ n : ℕ, x ≠ -(n : ℂ) := fun x h n e =>
    not_int h (-(n : ℤ)) (by rw [e]; push_cast; rfl)
  obtain ⟨m, rfl | rfl⟩ : ∃ m, e = 2 * m ∨ e = 2 * m + 1 := ⟨e / 2, by omega⟩
  · refine ⟨(-1) ^ m, pow_ne_zero _ (by norm_num), fun u s h => ?_⟩
    set x := s + u with hx
    have b := Complex.inv_Gammaℝ_one_sub (one x h)
    have nb : (Gammaℝ (1 - x))⁻¹ ≠ 0 := inv_ne_zero fun z => by
      obtain ⟨n, e⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
      exact not_int h (2 * n + 1 : ℤ) (by push_cast; linear_combination -e)
    have e2 : (2 * m) % 2 = 0 := by omega
    have : gR (2 * m) u s = (Gammaℝ x)⁻¹ / (Gammaℝ (1 - x))⁻¹ := by
      simp only [gR, RankinSelbergTheory.iR, e2, pow_zero, one_mul, Nat.cast_zero, add_zero, ← hx]
      rw [show 1 - s - u = 1 - x by rw [hx]; ring]
    rw [this, T_ev]
    rw [div_mul_eq_mul_div, div_eq_iff nb, b]
    ring
  · refine ⟨I * (-1) ^ m, mul_ne_zero I_ne_zero (pow_ne_zero _ (by norm_num)), fun u s h => ?_⟩
    set x := s + u with hx
    have b := Complex.inv_Gammaℝ_two_sub (one x h)
    have nb : (Gammaℝ (2 - x))⁻¹ ≠ 0 := inv_ne_zero fun z => by
      obtain ⟨n, e⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
      exact not_int h (2 * n + 2 : ℤ) (by push_cast; linear_combination -e)
    have e2 : (2 * m + 1) % 2 = 1 := by omega
    have : gR (2 * m + 1) u s = I * ((Gammaℝ (x + 1))⁻¹ / (Gammaℝ (2 - x))⁻¹) := by
      simp only [gR, RankinSelbergTheory.iR, e2, pow_one, Nat.cast_one, ← hx, mul_div_assoc]
      rw [show 1 - s - u + 1 = 2 - x by rw [hx]; ring]
    rw [this, trigFactor_odd]
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff nb, b]
    ring
def ComplexGammaRatio (κ U s : ℂ) : ℂ := Gammaℂ (1 - s - U + κ) / Gammaℂ (s + U + κ)
theorem Kc_add_mul_Kc_sub_swap (κ l Y s : ℂ) : ComplexGammaRatio κ (Y + l) s * ComplexGammaRatio κ (Y - l) s = ComplexGammaRatio (κ + l) Y s * ComplexGammaRatio (κ - l) Y s := by
  simp only [ComplexGammaRatio]
  rw [show 1 - s - (Y + l) + κ = 1 - s - Y + (κ - l) by ring, show s + (Y + l) + κ = s + Y + (κ + l) by ring,
    show 1 - s - (Y - l) + κ = 1 - s - Y + (κ + l) by ring, show s + (Y - l) + κ = s + Y + (κ - l) by ring]
  ring
def IsProportional₂ (f g : ℂ → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq f fun s => c * g s
theorem IsProportional₂.of_eq {f g : ℂ → ℂ} (h : ∀ s, f s = g s) : IsProportional₂ f g := ⟨1, one_ne_zero, MeromorphicEq.of_eq fun s => by simp [h]⟩
theorem IsProportional₂.mul {f g f' g' : ℂ → ℂ} (h : IsProportional₂ f g) (h' : IsProportional₂ f' g') : IsProportional₂ (fun s => f s * f' s) fun s => g s * g' s := by
  obtain ⟨c, c0, e⟩ := h
  obtain ⟨d, d0, e'⟩ := h'
  exact ⟨c * d, mul_ne_zero c0 d0, (e.mul e').trans (MeromorphicEq.of_eq fun s => by ring)⟩
theorem IsProportional₂.trans {f g h : ℂ → ℂ} (a : IsProportional₂ f g) (b : IsProportional₂ g h) : IsProportional₂ f h := by
  obtain ⟨c, c0, e⟩ := a
  obtain ⟨d, d0, e'⟩ := b
  refine ⟨c * d, mul_ne_zero c0 d0, ?_⟩
  filter_upwards [e, e'] with s x y
  rw [x, y]; ring
theorem IsProportional₂.mprod {ι : Type} (A : Multiset ι) {f g : ι → ℂ → ℂ} (h : ∀ i ∈ A, IsProportional₂ (f i) (g i)) :
    IsProportional₂ (fun s => (A.map fun i => f i s).prod) fun s => (A.map fun i => g i s).prod := by
  induction A using Multiset.induction_on with
  | empty => exact IsProportional₂.of_eq fun s => by simp
  | cons a A ih =>
    simpa using (h a (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem pair (k e₁ e₂ : ℕ) (u₁ u₂ U : ℂ) (h : e₁ = k + 1 + e₂) (h₁ : u₁ = U + (k : ℂ) / 2) (h₂ : u₂ = U - (k : ℂ) / 2) :
    IsProportional₂ (fun s => gR e₁ u₁ s * gR e₂ u₂ s) (ComplexGammaRatio ((k : ℂ) / 2) U) := by
  subst h h₁ h₂
  obtain ⟨c₁, n₁, t₁⟩ := realGammaFactor_mul_trigFactor_const (k + 1 + e₂)
  obtain ⟨c₂, n₂, t₂⟩ := realGammaFactor_mul_trigFactor_const e₂
  refine ⟨(-1) ^ e₂ * (c₁ * c₂), mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero n₁ n₂), ?_⟩
  filter_upwards [InductionCentralCharacter.sin_ev (U + (k : ℂ) / 2), InductionCentralCharacter.sin_ev (U - (k : ℂ) / 2)] with s a b
  have h1 := t₁ _ _ a
  have h2 := t₂ _ _ b
  set x := s + (U - (k : ℂ) / 2) with hx
  have hx1 : s + (U + (k : ℂ) / 2) = x + k := by rw [hx]; ring
  rw [hx1] at h1 a
  have y1 : T (k + 1 + e₂) (x + k) = Complex.sin (Real.pi * (x - e₂) / 2) := by
    rw [T, ← Complex.cos_sub_pi_div_two]
    congr 1; push_cast; ring
  have y2 : T e₂ x = Complex.cos (Real.pi * (x - e₂) / 2) := rfl
  have sn : Complex.sin (Real.pi * x) = (-1) ^ e₂ * (2 * Complex.sin (Real.pi * (x - e₂) / 2) * Complex.cos (Real.pi * (x - e₂) / 2)) := by
    rw [← Complex.sin_two_mul, show 2 * ((Real.pi : ℂ) * (x - e₂) / 2) = Real.pi * x - e₂ * Real.pi by ring,
      Complex.sin_antiperiodic.sub_nat_mul_eq e₂, ← mul_assoc, ← mul_pow]
    simp
  rw [y1] at h1
  rw [y2] at h2
  have g2 := InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ x
  have g1 := InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ (x + k)
  have G1 : Gammaℂ (x + k) ≠ 0 := fun e => by
    rw [e, zero_mul] at g1; exact (div_ne_zero two_ne_zero a) g1.symm
  have g2' : Gammaℂ x * Gammaℂ (1 - x) * Complex.sin (Real.pi * x) = 2 := by
    rw [g2]; field_simp
  have G2 : Gammaℂ x ≠ 0 := fun e => by
    rw [e] at g2'; simp at g2'
  have σ : ((-1 : ℂ) ^ e₂) * (-1) ^ e₂ = 1 := by rw [← mul_pow]; simp
  have E : (s + (U + (k : ℂ) / 2)) = x + k := hx1
  rw [ComplexGammaRatio, show s + U + (k : ℂ) / 2 = x + k by rw [← hx1]; ring, show 1 - s - U + (k : ℂ) / 2 = 1 - x by rw [hx]; ring,
    eq_comm, mul_div_assoc', div_eq_iff G1]
  apply mul_left_cancel₀ (mul_ne_zero G2 b)
  have M : gR (k + 1 + e₂) (U + (k : ℂ) / 2) s * gR e₂ (U - (k : ℂ) / 2) s * (Gammaℂ (x + k) * Gammaℂ x) *
      (Complex.sin (Real.pi * (x - e₂) / 2) * Complex.cos (Real.pi * (x - e₂) / 2)) = c₁ * c₂ := by
    rw [← h1, ← h2]; ring
  linear_combination ((-1) ^ e₂ * (c₁ * c₂)) * g2' - (Gammaℂ x * (gR (k + 1 + e₂) (U + (k : ℂ) / 2) s * gR e₂ (U - (k : ℂ) / 2) s) * Gammaℂ (x + k)) * sn - (2 * (-1) ^ e₂) * M
abbrev Ch := Multiset (ℕ × ℂ)
def G (P : Ch) (q : ℕ) (s : ℂ) : ℂ := (P.map fun c => gR (c.1 + q) c.2 s).prod
def tn (P P' : Ch) : Ch := P.bind fun c => P'.map fun c' => (c.1 + c'.1, c.2 + c'.2)
def Ex (a : RI × ℝ) (ε : ℕ) : Ch :=
  match a.1 with
  | .inl c => {(c.1.toNat, (a.2 : ℂ) + c.2 * I)}
  | .inr c => {((c.1 : ℕ) + 1 + ε, (a.2 : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2), (ε, (a.2 : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2)}
def gW (m : Multiset (RI × ℝ)) (j : Bool) : ℂ → ℂ := DirichletSeriesPositivity.gam (toRealWeilRep m) j
theorem G_cons (p : ℕ × ℂ) (P : Ch) (q s) : G (p ::ₘ P) q s = gR (p.1 + q) p.2 s * G P q s := by simp [G]
theorem G_zero (q s) : G 0 q s = 1 := by simp [G]
theorem weilGammaFactor_zero (j s) : gW 0 j s = 1 := by simp [gW, toRealWeilRep, DirichletSeriesPositivity.gam]
theorem gW_add_eq_mul (m m' j s) : gW (m + m') j s = gW m j s * gW m' j s := by
  simp only [gW, toRealWeilRep, DirichletSeriesPositivity.gam, Multiset.filterMap_add, Multiset.map_add, Multiset.prod_add]
  ring
theorem gW_singleton_inl_eq_GammaReal_div (c : Bool × ℝ) (x : ℝ) (j s) : gW {(.inl c, x)} j s =
    Gammaℝ (1 - s - ((x : ℂ) + c.2 * I) + (xor c.1 j).toNat) / Gammaℝ (s + ((x : ℂ) + c.2 * I) + (xor c.1 j).toNat) := by
  rw [show ({(.inl c, x)} : Multiset (RI × ℝ)) = (.inl c, x) ::ₘ 0 from rfl, gW, toRealWeilRep_inl]
  simp [toRealWeilRep, DirichletSeriesPositivity.gam]
theorem weilGammaFactor_inr (c : ℕ+ × ℝ) (x : ℝ) (j s) : gW {(.inr c, x)} j s = ComplexGammaRatio (((c.1 : ℕ) : ℂ) / 2) ((x : ℂ) + c.2 * I) s := by
  rw [show ({(.inr c, x)} : Multiset (RI × ℝ)) = (.inr c, x) ::ₘ 0 from rfl, gW, toRealWeilRep_inr]
  simp [toRealWeilRep, DirichletSeriesPositivity.gam, ComplexGammaRatio]
theorem gW_map_D_eq_Kc (m : ℕ) (t x : ℝ) (j s) : gW ((RI.D m t).map fun c => (c, x)) j s = ComplexGammaRatio ((m : ℂ) / 2) ((x : ℂ) + t * I) s := by
  rw [RI.D]
  split_ifs with h
  · rw [Multiset.map_singleton, weilGammaFactor_inr]
    rfl
  · obtain rfl : m = 0 := by omega
    rw [show ({.inl (false, t), .inl (true, t)} : Multiset RI).map (fun c => (c, x)) =
      {(.inl (false, t), x)} + {(.inl (true, t), x)} from rfl, gW_add_eq_mul, gW_singleton_inl_eq_GammaReal_div, gW_singleton_inl_eq_GammaReal_div, ComplexGammaRatio]
    set U := (x : ℂ) + t * I
    simp only [Nat.cast_zero, zero_div, add_zero]
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, ← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    cases j
    · simp only [Bool.xor_false, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, add_zero]
      rw [div_mul_div_comm]
    · simp only [Bool.xor_true, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, add_zero,
        Bool.not_false, Bool.not_true]
      rw [div_mul_div_comm, mul_comm, mul_comm (Gammaℝ (s + U + 1))]
theorem isProportional_realGammaFactor (e : ℕ) (b : Bool) (u u' : ℂ) (h : e % 2 = b.toNat) (hu : u = u') :
    IsProportional₂ (gR e u) fun s => Gammaℝ (1 - s - u' + b.toNat) / Gammaℝ (s + u' + b.toNat) := by
  subst hu
  refine ⟨I ^ (e % 2), pow_ne_zero _ I_ne_zero, MeromorphicEq.of_eq fun s => ?_⟩
  simp only [gR, RankinSelbergTheory.iR, h]
  rw [mul_div_assoc, inv_div_inv, show s + u + (b.toNat : ℂ) = s + u + b.toNat from rfl]
end TotallyRealFunctoriality.Rx
end
end
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace TotallyRealFunctoriality.Rx
open BaseChangeAndInduction SymmetricPowerDeduction
theorem Ex_l (c : Bool × ℝ) (x : ℝ) (ε : ℕ) : Ex (.inl c, x) ε = {(c.1.toNat, (x : ℂ) + c.2 * I)} := rfl
theorem Ex_r (c : ℕ+ × ℝ) (x : ℝ) (ε : ℕ) : Ex (.inr c, x) ε =
    ((c.1 : ℕ) + 1 + ε, (x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) ::ₘ {(ε, (x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2)} := rfl
theorem isProportional_tensor_inl_inl (c d : Bool × ℝ) (x y : ℝ) (ε ε' : ℕ) (j : Bool) :
    IsProportional₂ (G (tn (Ex (.inl c, x) ε) (Ex (.inl d, y) ε')) j.toNat)
      (gW ((RI.realWeilTensorDecomposition (.inl c) (.inl d)).map fun r => (r, x + y)) j) := by
  refine (IsProportional₂.of_eq (g := gR (c.1.toNat + d.1.toNat + j.toNat) ((x : ℂ) + c.2 * I + ((y : ℂ) + d.2 * I)))
    fun s => by simp [G, tn, Ex_l]).trans ?_
  refine (isProportional_realGammaFactor _ (xor (xor c.1 d.1) j) _ (((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I) ?_ ?_).trans
    (IsProportional₂.of_eq fun s => (gW_singleton_inl_eq_GammaReal_div (xor c.1 d.1, c.2 + d.2) (x + y) j s).symm)
  · cases c.1 <;> cases d.1 <;> cases j <;> rfl
  · push_cast; ring
theorem isProportional_tensor_inl_inr (c : Bool × ℝ) (d : ℕ+ × ℝ) (x y : ℝ) (ε ε' : ℕ) (j : Bool) :
    IsProportional₂ (G (tn (Ex (.inl c, x) ε) (Ex (.inr d, y) ε')) j.toNat)
      (gW ((RI.realWeilTensorDecomposition (.inl c) (.inr d)).map fun r => (r, x + y)) j) := by
  refine (IsProportional₂.of_eq (g := fun s => gR (c.1.toNat + ((d.1 : ℕ) + 1 + ε') + j.toNat) ((x : ℂ) + c.2 * I + ((y : ℂ) + d.2 * I + ((d.1 : ℕ) : ℂ) / 2)) s *
      gR (c.1.toNat + ε' + j.toNat) ((x : ℂ) + c.2 * I + ((y : ℂ) + d.2 * I - ((d.1 : ℕ) : ℂ) / 2)) s)
    fun s => by simp [G, tn, Ex_l, Ex_r]).trans ?_
  refine (pair (d.1 : ℕ) _ _ _ (((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I) (e₂ := c.1.toNat + ε' + j.toNat) (by omega) ?_ ?_).trans
    (IsProportional₂.of_eq fun s => (weilGammaFactor_inr (d.1, c.2 + d.2) (x + y) j s).symm)
  · push_cast; ring
  · push_cast; ring
theorem isProportional_tensor_inr_inl (c : ℕ+ × ℝ) (d : Bool × ℝ) (x y : ℝ) (ε ε' : ℕ) (j : Bool) :
    IsProportional₂ (G (tn (Ex (.inr c, x) ε) (Ex (.inl d, y) ε')) j.toNat)
      (gW ((RI.realWeilTensorDecomposition (.inr c) (.inl d)).map fun r => (r, x + y)) j) := by
  refine (IsProportional₂.of_eq (g := fun s => gR ((c.1 : ℕ) + 1 + ε + d.1.toNat + j.toNat) ((x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2 + ((y : ℂ) + d.2 * I)) s *
      gR (ε + d.1.toNat + j.toNat) ((x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2 + ((y : ℂ) + d.2 * I)) s)
    fun s => by simp [G, tn, Ex_l, Ex_r]).trans ?_
  refine (pair (c.1 : ℕ) _ _ _ (((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I) (e₂ := ε + d.1.toNat + j.toNat) (by omega) ?_ ?_).trans
    (IsProportional₂.of_eq fun s => (weilGammaFactor_inr (c.1, c.2 + d.2) (x + y) j s).symm)
  · push_cast; ring
  · push_cast; ring
theorem isProportional_tensor_inr_inr (c d : ℕ+ × ℝ) (x y : ℝ) (ε ε' : ℕ) (j : Bool) :
    IsProportional₂ (G (tn (Ex (.inr c, x) ε) (Ex (.inr d, y) ε')) j.toNat)
      (gW ((RI.realWeilTensorDecomposition (.inr c) (.inr d)).map fun r => (r, x + y)) j) := by
  set k : ℕ := ↑c.1 with hk
  set l : ℕ := ↑d.1 with hl
  set U : ℂ := (x : ℂ) + c.2 * I with hU
  set V : ℂ := (y : ℂ) + d.2 * I with hV
  set Y : ℂ := ((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I with hY
  have hYe : Y = U + V := by rw [hY, hU, hV]; push_cast; ring
  have E : ∀ s, gW ((RI.realWeilTensorDecomposition (.inr c) (.inr d)).map fun r => (r, x + y)) j s =
      ComplexGammaRatio (((k + l : ℕ) : ℂ) / 2) Y s * ComplexGammaRatio (((((k : ℤ) - l).natAbs : ℕ) : ℂ) / 2) Y s := fun s => by
    rw [show RI.realWeilTensorDecomposition (.inr c) (.inr d) = RI.D (k + l) (c.2 + d.2) + RI.D (((k : ℤ) - l).natAbs) (c.2 + d.2) from rfl,
      Multiset.map_add, gW_add_eq_mul, gW_map_D_eq_Kc, gW_map_D_eq_Kc]
  let g1 := gR (k + 1 + ε + (l + 1 + ε') + j.toNat) (U + (k : ℂ) / 2 + (V + (l : ℂ) / 2))
  let g2 := gR (k + 1 + ε + ε' + j.toNat) (U + (k : ℂ) / 2 + (V - (l : ℂ) / 2))
  let g3 := gR (ε + (l + 1 + ε') + j.toNat) (U - (k : ℂ) / 2 + (V + (l : ℂ) / 2))
  let g4 := gR (ε + ε' + j.toNat) (U - (k : ℂ) / 2 + (V - (l : ℂ) / 2))
  have F : ∀ s, G (tn (Ex (.inr c, x) ε) (Ex (.inr d, y) ε')) j.toNat s = g1 s * (g2 s * (g3 s * g4 s)) := fun s => by
    simp [G, tn, Ex_r, g1, g2, g3, g4, ← hk, ← hl, ← hU, ← hV]
    ring
  rcases le_total l k with h | h
  · have p1 := pair k (Y + (l : ℂ) / 2) (e₁ := k + 1 + ε + (l + 1 + ε') + j.toNat) (e₂ := ε + (l + 1 + ε') + j.toNat) (by omega)
      (u₁ := U + (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (u₂ := U - (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    have p2 := pair k (Y - (l : ℂ) / 2) (e₁ := k + 1 + ε + ε' + j.toNat) (e₂ := ε + ε' + j.toNat) (by omega)
      (u₁ := U + (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (u₂ := U - (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    refine (IsProportional₂.of_eq F).trans ((IsProportional₂.of_eq fun s => ?_).trans ((p1.mul p2).trans (IsProportional₂.of_eq fun s => ?_)))
    · show g1 s * (g2 s * (g3 s * g4 s)) = g1 s * g3 s * (g2 s * g4 s)
      ring
    · rw [E, Kc_add_mul_Kc_sub_swap]
      congr 2
      · push_cast; ring
      · rw [show ((k : ℤ) - l).natAbs = k - l by omega, Nat.cast_sub h]; ring
  · have p1 := pair l (Y + (k : ℂ) / 2) (e₁ := k + 1 + ε + (l + 1 + ε') + j.toNat) (e₂ := k + 1 + ε + ε' + j.toNat) (by omega)
      (u₁ := U + (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (u₂ := U + (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    have p2 := pair l (Y - (k : ℂ) / 2) (e₁ := ε + (l + 1 + ε') + j.toNat) (e₂ := ε + ε' + j.toNat) (by omega)
      (u₁ := U - (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (u₂ := U - (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    refine (IsProportional₂.of_eq F).trans ((IsProportional₂.of_eq fun s => ?_).trans ((p1.mul p2).trans (IsProportional₂.of_eq fun s => ?_)))
    · show g1 s * (g2 s * (g3 s * g4 s)) = g1 s * g2 s * (g3 s * g4 s)
      ring
    · rw [E, Kc_add_mul_Kc_sub_swap]
      congr 2
      · push_cast; ring
      · rw [show ((k : ℤ) - l).natAbs = l - k by omega, Nat.cast_sub h]; ring
theorem isProportional_tensor_blockCharacters (a b : RI × ℝ) (ε ε' : ℕ) (j : Bool) :
    IsProportional₂ (G (tn (Ex a ε) (Ex b ε')) j.toNat) (gW ((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) j) := by
  obtain ⟨c | c, x⟩ := a <;> obtain ⟨d | d, y⟩ := b
  · exact isProportional_tensor_inl_inl ..
  · exact isProportional_tensor_inl_inr ..
  · exact isProportional_tensor_inr_inl ..
  · exact isProportional_tensor_inr_inr ..
theorem G_bind {ι : Type} (A : Multiset ι) (f : ι → Ch) (q s) : G (A.bind f) q s = (A.map fun a => G (f a) q s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [G]
  | cons a A ih => simp only [Multiset.cons_bind, Multiset.map_cons, Multiset.prod_cons, ← ih]; simp [G]
theorem gW_bind_eq_prod {ι : Type} (A : Multiset ι) (f : ι → Multiset (RI × ℝ)) (j s) :
    gW (A.bind f) j s = (A.map fun a => gW (f a) j s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [weilGammaFactor_zero]
  | cons a A ih => simp only [Multiset.cons_bind, Multiset.map_cons, Multiset.prod_cons, ← ih, gW_add_eq_mul]
theorem tn_bind_left {ι : Type} (A : Multiset ι) (f : ι → Ch) (P : Ch) : tn (A.bind f) P = A.bind fun a => tn (f a) P := by
  simp only [tn, Multiset.bind_assoc]
theorem tn_bind_right {ι : Type} (A : Multiset ι) (f : ι → Ch) (P : Ch) : tn P (A.bind f) = A.bind fun a => tn P (f a) := by
  simp only [tn, Multiset.map_bind]
  exact Multiset.bind_bind _ _
abbrev Bk := Multiset ((RI × ℝ) × ℕ)
def ex (M : Bk) : Ch := M.bind fun m => Ex m.1 m.2
theorem isProportional_tensor_signedBlocks (M M' : Bk) (j : Bool) : IsProportional₂ (G (tn (ex M) (ex M')) j.toNat)
    (gW (Loc.tenP (l := WeilDeligneTheory.locR) (M.map Prod.fst) (M'.map Prod.fst)) j) := by
  have e : Loc.tenP (l := WeilDeligneTheory.locR) (M.map Prod.fst) (M'.map Prod.fst) =
      M.bind fun m => M'.bind fun m' => (RI.realWeilTensorDecomposition m.1.1 m'.1.1).map fun c => (c, m.1.2 + m'.1.2) := by
    show (M.map Prod.fst : Multiset (RI × ℝ)).bind (fun a => (M'.map Prod.fst : Multiset (RI × ℝ)).bind fun b =>
      (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) = _
    simp only [Multiset.bind, Multiset.map_map, Function.comp_def]
  rw [e]
  refine (IsProportional₂.of_eq fun s => ?_).trans ((IsProportional₂.mprod M fun m _ => IsProportional₂.mprod M' fun m' _ => isProportional_tensor_blockCharacters m.1 m'.1 m.2 m'.2 j).trans (IsProportional₂.of_eq fun s => ?_))
  · rw [ex, tn_bind_left, G_bind]
    refine congrArg _ (Multiset.map_congr rfl fun m _ => ?_)
    rw [ex, tn_bind_right, G_bind]
  · rw [gW_bind_eq_prod]
    refine congrArg _ (Multiset.map_congr rfl fun m _ => ?_)
    rw [gW_bind_eq_prod]
theorem one_pair (a : RI × ℝ) (ε : ℕ) (j : Bool) : IsProportional₂ (G (Ex a ε) j.toNat) (gW {a} j) := by
  obtain ⟨c | c, x⟩ := a
  · refine (IsProportional₂.of_eq (g := gR (c.1.toNat + j.toNat) ((x : ℂ) + c.2 * I)) fun s => by simp [G, Ex_l]).trans ?_
    refine (isProportional_realGammaFactor _ (xor c.1 j) _ _ ?_ rfl).trans (IsProportional₂.of_eq fun s => (gW_singleton_inl_eq_GammaReal_div c x j s).symm)
    cases c.1 <;> cases j <;> rfl
  · refine (IsProportional₂.of_eq (g := fun s => gR ((c.1 : ℕ) + 1 + ε + j.toNat) ((x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) s *
      gR (ε + j.toNat) ((x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2) s) fun s => by simp [G, Ex_r]).trans ?_
    exact (pair (c.1 : ℕ) _ _ _ ((x : ℂ) + c.2 * I) (e₂ := ε + j.toNat) (by omega) rfl rfl).trans
      (IsProportional₂.of_eq fun s => (weilGammaFactor_inr c x j s).symm)
theorem one_M (M : Bk) (j : Bool) : IsProportional₂ (G (ex M) j.toNat) (gW (M.map Prod.fst) j) := by
  refine (IsProportional₂.of_eq fun s => G_bind ..).trans ((IsProportional₂.mprod M fun m _ => one_pair m.1 m.2 j).trans (IsProportional₂.of_eq fun s => ?_))
  rw [show M.map Prod.fst = M.bind fun m => {m.1} by simp [Multiset.bind_singleton], gW_bind_eq_prod]
end TotallyRealFunctoriality.Rx
end
end
