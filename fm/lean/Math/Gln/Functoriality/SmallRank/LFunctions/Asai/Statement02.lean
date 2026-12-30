import Gln.Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AsaiFactors
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
def cx (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : ℂ := lch χ v (SymplecticTransfer.unif v)
def AsL (h : k ≤ k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (S : Finset (AutomorphicTensorProduct.Pl k)) (P : ℂ → ℂ) : Prop := ∃ (f : ℂ → ℂ) (x₀ : ℝ),
  Differentiable ℂ f ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧ ∀ z : ℂ, x₀ < z.re → ∃ a,
    HasProd (fun v : {v // v ∉ S} => ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹) a ∧ f z = P z * a
def IsConjugateSelfDualTwist₂ (G : AutomorphicTensorProduct.Pl k' → Prop) (h : k ≤ k') (σ : k' ≃+* k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (t : ℝ) : Prop := ∀ᶠ w in cofinite, G w →
  (satI {ρ} (CMBaseChange.tau σ w)).map (c (und h w) ^ fd h w * ·) = (satI {ρ} w).map fun a => (SymplecticTransfer.qv w : ℂ) ^ (t * Complex.I) * a⁻¹
end
def Quad (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] s σ η, CycExt k k' 2 s σ η → Prop) : Prop :=
  ∀ (k k' : Fld) [NumberField k] [NumberField k'] s σ η (C : CycExt k k' 2 s σ η), P k k' s σ η C
def FlickerIntegralPole : Prop := Quad fun k k' _ _ _ σ _ C => IsTotallyComplex k → ∀ ρ : CF k', ρ.f.Unitary → ∃ (t : ℝ) (S : Finset (AutomorphicTensorProduct.Pl k)), ∀ S' ⊇ S,
  ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧ (∀ z : ℂ, x₀ < z.re → ∃ a,
    HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {ρ} v.1) z)⁻¹) a ∧ f z = (z - 1 - t * Complex.I) * a) ∧
    (f (1 + t * Complex.I) ≠ 0 → IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ ρ (fun _ => 1) t)
def UnramifiedHeckeExtension : Prop := Quad fun k k' _ _ _ _ _ C => IsTotallyComplex k → ∀ χ : Hecke k, UH χ → ∃ χ' : Hecke k', UH χ' ∧
  ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx χ' w = cx χ v
def SplitStrongMultiplicityOne₃ : Prop := Quad fun k k' _ _ _ σ _ _ => TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ a b : CF k', a.f.Unitary → b.f.Unitary →
  (∀ᶠ w in cofinite, CMBaseChange.tau σ w ≠ w → satI {a} w = satI {b} w) → a = b
def AsF : Prop := Quad fun k k' _ _ _ σ η C => IsCMField k → ∀ (ρ : CF k') (χ : Hecke k), ρ.f.Unitary → UH χ →
  ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ S' ⊇ S,
    ((∀ t, ¬ IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ (cx χ) t) → AsL C.le ρ (cx χ) S' 1 ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' 1) ∧
    ∀ t : ℝ, IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ (cx χ) t →
      (AsL C.le ρ (cx χ) S' (fun s => s - 1 - t * Complex.I) ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' 1) ∨
      (AsL C.le ρ (cx χ) S' 1 ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' fun s => s - 1 - t * Complex.I)
section
variable {k : Fld} [NumberField k]
def Tm (A : Multiset (UC k)) : Prop := ∀ᶠ v in cofinite, ∀ a ∈ saI A v, ‖a‖ = 1
def AllSphericalAt (A : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : Prop := ∀ π ∈ A, RamanujanSelberg.sph π v
def inI (A : Multiset (UC k)) (τ : k →+* ℂ) : Multiset ℂ := A.bind (RamanujanSelberg.inf · τ)
def sums (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (z + ·)
def tr (A : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : ℂ := (saI A v).sum
def p2 (A : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : ℂ := ((saI A v).map (· ^ 2)).sum
abbrev HasPlaceMean (g : AutomorphicTensorProduct.Pl k → ℂ) (m : ℂ) : Prop := Mean (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) g m
def IsTensorProductForm₂ (A B C : Multiset (UC k)) : Prop := (∀ v, AllSphericalAt A v → AllSphericalAt B v → AllSphericalAt C v ∧ saI C v = tens (saI A v) (saI B v)) ∧
  ∀ τ, inI C τ = sums (inI A τ) (inI B τ)
def IsTwistedSelfDual (ρ : UC k) (c : AutomorphicTensorProduct.Pl k → ℂ) : Prop := ∀ᶠ v in cofinite, (sa ρ v).map (c v * ·) = (sa ρ v).map (·⁻¹)
end
def PlK : Prop := ∀ (k : Fld) [NumberField k], IsSummableNormSystem (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) ∧ HasPlaceMean (k := k) (fun _ => 1) 1 ∧
  ∀ (π : UC k), (∀ᶠ v in cofinite, RamanujanSelberg.sph π v) ∧ ∀ v, RamanujanSelberg.sph π v → sa π v = RamanujanSelberg.sat π v ∧ (sa π v).card = π.1.1 ∧ ∀ a ∈ sa π v, a ≠ 0
def TemperedTraceOrthogonality : Prop := ∀ (k : Fld) [NumberField k] (A B : Multiset (UC k)), Tm A → Tm B → HasPlaceMean (fun v => tr A v * conj (tr B v)) (pr A B)
def TensorProductExists₃ : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ A B : Multiset (UC k), Tm A → ∃ C, IsTensorProductForm₂ A B C
def Dua : Prop := ∀ (k : Fld) [NumberField k],
  (∀ π : UC k, ∃ π' : UC k, π'.1.1 = π.1.1 ∧ (∀ v, (RamanujanSelberg.sph π' v ↔ RamanujanSelberg.sph π v) ∧ (RamanujanSelberg.sph π v → sa π' v = (sa π v).map (·⁻¹))) ∧
    ∀ τ, RamanujanSelberg.inf π' τ = (RamanujanSelberg.inf π τ).map (-·)) ∧
  (∀ π : UC k, ∃ ω : UC k, ω.1.1 = 1 ∧ (∀ v, RamanujanSelberg.sph π v → RamanujanSelberg.sph ω v ∧ sa ω v = {(sa π v).prod}) ∧ ∀ τ, RamanujanSelberg.inf ω τ = {(RamanujanSelberg.inf π τ).sum}) ∧
  ((∀ v, RamanujanSelberg.sph (UC.one k) v ∧ sa (UC.one k) v = {1}) ∧ (∀ τ, RamanujanSelberg.inf (UC.one k) τ = {0}) ∧ (UC.one k).1.1 = 1) ∧
  (∀ ω : UC k, ω.1.1 = 1 → ∃ χ : Hecke k, UH χ ∧ ∀ᶠ v in cofinite, sa ω v = {cx χ v}) ∧
  ∀ (π : UC k) (χ : Hecke k), UH χ → ∃ π' : UC k, π'.1.1 = π.1.1 ∧ ∀ᶠ v in cofinite, sa π' v = (sa π v).map (cx χ v * ·)
def BCq : Prop := ∀ (F : Fld) [NumberField F], TotallyRealFunctoriality.IsTotallyRealOrCM₂ F → ∀ (ρ : UC F) (χ : Hecke F), Tm {ρ} → UH χ →
  ∃ (Q : ℕ → TotallyRealFunctoriality.QuadraticTowerSquare F) (ρ' : ∀ i, UC (Q i).E),
    (∀ i j, HasPlaceMean (fun v => cx (Q i).χ₁ v * conj (cx (Q j).χ₁ v)) (if i = j then 1 else 0)) ∧ ∀ i,
    (∀ᶠ w in cofinite, sa (ρ' i) w = (sa ρ (und (Q i).C₁.le w)).map (· ^ fd (Q i).C₁.le w)) ∧
    (IsTwistedSelfDual (ρ' i) (fun w => cx χ (und (Q i).C₁.le w) ^ fd (Q i).C₁.le w) ↔ IsTwistedSelfDual ρ (cx χ))
def FSk (k : Fld) [NumberField k] : Prop := ∀ (ρ : UC k) (χ : Hecke k), Tm {ρ} → UH χ →
  ∃ ε : ℤ, HasPlaceMean (fun v => p2 {ρ} v * cx χ v) ε ∧ (IsTwistedSelfDual ρ (cx χ) → ε = 1 ∨ ε = -1) ∧ (¬ IsTwistedSelfDual ρ (cx χ) → ε = 0)
def FrobeniusSchurSign : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → FSk k
def FrobeniusSchurCM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], FSk k
def A1c : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ (π Y : UC k) (X : Multiset (UC k)), π.1.1 = 3 → Tm {π} →
  (∀ᶠ v in cofinite, saI X v = tens (sa π v) (sa π v)) → (∀ᶠ v in cofinite, sa Y v = (sa π v).map fun a => (sa π v).prod * a⁻¹) → Y ∈ X
def sy2 (f : ℂ → ℂ → ℂ) (a b c : ℂ) : Multiset ℂ := {f a a, f b b, f c c, f a b, f a c, f b c}
def Lift {k : Fld} [NumberField k] (π : UC k) (s r s' r' : Multiset ℂ → Multiset ℂ) : Prop := ∃ S : Multiset (UC k),
  (∀ v, RamanujanSelberg.sph π v → AllSphericalAt S v ∧ saI S v + r (sa π v) = s (sa π v)) ∧ ∀ τ, inI S τ + r' (RamanujanSelberg.inf π τ) = s' (RamanujanSelberg.inf π τ)
def A1 : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ π : UC k, π.1.1 = 3 → Tm {π} →
  Lift π (fun a => tens a a) (fun a => a.map fun z => a.prod * z⁻¹) (fun a => sums a a) (fun a => a.map fun z => a.sum - z) ∧
  Lift π (fun a => tens a (a.map (·⁻¹))) (fun _ => {1}) (fun a => sums a (a.map (-·))) (fun _ => {0}) ∧
  Lift π (fun a => tens (tens a a) (a.map (·⁻¹))) (fun a => a + tens (a.map fun z => a.prod * z⁻¹) (a.map (·⁻¹)))
    (fun a => sums (sums a a) (a.map (-·))) (fun a => a + sums (a.map fun z => a.sum - z) (a.map (-·)))
end CyclicBaseChange.A
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiCoefficientMeans
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
def Gd (n : ℕ) (p : ℂ[X]) : Prop := p.coeff 0 = 1 ∧ p.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0
theorem eulerPoly_cons (a : ℂ) (s : Multiset ℂ) : eulerPolynomial₂ (a ::ₘ s) = (1 - C a * X) * eulerPolynomial₂ s := by simp [eulerPolynomial₂]
theorem eulerPoly_coeff_zero (s : Multiset ℂ) : (eulerPolynomial₂ s).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, CMBaseChange.eval_eulerPolynomial_eq_prod]; simp
theorem eulerPoly_coeff_one (s : Multiset ℂ) : (eulerPolynomial₂ s).coeff 1 = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂, coeff_one]
  | cons a s ih =>
    rw [eulerPoly_cons, mul_coeff_one, ih, eulerPoly_coeff_zero, Multiset.sum_cons]
    simp [coeff_one]
theorem eulerPoly_natDegree_le_card (s : Multiset ℂ) : (eulerPolynomial₂ s).natDegree ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih =>
    rw [eulerPoly_cons, Multiset.card_cons]
    refine natDegree_mul_le.trans ?_
    have : (1 - C a * X : ℂ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_one]
      exact max_le (by omega) ((natDegree_C_mul_le a X).trans natDegree_X_le)
    omega
theorem eulerPoly_eval_ne_zero_of_norm_lt_one (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) : (eulerPolynomial₂ s).eval z ≠ 0 := by
  rw [CMBaseChange.eval_eulerPolynomial_eq_prod]
  refine fun e => ?_
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e)
  have : y * z = 1 := by linear_combination -e
  have n := congrArg (‖·‖) this
  rw [norm_mul, h y hy, one_mul, norm_one] at n
  linarith
theorem gd_eulP_of_norm_eq_one (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ = 1) {n} (hn : Multiset.card s ≤ n) : Gd n (eulerPolynomial₂ s) :=
  ⟨eulerPoly_coeff_zero s, (eulerPoly_natDegree_le_card s).trans hn, eulerPoly_eval_ne_zero_of_norm_lt_one s h⟩
theorem e2_norm (t : Multiset ℂ) (h : ∀ a ∈ t, ‖a‖ = 1) : ∀ a ∈ CMBaseChange.e2 t, ‖a‖ = 1 := fun a ha => by
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.1 hs
  obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.1 hc
  have hb : b ∈ t := Multiset.mem_of_le hle (by simp)
  have hc' : c ∈ t := Multiset.mem_of_le hle (by simp)
  simp [h b hb, h c hc']
theorem asaiPoly_coeff_zero (t : Multiset ℂ) : (CMBaseChange.asP t).coeff 0 = 1 := by
  rw [CMBaseChange.asaiPolynomial_def, mul_coeff_zero, eulerPoly_coeff_zero, coeff_zero_eq_eval_zero, expand_eval]
  simp [← coeff_zero_eq_eval_zero, eulerPoly_coeff_zero]
theorem asaiPoly_coeff_one (t : Multiset ℂ) : (CMBaseChange.asP t).coeff 1 = -t.sum := by
  have e : (expand ℂ 2 (eulerPolynomial₂ (CMBaseChange.e2 t))).coeff 1 = 0 := by
    rw [coeff_expand (by norm_num)]; simp
  have e0 : (expand ℂ 2 (eulerPolynomial₂ (CMBaseChange.e2 t))).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, expand_eval]
    simp [← coeff_zero_eq_eval_zero, eulerPoly_coeff_zero]
  rw [CMBaseChange.asaiPolynomial_def, mul_coeff_one, e, e0, eulerPoly_coeff_one, eulerPoly_coeff_zero]
  ring
theorem gd_asP_of_norm_eq_one (t : Multiset ℂ) (h : ∀ a ∈ t, ‖a‖ = 1) {r : ℕ} (hc : Multiset.card t = r) :
    Gd (r + 2 * r.choose 2) (CMBaseChange.asP t) := by
  refine ⟨asaiPoly_coeff_zero t, ?_, fun z hz => ?_⟩
  · rw [CMBaseChange.asaiPolynomial_def]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_expand]
    have a := eulerPoly_natDegree_le_card t
    have b := eulerPoly_natDegree_le_card (CMBaseChange.e2 t)
    have c : Multiset.card (CMBaseChange.e2 t) = r.choose 2 := by
      rw [CMBaseChange.e2, Multiset.card_map, Multiset.card_powersetCard, hc]
    rw [c] at b
    rw [hc] at a
    nlinarith
  · rw [CMBaseChange.asaiPolynomial_def, eval_mul, expand_eval]
    refine mul_ne_zero (eulerPoly_eval_ne_zero_of_norm_lt_one t h z hz) (eulerPoly_eval_ne_zero_of_norm_lt_one _ (e2_norm t h) _ ?_)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by norm_num)
theorem goodEulerPoly_comp_unit_mul_X {n} {p : ℂ[X]} (h : Gd n p) {c : ℂ} (hc : ‖c‖ = 1) : Gd n (p.comp (C c * X)) := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [comp_C_mul_X_coeff]; simp [h.1]
  · refine natDegree_comp_le.trans ?_
    have := (natDegree_C_mul_le c X).trans (natDegree_X_le (R := ℂ))
    nlinarith [h.2.1]
  · rw [eval_comp]
    simpa using h.2.2 (c * z) (by rw [norm_mul, hc, one_mul]; exact hz)
theorem goodEulerPoly_mono {n m} {p : ℂ[X]} (h : Gd n p) (e : n ≤ m) : Gd m p := ⟨h.1, h.2.1.trans e, h.2.2⟩
theorem norm_multiset_sum_le_card₂ (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = 1) : ‖s.sum‖ ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have a := norm_add_le x s.sum
    have b := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have c := h x (Multiset.mem_cons_self _ _)
    push_cast
    linarith
theorem tens_sum (s t : Multiset ℂ) : (tens s t).sum = s.sum * t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih =>
    rw [CMBaseChange.tens_cons, Multiset.sum_add, ih, Multiset.sum_map_mul_left, Multiset.sum_cons, Multiset.map_id']
    ring
theorem tens_card (s t : Multiset ℂ) : Multiset.card (tens s t) = Multiset.card s * Multiset.card t := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih =>
    rw [CMBaseChange.tens_cons, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons]
    ring
theorem tens_norm (s t : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ = 1) (h' : ∀ a ∈ t, ‖a‖ = 1) : ∀ a ∈ tens s t, ‖a‖ = 1 := fun a ha => by
  simp only [tens, Multiset.mem_bind, Multiset.mem_map] at ha
  obtain ⟨x, hx, y, hy, rfl⟩ := ha
  simp [h x hx, h' y hy]
end CyclicBaseChange.A.AsaiCoefficientMeans
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Kronecker
noncomputable section
namespace CyclicBaseChange.A
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
def IsSym2F (x : Pt) (φ ψ : Par x) : Prop := ∃ (V : WeilDeligneRep₂ x.k x.P ℂ 3) (U : WeilDeligneRep₂ x.k x.P ℂ 6) (P : Matrix (Fin 3 × Fin 3) (Fin 6) ℂ),
  V.IsFrobeniusSemisimple ∧ V.par = φ ∧ U.par = ψ ∧ Function.Injective P.mulVec ∧ (∀ i j c, P (i, j) c = P (j, i) c) ∧
  (∀ w, (V.ρ w ⊗ₖ V.ρ w) * P = P * U.ρ w) ∧ (V.N ⊗ₖ (1 : Mat 3 ℂ) + (1 : Mat 3 ℂ) ⊗ₖ V.N) * P = P * U.N
def A1x : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ π : UC k, π.1.1 = 3 → ∃ (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) (Y : UC k) (ω : Hecke k),
  TotallyRealAndCMFunctoriality.Unitary S ∧ TotallyRealAndCMFunctoriality.rank S = 6 ∧ π.1.2.IsCC ω ∧ Y.1.1 = 3 ∧ HEq Y.1.2 (π.1.2.dual.tw ω) ∧
  (∀ v, IsSym2F (ptV k v) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v)) ∧
  (IsTotallyReal k → ∀ w, (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re w + (TotallyRealAndCMFunctoriality.cuspidalLocalParameters Y).re w = tenP (l := locR) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re w) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re w)) ∧
  ∀ w, (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co w + (TotallyRealAndCMFunctoriality.cuspidalLocalParameters Y).co w = ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).co w).bind fun a => ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).co w).map fun b => (a.1 + b.1, a.2 + b.2)
end CyclicBaseChange.A
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6.TensorSquareSelfDual
theorem tens_self (t : Multiset ℂ) : AutomorphicTensorProduct.tens t t = t.map (· ^ 2) + CMBaseChange.e2 t + CMBaseChange.e2 t := by
  induction t using Multiset.induction_on with
  | empty => simp [CMBaseChange.e2_zero, CMBaseChange.tens_zero]
  | cons a t ih =>
    have e : AutomorphicTensorProduct.tens t (a ::ₘ t) = t.map (a * ·) + AutomorphicTensorProduct.tens t t := by
      rw [← Multiset.singleton_add, CMBaseChange.tens_add_r]
      congr 1
      simp only [AutomorphicTensorProduct.tens, Multiset.map_singleton, Multiset.bind_singleton, mul_comm]
    rw [CMBaseChange.tens_cons, e, ih, CMBaseChange.e2_cons, Multiset.map_cons, Multiset.map_cons, ← pow_two]
    simp only [← Multiset.singleton_add]
    abel
theorem e2_sq (t : Multiset ℂ) : CMBaseChange.e2 (t.map (· ^ 2)) = (CMBaseChange.e2 t).map (· ^ 2) := by
  induction t using Multiset.induction_on with
  | empty => simp [CMBaseChange.e2_zero]
  | cons a t ih =>
    rw [Multiset.map_cons, CMBaseChange.e2_cons, CMBaseChange.e2_cons, ih, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, mul_pow]
theorem eul_add (s t : Multiset ℂ) (x : ℂ) : eul (s + t) x = eul s x * eul t x := by simp [eul]
theorem ev_eq (s : Multiset ℂ) (x : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ s).eval x = eul s x := CMBaseChange.eval_eulerPolynomial_eq_prod s x
theorem split (t : Multiset ℂ) (x : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.tens t t)).eval x = eul (s2 1 t) x := by
  rw [ev_eq, tens_self, s2, sc]
  simp only [one_mul, Multiset.map_id']
  rfl
theorem inert (t : Multiset ℂ) (x : ℂ) : (CMBaseChange.asP (t.map (· ^ 2))).eval x = eul (s2 (-1) t) x := by
  rw [CMBaseChange.asaiPolynomial_def, eval_mul, expand_eval, ev_eq, ev_eq, e2_sq, s2, eul_add, eul_add, mul_assoc]
  congr 1
  simp only [eul, sc, Multiset.map_map, ← Multiset.prod_map_mul, Function.comp_def]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by ring
def IsEntireNonvanishingPartialL {P : Type} (q : P → ℝ) (T : P → Multiset ℂ) (S : Finset P) (R : ℂ → ℂ) : Prop := ∃ (f : ℂ → ℂ) (x₀ : ℝ),
  Differentiable ℂ f ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧ ∀ z : ℂ, x₀ < z.re → ∃ a,
    HasProd (fun v : {v // v ∉ S} => (eul (T v) ((q v : ℂ) ^ (-z)))⁻¹) a ∧ f z = R z * a
variable {P : Type} {q : P → ℝ} {T : P → Multiset ℂ}
theorem ord_one {S : Finset P} {R Q : ℂ → ℂ} (h : IsEntireNonvanishingPartialL q T S R) (s₀ : ℝ) (m : ℕ) (h1 : 1 ≤ s₀) (dR : Differentiable ℂ R)
    (nR : ∀ s : ℂ, s₀ < s.re → R s ≠ 0) (cQ : Continuous Q) (nQ : Q s₀ ≠ 0) (e : ∀ s, R s = (s - s₀) ^ m * Q s) :
    ∃ (f : ℂ → ℂ) (c : ℂ), IsPartialEulerProduct q T S f ∧ DifferentiableOn ℂ f {s | s₀ < s.re} ∧ c ≠ 0 ∧
      Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m * f s) (𝓝[>] s₀) (𝓝 c) := by
  obtain ⟨f, x₀, df, nf, H⟩ := h
  refine ⟨fun s => f s / R s, f s₀ / Q s₀, ⟨max x₀ s₀, fun z hz => ?_⟩,
    df.differentiableOn.div dR.differentiableOn nR, div_ne_zero (nf _ (by simpa using h1)) nQ, ?_⟩
  · obtain ⟨a, ha, ea⟩ := H z (lt_of_le_of_lt (le_max_left _ _) hz)
    have := nR z (lt_of_le_of_lt (le_max_right _ _) hz)
    show HasProd _ (f z / R z)
    rwa [ea, mul_div_cancel_left₀ _ this]
  · have c : ContinuousAt (fun s : ℝ => f s / Q s) s₀ :=
      (df.continuous.comp Complex.continuous_ofReal).continuousAt.div (cQ.comp Complex.continuous_ofReal).continuousAt nQ
    refine (c.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : ((s : ℂ) - s₀) ^ m ≠ 0 := pow_ne_zero _ (by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (ne_of_gt hs)))
    rw [e, Complex.ofReal_sub, ← mul_div_assoc, mul_div_mul_left _ _ this]
theorem ord_zero {S : Finset P} {R : ℂ → ℂ} (h : IsEntireNonvanishingPartialL q T S R) (s₀ : ℝ) (h1 : 1 ≤ s₀) (dR : Differentiable ℂ R)
    (nR : ∀ s : ℂ, 1 < s.re → R s ≠ 0) (n : R s₀ ≠ 0) :
    ∃ (f : ℂ → ℂ) (c : ℂ), IsPartialEulerProduct q T S f ∧ DifferentiableOn ℂ f {s | s₀ < s.re} ∧ c ≠ 0 ∧
      Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ 0 * f s) (𝓝[>] s₀) (𝓝 c) :=
  ord_one h s₀ 0 h1 dR (fun s hs => nR s (lt_of_le_of_lt h1 hs)) dR.continuous n fun s => by simp
theorem reg_zero {R : ℂ → ℂ} (h : ∀ᶠ S in atTop, IsEntireNonvanishingPartialL q T S R) (dR : Differentiable ℂ R)
    (nR : ∀ s : ℂ, 1 < s.re → R s ≠ 0) (n : R (1 : ℝ) ≠ 0) : Reg q T 0 :=
  ⟨h.mono fun _ hS => ord_zero hS 1 le_rfl dR nR n,
    fun s₁ h1 => h.mono fun _ hS => ord_zero hS s₁ h1.le dR nR (nR _ (by simpa using h1))⟩
theorem ne_line (t : ℝ) (s : ℂ) (hs : 1 < s.re) : s - 1 - t * Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.re e
  simp at this
  linarith
theorem reg_const (h : ∀ᶠ S in atTop, IsEntireNonvanishingPartialL q T S 1) : Reg q T 0 :=
  reg_zero h (differentiable_const _) (fun _ _ => one_ne_zero) one_ne_zero
theorem reg_pole (t : ℝ) (h : ∀ᶠ S in atTop, IsEntireNonvanishingPartialL q T S fun s => s - 1 - t * Complex.I) : Reg q T (if t = 0 then 1 else 0) := by
  have d : Differentiable ℂ fun s : ℂ => s - 1 - t * Complex.I := by fun_prop
  split_ifs with e
  · exact ⟨h.mono fun _ hS => ord_one (Q := 1) hS 1 1 le_rfl d (ne_line t) continuous_const one_ne_zero fun s => by simp [e],
      fun s₁ h1 => h.mono fun _ hS => ord_zero hS s₁ h1.le d (ne_line t) (ne_line t _ (by simpa using h1))⟩
  · exact reg_zero h d (ne_line t) (by simpa using e)
theorem single {α : Type} (A : Multiset α) (h : (A.map fun a => A.count a).sum = 1) : ∃ a, A = {a} := by
  have : A.card ≤ 1 := by
    have := Multiset.card_nsmul_le_sum (s := A.map fun a => A.count a) (a := 1) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      exact Multiset.one_le_count_iff_mem.2 ha
    simpa [h] using this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with e | e
  · rw [Multiset.card_eq_zero] at e
    simp [e] at h
  · exact Multiset.card_eq_one.1 e
theorem eul_ne {t : Multiset ℂ} {r : ℝ} (h1 : 1 ≤ r) (h : ∀ a ∈ t, ‖a‖ < r) {z : ℂ} (hz : 1 ≤ z.re) :
    eul t ((r : ℂ) ^ (-z)) ≠ 0 := by
  refine Multiset.prod_ne_zero fun m => ?_
  obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 m
  have r0 : 0 < r := by linarith
  have e2 := congrArg norm (sub_eq_zero.1 e)
  rw [norm_one, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos r0] at e2
  have b : r ^ (-z).re ≤ r⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hz)
  have : ‖a‖ * r ^ (-z).re ≤ ‖a‖ * r⁻¹ := mul_le_mul_of_nonneg_left b (norm_nonneg _)
  have : ‖a‖ * r⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one r0]; exact h a ha
  linarith
theorem eul_diff (t : Multiset ℂ) {r : ℝ} (h1 : 1 ≤ r) : Differentiable ℂ fun z : ℂ => eul t ((r : ℂ) ^ (-z)) := by
  simp only [← ev_eq]
  exact (Polynomial.differentiable _).comp
    (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.2 (by linarith))))
theorem lq_mono {S S' : Finset P} {R : ℂ → ℂ} (h : IsEntireNonvanishingPartialL q T S R) (le : S ≤ S') (h1 : ∀ v, 1 ≤ q v)
    (b : ∀ v ∉ S, ∀ a ∈ T v, ‖a‖ < q v) : IsEntireNonvanishingPartialL q T S' R := by
  obtain ⟨f, x₀, df, nf, H⟩ := h
  have ne : ∀ z : ℂ, 1 ≤ z.re → ∀ v ∈ S' \ S, eul (T v) ((q v : ℂ) ^ (-z)) ≠ 0 := fun z hz v hv =>
    eul_ne (h1 v) (b v (Finset.mem_sdiff.1 hv).2) hz
  refine ⟨fun z => f z * ∏ v ∈ S' \ S, eul (T v) ((q v : ℂ) ^ (-z)), max x₀ 1,
    df.mul (Differentiable.fun_finsetProd fun v _ => eul_diff _ (h1 v)),
    fun z hz => mul_ne_zero (nf z hz) (Finset.prod_ne_zero_iff.2 (ne z hz)), fun z hz => ?_⟩
  obtain ⟨a, ha, e⟩ := H z (lt_of_le_of_lt (le_max_left _ _) hz)
  have n := ne z (lt_of_le_of_lt (le_max_right _ _) hz).le
  refine ⟨a * ∏ v ∈ S' \ S, eul (T v) ((q v : ℂ) ^ (-z)), ?_, by simp only [e, mul_assoc]⟩
  set g : P → ℂ := fun v => eul (T v) ((q v : ℂ) ^ (-z))
  have a1 := (hasProd_subtype_iff_mulIndicator (f := fun v => (g v)⁻¹) (s := {v | v ∉ S})).1 ha
  have a2 : HasProd (fun v => if v ∈ S' \ S then g v else 1) (∏ v ∈ S' \ S, if v ∈ S' \ S then g v else 1) :=
    hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
  rw [Finset.prod_congr rfl fun v hv => if_pos hv] at a2
  refine (hasProd_subtype_iff_mulIndicator (f := fun v => (g v)⁻¹) (s := {v | v ∉ S'})).2 ?_
  convert a1.mul a2 using 2 with v
  by_cases m : v ∈ S
  · simp [m, le m]
  · by_cases m' : v ∈ S'
    · have : g v ≠ 0 := n v (Finset.mem_sdiff.2 ⟨m', m⟩)
      simp [m, m', this]
    · simp [m, m']
theorem lq_or {R R' : ℂ → ℂ} (h : ∀ᶠ S in atTop, IsEntireNonvanishingPartialL q T S R ∨ IsEntireNonvanishingPartialL q T S R') (h1 : ∀ v, 1 ≤ q v)
    (b : ∀ᶠ v in cofinite, ∀ a ∈ T v, ‖a‖ < q v) : (∀ᶠ S in atTop, IsEntireNonvanishingPartialL q T S R) ∨ ∀ᶠ S in atTop, IsEntireNonvanishingPartialL q T S R' := by
  obtain ⟨S, hS, le⟩ := (h.and (eventually_ge_atTop (Filter.eventually_cofinite.1 b).toFinset)).exists
  have b' : ∀ v ∉ S, ∀ a ∈ T v, ‖a‖ < q v := fun v hv => by
    by_contra c
    exact hv (le ((Set.Finite.mem_toFinset _).2 c))
  exact hS.imp (fun x => (eventually_ge_atTop S).mono fun _ l => lq_mono x l h1 b')
    fun x => (eventually_ge_atTop S).mono fun _ l => lq_mono x l h1 b'
theorem e2_lt {t : Multiset ℂ} {r : ℝ} (h : ∀ a ∈ t, ‖a‖ ^ 2 < r) : ∀ a ∈ CMBaseChange.e2 t, ‖a‖ < r := by
  induction t using Multiset.induction_on with
  | empty => simp [CMBaseChange.e2_zero]
  | cons a t ih =>
    intro x hx
    rw [CMBaseChange.e2_cons, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact ih (fun b m => h b (Multiset.mem_cons_of_mem m)) x hx
    · obtain ⟨b, m, rfl⟩ := Multiset.mem_map.1 hx
      have := h a (Multiset.mem_cons_self _ _)
      have := h b (Multiset.mem_cons_of_mem m)
      rw [norm_mul]
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
theorem s2_lt {t : Multiset ℂ} {r : ℝ} {η : ℂ} (e : η = 1 ∨ η = -1) (h : ∀ a ∈ t, ‖a‖ ^ 2 < r) : ∀ a ∈ s2 η t, ‖a‖ < r := by
  intro x hx
  rw [s2, Multiset.mem_add, Multiset.mem_add] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨b, m, rfl⟩ := Multiset.mem_map.1 hx
    rw [norm_pow]; exact h b m
  · exact e2_lt h x hx
  · obtain ⟨b, m, rfl⟩ := Multiset.mem_map.1 hx
    have := e2_lt h b m
    rcases e with rfl | rfl <;> simpa using this
end CyclicBaseChange.RamanujanGL6.TensorSquareSelfDual
end
end
