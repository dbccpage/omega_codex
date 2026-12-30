import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.Lattices.FundamentalDomains.ShortVectorsLatticeDual
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.LatticesOrbitalIntegrals
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Polynomial Topology
open SimpleTraceFormula (cv adj TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel Gam AdelicUnipotentRadicals HasTr IsLocallyConstantCompactSupport₂ cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
def WeightedGeometricSide : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (μ : Measure H) [IsTwoSidedHaarMeasure μ]
  (Γ : Subgroup H) [Countable Γ] (D : Set H), IsFundamentalDomain Γ D μ → ∀ (φ : H → ℂ) (W : H → ℝ), Measurable φ →
  Measurable W → (∀ x, 0 ≤ W x) → (∀ γ ∈ Γ, ∀ x, W (γ * x) = W x) → ∀ (ι : Type) [Fintype ι] (T : ι → Subgroup H)
  [∀ k, LG (T k)] (ν : ∀ k, Measure (T k)) [∀ k, IsTwoSidedHaarMeasure (ν k)] (E : ∀ k, Set (T k)) (δ : ι → H),
  (∀ k, IsClosed (T k : Set H) ∧ IsFundamentalDomain (Γ.subgroupOf (T k)) (E k) (ν k) ∧ δ k ∈ Γ ∧ T k = ElementCentralizer (δ k) ∧
    ∫⁻ x, ‖φ (x⁻¹ * δ k * x)‖ₑ * ∫⁻ t in E k, ENNReal.ofReal (W (t.1 * x)) ∂ν k ∂qm (T k).subtype (ν k) μ < ⊤) →
  (∀ k k', ∀ b ∈ Γ, b⁻¹ * δ k * b = δ k' → k = k') →
  (∀ γ ∈ Γ, ∀ x, φ (x⁻¹ * γ * x) ≠ 0 → ∃ k, ∃ b ∈ Γ, γ = b⁻¹ * δ k * b) →
  ∫ x in D, W x * AutomorphicKernel Γ φ x x ∂μ =
    ∑ k, ∫ x, φ (x⁻¹ * δ k * x) * (∫ t in E k, W (t.1 * x) ∂ν k : ℝ) ∂qm (T k).subtype (ν k) μ
def sg (b : Bool) : ℝ := if b then 1 else -1
def SignProductSymmetricExpansion : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (l : W → ℝ), ∃ (J : Type) (_ : Fintype J) (a : J → ℂ) (n : J → ℕ)
  (r : J → W → ℝ), ∀ (R : Type) [CommRing R] [Algebra ℂ R] (σ : W → Multiplicative ℝ →* R) (x : R),
    ∑ j, a j • (x ^ n j * ∏ w, (σ w (.ofAdd (r j w)) + σ w (.ofAdd (-r j w)))) =
      ∏ ε : W → Bool, (x - ∏ w, σ w (.ofAdd (sg (ε w) * l w / 2)) - ∏ w, σ w (.ofAdd (-(sg (ε w) * l w / 2))))
def SupertraceChainMaps : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (W : Type) [Fintype W]
  [DecidableEq W] (S T T' : (W → Bool) → E →L[ℂ] E) (e : W → E →L[ℂ] E) (c : (W → Bool) → ℂ) (l₀ : ℂ),
  (∀ b, IsSelfAdjoint (S b) ∧ IsCompactOperator (S b) ∧ HasTr (T b) (c b) ∧ T b = T' b * S b ∧ Commute (S b) (T b)) →
  (∀ b w, b w = false → S (Function.update b w true) * e w = e w * S b ∧ T (Function.update b w true) * e w = e w * T b ∧
    star (e w) * T (Function.update b w true) = T b * star (e w) ∧
    ∀ (l : ℂ) x, l ≠ 0 → S b x = l • x → e w x = 0 → x = 0) →
  (∀ w w', w ≠ w' → Commute (e w) (e w') ∧ Commute (e w) (star (e w'))) → l₀ ≠ 0 →
  (∀ (l : ℂ) x, l ≠ 0 → x ≠ 0 → S (fun _ => true) x = l • x → (∀ w, star (e w) x = 0) → l = l₀) →
  ∀ V : Submodule ℂ E, (∀ x, x ∈ V ↔ S (fun _ => true) x = l₀ • x ∧ ∀ w, star (e w) x = 0) →
  FiniteDimensional ℂ V ∧ ∃ h : ∀ x ∈ V, (T fun _ => true).toLinearMap x ∈ V,
    ∑ b : W → Bool, (∏ w, sg (b w) : ℝ) * c b = LinearMap.trace ℂ V ((T fun _ => true).toLinearMap.restrict h)
variable (F : Type) [Field F] [NumberField F]
abbrev AdelicGL2₂ : Type := GA F (Fin 2)
abbrev ΓA : Subgroup (AdelicGL2₂ F) := Gam F 2 (Real.log 2)
variable {F}
abbrev Quat.ΓD (Q : Quat F) : Subgroup (RealCenterTimesFiniteGL2 F) := Q.Gam (Real.log 2)
def Quat.el (Q : Quat F) (d : Q.Dˣ) (k : ℤ) : RealCenterTimesFiniteGL2 F := Q.rat d * aD F (Real.log 2) ^ k
def ht (ξ : Fin 2 → F) (x : AdelicGL2₂ F) : ℝ :=
  (∏ w : RP F, √(∑ j, ((fun i => AutomorphicRepresentationsGL.reE w (ξ i)) ᵥ* (x.1.1 w).val) j ^ 2)) *
    ∏ᶠ v : Pl F, ‖(fun i => algebraMap F (Fv F v) (ξ i)) ᵥ* (cp v x.2).val‖
def cut (T : ℝ) (x : AdelicGL2₂ F) : ℝ := if ∀ ξ ≠ 0, Real.exp (-T) * AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x) ≤ ht ξ x ^ 2 then 1 else 0
def diagonalUnit₄ (a b : Fˣ) : GL (Fin 2) F := ⟨!![a, 0; 0, b], !![↑a⁻¹, 0; 0, ↑b⁻¹], by simp [one_fin_two], by simp [one_fin_two]⟩
def el (γ : GL (Fin 2) F) (k : ℤ) : AdelicGL2₂ F := rationalToAdelicGL₄ F _ γ * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ k
def tn (a : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (g : AdelicGL2₂ F) : ℂ := (∏ w, a w (g.1.1 w)) * f g.2
def quaternionPureTensor (a : RP F → ℝ → ℂ) (f : FiniteAdelicGL2 F → ℂ) (g : RealCenterTimesFiniteGL2 F) : ℂ := (∏ w, a w (g.1.toAdd w)) * f g.2
structure CompatibleHaarMeasures (F : Type) [Field F] [NumberField F] where
  μ : Measure (AdelicGL2₂ F)
  μ' : Measure (RealCenterTimesFiniteGL2 F)
  mw : RP F → Measure RealGL2
  mf : Measure (FiniteAdelicGL2 F)
  κ : RP F → ℝ
  hμ : μ.IsHaarMeasure
  hμ' : μ'.IsHaarMeasure
  hw : ∀ w, (mw w).IsHaarMeasure ∧ 0 < κ w ∧ Pol (mw w) (κ w)
  hf : mf.IsHaarMeasure
  pr : μ.map (fun g => (g.1.1, g.2)) = (Measure.pi mw).prod mf
  pr' : μ'.map (fun g => (g.1.toAdd, g.2)) = (volume : Measure (RP F → ℝ)).prod mf
def ForAllTotallyReal (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], P F
def CompatibleMeasuresExist : Prop := ForAllTotallyReal fun F _ _ => ∀ mf : Measure (FiniteAdelicGL2 F), mf.IsHaarMeasure → ∃ m : CompatibleHaarMeasures F, m.mf = mf
def CutoffBasicProperties : Prop := ForAllTotallyReal fun F _ _ => (∀ T, Measurable (cut (F := F) T) ∧ ∀ γ ∈ ΓA F, ∀ x, cut T (γ * x) = cut T x) ∧
  (∀ x : AdelicGL2₂ F, ∀ᶠ T in atTop, cut T x = 1) ∧
  ∀ (a b : Fˣ) (Ω : Set (AdelicGL2₂ F)), a ≠ b → IsCompact Ω → ∀ᶠ T in atTop, ∀ t ∈ ElementCentralizer (el (diagonalUnit₄ a b) 0), ∀ y ∈ Ω,
    (cut T (t * y) = 1 ↔ ∀ i, Real.exp (-T) * AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (t * y)) ≤ ht (Pi.single i 1) (t * y) ^ 2)
def SplitClassWeight : Prop := ForAllTotallyReal fun F _ _ => ∀ (a b : Fˣ) (k : ℤ) (Ω : Set (AdelicGL2₂ F)) (w₁ w₂ : RP F), a ≠ b → IsCompact Ω → w₁ ≠ w₂ →
  let A := ElementCentralizer (el (diagonalUnit₄ a b) k)
  IsClosed (A : Set (AdelicGL2₂ F)) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ SimpleTraceFormula.IsTwistedConjProperMod A.subtype id (el (diagonalUnit₄ a b) k) ∧
  ∀ ν : Measure A, ν.IsHaarMeasure → (∃ E, IsFundamentalDomain ((ΓA F).subgroupOf A) E ν) ∧
  ∀ E, IsFundamentalDomain ((ΓA F).subgroupOf A) E ν → ∀ᶠ T in atTop, ∃ W₁ W₂ : AdelicGL2₂ F → ℝ, Continuous W₁ ∧ Continuous W₂ ∧
    (∀ t ∈ A, ∀ x, W₁ (t * x) = W₁ x ∧ W₂ (t * x) = W₂ x) ∧ (∀ x h, W₁ (x * jR w₁ h) = W₁ x ∧ W₂ (x * jR w₂ h) = W₂ x) ∧
    ∀ t ∈ A, ∀ y ∈ Ω, 0 ≤ W₁ y + W₂ y ∧
      ∫⁻ s in E, ENNReal.ofReal (cut T (s.1 * (t * y))) ∂ν = ENNReal.ofReal (W₁ y + W₂ y)
def RealSplitClassVanishing : Prop := ForAllTotallyReal fun F _ _ => ∀ (μ : Measure (AdelicGL2₂ F)) (γ : GL (Fin 2) F) (k : ℤ) (ν : Measure (ElementCentralizer (el γ k))) (w : RP F)
  (t : RP F → Bool → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (W : AdelicGL2₂ F → ℝ), μ.IsHaarMeasure → ν.IsHaarMeasure → γ.val.charpoly.Separable →
  ¬ Irreducible (γ.val.charpoly.map (AutomorphicRepresentationsGL.reE w)) → (∀ u, IsPair (t u)) → IsLocallyConstantCompactSupport₂ f → Continuous W →
  (∀ s ∈ ElementCentralizer (el γ k), ∀ x, W (s * x) = W x) → (∀ x h, W (x * jR w h) = W x) →
  ∫ x, tn (fun u => t u true - t u false) f (x⁻¹ * el γ k * x) * W x ∂qm (ElementCentralizer (el γ k)).subtype ν μ = 0
def SameCharpoly (Q : Quat F) (γ : GL (Fin 2) F) (d : Q.Dˣ) : Prop := (Q.ι d).charpoly = γ.val.charpoly.map (algebraMap F (FiniteAdeles₄ F))
def mt (κ : ℝ) (t : Bool → RealGL2 → ℂ) (s : ℝ) : ℂ := κ / (2 * Real.pi) * mass (t false) s
def ConjugacyClassMatching : Prop := ForAllTotallyReal fun F _ _ => ∀ Q : Quat F,
  (∀ γ : GL (Fin 2) F, (∀ w : RP F, Irreducible (γ.val.charpoly.map (AutomorphicRepresentationsGL.reE w))) → ∃ d, SameCharpoly Q γ d) ∧
  (∀ d : Q.Dˣ, ∃ γ, SameCharpoly Q γ d ∧ (γ.val.charpoly.Separable → ∀ w : RP F, Irreducible (γ.val.charpoly.map (AutomorphicRepresentationsGL.reE w)))) ∧
  (∀ γ d d', SameCharpoly Q γ d → SameCharpoly Q γ d' → IsConj d d') ∧
  (∀ γ d, SameCharpoly Q γ d → ∀ w, Quaternion.normSq (Q.φ w d) = AutomorphicRepresentationsGL.reE w γ.val.det) ∧
  ∀ γ d, SameCharpoly Q γ d → γ.val.charpoly.Separable → ∃ y : FiniteAdelicGL2 F, Q.u d = y * (rationalToAdelicGL₄ F _ γ).2 * y⁻¹ ∧
    ∀ g : FiniteAdelicGL2 F, Commute g (rationalToAdelicGL₄ F _ γ).2 →
      (y * g * y⁻¹ ∈ Q.Γ ↔ ∃ b : GL (Fin 2) F, g = (rationalToAdelicGL₄ F _ b).2)
def EllipticClassMatching : Prop := ForAllTotallyReal fun F _ _ => ∀ (Q : Quat F) (m : CompatibleHaarMeasures F) (γ : GL (Fin 2) F) (d : Q.Dˣ) (k : ℤ)
  (ν : Measure (ElementCentralizer (el γ k))) (E : Set (ElementCentralizer (el γ k))) (ν' : Measure (ElementCentralizer (Q.el d k))) (E' : Set (ElementCentralizer (Q.el d k)))
  (t : RP F → Bool → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ), SameCharpoly Q γ d → (∀ w : RP F, Irreducible (γ.val.charpoly.map (AutomorphicRepresentationsGL.reE w))) →
  ν.IsHaarMeasure → ν'.IsHaarMeasure → IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer (el γ k))) E ν →
  IsFundamentalDomain (Q.ΓD.subgroupOf (ElementCentralizer (Q.el d k))) E' ν' → (∀ u, IsPair (t u)) → IsLocallyConstantCompactSupport₂ f →
  ν.real E * TwistedOrbitalIntegral₂ (ElementCentralizer _).subtype ν m.μ id (el γ k) (tn (fun u => t u true - t u false) f) =
    (-1) ^ Fintype.card (RP F) * ν'.real E' *
      TwistedOrbitalIntegral₂ (ElementCentralizer _).subtype ν' m.μ' id (Q.el d k) (quaternionPureTensor (fun u => mt (m.κ u) (t u)) f)
def Reg (f : FiniteAdelicGL2 F → ℂ) : Prop := ∃ u, ∀ g, f g ≠ 0 → (cp u g).val.charpoly.Separable
def GeometricSidesEqual : Prop := ForAllTotallyReal fun F _ _ => 1 < Module.finrank ℚ F → ∀ (Q : Quat F) (m : CompatibleHaarMeasures F) D D' (J : Type) [Fintype J]
  (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ), IsFundamentalDomain (ΓA F) D m.μ → IsFundamentalDomain Q.ΓD D' m.μ' →
  (∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ Reg (f j)) →
  (∃ C, ∀ x, ‖AutomorphicKernel (ΓA F) (∑ j, tn (fun w => t j w true - t j w false) (f j)) x x‖ ≤ C) →
  ∫ x in D, AutomorphicKernel (ΓA F) (∑ j, tn (fun w => t j w true - t j w false) (f j)) x x ∂m.μ =
    (-1) ^ Fintype.card (RP F) * ∫ x in D', AutomorphicKernel Q.ΓD (∑ j, quaternionPureTensor (fun w => mt (m.κ w) (t j w)) (f j)) x x ∂m.μ'
end QuaternionJacquetLanglands
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace NaturalCharacterExpressions
variable {W : Type} [Fintype W] [DecidableEq W]
abbrev NaturalExpression (W : Type) : Type 1 := ∀ (R : Type) [CommRing R] [Algebra ℂ R], (W → Multiplicative ℝ →* R) → R → R
def fl (η : W → Bool) (R : Type) [CommRing R] (σ : W → Multiplicative ℝ →* R) : W → Multiplicative ℝ →* R :=
  fun w => if η w then σ w else (σ w).comp invMonoidHom
def Rep (e : NaturalExpression W) : Prop := ∃ (J : Type) (_ : Fintype J) (a : J → ℂ) (n : J → ℕ) (r : J → W → ℝ),
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (σ : W → Multiplicative ℝ →* R) (x : R),
    ∑ j, a j • (x ^ n j * ∏ w, σ w (.ofAdd (r j w))) = e R σ x

theorem rep_const (c : ℂ) (n : ℕ) (r : W → ℝ) :
    Rep (W := W) fun R _ _ σ x => c • (x ^ n * ∏ w, σ w (.ofAdd (r w))) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => n, fun _ => r, fun R _ _ σ x => by simp⟩

theorem rep_add {e e' : NaturalExpression W} (h : Rep e) (h' : Rep e') : Rep (W := W) fun R _ _ σ x => e R σ x + e' R σ x := by
  obtain ⟨J, _, a, n, r, H⟩ := h
  obtain ⟨J', _, a', n', r', H'⟩ := h'
  refine ⟨J ⊕ J', inferInstance, Sum.elim a a', Sum.elim n n', Sum.elim r r', fun R _ _ σ x => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [H, H']

theorem rep_mul {e e' : NaturalExpression W} (h : Rep e) (h' : Rep e') : Rep (W := W) fun R _ _ σ x => e R σ x * e' R σ x := by
  obtain ⟨J, _, a, n, r, H⟩ := h
  obtain ⟨J', _, a', n', r', H'⟩ := h'
  refine ⟨J × J', inferInstance, fun p => a p.1 * a' p.2, fun p => n p.1 + n' p.2, fun p w => r p.1 w + r' p.2 w,
    fun R _ _ σ x => ?_⟩
  show _ = e R σ x * e' R σ x
  rw [← H, ← H', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [ofAdd_add, map_mul, Finset.prod_mul_distrib, pow_add]
  rw [smul_mul_smul_comm]
  congr 1
  ring

theorem rep_prod {ι : Type} (s : Finset ι) (e : ι → NaturalExpression W) (h : ∀ i, Rep (e i)) :
    Rep (W := W) fun R _ _ σ x => ∏ i ∈ s, e i R σ x := by
  induction s using Finset.induction_on with
  | empty => simpa using rep_const (W := W) 1 0 (fun _ => 0)
  | insert i s hi ih =>
    have := rep_mul (h i) ih
    simpa only [Finset.prod_insert hi] using this

theorem sym_of_rep (e : NaturalExpression W) (h : Rep e)
    (hinv : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (σ : W → Multiplicative ℝ →* R) (x : R) (η : W → Bool),
      e R (fl η R σ) x = e R σ x) :
    ∃ (J : Type) (_ : Fintype J) (a : J → ℂ) (n : J → ℕ) (r : J → W → ℝ),
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] (σ : W → Multiplicative ℝ →* R) (x : R),
        ∑ j, a j • (x ^ n j * ∏ w, (σ w (.ofAdd (r j w)) + σ w (.ofAdd (-r j w)))) = e R σ x := by
  obtain ⟨J, _, a, n, r, H⟩ := h
  refine ⟨J, inferInstance, fun j => a j / (Fintype.card (W → Bool) : ℂ), n, r, fun R _ _ σ x => ?_⟩
  have hc : (Fintype.card (W → Bool) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ r : W → ℝ, ∏ w, (σ w (.ofAdd (r w)) + σ w (.ofAdd (-r w))) =
      ∑ η : W → Bool, ∏ w, fl η R σ w (.ofAdd (r w)) := by
    intro r
    have := Finset.prod_univ_sum (fun _ : W => (Finset.univ : Finset Bool))
      (fun w b => if b then σ w (.ofAdd (r w)) else σ w (.ofAdd (-r w)))
    rw [Fintype.piFinset_univ] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
    rw [this]
    refine Finset.sum_congr rfl fun η _ => Finset.prod_congr rfl fun w _ => ?_
    by_cases hη : η w <;> simp [fl, hη]
  have tot : ∑ η : W → Bool, e R (fl η R σ) x = (Fintype.card (W → Bool) : ℂ) • e R σ x := by
    simp only [hinv, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have h2 : ∑ j, a j • (x ^ n j * ∏ w, (σ w (.ofAdd (r j w)) + σ w (.ofAdd (-r j w)))) =
      (Fintype.card (W → Bool) : ℂ) • e R σ x := by
    rw [← tot]
    simp only [← H, key, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
  simp only [div_eq_inv_mul, mul_smul]
  rw [← Finset.smul_sum, h2, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem sg_not_eq_neg (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

theorem signProductSymmetricExpansion_holds : SignProductSymmetricExpansion := by
  intro W _ _ l
  let e : NaturalExpression W := fun R _ _ σ x => ∏ ε : W → Bool,
    (x - ∏ w, σ w (.ofAdd (sg (ε w) * l w / 2)) - ∏ w, σ w (.ofAdd (-(sg (ε w) * l w / 2))))
  have hx : Rep (W := W) fun R _ _ σ x => x := by
    simpa using rep_const (W := W) 1 1 (fun _ => 0)
  have hr : ∀ (c : ℂ) (r : W → ℝ), Rep (W := W) fun R _ _ σ x => c • ∏ w, σ w (.ofAdd (r w)) := fun c r => by
    simpa using rep_const (W := W) c 0 r
  have hrep : Rep e := by
    refine rep_prod _ _ fun ε => ?_
    have := rep_add (rep_add hx (hr (-1) fun w => sg (ε w) * l w / 2)) (hr (-1) fun w => -(sg (ε w) * l w / 2))
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using this
  refine sym_of_rep e hrep fun R _ _ σ x η => ?_
  let f : (W → Bool) → (W → Bool) := fun ε w => if η w then ε w else !ε w
  have hf : Function.Involutive f := fun ε => by
    funext w
    by_cases h : η w <;> simp [f, h]
  refine Fintype.prod_equiv hf.toPerm _ _ fun ε => ?_
  have h1 : ∀ w, fl η R σ w (.ofAdd (sg (ε w) * l w / 2)) = σ w (.ofAdd (sg (f ε w) * l w / 2)) := fun w => by
    by_cases h : η w
    · simp [fl, f, h]
    · simp only [fl, f, h, Bool.false_eq_true, if_false, sg_not_eq_neg, MonoidHom.comp_apply, invMonoidHom_apply, ← ofAdd_neg]
      congr 2
      ring
  have h2 : ∀ w, fl η R σ w (.ofAdd (-(sg (ε w) * l w / 2))) = σ w (.ofAdd (-(sg (f ε w) * l w / 2))) := fun w => by
    by_cases h : η w
    · simp [fl, f, h]
    · simp only [fl, f, h, Bool.false_eq_true, if_false, sg_not_eq_neg, MonoidHom.comp_apply, invMonoidHom_apply, ← ofAdd_neg]
      congr 2
      ring
  simp only [h1, h2, Function.Involutive.coe_toPerm]
end NaturalCharacterExpressions
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Matrix NumberField
open SimpleTraceFormula (LG)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace NaturalCharacterExpressions
section gen
variable {A B H C : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [IsTopologicalGroup A]
  [SecondCountableTopology A] [Group B] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [IsTopologicalGroup B]
  [SecondCountableTopology B] [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H]
  [MeasurableSpace C]

theorem ex_map (e : A × B ≃* H) (he : Continuous e) (he' : Continuous e.symm) (ma : Measure A) (mb : Measure B)
    [ma.IsHaarMeasure] [mb.IsHaarMeasure] [SFinite ma] [SFinite mb] (t : A → C) (ht : Measurable t) (mc : Measure C)
    (hc : ma.map t = mc) [SFinite mc] :
    ∃ μ : Measure H, μ.IsHaarMeasure ∧ μ.map (fun g => (t (e.symm g).1, (e.symm g).2)) = mc.prod mb := by
  have hs : Measurable e.symm := he'.measurable
  refine ⟨(ma.prod mb).map e, e.isHaarMeasure_map _ he he', ?_⟩
  have hm : Measurable fun g => (t (e.symm g).1, (e.symm g).2) :=
    (ht.comp (measurable_fst.comp hs)).prodMk (measurable_snd.comp hs)
  rw [Measure.map_map hm he.measurable]
  have h1 : (fun g => (t (e.symm g).1, (e.symm g).2)) ∘ e = Prod.map t id := by
    funext p
    show (t (e.symm (e p)).1, (e.symm (e p)).2) = (t p.1, p.2)
    rw [e.symm_apply_apply]
  rw [h1, ← Measure.map_prod_map ma mb ht measurable_id, hc, Measure.map_id]

theorem haar_mult {E : Type} [AddGroup E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [IsTopologicalAddGroup E] [MeasurableSpace (Multiplicative E)] [BorelSpace (Multiplicative E)]
    (m : Measure E) [m.IsAddHaarMeasure] : (m.map Multiplicative.ofAdd).IsHaarMeasure := by
  let h : E ≃ₜ Multiplicative E := ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  have hm : Measurable (Multiplicative.ofAdd : E → Multiplicative E) := h.continuous.measurable
  have hd : Measurable (Multiplicative.toAdd : Multiplicative E → E) := h.symm.continuous.measurable
  refine { toIsFiniteMeasureOnCompacts := ⟨fun K hK => ?_⟩, toIsMulLeftInvariant := ⟨fun g => ?_⟩,
           toIsOpenPosMeasure := h.continuous.isOpenPosMeasure_map h.surjective }
  · show (m.map h.toMeasurableEquiv) K < ⊤
    rw [h.toMeasurableEquiv.map_apply]
    exact (h.isCompact_preimage.2 hK).measure_lt_top
  · have h1 : (fun x => g * x) ∘ (Multiplicative.ofAdd : E → Multiplicative E) =
        Multiplicative.ofAdd ∘ fun x => Multiplicative.toAdd g + x := by
      funext x
      rfl
    have hg : Measurable fun x : Multiplicative E => g * x := (continuous_mul_left g).measurable
    rw [Measure.map_map hg hm, h1,
      ← Measure.map_map hm (measurable_const_add _), map_add_left_eq_self]
end gen
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem complexPlaces_isEmpty : IsEmpty (CP F) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩

def eA : (RP F → RealGL2) × FiniteAdelicGL2 F ≃* AdelicGL2₂ F where
  toFun p := ((p.1, 1), p.2)
  invFun g := (g.1.1, g.2)
  left_inv _ := rfl
  right_inv g := Prod.ext (Prod.ext rfl (funext fun w => (complexPlaces_isEmpty.false w).elim)) rfl
  map_mul' p q := Prod.ext (Prod.ext rfl (funext fun w => (complexPlaces_isEmpty.false w).elim)) rfl

theorem continuous_auxiliary_adelic_map : Continuous (eA (F := F)) :=
  show Continuous fun p : (RP F → RealGL2) × FiniteAdelicGL2 F => (((p.1, 1), p.2) : AdelicGL2₂ F) from
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd

theorem continuous_eA_symm : Continuous (eA (F := F)).symm :=
  show Continuous fun g : AdelicGL2₂ F => ((g.1.1, g.2) : (RP F → RealGL2) × FiniteAdelicGL2 F) from
    (continuous_fst.comp continuous_fst).prodMk continuous_snd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem compatibleMeasuresExist_of_polarIntegration (hS : RealGL2BasicProperties) (hP : PolarIntegration) (hT : SimpleTraceFormula.AdelicGroupProperties) : CompatibleMeasuresExist := by
  intro F _ _ _ mf hmf
  haveI : LG RealGL2 := hS.1
  haveI : LG (FiniteAdelicGL2 F) := (hT F 2).lgF
  haveI : LG (AdelicGL2₂ F) := (hT F 2).lgA
  have hsf : SigmaFinite mf := Measure.IsHaarMeasure.sigmaFinite mf
  obtain ⟨m0, hm0⟩ : ∃ m0 : Measure RealGL2, m0.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨κ, hκ, polarization_condition⟩ := hP m0 hm0
  obtain ⟨μ, hμ, hpr⟩ := ex_map (eA (F := F)) continuous_auxiliary_adelic_map continuous_eA_symm (Measure.pi fun _ : RP F => m0) mf id measurable_id
    (Measure.pi fun _ : RP F => m0) Measure.map_id
  letI mM : MeasurableSpace (Multiplicative (RP F → ℝ)) := borel _
  haveI : BorelSpace (Multiplicative (RP F → ℝ)) := ⟨rfl⟩
  haveI : SecondCountableTopology (Multiplicative (RP F → ℝ)) := inferInstanceAs (SecondCountableTopology (RP F → ℝ))
  haveI : BorelSpace (RealCenterTimesFiniteGL2 F) := ⟨rfl⟩
  let h : (RP F → ℝ) ≃ₜ Multiplicative (RP F → ℝ) := ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  have hto : Measurable (Multiplicative.toAdd : Multiplicative (RP F → ℝ) → (RP F → ℝ)) := h.symm.continuous.measurable
  have hof : Measurable (Multiplicative.ofAdd : (RP F → ℝ) → Multiplicative (RP F → ℝ)) := h.continuous.measurable
  haveI hν := haar_mult (volume : Measure (RP F → ℝ))
  have hc : ((volume : Measure (RP F → ℝ)).map Multiplicative.ofAdd).map Multiplicative.toAdd = volume := by
    rw [Measure.map_map hto hof]
    exact Measure.map_id
  obtain ⟨μ', hμ', hpr'⟩ := ex_map (H := RealCenterTimesFiniteGL2 F) (MulEquiv.refl _) continuous_id continuous_id
    ((volume : Measure (RP F → ℝ)).map Multiplicative.ofAdd) mf Multiplicative.toAdd hto volume hc
  exact ⟨⟨μ, μ', fun _ => m0, mf, fun _ => κ, hμ, hμ', fun _ => ⟨hm0, hκ, polarization_condition⟩, hmf, hpr, hpr'⟩, rfl⟩
end NaturalCharacterExpressions
end QuaternionJacquetLanglands
end
end
section
open scoped Classical InnerProductSpace Topology
open Filter
open SimpleTraceFormula (HasTr finiteRankTrace₃ TraceCalculus)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.FiniteTraceCalculus
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def tr (T : E →L[ℂ] E) (U : Submodule ℂ E) : ℂ :=
  if h : ∀ x ∈ U, T.toLinearMap x ∈ U then LinearMap.trace ℂ U (T.toLinearMap.restrict h) else 0
theorem tr_eq {T : E →L[ℂ] E} {U : Submodule ℂ E} (h : ∀ x ∈ U, T.toLinearMap x ∈ U) :
    tr T U = LinearMap.trace ℂ U (T.toLinearMap.restrict h) := dif_pos h
theorem tr_bot (T : E →L[ℂ] E) : tr T ⊥ = 0 := by
  unfold tr; split_ifs with h
  · rw [Subsingleton.elim (T.toLinearMap.restrict h) 0, map_zero]
  · rfl
theorem finiteRankTrace_eq_trace_restrict (A : Module.End ℂ E) (U : Submodule ℂ E) [FiniteDimensional ℂ U] (h : ∀ x, A x ∈ U) :
    finiteRankTrace₃ A = LinearMap.trace ℂ U (A.restrict fun x _ => h x) := by
  have le : LinearMap.range A ≤ U := by rintro _ ⟨x, rfl⟩; exact h x
  have := Submodule.finiteDimensional_of_le le
  exact LinearMap.trace_comp_comm' (Submodule.inclusion le) (A.rangeRestrict ∘ₗ U.subtype)
theorem step {A B D : Submodule ℂ E} [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] {e T₁ T₂ : E →L[ℂ] E}
    (hD : ∀ x, x ∈ D ↔ x ∈ B ∧ star e x = 0) (hA : ∀ x ∈ A, e x ∈ B) (hB : ∀ x ∈ B, star e x ∈ A)
    (hi : ∀ x ∈ A, e x = 0 → x = 0) (h₁ : ∀ x ∈ A, T₁.toLinearMap x ∈ A) (h₂ : ∀ x ∈ B, T₂.toLinearMap x ∈ B)
    (h₃ : ∀ x ∈ D, T₂.toLinearMap x ∈ D) (h : T₂ * e = e * T₁) : tr T₂ B = tr T₁ A + tr T₂ D := by
  have le : D ≤ B := fun x hx => ((hD x).1 hx).1
  have := Submodule.finiteDimensional_of_le le
  have ad : ∀ x y, ⟪e x, y⟫_ℂ = ⟪x, star e y⟫_ℂ := fun x y =>
    (ContinuousLinearMap.adjoint_inner_right e x y).symm
  let f : (A × D) →ₗ[ℂ] B := (e.toLinearMap.restrict hA).coprod (Submodule.inclusion le)
  have fv : ∀ p, (f p : E) = e p.1 + p.2 := fun p => rfl
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, d⟩ h0
    have h1 : e a + d = 0 := congrArg Subtype.val h0
    have h2 : e a = 0 := by
      have : ⟪e a, e a + d⟫_ℂ = 0 := by rw [h1, inner_zero_right]
      rw [inner_add_right, ad _ d.1, ((hD d).1 d.2).2, inner_zero_right, add_zero] at this
      exact inner_self_eq_zero.1 this
    rw [h2, zero_add] at h1
    exact Prod.ext (Subtype.ext (hi a a.2 h2)) (Subtype.ext h1)
  have sur : Function.Surjective f := by
    intro b
    let C := A.map e.toLinearMap
    obtain ⟨a, ha, hb⟩ : C.starProjection b ∈ C := Submodule.starProjection_apply_mem C b
    have hb' : e a = C.starProjection b := hb
    have m : b.1 - e a ∈ B := B.sub_mem b.2 (hA a ha)
    refine ⟨(⟨a, ha⟩, ⟨b - e a, (hD _).2 ⟨m, ?_⟩⟩), Subtype.ext (by rw [fv]; simp)⟩
    have := Submodule.starProjection_inner_eq_zero (K := C) b.1 (e (star e (b.1 - e a))) ⟨_, hB _ m, rfl⟩
    rw [← hb', inner_eq_zero_symm, ad] at this
    exact inner_self_eq_zero.1 this
  rw [tr_eq h₁, tr_eq h₂, tr_eq h₃, ← LinearMap.trace_prodMap',
    ← LinearMap.trace_conj' _ (LinearEquiv.ofBijective f ⟨inj, sur⟩)]
  congr 1
  refine LinearMap.ext fun b => ?_
  obtain ⟨p, rfl⟩ := (LinearEquiv.ofBijective f ⟨inj, sur⟩).surjective b
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  change T₂ (e p.1 + p.2) = e (T₁ p.1) + T₂ p.2
  rw [map_add]; congr 1
  exact congrArg (fun X : E →L[ℂ] E => X p.1) h
theorem sm {u w : ℕ → E} (hu : Summable fun i => ‖u i‖ ^ 2) (hw : Summable fun i => ‖w i‖ ^ 2) :
    Summable fun i => ‖w i‖ * ‖u i‖ :=
  (hw.add hu).of_nonneg_of_le (fun i => by positivity) fun i => by
    nlinarith [sq_nonneg (‖w i‖ - ‖u i‖), norm_nonneg (w i), norm_nonneg (u i)]
theorem bd (U : Submodule ℂ E) [U.HasOrthogonalProjection] (x y : E) : ‖⟪U.starProjection x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (U.norm_starProjection_apply_le x) (norm_nonneg _))
theorem hasTr_proj {T : E →L[ℂ] E} {u w : ℕ → E} (hu : Summable fun i => ‖u i‖ ^ 2)
    (hw : Summable fun i => ‖w i‖ ^ 2) (h : ∀ v, HasSum (fun i => ⟪w i, v⟫_ℂ • u i) (T v)) (U : Submodule ℂ E)
    [U.HasOrthogonalProjection] : HasTr (T * U.starProjection) (∑' i, ⟪U.starProjection (w i), u i⟫_ℂ) := by
  refine ⟨u, fun i => U.starProjection (w i), hu, hw.of_nonneg_of_le (fun i => by positivity) fun i => ?_, fun v => ?_,
    (Summable.of_norm_bounded (sm hu hw) fun i => bd U _ _).hasSum⟩
  · gcongr; exact U.norm_starProjection_apply_le _
  · simp only [U.inner_starProjection_left_eq_right]; exact h _
theorem hasTr_tr (N : TraceCalculus) {T : E →L[ℂ] E} (U : Submodule ℂ E) [FiniteDimensional ℂ U]
    (h : ∀ x ∈ U, T.toLinearMap x ∈ U) : HasTr (T * U.starProjection) (tr T U) := by
  have m : ∀ x, (T * U.starProjection).toLinearMap x ∈ U := fun x => h _ (U.starProjection_apply_mem x)
  have le : LinearMap.range (T * U.starProjection).toLinearMap ≤ U := by rintro _ ⟨x, rfl⟩; exact m x
  have := (N E).2.2.2.2.1 _ (Submodule.finiteDimensional_of_le le)
  rw [finiteRankTrace_eq_trace_restrict _ U m] at this
  rw [tr_eq h]; convert this using 2
  ext x
  change T x = T (U.starProjection x)
  rw [Submodule.starProjection_eq_self_iff.2 x.2]
theorem hasTr_sum (N : TraceCalculus) {ι : Type} (X : ι → E →L[ℂ] E) (c : ι → ℂ) (h : ∀ i, HasTr (X i) (c i)) (L : Finset ι) :
    HasTr (∑ i ∈ L, X i) (∑ i ∈ L, c i) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp [hasSum_zero], by simp [hasSum_zero]⟩
  | insert i L hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa using (N E).2.1 _ _ _ _ 1 (h i) ih
theorem hasSum_tr (N : TraceCalculus) {ι : Type} (A : ι → Submodule ℂ E) [∀ i, FiniteDimensional ℂ (A i)]
    (ho : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ⟪x, y⟫_ℂ = 0) {T : E →L[ℂ] E} {c : ℂ} (hT : HasTr T c)
    (h : ∀ i, ∀ x ∈ A i, T.toLinearMap x ∈ A i) (h0 : ∀ y, (∀ i, ∀ x ∈ A i, ⟪x, y⟫_ℂ = 0) → T y = 0) :
    HasSum (fun i => tr T (A i)) c := by
  let U : Finset ι → Submodule ℂ E := fun L => ⨆ i ∈ L, A i
  have fd : ∀ L, FiniteDimensional ℂ (U L) := fun L => by
    have : FiniteDimensional ℂ (L.sup A : Submodule ℂ E) := inferInstance
    rwa [Finset.sup_eq_iSup] at this
  have mono : Monotone U := fun L L' hL => biSup_mono hL
  have hU : ∀ L, (U L).starProjection = ∑ i ∈ L, (A i).starProjection := fun L => by
    ext v
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
    · rw [_root_.sum_apply]
      exact Submodule.sum_mem _ fun i hi => (le_iSup₂_of_le (f := fun i (_ : i ∈ L) => A i) i hi le_rfl)
        ((A i).starProjection_apply_mem v)
    · have : U L ≤ (ℂ ∙ (v - (∑ i ∈ L, (A i).starProjection) v))ᗮ := iSup₂_le fun j hj y hy => by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, _root_.sum_apply, inner_sub_left, sum_inner,
          Finset.sum_eq_single_of_mem j hj fun i _ hi => ho i j hi _ ((A i).starProjection_apply_mem v) y hy,
          ← inner_sub_left]
        exact Submodule.starProjection_inner_eq_zero v y hy
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this hy)
  obtain ⟨u, w, hu, hw, hs, hc⟩ := id hT
  let C := (⨆ L, U L).topologicalClosure
  have hC : T * C.starProjection = T := by
    ext v
    have : T (v - C.starProjection v) = 0 := h0 _ fun i x hx => by
      rw [inner_eq_zero_symm]
      refine Submodule.starProjection_inner_eq_zero v x (Submodule.le_topologicalClosure _ ?_)
      exact le_iSup U {i} (by simpa [U] using hx)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have e1 : c = ∑' i, ⟪C.starProjection (w i), u i⟫_ℂ := (N E).1 T _ _ hT (hC ▸ hasTr_proj hu hw hs C)
  have e2 : ∀ L, ∑ i ∈ L, tr T (A i) = ∑' i, ⟪(U L).starProjection (w i), u i⟫_ℂ := fun L => by
    refine (N E).1 _ _ _ ?_ (hasTr_proj hu hw hs (U L))
    rw [hU, Finset.mul_sum]
    exact hasTr_sum N _ _ (fun i => hasTr_tr N _ (h i)) L
  rw [e1]
  unfold HasSum
  simp only [e2, SummationFilter.unconditional_filter]
  exact tendsto_tsum_of_dominated_convergence (sm hu hw)
    (fun k => (Submodule.starProjection_tendsto_closure_iSup U mono (w k)).inner tendsto_const_nhds)
    (Eventually.of_forall fun L k => bd _ _ _)
end QuaternionJacquetLanglands.FiniteTraceCalculus
end
end
section
open scoped Classical InnerProductSpace Topology
open Filter Function
open SimpleTraceFormula (HasTr finiteRankTrace₃ TraceCalculus)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.FiniteTraceCalculus
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {W : Type} [Fintype W] [DecidableEq W]
def sp (S : E →L[ℂ] E) (e : W → E →L[ℂ] E) (l : ℂ) (J : Finset W) : Submodule ℂ E :=
  Module.End.eigenspace S.toLinearMap l ⊓ ⨅ w ∈ J, LinearMap.ker (star (e w)).toLinearMap
theorem mem_jointEigenspace_iff₂ {S : E →L[ℂ] E} {e : W → E →L[ℂ] E} {l : ℂ} {J : Finset W} {x : E} :
    x ∈ sp S e l J ↔ S x = l • x ∧ ∀ w ∈ J, star (e w) x = 0 := by
  simp [sp, Submodule.mem_iInf]
theorem finiteDimensional_jointEigenspace_of_compact {S : E →L[ℂ] E} (h : IsCompactOperator S) (e : W → E →L[ℂ] E) {l : ℂ} (hl : l ≠ 0) (J : Finset W) :
    FiniteDimensional ℂ (sp S e l J) :=
  have := ContinuousLinearMap.finite_dimensional_eigenspace h l hl
  Submodule.finiteDimensional_of_le inf_le_left
theorem ap {X Y Z U : E →L[ℂ] E} (h : X * Y = Z * U) (x : E) : X (Y x) = Z (U x) :=
  congrArg (fun A : E →L[ℂ] E => A x) h
def sn (b : W → Bool) : ℂ := (∏ w, sg (b w) : ℝ)
theorem sn_update_false (b : W → Bool) (w : W) : sn (update b w false) = -sn (update b w true) := by
  have : ∀ x, ∏ u, sg (update b w x u) = sg x * ∏ u ∈ Finset.univ.erase w, sg (b u) := fun x => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), update_self]
    congr 1
    exact Finset.prod_congr rfl fun u hu => by rw [update_of_ne (Finset.ne_of_mem_erase hu)]
  simp only [sn, this]; simp [sg]
theorem pair (f g : (W → Bool) → ℂ) (w : W) (h : ∀ b, f (update b w true) + f (update b w false) =
    g (update b w true) + g (update b w false)) : ∑ b, f b = ∑ b, g b := by
  have iv : Involutive fun b : W → Bool => update b w (!b w) := fun b => by simp
  have k : ∀ f : (W → Bool) → ℂ, ∑ b, (f (update b w true) + f (update b w false)) = 2 * ∑ b, f b := fun f => by
    rw [two_mul]
    conv_rhs => rhs; rw [← Equiv.sum_comp iv.toPerm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [iv.coe_toPerm]
    cases hb : b w
    · have : update b w false = b := by rw [← hb, update_eq_self]
      simp [this, hb, add_comm]
    · have : update b w true = b := by rw [← hb, update_eq_self]
      simp [this, hb]
  have := k f
  simp only [h, k g] at this
  exact (mul_left_cancel₀ two_ne_zero this).symm
section
variable {S T : (W → Bool) → E →L[ℂ] E} {e : W → E →L[ℂ] E}
  (h1 : ∀ b, IsSelfAdjoint (S b) ∧ IsCompactOperator (S b) ∧ Commute (S b) (T b))
  (h2 : ∀ b w, b w = false → S (update b w true) * e w = e w * S b ∧ T (update b w true) * e w = e w * T b ∧
    star (e w) * T (update b w true) = T b * star (e w) ∧ ∀ (l : ℂ) x, l ≠ 0 → S b x = l • x → e w x = 0 → x = 0)
  (h3 : ∀ w w', w ≠ w' → Commute (e w) (e w') ∧ Commute (e w) (star (e w')))
include h1 h2
theorem stab (l : ℂ) {J : Finset W} {b : W → Bool} (hb : ∀ w ∈ J, b w = true) :
    ∀ x ∈ sp (S b) e l J, (T b).toLinearMap x ∈ sp (S b) e l J := fun x hx => by
  rw [mem_jointEigenspace_iff₂] at hx ⊢
  refine ⟨?_, fun w hw => ?_⟩
  · change S b (T b x) = l • T b x
    rw [ap (h1 b).2.2.eq, hx.1, map_smul]
  · have := (h2 (update b w false) w (update_self ..)).2.2.1
    rw [update_idem, ← hb w hw, update_eq_self] at this
    change star (e w) (T b x) = 0
    rw [ap this, hx.2 w hw, map_zero]
include h3
theorem one {l : ℂ} (hl : l ≠ 0) {J : Finset W} {b : W → Bool} (hb : ∀ w ∈ J, b w = true) {w : W} (hw : b w = false) :
    tr (T (update b w true)) (sp (S (update b w true)) e l J) =
      tr (T b) (sp (S b) e l J) + tr (T (update b w true)) (sp (S (update b w true)) e l (insert w J)) := by
  have ne : ∀ u ∈ J, w ≠ u := fun u hu h => by rw [h, hb u hu] at hw; cases hw
  have hb' : ∀ u ∈ insert w J, update b w true u = true := fun u hu => by
    by_cases h : u = w
    · rw [h, update_self]
    · rw [update_of_ne h]; exact hb u ((Finset.mem_insert.1 hu).resolve_left h)
  obtain ⟨k1, k2, -, k4⟩ := h2 b w hw
  have := finiteDimensional_jointEigenspace_of_compact (h1 b).2.1 e hl J
  have := finiteDimensional_jointEigenspace_of_compact (h1 (update b w true)).2.1 e hl J
  refine step (e := e w) (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => k4 l x hl (mem_jointEigenspace_iff₂.1 hx).1)
    (stab h1 h2 l hb) (stab h1 h2 l fun u hu => hb' u (Finset.mem_insert_of_mem hu)) (stab h1 h2 l hb') k2
  · simp only [mem_jointEigenspace_iff₂, Finset.forall_mem_insert]; tauto
  · rw [mem_jointEigenspace_iff₂] at hx ⊢
    exact ⟨by rw [ap k1, hx.1, map_smul], fun u hu => by rw [← ap (h3 w u (ne u hu)).2.eq, hx.2 u hu, map_zero]⟩
  · rw [mem_jointEigenspace_iff₂] at hx ⊢
    have k5 := congrArg star k1
    rw [star_mul, star_mul, (h1 _).1.star_eq, (h1 _).1.star_eq] at k5
    exact ⟨by rw [← ap k5, hx.1, map_smul], fun u hu => by
      rw [← ap (h3 w u (ne u hu)).1.star_star.eq, hx.2 u hu, map_zero]⟩
theorem ind {l : ℂ} (hl : l ≠ 0) (J : Finset W) : ∑ b, sn b * tr (T b) (sp (S b) e l ∅) =
    ∑ b, if ∀ w ∈ J, b w = true then sn b * tr (T b) (sp (S b) e l J) else 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert w J hw ih =>
    rw [ih]
    refine pair _ _ w fun b => ?_
    have k : ∀ x, (∀ u ∈ J, update b w x u = true) ↔ ∀ u ∈ J, b u = true := fun x =>
      forall₂_congr fun u hu => by rw [update_of_ne (by rintro rfl; exact hw hu)]
    simp only [Finset.forall_mem_insert, k, update_self]
    by_cases hb : ∀ u ∈ J, b u = true
    · have := one h1 h2 h3 hl ((k false).2 hb) (w := w) (update_self ..)
      rw [update_idem] at this
      rw [if_pos hb, if_pos hb, if_pos ⟨trivial, hb⟩, if_neg (by simp), this, sn_update_false]; ring
    · simp [hb]
theorem fin {l : ℂ} (hl : l ≠ 0) : ∑ b, sn b * tr (T b) (sp (S b) e l ∅) =
    tr (T fun _ => true) (sp (S fun _ => true) e l Finset.univ) := by
  rw [ind h1 h2 h3 hl Finset.univ, Finset.sum_eq_single fun _ => true]
  · simp [sn, sg]
  · exact fun b _ hb => if_neg fun h => hb (funext fun w => h w (Finset.mem_univ w))
  · simp
end
theorem spec (N : TraceCalculus) {S T T' : E →L[ℂ] E} {c : ℂ} (e : W → E →L[ℂ] E) (hS : IsSelfAdjoint S) (hK : IsCompactOperator S)
    (hT : HasTr T c) (h : T = T' * S) (hc : Commute S T) :
    HasSum (fun l : {l : ℂ // l ≠ 0} => tr T (sp S e l ∅)) c := by
  have sy := hS.isSymmetric
  have := fun l : {l : ℂ // l ≠ 0} => finiteDimensional_jointEigenspace_of_compact hK e l.2 ∅
  refine hasSum_tr N (fun l : {l : ℂ // l ≠ 0} => sp S e l ∅) (fun i j hij x hx y hy => ?_) hT (fun l x hx => ?_)
    fun y hy => ?_
  · exact sy.orthogonalFamily_eigenspaces (Subtype.coe_ne_coe.2 hij) ⟨x, hx.1⟩ ⟨y, hy.1⟩
  · rw [mem_jointEigenspace_iff₂] at hx ⊢
    refine ⟨?_, by simp⟩
    change S (T x) = l.1 • T x
    rw [ap hc.eq, hx.1, map_smul]
  · have : S y ∈ (⨆ μ, Module.End.eigenspace S.toLinearMap μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro l x hx
      have hx' : S x = l • x := Module.End.mem_eigenspace_iff.1 hx
      have e1 : ⟪x, S y⟫_ℂ = ⟪S x, y⟫_ℂ := (sy x y).symm
      rw [e1, hx', inner_smul_left]
      by_cases hl : l = 0
      · simp [hl]
      · rw [hy ⟨l, hl⟩ x (mem_jointEigenspace_iff₂.2 ⟨hx', by simp⟩), mul_zero]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK sy, Submodule.mem_bot] at this
    rw [h]; change T' (S y) = 0
    rw [this, map_zero]
end QuaternionJacquetLanglands.FiniteTraceCalculus
namespace QuaternionJacquetLanglands
open FiniteTraceCalculus
theorem sup (N : TraceCalculus) : SupertraceChainMaps := by
  intro E _ _ _ W _ _ S T T' e c l₀ h h2 h3 hl h4 V hV
  have h1 := fun b => And.intro (h b).1 (And.intro (h b).2.1 (h b).2.2.2.2)
  obtain rfl : V = sp (S fun _ => true) e l₀ Finset.univ := Submodule.ext fun x => by rw [hV, mem_jointEigenspace_iff₂]; simp
  refine ⟨finiteDimensional_jointEigenspace_of_compact (h _).2.1 e hl _, stab h1 h2 l₀ fun _ _ => rfl, ?_⟩
  rw [← tr_eq]
  have s1 := hasSum_sum (s := Finset.univ) fun b _ =>
    (spec N e (h b).1 (h b).2.1 (h b).2.2.1 (h b).2.2.2.1 (h b).2.2.2.2).mul_left (sn b)
  have s2 : ∀ l : {l : ℂ // l ≠ 0}, _ := fun l => fin h1 h2 h3 l.2
  simp only [s2] at s1
  refine s1.unique (hasSum_single (⟨l₀, hl⟩ : {l : ℂ // l ≠ 0}) fun l hl' => ?_)
  have : sp (S fun _ => true) e l Finset.univ = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    by_contra h0
    exact hl' (Subtype.ext (h4 l x l.2 h0 (mem_jointEigenspace_iff₂.1 hx).1 fun w => (mem_jointEigenspace_iff₂.1 hx).2 w (Finset.mem_univ w)))
  rw [this, tr_bot]
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ ev reE abI adelicDet principalIdele₂ IdeleGroup₃ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CutoffInvariance
variable {F : Type} [Field F] [NumberField F]
section loc
variable {v : Pl F}
def mx (M : Matrix (Fin 2) (Fin 2) (Fv F v)) : ℝ := ‖(fun i j => M i j : Fin 2 → Fin 2 → Fv F v)‖
theorem norm_entry_le_maxEntryNorm (M : Matrix (Fin 2) (Fin 2) (Fv F v)) (i j) : ‖M i j‖ ≤ mx M :=
  (norm_le_pi_norm (fun j => M i j) j).trans (norm_le_pi_norm (fun i j => M i j) i)
theorem maxEntryNorm_nonneg (M : Matrix (Fin 2) (Fin 2) (Fv F v)) : 0 ≤ mx M := norm_nonneg _
theorem maxEntryNorm_le {M : Matrix (Fin 2) (Fin 2) (Fv F v)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, ‖M i j‖ ≤ C) : mx M ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).2 fun i => (pi_norm_le_iff_of_nonneg hC).2 (h i)
theorem vec_le (u : Fin 2 → Fv F v) (M : Matrix (Fin 2) (Fin 2) (Fv F v)) : ‖u ᵥ* M‖ ≤ ‖u‖ * mx M := by
  have h0 : 0 ≤ ‖u‖ * mx M := mul_nonneg (norm_nonneg _) (maxEntryNorm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  show ‖∑ i, u i * M i j‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm u i) (norm_entry_le_maxEntryNorm M i j) (norm_nonneg _) (norm_nonneg _)
theorem maxEntryNorm_mul_le (A B : Matrix (Fin 2) (Fin 2) (Fv F v)) : mx (A * B) ≤ mx A * mx B := by
  have h0 : 0 ≤ mx A * mx B := mul_nonneg (maxEntryNorm_nonneg _) (maxEntryNorm_nonneg _)
  refine maxEntryNorm_le h0 fun i j => ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_entry_le_maxEntryNorm A i k) (norm_entry_le_maxEntryNorm B k j) (norm_nonneg _) (maxEntryNorm_nonneg _)
theorem vec_int (u : Fin 2 → Fv F v) {A B : Matrix (Fin 2) (Fin 2) (Fv F v)} (hA : mx A ≤ 1) (hB : mx B ≤ 1)
    (h : A * B = 1) : ‖u ᵥ* A‖ = ‖u‖ := by
  refine le_antisymm ((vec_le u A).trans (mul_le_of_le_one_right (norm_nonneg _) hA)) ?_
  calc ‖u‖ = ‖(u ᵥ* A) ᵥ* B‖ := by rw [vecMul_vecMul, h, vecMul_one]
    _ ≤ ‖u ᵥ* A‖ * mx B := vec_le _ _
    _ ≤ ‖u ᵥ* A‖ := mul_le_of_le_one_right (norm_nonneg _) hB
theorem mx_mul_eq_of_integral_inverse (M : Matrix (Fin 2) (Fin 2) (Fv F v)) {A B : Matrix (Fin 2) (Fin 2) (Fv F v)} (hA : mx A ≤ 1) (hB : mx B ≤ 1)
    (h : A * B = 1) : mx (M * A) = mx M := by
  refine le_antisymm ((maxEntryNorm_mul_le M A).trans (mul_le_of_le_one_right (maxEntryNorm_nonneg _) hA)) ?_
  calc mx M = mx ((M * A) * B) := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    _ ≤ mx (M * A) * mx B := maxEntryNorm_mul_le _ _
    _ ≤ mx (M * A) := mul_le_of_le_one_right (maxEntryNorm_nonneg _) hB
theorem one_le_maxEntryNorm_mul_of_mul_eq_one {A B : Matrix (Fin 2) (Fin 2) (Fv F v)} (h : A * B = 1) : 1 ≤ mx A * mx B := by
  refine le_trans ?_ ((norm_entry_le_maxEntryNorm (A * B) 0 0).trans (maxEntryNorm_mul_le A B))
  rw [h, Matrix.one_apply_eq, norm_one]
end loc
def vv (v : Pl F) (ξ : Fin 2 → F) : Fin 2 → Fv F v := fun i => algebraMap F (Fv F v) (ξ i)
theorem cp_val_mul_cp_inv_val (v : Pl F) (g : FiniteAdelicGL2 F) : (cp v g).val * (cp v g⁻¹).val = 1 := by
  rw [← Units.val_mul, ← map_mul]; simp
theorem eventually_mx_cp_le_one (g : FiniteAdelicGL2 F) : ∀ᶠ v in cofinite, mx (cp v g).val ≤ 1 := by
  have h : ∀ᶠ v : Pl F in cofinite, ∀ i j, ‖(cp v g).val i j‖ ≤ 1 :=
    eventually_all.2 fun i => eventually_all.2 fun j => AutomorphicRepresentationsGL.ev_int (g.val i j)
  exact h.mono fun v hv => maxEntryNorm_le zero_le_one hv
theorem alg_ae {c : F} (hc : c ≠ 0) : ∀ᶠ v : Pl F in cofinite, ‖algebraMap F (Fv F v) c‖ = 1 := by
  have := AutomorphicRepresentationsGL.finite_mulSupport_norm_ev (principalIdele₂ F (Units.mk0 c hc)).2
  refine this.eventually_cofinite_notMem.mono fun v hv => ?_
  have e : ev v (principalIdele₂ F (Units.mk0 c hc)).2.val = algebraMap F (Fv F v) c := rfl
  rw [← e]
  simpa [Function.mem_mulSupport] using hv
theorem eventually_norm_vv_eq_one {ξ : Fin 2 → F} (hξ : ξ ≠ 0) : ∀ᶠ v : Pl F in cofinite, ‖vv v ξ‖ = 1 := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 hξ
  have h : ∀ᶠ v : Pl F in cofinite, ∀ i, ξ i ≠ 0 → ‖algebraMap F (Fv F v) (ξ i)‖ = 1 :=
    eventually_all.2 fun i => by
      by_cases hc : ξ i = 0
      · simp [hc]
      · exact (alg_ae hc).mono fun v hv _ => hv
  refine h.mono fun v hv => le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · by_cases hc : ξ i = 0
    · simp [vv, hc]
    · exact (hv i hc).le
  · rw [← hv i₀ hi]; exact norm_le_pi_norm (vv v ξ) i₀
theorem eventually_norm_vecMul_eq_one {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (g : FiniteAdelicGL2 F) : ∀ᶠ v : Pl F in cofinite, ‖vv v ξ ᵥ* (cp v g).val‖ = 1 := by
  filter_upwards [eventually_norm_vv_eq_one hξ, eventually_mx_cp_le_one g, eventually_mx_cp_le_one g⁻¹] with v h1 h2 h3
  rw [vec_int _ h2 h3 (cp_val_mul_cp_inv_val v g), h1]
theorem eventually_maxEntryNorm_eq_one (g : FiniteAdelicGL2 F) : ∀ᶠ v : Pl F in cofinite, mx (cp v g).val = 1 := by
  filter_upwards [eventually_mx_cp_le_one g, eventually_mx_cp_le_one g⁻¹] with v h2 h3
  have := one_le_maxEntryNorm_mul_of_mul_eq_one (cp_val_mul_cp_inv_val v g)
  nlinarith [maxEntryNorm_nonneg (cp v g).val, maxEntryNorm_nonneg (cp v g⁻¹).val]
def eu (u : Fin 2 → ℝ) : ℝ := √(∑ j, u j ^ 2)
def fr (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := √(∑ j, ∑ i, M i j ^ 2)
theorem zero_le_eu (u : Fin 2 → ℝ) : 0 ≤ eu u := Real.sqrt_nonneg _
theorem fr_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ fr M := Real.sqrt_nonneg _
theorem abs_le_euclideanNorm (u : Fin 2 → ℝ) (i) : |u i| ≤ eu u := by
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
theorem eu_pos_of_ne_zero {u : Fin 2 → ℝ} (h : u ≠ 0) : 0 < eu u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (abs_pos.2 hi).trans_le (abs_le_euclideanNorm u i)
theorem eu_vecMul_le (u : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : eu (u ᵥ* M) ≤ eu u * fr M := by
  rw [eu, eu, fr, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => M i j)
theorem euclideanNorm_smul (c : ℝ) (u : Fin 2 → ℝ) : eu (c • u) = |c| * eu u := by
  simp only [eu, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
theorem vec_ne {R : Type} [Ring R] {u : Fin 2 → R} {A B : Matrix (Fin 2) (Fin 2) R} (hu : u ≠ 0) (h : A * B = 1) : u ᵥ* A ≠ 0 := by
  intro e
  apply hu
  rw [← vecMul_one u, ← h, ← vecMul_vecMul, e, zero_vecMul]
theorem map_vec {R : Type} [CommRing R] (f : F →+* R) (ξ : Fin 2 → F) (M : Matrix (Fin 2) (Fin 2) F) :
    (fun i => f (ξ i)) ᵥ* M.map f = fun j => f ((ξ ᵥ* M) j) :=
  funext fun j => (RingHom.map_vecMul f M ξ j).symm
def vr (w : RP F) (ξ : Fin 2 → F) : Fin 2 → ℝ := fun i => reE w (ξ i)
def hF (ξ : Fin 2 → F) (g : FiniteAdelicGL2 F) : ℝ := ∏ᶠ v : Pl F, ‖vv v ξ ᵥ* (cp v g).val‖
def hR (ξ : Fin 2 → F) (r : RP F → GL (Fin 2) ℝ) : ℝ := ∏ w, eu (vr w ξ ᵥ* (r w).val)
theorem ht_eq (ξ : Fin 2 → F) (x : AdelicGL2₂ F) : ht ξ x = hR ξ x.1.1 * hF ξ x.2 := rfl
theorem realPlaceVector_ne_zero {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (w : RP F) : vr w ξ ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
  exact Function.ne_iff.2 ⟨i, (map_ne_zero (reE w)).2 hi⟩
theorem finitePlaceVector_ne_zero {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (v : Pl F) : vv v ξ ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
  exact Function.ne_iff.2 ⟨i, (map_ne_zero (algebraMap F (Fv F v))).2 hi⟩
theorem gl_mul_inv {R : Type} [CommRing R] (g : GL (Fin 2) R) : g.val * (g⁻¹).val = 1 := by
  rw [← Units.val_mul]; simp
theorem hR_pos {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (r : RP F → GL (Fin 2) ℝ) : 0 < hR ξ r :=
  Finset.prod_pos fun w _ => eu_pos_of_ne_zero (vec_ne (realPlaceVector_ne_zero hξ w) (gl_mul_inv (r w)))
theorem finite_mulSupport_norm_vecMul {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (g : FiniteAdelicGL2 F) :
    (Function.mulSupport fun v : Pl F => ‖vv v ξ ᵥ* (cp v g).val‖).Finite := eventually_cofinite.1 (eventually_norm_vecMul_eq_one hξ g)
theorem finite_mulSupport_mx_cp (g : FiniteAdelicGL2 F) : (Function.mulSupport fun v : Pl F => mx (cp v g).val).Finite :=
  eventually_cofinite.1 (eventually_maxEntryNorm_eq_one g)
theorem fp_pos {f : Pl F → ℝ} (hf : (Function.mulSupport f).Finite) (h : ∀ v, 0 < f v) : 0 < ∏ᶠ v, f v := by
  rw [finprod_eq_prod f hf]; exact Finset.prod_pos fun v _ => h v
theorem fp_le {f g : Pl F → ℝ} (hf : (Function.mulSupport f).Finite) (hg : (Function.mulSupport g).Finite)
    (h0 : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) : ∏ᶠ v, f v ≤ ∏ᶠ v, g v := by
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset ∪ hg.toFinset) (by simp),
    finprod_eq_prod_of_mulSupport_subset g (s := hf.toFinset ∪ hg.toFinset) (by simp)]
  exact Finset.prod_le_prod₀ (fun v _ => h0 v) fun v _ => h v
theorem hF_pos {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (g : FiniteAdelicGL2 F) : 0 < hF ξ g :=
  fp_pos (finite_mulSupport_norm_vecMul hξ g) fun v => norm_pos_iff.2 (vec_ne (finitePlaceVector_ne_zero hξ v) (cp_val_mul_cp_inv_val v g))
theorem ht_pos {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (x : AdelicGL2₂ F) : 0 < ht ξ x := mul_pos (hR_pos hξ _) (hF_pos hξ _)
def finiteRightTranslationBound (h : FiniteAdelicGL2 F) : ℝ := ∏ᶠ v : Pl F, mx (cp v h).val
def frR (r : RP F → GL (Fin 2) ℝ) : ℝ := ∏ w, fr (r w).val
def Bd (h : AdelicGL2₂ F) : ℝ := frR h.1.1 * finiteRightTranslationBound h.2
theorem cp_mul_val_eq_mul (v : Pl F) (g h : FiniteAdelicGL2 F) : (cp v (g * h)).val = (cp v g).val * (cp v h).val := by
  rw [map_mul, Units.val_mul]
theorem hF_mul_le {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (g h : FiniteAdelicGL2 F) : hF ξ (g * h) ≤ hF ξ g * finiteRightTranslationBound h := by
  rw [hF, hF, finiteRightTranslationBound, ← finprod_mul_distrib (finite_mulSupport_norm_vecMul hξ g) (finite_mulSupport_mx_cp h)]
  refine fp_le (finite_mulSupport_norm_vecMul hξ _) (((finite_mulSupport_norm_vecMul hξ g).union (finite_mulSupport_mx_cp h)).subset (Function.mulSupport_mul _ _)) (fun v => norm_nonneg _) fun v => ?_
  rw [cp_mul_val_eq_mul, ← vecMul_vecMul]
  exact vec_le _ _
theorem hR_mul_le_mul_frR (ξ : Fin 2 → F) (r s : RP F → GL (Fin 2) ℝ) : hR ξ (r * s) ≤ hR ξ r * frR s := by
  rw [hR, hR, frR, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => zero_le_eu _) fun w _ => ?_
  rw [Pi.mul_apply, Units.val_mul, ← vecMul_vecMul]
  exact eu_vecMul_le _ _
theorem ht_mul_le {ξ : Fin 2 → F} (hξ : ξ ≠ 0) (x h : AdelicGL2₂ F) : ht ξ (x * h) ≤ ht ξ x * Bd h := by
  rw [ht_eq, ht_eq, Bd]
  have h1 := hF_mul_le hξ x.2 h.2
  have h2 := hR_mul_le_mul_frR ξ x.1.1 h.1.1
  have h3 := hF_pos hξ (x * h).2
  calc hR ξ (x * h).1.1 * hF ξ (x * h).2 ≤ (hR ξ x.1.1 * frR h.1.1) * (hF ξ x.2 * finiteRightTranslationBound h.2) :=
        mul_le_mul h2 h1 h3.le (mul_nonneg (hR_pos hξ _).le (Finset.prod_nonneg fun w _ => fr_nonneg _))
    _ = _ := by ring
def IntegralAdelicGL2 : Set (FiniteAdelicGL2 F) := {k | (∀ i j, k.val i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) ∧ ∀ i j, (k⁻¹).val i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F}
theorem isOpen_Kh : IsOpen (IntegralAdelicGL2 : Set (FiniteAdelicGL2 F)) := by
  have h1 : IsOpen {k : FiniteAdelicGL2 F | ∀ i j, k.val i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (Units.continuous_val.matrix_elem i j)
  have h2 : IsOpen {k : FiniteAdelicGL2 F | ∀ i j, (k⁻¹).val i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (Units.continuous_coe_inv.matrix_elem i j)
  exact h1.inter h2
theorem one_mem_integralAdelicGL2 : (1 : FiniteAdelicGL2 F) ∈ IntegralAdelicGL2 := by
  have h : ∀ i j, (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)) i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := fun i j => by
    rw [Matrix.one_apply]; split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨h, by simp [h]⟩
theorem mx_cp_le_one_of_mem_Kh {k : FiniteAdelicGL2 F} (hk : k ∈ IntegralAdelicGL2) (v : Pl F) : mx (cp v k).val ≤ 1 ∧ mx (cp v k⁻¹).val ≤ 1 :=
  ⟨maxEntryNorm_le zero_le_one fun i j => hk.1 i j v, maxEntryNorm_le zero_le_one fun i j => hk.2 i j v⟩
theorem hF_K (ξ : Fin 2 → F) (g : FiniteAdelicGL2 F) {k : FiniteAdelicGL2 F} (hk : k ∈ IntegralAdelicGL2) : hF ξ (g * k) = hF ξ g :=
  finprod_congr fun v => by
    rw [cp_mul_val_eq_mul, ← vecMul_vecMul, vec_int _ (mx_cp_le_one_of_mem_Kh hk v).1 (mx_cp_le_one_of_mem_Kh hk v).2 (cp_val_mul_cp_inv_val v k)]
theorem finiteRightTranslationBound_mul_integral (g : FiniteAdelicGL2 F) {k : FiniteAdelicGL2 F} (hk : k ∈ IntegralAdelicGL2) : finiteRightTranslationBound (g * k) = finiteRightTranslationBound g :=
  finprod_congr fun v => by
    rw [cp_mul_val_eq_mul, mx_mul_eq_of_integral_inverse _ (mx_cp_le_one_of_mem_Kh hk v).1 (mx_cp_le_one_of_mem_Kh hk v).2 (cp_val_mul_cp_inv_val v k)]
theorem cont_K {f : FiniteAdelicGL2 F → ℝ} (h : ∀ g, ∀ k ∈ IntegralAdelicGL2, f (g * k) = f g) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_)
  have ho : IsOpen {b : FiniteAdelicGL2 F | a⁻¹ * b ∈ IntegralAdelicGL2} := isOpen_Kh.preimage (by fun_prop)
  filter_upwards [ho.mem_nhds (by simp [one_mem_integralAdelicGL2])] with b hb
  have e : b = a * (a⁻¹ * b) := by simp
  rw [e, h _ _ hb]
theorem continuous_realHeight₂ (ξ : Fin 2 → F) : Continuous (hR ξ) := by
  refine continuous_finsetProd _ fun w _ => Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => ?_)
  have : Continuous fun r : RP F → GL (Fin 2) ℝ => (r w).val := Units.continuous_val.comp (continuous_apply w)
  exact (((continuous_const.matrix_vecMul this)).comp' continuous_id |> fun h => (continuous_apply j).comp h).pow 2
theorem frR_cont : Continuous (frR (F := F)) := by
  refine continuous_finsetProd _ fun w _ => Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_)
  have : Continuous fun r : RP F → GL (Fin 2) ℝ => (r w).val := Units.continuous_val.comp (continuous_apply w)
  exact (this.matrix_elem i j).pow 2
theorem ht_cont (ξ : Fin 2 → F) : Continuous (ht ξ : AdelicGL2₂ F → ℝ) :=
  ((continuous_realHeight₂ ξ).comp (continuous_fst.comp continuous_fst)).mul ((cont_K fun g _ hk => hF_K ξ g hk).comp continuous_snd)
theorem Bd_cont : Continuous (Bd : AdelicGL2₂ F → ℝ) :=
  (frR_cont.comp (continuous_fst.comp continuous_fst)).mul ((cont_K fun g _ hk => finiteRightTranslationBound_mul_integral g hk).comp continuous_snd)
theorem hF_rat (ξ : Fin 2 → F) (γ : GL (Fin 2) F) (g : FiniteAdelicGL2 F) : hF ξ ((rationalToAdelicGL₄ F _ γ).2 * g) = hF (ξ ᵥ* γ.val) g :=
  finprod_congr fun v => by
    rw [cp_mul_val_eq_mul, ← vecMul_vecMul]
    congr 2
    exact map_vec (algebraMap F (Fv F v)) ξ γ.val
theorem hR_ratG_mul (ξ : Fin 2 → F) (γ : GL (Fin 2) F) (r : RP F → GL (Fin 2) ℝ) :
    hR ξ ((rationalToAdelicGL₄ F _ γ).1.1 * r) = hR (ξ ᵥ* γ.val) r :=
  Finset.prod_congr rfl fun w _ => by
    rw [Pi.mul_apply, Units.val_mul, ← vecMul_vecMul]
    congr 2
    exact map_vec (reE w) ξ γ.val
theorem ht_rat (ξ : Fin 2 → F) (γ : GL (Fin 2) F) (x : AdelicGL2₂ F) : ht ξ (rationalToAdelicGL₄ F _ γ * x) = ht (ξ ᵥ* γ.val) x :=
  congrArg₂ (· * ·) (hR_ratG_mul ξ γ x.1.1) (hF_rat ξ γ x.2)
theorem sc_val {R : Type} [CommRing R] (z : Rˣ) (r : GL (Fin 2) R) :
    (GeneralLinearGroup.scalar (Fin 2) z * r).val = z.val • r.val := by
  ext i j; simp [Matrix.mul_apply, GeneralLinearGroup.scalar, Matrix.diagonal_apply]
theorem ht_sc (ξ : Fin 2 → F) (t : ℝ) (x : AdelicGL2₂ F) :
    ht ξ (scA (aI t) * x) = Real.exp t ^ Fintype.card (RP F) * ht ξ x := by
  rw [ht_eq, ht_eq, ← mul_assoc]
  have h2 : (scA (aI t) * x).2 = x.2 := by
    show GeneralLinearGroup.scalar _ (1 : (FiniteAdeles₄ F)ˣ) * x.2 = x.2
    simp
  rw [h2]
  congr 1
  rw [hR, hR, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : ((scA (aI t) * x).1.1 w).val = Real.exp t • (x.1.1 w).val := sc_val _ _
  rw [e, vecMul_smul, euclideanNorm_smul, abs_of_pos (Real.exp_pos t)]
instance [IsTotallyReal F] : IsEmpty (CP F) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
theorem ideleNorm_eq_of_isTotallyReal [IsTotallyReal F] (J : IdeleGroup₃ F) : abI J = (∏ w, |(J.1.1 w : ℝ)|) * AutomorphicRepresentationsGL.abF J.2 := by
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod]; simp
theorem ideleNorm_le_prod_mul_finprod [IsTotallyReal F] (J : IdeleGroup₃ F) (A : RP F → ℝ) (B : Pl F → ℝ) (hB : (Function.mulSupport B).Finite)
    (hA : ∀ w, |(J.1.1 w : ℝ)| ≤ A w) (hv : ∀ v, ‖ev v J.2.val‖ ≤ B v) : abI J ≤ (∏ w, A w) * ∏ᶠ v, B v := by
  rw [ideleNorm_eq_of_isTotallyReal]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun w _ => abs_nonneg _) fun w _ => hA w)
    (fp_le (AutomorphicRepresentationsGL.finite_mulSupport_norm_ev _) hB (fun v => norm_nonneg _) hv) (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ _).le
    (Finset.prod_nonneg fun w _ => (abs_nonneg _).trans (hA w))
theorem ht_smul [IsTotallyReal F] {c : F} (hc : c ≠ 0) (ξ : Fin 2 → F) (x : AdelicGL2₂ F) : ht (c • ξ) x = ht ξ x := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have h1 : hR (c • ξ) x.1.1 = (∏ w : RP F, |reE w c|) * hR ξ x.1.1 := by
    rw [hR, hR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have e : vr w (c • ξ) = reE w c • vr w ξ := funext fun i => by simp [vr]
    rw [e, smul_vecMul, euclideanNorm_smul]
  have h2 : hF (c • ξ) x.2 = AutomorphicRepresentationsGL.abF (principalIdele₂ F (Units.mk0 c hc)).2 * hF ξ x.2 := by
    rw [hF, hF, AutomorphicRepresentationsGL.abF, ← finprod_mul_distrib (AutomorphicRepresentationsGL.finite_mulSupport_norm_ev _) (finite_mulSupport_norm_vecMul hξ _)]
    refine finprod_congr fun v => ?_
    have e : vv v (c • ξ) = algebraMap F (Fv F v) c • vv v ξ := funext fun i => by simp [vv]
    rw [e, smul_vecMul, norm_smul]
    rfl
  have h3 := ideleNorm_eq_of_isTotallyReal (principalIdele₂ F (Units.mk0 c hc))
  rw [AutomorphicRepresentationsGL.ideleNorm_principal_eq_one] at h3
  have h4 : (∏ w : RP F, |reE w c|) * AutomorphicRepresentationsGL.abF (principalIdele₂ F (Units.mk0 c hc)).2 = 1 := h3.symm
  rw [ht_eq, ht_eq, h1, h2]
  linear_combination (hR ξ x.1.1 * hF ξ x.2) * h4
theorem one_le_ht [IsTotallyReal F] {ξ : Fin 2 → F} (hξ : ξ ≠ 0) : 1 ≤ ht ξ (1 : AdelicGL2₂ F) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
  have h := ideleNorm_le_prod_mul_finprod (principalIdele₂ F (Units.mk0 (ξ i) hi)) (fun w => eu (vr w ξ ᵥ* ((1 : AdelicGL2₂ F).1.1 w).val))
    (fun v => ‖vv v ξ ᵥ* (cp v (1 : AdelicGL2₂ F).2).val‖) (finite_mulSupport_norm_vecMul hξ _) (fun w => ?_) (fun v => ?_)
  · rw [AutomorphicRepresentationsGL.ideleNorm_principal_eq_one] at h; exact h
  · have : ((1 : AdelicGL2₂ F).1.1 w).val = 1 := rfl
    rw [this, vecMul_one]
    exact abs_le_euclideanNorm (vr w ξ) i
  · have : (cp v (1 : AdelicGL2₂ F).2).val = 1 := by simp
    rw [this, vecMul_one]
    exact norm_le_pi_norm (vv v ξ) i
theorem ht_lower {Ω : Set (AdelicGL2₂ F)} (hΩ : IsCompact Ω) : ∃ c > 0, ∀ ξ : Fin 2 → F, ξ ≠ 0 → ∀ x, ∀ y ∈ Ω, c * ht ξ x ≤ ht ξ (x * y) := by
  obtain ⟨B, hB⟩ := (hΩ.inv.image (Bd_cont (F := F))).bddAbove
  refine ⟨(max B 1)⁻¹, by positivity, fun ξ hξ x y hy => ?_⟩
  have h1 := ht_mul_le hξ (x * y) y⁻¹
  rw [mul_inv_cancel_right] at h1
  have h2 : Bd y⁻¹ ≤ max B 1 := (hB ⟨y⁻¹, by simpa using hy, rfl⟩).trans (le_max_left _ _)
  have h3 := ht_pos hξ (x * y)
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ht ξ x ≤ ht ξ (x * y) * Bd y⁻¹ := h1
    _ ≤ ht ξ (x * y) * max B 1 := by gcongr
    _ = _ := mul_comm _ _
end QuaternionJacquetLanglands.CutoffInvariance
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cp ElementCentralizer)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ ev reE abI adelicDet principalIdele₂ IdeleGroup₃ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CutoffInvariance
variable {F : Type} [Field F] [NumberField F]
theorem diag_vec {R : Type} [CommRing R] (u : Fin 2 → R) (M : Matrix (Fin 2) (Fin 2) R) (h01 : M 0 1 = 0)
    (h10 : M 1 0 = 0) : (u ᵥ* M) 0 * (u ᵥ* M) 1 = u 0 * u 1 * M.det := by
  simp [vecMul, dotProduct, Fin.sum_univ_two, det_fin_two, h01, h10]; ring
def IsAdelicDiagonal₂ (t : AdelicGL2₂ F) : Prop := (∀ w, (t.1.1 w).val 0 1 = 0 ∧ (t.1.1 w).val 1 0 = 0) ∧
  ∀ v : Pl F, (cp v t.2).val 0 1 = 0 ∧ (cp v t.2).val 1 0 = 0
theorem det_le_ht [IsTotallyReal F] {t : AdelicGL2₂ F} (hd : IsAdelicDiagonal₂ t) {ξ : Fin 2 → F} (h0 : ξ 0 ≠ 0) (h1 : ξ 1 ≠ 0) :
    abI (adelicDet t) ≤ ht ξ t ^ 2 := by
  have hξ : ξ ≠ 0 := fun e => h0 (by simp [e])
  have hc : ξ 0 * ξ 1 ≠ 0 := mul_ne_zero h0 h1
  have hs : (Function.mulSupport fun v : Pl F => ‖vv v ξ ᵥ* (cp v t.2).val‖ ^ 2).Finite :=
    eventually_cofinite.1 ((eventually_norm_vecMul_eq_one hξ t.2).mono fun v h => by simp [h])
  have h := ideleNorm_le_prod_mul_finprod (principalIdele₂ F (Units.mk0 _ hc) * adelicDet t) (fun w => eu (vr w ξ ᵥ* (t.1.1 w).val) ^ 2)
    (fun v => ‖vv v ξ ᵥ* (cp v t.2).val‖ ^ 2) hs (fun w => ?_) fun v => ?_
  · rw [AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, one_mul] at h
    rw [ht_eq, mul_pow, hR, hF, ← Finset.prod_pow, finprod_pow (finite_mulSupport_norm_vecMul hξ _)]
    exact h
  · have e : ((principalIdele₂ F (Units.mk0 _ hc) * adelicDet t).1.1 w : ℝ) =
        (vr w ξ ᵥ* (t.1.1 w).val) 0 * (vr w ξ ᵥ* (t.1.1 w).val) 1 := by
      rw [diag_vec _ _ (hd.1 w).1 (hd.1 w).2]
      show reE w (ξ 0 * ξ 1) * (t.1.1 w).val.det = _
      simp [vr]
    rw [e, abs_mul, sq]
    exact mul_le_mul (abs_le_euclideanNorm _ 0) (abs_le_euclideanNorm _ 1) (abs_nonneg _) (zero_le_eu _)
  · have e : ev v (principalIdele₂ F (Units.mk0 _ hc) * adelicDet t).2.val =
        (vv v ξ ᵥ* (cp v t.2).val) 0 * (vv v ξ ᵥ* (cp v t.2).val) 1 := by
      rw [diag_vec _ _ (hd.2 v).1 (hd.2 v).2]
      show ev v (algebraMap F (FiniteAdeles₄ F) (ξ 0 * ξ 1) * t.2.val.det) = _
      rw [map_mul, RingHom.map_det]
      simp [vv, map_mul]
      rfl
    rw [e, norm_mul, sq]
    exact mul_le_mul (norm_le_pi_norm _ 0) (norm_le_pi_norm _ 1) (norm_nonneg _) (norm_nonneg _)
theorem comm_diag {R : Type} [Field R] (f : F →+* R) {a b : Fˣ} (hab : a ≠ b) (M : Matrix (Fin 2) (Fin 2) R)
    (h : (diagonalUnit₄ a b).val.map f * M = M * (diagonalUnit₄ a b).val.map f) : M 0 1 = 0 ∧ M 1 0 = 0 := by
  have hne : f a - f b ≠ 0 := sub_ne_zero.2 (f.injective.ne (fun e => hab (Units.ext e)))
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, diagonalUnit₄] at e01 e10
  constructor
  · have : M 0 1 * (f a - f b) = 0 := by linear_combination e01
    exact (mul_eq_zero.1 this).resolve_right hne
  · have : M 1 0 * (f a - f b) = 0 := by linear_combination -e10
    exact (mul_eq_zero.1 this).resolve_right hne
theorem Dg_of_mem_centralizer {a b : Fˣ} (hab : a ≠ b) {t : AdelicGL2₂ F} (ht : t ∈ ElementCentralizer (el (diagonalUnit₄ a b) 0)) : IsAdelicDiagonal₂ t := by
  have hc : rationalToAdelicGL₄ F _ (diagonalUnit₄ a b) * t = t * rationalToAdelicGL₄ F _ (diagonalUnit₄ a b) := by
    have := Subgroup.mem_centralizer_iff.1 ht _ (Set.mem_singleton _)
    simpa [el] using this
  refine ⟨fun w => ?_, fun v => ?_⟩
  · have e := congrArg (fun x : AdelicGL2₂ F => (x.1.1 w).val) hc
    exact comm_diag (reE w) hab _ e
  · have e := congrArg (fun x : AdelicGL2₂ F => (cp v x.2).val) hc
    simp only [Prod.snd_mul, map_mul, Units.val_mul] at e
    exact comm_diag (algebraMap F (Fv F v)) hab _ e
def CutoffHeightCondition (T : ℝ) (x : AdelicGL2₂ F) : Prop := ∀ ξ : Fin 2 → F, ξ ≠ 0 → Real.exp (-T) * abI (adelicDet x) ≤ ht ξ x ^ 2
theorem cut_eq (T : ℝ) (x : AdelicGL2₂ F) : cut T x = if CutoffHeightCondition T x then 1 else 0 := rfl
theorem cut_one (T : ℝ) (x : AdelicGL2₂ F) : cut T x = 1 ↔ CutoffHeightCondition T x := by
  rw [cut_eq]; split_ifs with h <;> simp [h]
theorem isClosed_setOf_Pc (T : ℝ) : IsClosed {x : AdelicGL2₂ F | CutoffHeightCondition T x} := by
  simp only [CutoffHeightCondition, Set.ofPred_forall]
  exact isClosed_iInter fun ξ => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.mul AutomorphicRepresentationsGL.abDet_cont) ((ht_cont ξ).pow 2)
theorem cut_meas (T : ℝ) : Measurable (cut (F := F) T) := by
  have : BorelSpace (AdelicGL2₂ F) := ⟨rfl⟩
  show Measurable fun x => if CutoffHeightCondition T x then (1 : ℝ) else 0
  exact Measurable.ite (isClosed_setOf_Pc T).measurableSet measurable_const measurable_const
theorem Pc_ratG_mul (γ : GL (Fin 2) F) {T : ℝ} {x : AdelicGL2₂ F} (h : CutoffHeightCondition T x) : CutoffHeightCondition T (rationalToAdelicGL₄ F _ γ * x) := by
  intro ξ hξ
  rw [ht_rat, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, one_mul]
  exact h _ (vec_ne hξ (gl_mul_inv γ))
theorem Pc_scA_mul_iff [IsTotallyReal F] (t T : ℝ) (x : AdelicGL2₂ F) : CutoffHeightCondition T (scA (aI t) * x) ↔ CutoffHeightCondition T x := by
  have hE : abI (adelicDet (scA (aI t) : AdelicGL2₂ F)) = (Real.exp t ^ Fintype.card (RP F)) ^ 2 := by
    rw [AutomorphicRepresentationsGL.abDet_a, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    simp [AutomorphicRepresentationsGL.dK]; ring
  have hE0 : 0 < (Real.exp t ^ Fintype.card (RP F)) ^ 2 := by positivity
  refine forall_congr' fun ξ => imp_congr_right fun _ => ?_
  rw [ht_sc, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, hE, mul_pow, mul_left_comm]
  exact ⟨fun h => le_of_mul_le_mul_left h hE0, fun h => mul_le_mul_of_nonneg_left h hE0.le⟩
def CutoffStabilizer : Subgroup (AdelicGL2₂ F) where
  carrier := {g | ∀ T x, CutoffHeightCondition T (g * x) ↔ CutoffHeightCondition T x}
  mul_mem' {g h} hg hh T x := by
    show CutoffHeightCondition T (g * h * x) ↔ CutoffHeightCondition T x
    rw [mul_assoc]; exact (hg T (h * x)).trans (hh T x)
  one_mem' T x := by simp
  inv_mem' {g} hg T x := by
    show CutoffHeightCondition T (g⁻¹ * x) ↔ CutoffHeightCondition T x
    have := hg T (g⁻¹ * x)
    rw [mul_inv_cancel_left] at this
    exact this.symm
theorem Gam_le [IsTotallyReal F] : ΓA F ≤ CutoffStabilizer := by
  refine sup_le ?_ (Subgroup.zpowers_le.2 fun T x => Pc_scA_mul_iff _ T x)
  rintro _ ⟨γ, rfl⟩ T x
  refine ⟨fun h => ?_, Pc_ratG_mul γ⟩
  have := Pc_ratG_mul γ⁻¹ h
  rwa [map_inv, inv_mul_cancel_left] at this
theorem ev_exp (C : ℝ) : ∀ᶠ T in atTop, Real.exp (-T) * C ≤ 1 := by
  have h : Tendsto (fun T => Real.exp (-T) * C) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C
  exact h.eventually (Iic_mem_nhds zero_lt_one)
theorem cut_ev [IsTotallyReal F] (x : AdelicGL2₂ F) : ∀ᶠ T in atTop, cut T x = 1 := by
  obtain ⟨c, hc, hl⟩ := ht_lower (isCompact_singleton (x := x))
  filter_upwards [ev_exp (abI (adelicDet x) / c ^ 2)] with T hT
  rw [cut_one]
  intro ξ hξ
  have h1 := hl ξ hξ 1 x rfl
  rw [one_mul] at h1
  have h2 := one_le_ht hξ
  have h4 : c ≤ ht ξ x := by nlinarith
  have h3 : Real.exp (-T) * abI (adelicDet x) ≤ c ^ 2 := by
    rw [← mul_div_assoc, div_le_one (by positivity)] at hT; exact hT
  exact h3.trans (pow_le_pow_left₀ hc.le h4 2)
theorem single_ne (i : Fin 2) : (Pi.single i (1 : F) : Fin 2 → F) ≠ 0 := fun e => by simpa using congrFun e i
theorem cut_split [IsTotallyReal F] {a b : Fˣ} {Ω : Set (AdelicGL2₂ F)} (hab : a ≠ b) (hΩ : IsCompact Ω) :
    ∀ᶠ T in atTop, ∀ t ∈ ElementCentralizer (el (diagonalUnit₄ a b) 0), ∀ y ∈ Ω,
      (cut T (t * y) = 1 ↔ ∀ i, Real.exp (-T) * abI (adelicDet (t * y)) ≤ ht (Pi.single i 1) (t * y) ^ 2) := by
  obtain ⟨c, hc, hl⟩ := ht_lower hΩ
  obtain ⟨B, hB⟩ := (hΩ.image (AutomorphicRepresentationsGL.abDet_cont (K := F) (ι := Fin 2))).bddAbove
  filter_upwards [ev_exp (max B 0 / c ^ 2)] with T hT t htc y hy
  rw [cut_one]
  refine ⟨fun h i => h _ (single_ne i), fun h ξ hξ => ?_⟩
  by_cases h0 : ξ 0 = 0
  · have h1 : ξ 1 ≠ 0 := fun h1 => hξ (funext fun i => by fin_cases i <;> simp [h0, h1])
    have e : ξ = ξ 1 • Pi.single 1 1 := funext fun i => by fin_cases i <;> simp [h0]
    rw [e, ht_smul h1]; exact h 1
  by_cases h1 : ξ 1 = 0
  · have e : ξ = ξ 0 • Pi.single 0 1 := funext fun i => by fin_cases i <;> simp [h1]
    rw [e, ht_smul h0]; exact h 0
  have hd := det_le_ht (Dg_of_mem_centralizer hab htc) h0 h1
  have hl' := hl ξ hξ t y hy
  have hBy : abI (adelicDet y) ≤ max B 0 := (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hT' : Real.exp (-T) * max B 0 ≤ c ^ 2 := by
    rw [← mul_div_assoc, div_le_one (by positivity)] at hT; exact hT
  have hp := ht_pos hξ t
  rw [AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃]
  calc Real.exp (-T) * (abI (adelicDet t) * abI (adelicDet y)) ≤ Real.exp (-T) * (ht ξ t ^ 2 * max B 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hd hBy (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (sq_nonneg _)) (Real.exp_pos _).le
    _ = (Real.exp (-T) * max B 0) * ht ξ t ^ 2 := by ring
    _ ≤ c ^ 2 * ht ξ t ^ 2 := mul_le_mul_of_nonneg_right hT' (sq_nonneg _)
    _ = (c * ht ξ t) ^ 2 := by ring
    _ ≤ ht ξ (t * y) ^ 2 := pow_le_pow_left₀ (by positivity) hl' 2
end QuaternionJacquetLanglands.CutoffInvariance
namespace QuaternionJacquetLanglands
theorem cutoffBasicProperties_holds : CutoffBasicProperties := by
  intro F _ _ _
  refine ⟨fun T => ⟨CutoffInvariance.cut_meas T, fun γ hγ x => ?_⟩, CutoffInvariance.cut_ev, fun a b Ω hab hΩ => CutoffInvariance.cut_split hab hΩ⟩
  rw [CutoffInvariance.cut_eq, CutoffInvariance.cut_eq]
  exact if_congr (CutoffInvariance.Gam_le hγ T x) rfl rfl
end QuaternionJacquetLanglands
end
end
section
open scoped Classical ENNReal NNReal Pointwise
open MeasureTheory Filter Matrix Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.DiagonalTorusHeights
section abs
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  {Γ : Subgroup A} [Countable Γ] {ν : Measure A} [ν.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ν] {E : Set A}
theorem fd_le (h : IsFundamentalDomain Γ E ν) {S Q : Set A} (hS : ∀ g ∈ S, ∃ γ ∈ Γ, γ * g ∈ Q) : ν (S ∩ E) ≤ ν Q := by
  rw [h.measure_eq_tsum Q]
  refine le_trans (measure_mono fun g hg => ?_) (measure_iUnion_le _)
  obtain ⟨γ, h1, h2⟩ := hS g hg.1
  exact mem_iUnion.2 ⟨⟨γ, h1⟩⁻¹, ⟨_, h2, by simp [Subgroup.smul_def]⟩, hg.2⟩
theorem push (hc : ∀ x y : A, x * y = y * x) (h : IsFundamentalDomain Γ E ν) {ρ : A → ℝ} (c : Continuous ρ)
    (m : ∀ s t, ρ (s * t) = ρ s + ρ t) (z : ∀ γ ∈ Γ, ρ γ = 0) (s : Function.Surjective ρ)
    (p : ∀ a b, ∃ Q, IsCompact Q ∧ ∀ t, ρ t ∈ Icc a b → ∃ γ ∈ Γ, γ * t ∈ Q) :
    ∃ k : ℝ≥0, ∀ a b, ν (ρ ⁻¹' Icc a b ∩ E) = ENNReal.ofReal (k * (b - a)) := by
  set μ := (ν.restrict E).map ρ
  have e : ∀ S, MeasurableSet S → μ S = ν (ρ ⁻¹' S ∩ E) := fun S hS => by
    rw [Measure.map_apply c.measurable hS, Measure.restrict_apply (c.measurable hS)]
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by
    obtain ⟨a, b, hab⟩ := hK.isBounded.subset_Icc_sInf_sSup |> fun h => (⟨_, _, h⟩ : ∃ a b, K ⊆ Icc a b)
    obtain ⟨Q, hQ, hq⟩ := p a b
    refine (measure_mono hab).trans_lt ?_
    rw [e _ measurableSet_Icc]
    exact (fd_le h hq).trans_lt hQ.measure_lt_top⟩
  have : μ.IsAddLeftInvariant := ⟨fun x => Measure.ext fun S hS => by
    obtain ⟨g, rfl⟩ := s x
    have : SMulCommClass A Γ A := ⟨fun a γ b => by
      simp only [Subgroup.smul_def, smul_eq_mul]; rw [← mul_assoc, ← mul_assoc, hc a]⟩
    rw [Measure.map_apply (measurable_const_add _) hS, e _ hS, e _ (measurable_const_add _ hS),
      h.measure_set_eq (h.smul_of_comm g) (c.measurable hS) fun γ => by
        ext y; simp [Subgroup.smul_def, m, z γ.1 γ.2], ← measure_preimage_mul ν g (ρ ⁻¹' S ∩ g • E)]
    congr 1
    ext y
    simp [m, mem_smul_set_iff_inv_smul_mem]⟩
  refine ⟨μ.addHaarScalarFactor volume, fun a b => ?_⟩
  rw [← e _ measurableSet_Icc, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ← Real.volume_Icc]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  rfl
end abs
section ring
variable {R : Type} [CommRing R]
def d2 (a b : Rˣ) : GL (Fin 2) R := ⟨!![a, 0; 0, b], !![↑a⁻¹, 0; 0, ↑b⁻¹], by simp [one_fin_two], by simp [one_fin_two]⟩
theorem d2_val (a b : Rˣ) : (d2 a b).val = !![(a : R), 0; 0, b] := rfl
theorem d2_mul (a b a' b' : Rˣ) : d2 (a * a') (b * b') = d2 a b * d2 a' b' := Units.ext (by simp [d2_val])
theorem d2_det (a b : Rˣ) : GeneralLinearGroup.det (d2 a b) = a * b := Units.ext (by simp [d2_val])
theorem d2_sc (a : Rˣ) : d2 a a = GeneralLinearGroup.scalar _ a := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d2_val, GeneralLinearGroup.scalar])
theorem d2_map {S : Type} [CommRing S] (f : R →+* S) (a b : Rˣ) :
    GeneralLinearGroup.map f (d2 a b) = d2 (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d2_val, GeneralLinearGroup.map])
theorem d2_cont [TopologicalSpace R] [IsTopologicalRing R] : Continuous fun p : Rˣ × Rˣ => d2 p.1 p.2 := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [d2_val] <;> fun_prop
  · show Continuous fun p : Rˣ × Rˣ => (!![(↑p.1⁻¹ : R), 0; 0, ↑p.2⁻¹] : Matrix _ _ R) i j
    have h1 : Continuous fun p : Rˣ × Rˣ => (↑p.1⁻¹ : R) := Units.continuous_coe_inv.comp continuous_fst
    have h2 : Continuous fun p : Rˣ × Rˣ => (↑p.2⁻¹ : R) := Units.continuous_coe_inv.comp continuous_snd
    fin_cases i <;> fin_cases j
    exacts [h1, continuous_const, continuous_const, h2]
theorem ex_d2 {g : GL (Fin 2) R} (h1 : g.val 0 1 = 0) (h2 : g.val 1 0 = 0) : ∃ a b, g = d2 a b := by
  have hd : IsUnit (g.val 0 0 * g.val 1 1) := by
    have := (isUnit_iff_isUnit_det _).1 g.isUnit
    rwa [det_fin_two, h1, zero_mul, sub_zero] at this
  obtain ⟨a, ha⟩ := isUnit_of_mul_isUnit_left hd
  obtain ⟨b, hb⟩ := isUnit_of_mul_isUnit_right hd
  refine ⟨a, b, Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [d2_val, ha, hb, h1, h2]
theorem exists_eq_diagonal_of_commute_diagonal {a b : Rˣ} (hu : IsUnit ((a : R) - b)) {g : GL (Fin 2) R} (h : g * d2 a b = d2 a b * g) :
    ∃ x y, g = d2 x y := by
  have e := congrArg Units.val h
  have e1 := congrFun (congrFun e 0) 1
  have e2 := congrFun (congrFun e 1) 0
  simp [d2_val, mul_apply, Fin.sum_univ_two] at e1 e2
  refine ex_d2 (hu.mul_right_eq_zero.1 ?_) (hu.mul_right_eq_zero.1 ?_)
  · linear_combination -e1
  · linear_combination e2
theorem diagonal_mul_row_zero (a b : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) : ((d2 a b).val * M) 0 = (a : R) • M 0 := by
  ext j; simp [d2_val, mul_apply, Fin.sum_univ_two]
theorem diagonal_mul_row_one (a b : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) : ((d2 a b).val * M) 1 = (b : R) • M 1 := by
  ext j; simp [d2_val, mul_apply, Fin.sum_univ_two]
end ring
end QuaternionJacquetLanglands.DiagonalTorusHeights
end
end
section
open scoped NumberField Quaternion Classical
open NumberField Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ ev reE rationalToAdelicGL₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuadraticPolynomialClasses
section poly
variable {R : Type} [CommRing R]
def qp (t n : R) : R[X] := X ^ 2 - C t * X + C n
theorem qp_eq (t n : R) : qp t n = X ^ 2 + (C (-t) * X + C n) := by
  simp only [qp, map_neg]; ring
theorem quadraticPoly_map {S : Type} [CommRing S] (f : R →+* S) (t n : R) : (qp t n).map f = qp (f t) (f n) := by
  simp [qp]
theorem degree_linear_lt_two (t n : R) : degree (C (-t) * X + C n) < 2 :=
  lt_of_le_of_lt degree_linear_le (by norm_num)
theorem quadraticPoly_monic [Nontrivial R] (t n : R) : (qp t n).Monic := by
  rw [qp_eq]; exact monic_X_pow_add (degree_linear_lt_two t n)
theorem quadraticPoly_natDegree [Nontrivial R] (t n : R) : (qp t n).natDegree = 2 := by
  unfold qp; compute_degree!
theorem quadraticPoly_inj {t n t' n' : R} (h : qp t n = qp t' n') : t = t' ∧ n = n' := by
  have h1 := congrArg (fun p => coeff p 1) h
  have h0 := congrArg (fun p => coeff p 0) h
  simp [qp, coeff_X, coeff_C] at h1 h0
  exact ⟨h1, h0⟩
theorem quadraticPoly_eval₂ (t n r : R) : (qp t n).eval r = r ^ 2 - t * r + n := by simp [qp]
end poly
theorem irr_iff (t n : ℝ) : Irreducible (qp t n) ↔ t ^ 2 - 4 * n < 0 := by
  rw [(quadraticPoly_monic t n).irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [quadraticPoly_natDegree])
    (by rw [quadraticPoly_natDegree]; norm_num), Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h
    by_contra hn
    have hD : 0 ≤ t ^ 2 - 4 * n := not_lt.mp hn
    refine h ((t + √(t ^ 2 - 4 * n)) / 2) ((mem_roots (quadraticPoly_monic t n).ne_zero).mpr ?_)
    have hs := Real.sq_sqrt hD
    rw [IsRoot.def, quadraticPoly_eval₂]
    nlinarith
  · intro h r hr
    have := (mem_roots (quadraticPoly_monic t n).ne_zero).mp hr
    rw [IsRoot.def, quadraticPoly_eval₂] at this
    nlinarith [sq_nonneg (2 * r - t)]
variable {F : Type} [Field F] [NumberField F]
instance ntA : Nontrivial (FiniteAdeles₄ F) := by
  obtain ⟨v⟩ : Nonempty (Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (ev v).domain_nontrivial
theorem algInj : Function.Injective (algebraMap F (FiniteAdeles₄ F)) := (algebraMap F (FiniteAdeles₄ F)).injective
theorem cpG (γ : GL (Fin 2) F) : γ.val.charpoly = qp γ.val.trace γ.val.det := charpoly_fin_two _
def Φ : Matrix (Fin 2) (Fin 2) F →ₐ[F] Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F) := AlgHom.mapMatrix (Algebra.ofId F (FiniteAdeles₄ F))
theorem val_rationalEmbedding_finite (γ : GL (Fin 2) F) : (rationalToAdelicGL₄ F _ γ).2.val = Φ γ.val := rfl
theorem Φ_inj : Function.Injective (Φ (F := F)) := fun a b h => by
  ext i j
  exact algInj (congrFun (congrFun h i) j)
def cmp (t n : F) (h : n ≠ 0) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -n; 1, t] (by simpa [det_fin_two] using h)
theorem cmp_tr (t n : F) (h : n ≠ 0) : (cmp t n h).val.trace = t := by
  simp [cmp, GeneralLinearGroup.mkOfDetNeZero, trace_fin_two]
theorem cmp_det (t n : F) (h : n ≠ 0) : (cmp t n h).val.det = n := by
  simp [cmp, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]
theorem hasCharpoly_empty_of_charpoly_eq (g : FiniteAdelicGL2 F) (P : F[X]) (h : g.val.charpoly = P.map (algebraMap F (FiniteAdeles₄ F))) : SimpleTraceFormula.HasCharpolyAwayFrom ∅ g P := by
  intro w _
  have e : (SimpleTraceFormula.cp w g).val = g.val.map (ev w) := rfl
  rw [e, charpoly_map, h, Polynomial.map_map]
  rfl
theorem adjoin_lin {B : Type} [Ring B] [Algebra F B] (m : B) (t n : F) (h : m * m = t • m - n • 1) (x : B)
    (hx : x ∈ Algebra.adjoin F {m}) : ∃ a c : F, x = algebraMap F B a + c • m := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, 1, by simp [Set.mem_singleton_iff.mp hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, c, rfl⟩ := hx
    obtain ⟨a', c', rfl⟩ := hy
    exact ⟨a + a', c + c', by rw [map_add, add_smul]; abel⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, c, rfl⟩ := hx
    obtain ⟨a', c', rfl⟩ := hy
    refine ⟨a * a' - c * c' * n, a * c' + a' * c + c * c' * t, ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      h]
    module
theorem sq_mat (M : Matrix (Fin 2) (Fin 2) F) : M * M = M.trace • M - M.det • 1 := by
  have := Matrix.aeval_self_charpoly M
  rw [charpoly_fin_two] at this
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at this
  rw [sq] at this
  exact sub_eq_zero.mp (by rw [← this]; abel)
end QuaternionJacquetLanglands.QuadraticPolynomialClasses
end
end
section
open scoped NumberField Quaternion Classical
open NumberField Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ ev reE rationalToAdelicGL₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuadraticPolynomialClasses
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem nonempty_realPlace₂ : Nonempty (RP F) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact ⟨⟨w, IsTotallyReal.isReal w⟩⟩
theorem cpι (hA : Alg) (Q : Quat F) (d : Q.D) :
    (Q.ι d).charpoly = (qp (Q.trd d) (Q.reducedNorm₂ d)).map (algebraMap F (FiniteAdeles₄ F)) := by
  obtain ⟨-, h1, -⟩ := hA F Q
  rw [charpoly_fin_two, quadraticPoly_map, (h1 d).1, (h1 d).2.1]
  rfl
theorem sameCharpoly_iff_trd_nrd (hA : Alg) (Q : Quat F) (γ : GL (Fin 2) F) (d : Q.Dˣ) :
    SameCharpoly Q γ d ↔ Q.trd d = γ.val.trace ∧ Q.reducedNorm₂ d = γ.val.det := by
  unfold SameCharpoly
  rw [cpι hA, cpG]
  constructor
  · intro h
    exact quadraticPoly_inj (Polynomial.map_injective _ algInj h)
  · rintro ⟨a, b⟩
    rw [a, b]
theorem reducedNorm_unit_ne_zero₂ (hA : Alg) (Q : Quat F) (d : Q.Dˣ) : Q.reducedNorm₂ d ≠ 0 := by
  obtain ⟨-, -, h2, h3, -⟩ := hA F Q
  intro h
  have e := (h2 d.val (d⁻¹ : Q.Dˣ).val).1
  have o := (h3 1).2
  rw [map_one] at o
  rw [Units.mul_inv, o, h, zero_mul] at e
  norm_num at e
theorem irr_of (w : RP F) (t n : F) (h : reE w (t ^ 2 - 4 * n) < 0) : Irreducible ((qp t n).map (reE w)) := by
  have e4 : reE w (4 : F) = 4 := map_ofNat (reE w) 4
  rw [quadraticPoly_map, irr_iff]
  simpa [e4] using h
theorem disc_of (w : RP F) (t n : F) (h : Irreducible ((qp t n).map (reE w))) : reE w (t ^ 2 - 4 * n) < 0 := by
  have e4 : reE w (4 : F) = 4 := map_ofNat (reE w) 4
  rw [quadraticPoly_map, irr_iff] at h
  simpa [e4] using h
theorem not_mem_center_of_separable (hA : Alg) (Q : Quat F) (d : Q.D) (hs : (qp (Q.trd d) (Q.reducedNorm₂ d)).Separable) :
    d ∉ (algebraMap F Q.D).range := by
  obtain ⟨-, -, -, h3, -⟩ := hA F Q
  rintro ⟨a, rfl⟩
  rw [(h3 a).1, (h3 a).2] at hs
  have e : qp (2 * a) (a ^ 2) = (X - C a) ^ 2 := by
    simp only [qp, map_mul, map_pow, map_ofNat]; ring
  rw [e] at hs
  have := Polynomial.Separable.of_pow (not_isUnit_X_sub_C a) (by norm_num) hs
  norm_num at this
theorem c1 (hA : Alg) (hE : CMExtensionsEmbedInQuaternion) (Q : Quat F) (γ : GL (Fin 2) F)
    (h : ∀ w : RP F, Irreducible (γ.val.charpoly.map (reE w))) : ∃ d, SameCharpoly Q γ d := by
  obtain ⟨d, ht, hn⟩ := hE F Q γ.val.trace γ.val.det fun w => disc_of w _ _ (by rw [← cpG]; exact h w)
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨-, -, -, h3, -⟩ := hA F Q
    have := (h3 0).2
    rw [map_zero, hn] at this
    exact (GeneralLinearGroup.det_ne_zero γ) (by simpa using this)
  exact ⟨Units.mk0 d hd, (sameCharpoly_iff_trd_nrd hA Q γ _).mpr ⟨ht, hn⟩⟩
theorem c2 (hA : Alg) (Q : Quat F) (d : Q.Dˣ) :
    ∃ γ, SameCharpoly Q γ d ∧ (γ.val.charpoly.Separable → ∀ w : RP F, Irreducible (γ.val.charpoly.map (reE w))) := by
  obtain ⟨-, h1, -⟩ := hA F Q
  have ht := cmp_tr (Q.trd d) (Q.reducedNorm₂ d) (reducedNorm_unit_ne_zero₂ hA Q d)
  have hn := cmp_det (Q.trd d) (Q.reducedNorm₂ d) (reducedNorm_unit_ne_zero₂ hA Q d)
  refine ⟨cmp _ _ (reducedNorm_unit_ne_zero₂ hA Q d), (sameCharpoly_iff_trd_nrd hA Q _ d).mpr ⟨ht.symm, hn.symm⟩, fun hs w => ?_⟩
  rw [cpG, ht, hn] at hs ⊢
  exact irr_of w _ _ ((h1 d).2.2.2.2.2.1 (not_mem_center_of_separable hA Q _ hs) w)
theorem c3 (hA : Alg) (Q : Quat F) (γ : GL (Fin 2) F) (d d' : Q.Dˣ) (h : SameCharpoly Q γ d) (h' : SameCharpoly Q γ d') : IsConj d d' := by
  obtain ⟨e1, e2⟩ := (sameCharpoly_iff_trd_nrd hA Q γ d).mp h
  obtain ⟨e1', e2'⟩ := (sameCharpoly_iff_trd_nrd hA Q γ d').mp h'
  obtain ⟨-, h1, -, h3, -, h5⟩ := hA F Q
  by_cases hc : d.val ∈ (algebraMap F Q.D).range
  · obtain ⟨a, ha⟩ := hc
    have ta : Q.trd d = 2 * a := by rw [← ha]; exact (h3 a).1
    have na : Q.reducedNorm₂ d = a ^ 2 := by rw [← ha]; exact (h3 a).2
    by_cases hc' : d'.val ∈ (algebraMap F Q.D).range
    · obtain ⟨a', ha'⟩ := hc'
      have ta' : Q.trd d' = 2 * a' := by rw [← ha']; exact (h3 a').1
      have : a = a' := by
        have : 2 * a = 2 * a' := by rw [← ta, ← ta', e1, e1']
        simpa using this
      have : d = d' := Units.ext (by rw [← ha, ← ha', this])
      rw [this]
    · exfalso
      obtain ⟨w⟩ := nonempty_realPlace₂ (F := F)
      have := (h1 d').2.2.2.2.2.1 hc' w
      rw [e1', e2', ← e1, ← e2, ta, na] at this
      have z : (2 * a) ^ 2 - 4 * a ^ 2 = 0 := by ring
      rw [z, map_zero] at this
      exact lt_irrefl _ this
  · obtain ⟨x, hx⟩ := (h5 d hc).2 d' (by rw [e1, e1']) (by rw [e2, e2'])
    exact isConj_iff.mpr ⟨x, Units.ext (by simpa using hx.symm)⟩
theorem c4 (hA : Alg) (Q : Quat F) (γ : GL (Fin 2) F) (d : Q.Dˣ) (h : SameCharpoly Q γ d) (w : RP F) :
    Quaternion.normSq (Q.φ w d) = reE w γ.val.det := by
  obtain ⟨-, h1, -⟩ := hA F Q
  rw [← ((sameCharpoly_iff_trd_nrd hA Q γ d).mp h).2]
  exact ((h1 d).2.2.2.2.1 w).1.symm
end QuaternionJacquetLanglands.QuadraticPolynomialClasses
end
end
section
open scoped NumberField Quaternion Classical
open NumberField Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ ev reE rationalToAdelicGL₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuadraticPolynomialClasses
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem conj_lin (y g G : FiniteAdelicGL2 F) (a b : F) :
    (y * g * y⁻¹).val = algebraMap F _ a + b • (y * G * y⁻¹).val ↔ g.val = algebraMap F _ a + b • G.val := by
  have hy : y.val * (y⁻¹).val = 1 := y.mul_inv
  have key : y.val * (algebraMap F _ a + b • G.val) * (y⁻¹).val =
      algebraMap F _ a + b • (y.val * G.val * (y⁻¹).val) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← Algebra.commutes, mul_assoc, hy, mul_one]
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, ← key]
  constructor
  · intro h
    exact (Units.mul_right_inj y).mp ((Units.mul_left_inj y⁻¹).mp h)
  · intro h
    rw [h]
theorem uInj (Q : Quat F) : Function.Injective Q.u := fun a b h =>
  Units.ext (Q.ι.toRingHom.injective (congrArg Units.val h))
theorem exists_rational_of_eq_affine_rational (a b : F) (γ : GL (Fin 2) F) (g : FiniteAdelicGL2 F)
    (h : g.val = algebraMap F _ a + b • (rationalToAdelicGL₄ F _ γ).2.val) : ∃ β : GL (Fin 2) F, g = (rationalToAdelicGL₄ F _ β).2 := by
  have hβ : Φ (algebraMap F _ a + b • γ.val) = g.val := by
    rw [h, map_add, AlgHom.commutes, map_smul]; rfl
  have hd : (algebraMap F _ a + b • γ.val : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
    intro h0
    have e : (Φ (algebraMap F _ a + b • γ.val)).det = algebraMap F (FiniteAdeles₄ F) 0 := by
      rw [← h0]
      exact ((algebraMap F (FiniteAdeles₄ F)).map_det _).symm
    rw [hβ, map_zero] at e
    exact not_isUnit_zero (e ▸ (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, Units.ext (by rw [val_rationalEmbedding_finite]; exact hβ.symm)⟩
theorem c5 (hA : Alg) (hP : SimpleTraceFormula.AdelicToriProperties) (Q : Quat F) (γ : GL (Fin 2) F) (d : Q.Dˣ) (h : SameCharpoly Q γ d)
    (hs : γ.val.charpoly.Separable) : ∃ y : FiniteAdelicGL2 F, Q.u d = y * (rationalToAdelicGL₄ F _ γ).2 * y⁻¹ ∧
      ∀ g : FiniteAdelicGL2 F, Commute g (rationalToAdelicGL₄ F _ γ).2 → (y * g * y⁻¹ ∈ Q.Γ ↔ ∃ b : GL (Fin 2) F, g = (rationalToAdelicGL₄ F _ b).2) := by
  obtain ⟨e1, e2⟩ := (sameCharpoly_iff_trd_nrd hA Q γ d).mp h
  have hs' : (qp (Q.trd d) (Q.reducedNorm₂ d)).Separable := by rw [e1, e2, ← cpG]; exact hs
  have hnc := not_mem_center_of_separable hA Q _ hs'
  obtain ⟨-, h1, -, -, -, h5⟩ := hA F Q
  have heval : γ.val.charpoly.eval 0 ≠ 0 := by
    rw [cpG, quadraticPoly_eval₂]
    simpa using GeneralLinearGroup.det_ne_zero γ
  have hcp : SimpleTraceFormula.HasCharpolyAwayFrom ∅ (rationalToAdelicGL₄ F _ γ).2 γ.val.charpoly := hasCharpoly_empty_of_charpoly_eq _ _ (by
    rw [val_rationalEmbedding_finite]; exact charpoly_map _ _)
  have hcp' : SimpleTraceFormula.HasCharpolyAwayFrom ∅ (Q.u d) γ.val.charpoly := hasCharpoly_empty_of_charpoly_eq _ _ h
  have hP' := (hP F 2 two_pos).1 ∅ γ.val.charpoly ⟨(rationalToAdelicGL₄ F _ γ).2, by simp [SimpleTraceFormula.FiniteAdelicGLAwayFrom₂]⟩ hs heval hcp
  obtain ⟨c, hc⟩ := isConj_iff.mp (hP'.2.2.2 ⟨Q.u d, by simp [SimpleTraceFormula.FiniteAdelicGLAwayFrom₂]⟩ hcp')
  have hc' : c.1 * (rationalToAdelicGL₄ F _ γ).2 * c.1⁻¹ = Q.u d := congrArg Subtype.val hc
  refine ⟨c.1, hc'.symm, fun g hg => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    have comm : Q.u x * Q.u d = Q.u d * Q.u x := by
      have hg' : g * (rationalToAdelicGL₄ F _ γ).2 = (rationalToAdelicGL₄ F _ γ).2 * g := hg
      rw [← hc', hx]
      calc _ = c.1 * (g * (rationalToAdelicGL₄ F _ γ).2) * c.1⁻¹ := by group
        _ = c.1 * ((rationalToAdelicGL₄ F _ γ).2 * g) * c.1⁻¹ := by rw [hg']
        _ = _ := by group
    have comm' : Commute x.val d.val := by
      have : x * d = d * x := uInj Q (by rw [map_mul, map_mul, comm])
      exact congrArg Units.val this
    obtain ⟨a, b, hab⟩ := ((h5 d hnc).1 x.val).mp comm'
    have hv : (c.1 * g * c.1⁻¹).val = algebraMap F _ a + b • (c.1 * (rationalToAdelicGL₄ F _ γ).2 * c.1⁻¹).val := by
      rw [← hx, hc']
      show Q.ι x.val = _ + b • Q.ι d.val
      rw [hab, map_add, AlgHom.commutes, map_smul]
    exact exists_rational_of_eq_affine_rational a b γ g ((conj_lin _ _ _ a b).mp hv)
  · rintro ⟨b, rfl⟩
    have hcomm : b * γ = γ * b := by
      have e : (rationalToAdelicGL₄ F _ b).2.val * (rationalToAdelicGL₄ F _ γ).2.val = (rationalToAdelicGL₄ F _ γ).2.val * (rationalToAdelicGL₄ F _ b).2.val :=
        congrArg Units.val hg
      rw [val_rationalEmbedding_finite, val_rationalEmbedding_finite, ← map_mul, ← map_mul] at e
      exact Units.ext (Φ_inj e)
    obtain ⟨w⟩ := nonempty_realPlace₂ (F := F)
    have hirr : Irreducible γ.val.charpoly := by
      refine Monic.irreducible_of_irreducible_map (reE w) _ (charpoly_monic _) ?_
      rw [cpG, ← e1, ← e2]
      exact irr_of w _ _ ((h1 d).2.2.2.2.2.1 hnc w)
    have hb := ((hP F 2 two_pos).2.2.2 1 one_pos γ hirr).2.2.2.1 b
    obtain ⟨a, c', hac⟩ := adjoin_lin γ.val _ _ (sq_mat _) _ (hb.mp hcomm)
    have hv : (rationalToAdelicGL₄ F _ b).2.val = algebraMap F _ a + c' • (rationalToAdelicGL₄ F _ γ).2.val := by
      rw [val_rationalEmbedding_finite, hac, map_add, AlgHom.commutes, map_smul]; rfl
    have hy := (conj_lin c.1 _ _ a c').mpr hv
    rw [hc'] at hy
    have hι : Q.ι (algebraMap F _ a + c' • d.val) = (c.1 * (rationalToAdelicGL₄ F _ b).2 * c.1⁻¹).val := by
      rw [hy, map_add, AlgHom.commutes, map_smul]; rfl
    have hx : algebraMap F Q.D a + c' • d.val ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hι
      exact Units.ne_zero _ hι.symm
    exact ⟨Units.mk0 _ hx, Units.ext hι⟩
theorem cls (hA : Alg) (hE : CMExtensionsEmbedInQuaternion) (hP : SimpleTraceFormula.AdelicToriProperties) : ConjugacyClassMatching := by
  intro F _ _ _ Q
  exact ⟨c1 hA hE Q, c2 hA Q, c3 hA Q, c4 hA Q, c5 hA hP Q⟩
end QuaternionJacquetLanglands.QuadraticPolynomialClasses
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter Function Set
open SimpleTraceFormula SimpleTraceFormula.BruhatQuotientIntegral
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.G1
theorem lintegral_withDensity_eq_lintegral_mul_right {X : Type} [MeasurableSpace X] {m : Measure X} {w G : X → ℝ≥0∞} (mw : Measurable w) (hG : Measurable G) :
    ∫⁻ x, G x ∂m.withDensity w = ∫⁻ x, G x * w x ∂m := by
  rw [lintegral_withDensity_eq_lintegral_mul _ mw hG]; simp only [Pi.mul_apply, mul_comm]
theorem int_wd {X : Type} [MeasurableSpace X] {m : Measure X} {w : X → ℝ≥0∞} {F : X → ℂ} (mw : Measurable w)
    (mF : Measurable F) (h : ∫⁻ x, ‖F x‖ₑ * w x ∂m < ⊤) :
    Integrable F (m.withDensity w) ∧ ∫ x, F x ∂m.withDensity w = ∫ x, F x * ((w x).toReal : ℝ) ∂m := by
  refine ⟨⟨mF.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ mw mF.enorm]
    simpa only [Pi.mul_apply, mul_comm] using h
  have ms : MeasurableSet {x | F x ≠ 0} := (mF (measurableSet_singleton 0)).compl
  have fin : ∀ᵐ x ∂m.restrict {x | F x ≠ 0}, w x < ⊤ := by
    rw [ae_restrict_iff' ms]
    filter_upwards [ae_lt_top (mF.enorm.mul mw) h.ne] with x hx h0
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [Pi.mul_apply, hc, ENNReal.mul_top (by simpa using h0)] at hx
    exact lt_irrefl _ hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | F x ≠ 0}) (fun x hx => by simpa using hx),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | F x ≠ 0}) (μ := m)
      (fun x hx => by simp at hx; simp [hx]),
    restrict_withDensity ms, integral_withDensity_eq_integral_toReal_smul mw fin]
  simp only [Complex.real_smul, mul_comm]
variable {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] {ν : Measure T} [IsTwoSidedHaarMeasure ν] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {i : T →* H}
theorem weighted_unfolding_lattice (hi : Continuous i) {a₀ : H → ℝ≥0∞} (ha₀ : IsBruhatFunction i ν a₀) {Λ : Subgroup T} [Countable Λ] {E : Set T}
    (hE : IsFundamentalDomain Λ E ν) {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ)
    {R : Type} [Countable R] (r : R → H) (e : R × Λ ≃ Γ) (he : ∀ p, (e p : H) = (i p.2)⁻¹ * r p.1)
    {W : H → ℝ≥0∞} (mW : Measurable W) (iW : ∀ γ ∈ Γ, ∀ x, W (γ * x) = W x)
    {G : H → ℝ≥0∞} (hG : Measurable G) (iG : SimpleTraceFormula.Inv i G) :
    ∑' ρ, ∫⁻ x in D, G (r ρ * x) * W x ∂μ = ∫⁻ x, G x * ∫⁻ t in E, W (i t * x) ∂ν ∂qm i ν μ := by
  have ha := bru_epsilon ha₀
  set a := Classical.epsilon (IsBruhatFunction i ν) with ea
  let c : H → ℝ≥0∞ := fun x => ∫⁻ t in E, a ((i t)⁻¹ * x) ∂ν
  have mc : Measurable c := (ha.1.comp (mact' hi)).lintegral_prod_right'
  have mw : Measurable fun x => ∫⁻ t in E, W (i t * x) ∂ν := (mW.comp (measurable_hom_mul hi)).lintegral_prod_right'
  have s1 : ∀ x, ∑' l : Λ, c ((i l)⁻¹ * x) = 1 := fun x => by
    rw [← ha.2 x, ← lintegral_inv_eq_self, hE.lintegral_eq_tsum'']
    refine tsum_congr fun l => lintegral_congr fun t => ?_
    simp [Subgroup.smul_def, mul_assoc]
  have iG' : ∀ t x, G ((i t)⁻¹ * x) = G x := fun t x => by rw [← map_inv, iG]
  have h1 : ∫⁻ x, G x * W x * c x ∂μ = ∫⁻ x, G x * ∫⁻ t in E, W (i t * x) ∂ν ∂qm i ν μ := by
    have e1 : ∀ x, G x * W x * c x = ∫⁻ t in E, G x * W x * a ((i t)⁻¹ * x) ∂ν := fun x =>
      (lintegral_const_mul _ (ha.1.comp (Continuous.measurable (by fun_prop)))).symm
    have e2 : ∀ x, (G x * ∫⁻ t in E, W (i t * x) ∂ν) * a x = ∫⁻ t in E, G x * a x * W (i t * x) ∂ν := fun x => by
      rw [mul_right_comm]
      exact (lintegral_const_mul _ (mW.comp (Continuous.measurable (by fun_prop)))).symm
    rw [qm, ← ea, lintegral_withDensity_eq_lintegral_mul_right (G := fun x => G x * ∫⁻ t in E, W (i t * x) ∂ν) ha.1 (hG.mul mw)]
    simp only [e1, e2]
    rw [lintegral_lintegral_swap (((hG.mul mW).comp measurable_fst).mul (ha.1.comp (mact' hi))).aemeasurable,
      lintegral_lintegral_swap (μ := μ) (f := fun x t => G x * a x * W (i t * x)) 
        (((hG.mul ha.1).comp measurable_fst).mul (mW.comp (measurable_hom_mul hi))).aemeasurable]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_mul_left_eq_self (fun x => G x * W x * a ((i t)⁻¹ * x)) (i t)]
    refine lintegral_congr fun x => ?_
    simp only [iG t x, inv_mul_cancel_left]; ring
  rw [← h1, hD.lintegral_eq_tsum'', ← e.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun ρ => ?_
  rw [← lintegral_tsum]
  · refine lintegral_congr fun x => ?_
    simp only [Subgroup.smul_def, smul_eq_mul, iW _ (e _).2]
    simp only [he, mul_assoc _ (r ρ), iG']
    rw [ENNReal.tsum_mul_left, s1, mul_one]
  · exact fun l => (((hG.mul mW).mul mc).comp (measurable_const_mul _)).aemeasurable
theorem hasSum_weighted_orbital_integral (hi : Topology.IsClosedEmbedding i) {Γ : Subgroup H} [Countable Γ] {D : Set H}
    (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ}
    (mφ : Measurable φ) {Λ : Subgroup T} {E : Set T} {δ : H} (hE : IsFundamentalDomain Λ E ν)
    (hδ : δ ∈ Γ) (hT : ∀ t, (i t)⁻¹ * δ * i t = δ) (hΛ : ∀ b, b ∈ Λ.map i ↔ b ∈ Γ ∧ b⁻¹ * δ * b = δ)
    {W : H → ℝ≥0∞} (mW : Measurable W) (iW : ∀ γ ∈ Γ, ∀ x, W (γ * x) = W x)
    (hI : ∫⁻ x, ‖φ (x⁻¹ * δ * x)‖ₑ * ∫⁻ t in E, W (i t * x) ∂ν ∂qm i ν μ < ⊤) :
    ∑' γ : orb Γ (MonoidHom.id H) δ, ∫⁻ x, ‖φ (x⁻¹ * γ.1 * x)‖ₑ ∂(μ.restrict D).withDensity W ≠ ⊤ ∧
    HasSum (fun γ : orb Γ (MonoidHom.id H) δ => ∫ x, φ (x⁻¹ * γ.1 * x) ∂(μ.restrict D).withDensity W)
      (∫ x, φ (x⁻¹ * δ * x) * ((∫⁻ t in E, W (i t * x) ∂ν).toReal : ℝ) ∂qm i ν μ) := by
  obtain ⟨a, ha⟩ := exists_bru₂ (ν := ν) hi
  have hm : ∀ l : Λ, i l ∈ Γ := fun l => ((hΛ _).1 ⟨l, l.2, rfl⟩).1
  have : Countable Λ := Injective.countable (f := fun l : Λ => (⟨i l, hm l⟩ : Γ))
    fun l l' h => Subtype.ext (hi.injective (congrArg Subtype.val h))
  have : Countable (orb Γ (MonoidHom.id H) δ) := by unfold orb; infer_instance
  choose r hr er using fun γ : orb Γ (MonoidHom.id H) δ => γ.2
  simp only [MonoidHom.id_apply] at er
  let F : H → ℂ := fun x => φ (x⁻¹ * δ * x)
  have mF : Measurable F := mφ.comp (Continuous.measurable (by fun_prop))
  have act : ∀ b x : H, (b * x)⁻¹ * δ * (b * x) = x⁻¹ * (b⁻¹ * δ * b) * x := fun b x => by
    simp [mul_assoc]
  have iF : SimpleTraceFormula.Inv i F := fun t x => by simp only [F, act, hT]
  have eF : ∀ (γ : orb Γ (MonoidHom.id H) δ) x, φ (x⁻¹ * γ.1 * x) = F (r γ * x) := fun γ x => by
    simp only [F, act, er]
  let e : orb Γ (MonoidHom.id H) δ × Λ → Γ := fun p => ⟨(i p.2)⁻¹ * r p.1, Γ.mul_mem (Γ.inv_mem (hm _)) (hr _)⟩
  have eb : Bijective e := by
    refine ⟨fun p q h => ?_, fun g => ?_⟩
    · have h : (i p.2)⁻¹ * r p.1 = (i q.2)⁻¹ * r q.1 := congrArg Subtype.val h
      have h1 : p.1 = q.1 := by
        refine Subtype.ext (Subtype.ext ?_)
        have := act (i p.2)⁻¹ (r p.1)
        rw [h, act, ← map_inv i p.2.1, ← map_inv i q.2.1, hT, hT] at this
        rw [er, er, this]
      rw [h1, mul_left_inj, inv_inj] at h
      exact Prod.ext h1 (Subtype.ext (hi.injective h))
    · let γ : orb Γ (MonoidHom.id H) δ :=
        ⟨⟨g.1⁻¹ * δ * g, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem g.2) hδ) g.2⟩, g, g.2, rfl⟩
      obtain ⟨l, hl, el⟩ := (hΛ (r γ * g⁻¹)).2 ⟨Γ.mul_mem (hr _) (Γ.inv_mem g.2), by
        rw [act, ← er]; simp [γ, mul_assoc]⟩
      exact ⟨(γ, ⟨l, hl⟩), Subtype.ext (by simp [e, el])⟩
  have mw : Measurable fun x => ∫⁻ t in E, W (i t * x) ∂ν := (mW.comp (measurable_hom_mul hi.continuous)).lintegral_prod_right'
  have L : ∀ {G : H → ℝ≥0∞}, Measurable G → SimpleTraceFormula.Inv i G →
      ∑' γ, ∫⁻ x, G (r γ * x) ∂(μ.restrict D).withDensity W = ∫⁻ x, G x * ∫⁻ t in E, W (i t * x) ∂ν ∂qm i ν μ :=
    fun {G} hG iG => by
      rw [← weighted_unfolding_lattice hi.continuous ha hE hD r (Equiv.ofBijective e eb) (fun _ => rfl) mW iW hG iG]
      exact tsum_congr fun γ => lintegral_withDensity_eq_lintegral_mul_right mW (hG.comp (measurable_const_mul _))
  simp only [eF]
  refine ⟨?_, ?_⟩
  · rw [L mF.enorm fun t x => congrArg enorm (iF t x)]
    exact hI.ne
  · have := of_lint (m := Measure.sum fun γ => ((μ.restrict D).withDensity W).map (r γ * ·))
      (m' := (qm i ν μ).withDensity fun x => ∫⁻ t in E, W (i t * x) ∂ν) mF mF ENNReal.one_ne_top
      fun g hg => by
        rw [lintegral_sum_measure, one_mul, lintegral_withDensity_eq_lintegral_mul_right (G := fun x => g (F x)) mw (hg.comp mF),
          ← L (G := fun x => g (F x)) (hg.comp mF) fun t x => congrArg g (iF t x)]
        exact tsum_congr fun γ => lintegral_map (hg.comp mF) (measurable_const_mul _)
    have k := int_wd mw mF hI
    have h := hasSum_integral_measure (this.1 k.1)
    rw [this.2.2, k.2] at h
    simp only [integral_map (measurable_const_mul _).aemeasurable mF.aestronglyMeasurable] at h
    simpa using h
end QuaternionJacquetLanglands.G1
namespace QuaternionJacquetLanglands
open G1
theorem weightedGeometricSide_holds : WeightedGeometricSide := by
  intro H _ _ _ _ μ _ Γ _ D hD φ W mφ mW W0 iW ι _ T _ ν _ E δ h hinj hsup
  have cz : ∀ k b, b ∈ T k ↔ b⁻¹ * δ k * b = δ k := fun k b => by
    rw [(h k).2.2.2.1, SimpleTraceFormula.ElementCentralizer, Subgroup.mem_centralizer_singleton_iff, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]
  have h1 := fun k => hasSum_weighted_orbital_integral (i := (T k).subtype) (W := fun x => ENNReal.ofReal (W x))
    (h k).1.isClosedEmbedding_subtypeVal hD mφ (h k).2.1 (h k).2.2.1 (fun t => (cz k t).1 t.2)
    (fun b => by rw [Subgroup.subgroupOf_map_subtype, Subgroup.mem_inf, cz]) mW.ennreal_ofReal
    (fun γ hγ x => by rw [iW γ hγ]) (h k).2.2.2.2
  have : ∀ k, Countable (orb Γ (MonoidHom.id H) (δ k)) := fun k => by unfold orb; infer_instance
  let s : (Σ k, orb Γ (MonoidHom.id H) (δ k)) → Γ := fun p => p.2.1
  have si : Injective s := by
    rintro ⟨k, γ, b, hb, e⟩ ⟨k', γ', b', hb', e'⟩ (rfl : γ = γ')
    obtain rfl : k = k' := hinj k k' (b * b'⁻¹) (Γ.mul_mem hb (Γ.inv_mem hb')) (by
      simp only [MonoidHom.id_apply] at e e'
      have : δ k = b * (b'⁻¹ * δ k' * b') * b⁻¹ := by rw [← e', e]; group
      rw [this]; group)
    rfl
  have e : ∀ x, AutomorphicKernel Γ φ x x = ∑' p, φ (x⁻¹ * s p * x) := fun x =>
    (si.tsum_eq (f := fun γ : Γ => φ (x⁻¹ * γ * x)) fun γ hγ => by
      obtain ⟨k, hk⟩ := hsup γ γ.2 x hγ
      exact ⟨⟨k, γ, hk⟩, rfl⟩).symm
  have := hasSum_int (μ := (μ.restrict D).withDensity fun x => ENNReal.ofReal (W x))
    (F := fun p x => φ (x⁻¹ * s p * x))
    (fun p => mφ.comp (Continuous.measurable (by fun_prop))) (by
      rw [ENNReal.tsum_sigma', tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun k _ => (h1 k).1)
  have f := (this.sigma fun k => (h1 k).2).unique (hasSum_fintype _)
  rw [integral_withDensity_eq_integral_toReal_smul mW.ennreal_ofReal (by simp)] at f
  simp only [ENNReal.toReal_ofReal (W0 _), Complex.real_smul, ← e] at f
  rw [f]
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae (.of_forall fun x => ?_)
  have : ∫ t in E k, W (t.1 * x) ∂ν k = (∫⁻ t in E k, ENNReal.ofReal (W (t.1 * x)) ∂ν k).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun t => W0 _)
      (mW.comp (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  simp only [this, Subgroup.coe_subtype]
end QuaternionJacquetLanglands
end
end
section
open scoped Classical ENNReal NNReal Pointwise SimpleTraceFormula
open MeasureTheory Filter Matrix Topology Set NumberField Polynomial
open SimpleTraceFormula (ElementCentralizer cp IsTwistedConjProperMod FiniteAdelicGLAwayFrom₂ GF Gam)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ ev reE coE abI adelicDet principalIdele₂ IdeleGroup₃ scA aI)
open Subgroup (mem_centralizer_singleton_iff)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.DiagonalTorusHeights
theorem proper_centralizer_mul_central {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {g z : H} (hz : ∀ x, z * x = x * z)
    (h : IsTwistedConjProperMod (ElementCentralizer g).subtype id g) : IsTwistedConjProperMod (ElementCentralizer (g * z)).subtype id (g * z) := by
  intro Q hQ
  obtain ⟨C, hC, e⟩ := h _ (hQ.image (continuous_mul_const z⁻¹))
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨t, q, hq, r⟩ := e x ⟨_, hx, by
    show x⁻¹ * (g * z) * x * z⁻¹ = x⁻¹ * g * x
    rw [← mul_assoc x⁻¹, mul_assoc _ z, hz, ← mul_assoc, mul_inv_cancel_right]⟩
  refine ⟨⟨t.1, mem_centralizer_singleton_iff.2 ?_⟩, q, hq, r⟩
  rw [← mul_assoc, mem_centralizer_singleton_iff.1 t.2, mul_assoc, mul_assoc, hz]
variable {F : Type} [Field F] [NumberField F]
theorem prp_centralizer_ratG_of_separable (h : SimpleTraceFormula.AdelicToriProperties) {γ : GL (Fin 2) F} (hsep : γ.val.charpoly.Separable) :
    IsTwistedConjProperMod (ElementCentralizer (rationalToAdelicGL₄ F (Fin 2) γ)).subtype id (rationalToAdelicGL₄ F (Fin 2) γ) := by
  set G := rationalToAdelicGL₄ F (Fin 2) γ
  have em : ∀ g : GF F 2, g ∈ FiniteAdelicGLAwayFrom₂ 2 (∅ : Finset (Pl F)) := fun g => by simp [FiniteAdelicGLAwayFrom₂]
  have h0 : γ.val.charpoly.eval 0 ≠ 0 := by
    rw [eval_charpoly, map_zero, zero_sub, det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((isUnit_iff_isUnit_det _).1 γ.isUnit).ne_zero
  have A2 := ((h F 2 two_pos).2.1 G.1 (fun w => by
      rw [show (G.1.1 w).val = γ.val.map _ from rfl, charpoly_map]; exact hsep.map)
    (fun w => by rw [show (G.1.2 w).val = γ.val.map _ from rfl, charpoly_map]; exact hsep.map)).1
  set G2 : FiniteAdelicGLAwayFrom₂ 2 (∅ : Finset (Pl F)) := ⟨G.2, em _⟩
  have A1 := ((h F 2 two_pos).1 ∅ γ.val.charpoly G2 hsep h0 (fun w _ => by
      rw [show (cp w G2.1).val = γ.val.map (algebraMap F (Fv F w)) from rfl, charpoly_map])).1
  have hcl : IsClosed (FiniteAdelicGLAwayFrom₂ 2 (∅ : Finset (Pl F)) : Set (GF F 2)) := by
    convert isClosed_univ; ext g; simp [em]
  intro Q hQ
  obtain ⟨Q1, hQ1, e1⟩ := A2 _ (hQ.image continuous_fst)
  obtain ⟨Q2, hQ2, e2⟩ := A1 _ (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (hQ.image continuous_snd))
  refine ⟨Q1 ×ˢ (Subtype.val '' Q2), hQ1.prod (hQ2.image continuous_subtype_val), fun x hx => ?_⟩
  obtain ⟨t1, q1, hq1, r1⟩ := e1 x.1 ⟨_, hx, rfl⟩
  obtain ⟨t2, q2, hq2, r2⟩ := e2 ⟨x.2, em _⟩ ⟨_, hx, rfl⟩
  have ht1 := mem_centralizer_singleton_iff.1 t1.2
  have ht2 := congrArg Subtype.val (mem_centralizer_singleton_iff.1 t2.2)
  exact ⟨⟨(t1.1, t2.1.1), mem_centralizer_singleton_iff.2 (Prod.ext ht1 ht2)⟩, (q1, q2.1),
    ⟨hq1, q2, hq2, rfl⟩, Prod.ext r1 (congrArg Subtype.val r2)⟩
theorem separable_charpoly_dia {a b : Fˣ} (h : a ≠ b) : (diagonalUnit₄ a b).val.charpoly.Separable := by
  have : (diagonalUnit₄ a b).val.charpoly = (X - C (a : F)) * (X - C (b : F)) := by
    rw [charpoly_fin_two]; simp [diagonalUnit₄]; ring
  rw [this]
  exact separable_X_sub_C.mul separable_X_sub_C
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Units.val_injective.ne h)).isUnit)
def dA (a b : IdeleGroup₃ F) : AdelicGL2₂ F := ((fun w => d2 (a.1.1 w) (b.1.1 w), fun w => d2 (a.1.2 w) (b.1.2 w)), d2 a.2 b.2)
theorem adelicDiagonal_mul (a b a' b' : IdeleGroup₃ F) : dA (a * a') (b * b') = dA a b * dA a' b' :=
  Prod.ext (Prod.ext (funext fun _ => d2_mul _ _ _ _) (funext fun _ => d2_mul _ _ _ _)) (d2_mul _ _ _ _)
theorem adelicDiagonal_mul_comm (a b a' b' : IdeleGroup₃ F) : dA a b * dA a' b' = dA a' b' * dA a b := by
  rw [← adelicDiagonal_mul, ← adelicDiagonal_mul, mul_comm a, mul_comm b]
theorem detA_dA (a b : IdeleGroup₃ F) : adelicDet (dA a b) = a * b :=
  Prod.ext (Prod.ext (funext fun _ => d2_det _ _) (funext fun _ => d2_det _ _)) (d2_det _ _)
theorem dA_self_eq_scA (a : IdeleGroup₃ F) : dA a a = scA a :=
  Prod.ext (Prod.ext (funext fun _ => d2_sc _) (funext fun _ => d2_sc _)) (d2_sc _)
theorem dA_ratI_eq_ratG (a b : Fˣ) : dA (principalIdele₂ F a) (principalIdele₂ F b) = rationalToAdelicGL₄ F _ (d2 a b) :=
  Prod.ext (Prod.ext (funext fun w => (d2_map (reE w) a b).symm) (funext fun w => (d2_map (coE w) a b).symm))
    (d2_map (algebraMap F (FiniteAdeles₄ F)) a b).symm
theorem continuous_dA : Continuous fun p : IdeleGroup₃ F × IdeleGroup₃ F => dA p.1 p.2 :=
  ((continuous_pi fun w => d2_cont.comp (f := fun p : IdeleGroup₃ F × IdeleGroup₃ F => (p.1.1.1 w, p.2.1.1 w)) (by fun_prop)).prodMk
    (continuous_pi fun w => d2_cont.comp (f := fun p : IdeleGroup₃ F × IdeleGroup₃ F => (p.1.1.2 w, p.2.1.2 w)) (by fun_prop))).prodMk
    (d2_cont.comp (f := fun p : IdeleGroup₃ F × IdeleGroup₃ F => (p.1.2, p.2.2)) (by fun_prop))
theorem sc_zpow (z : IdeleGroup₃ F) (k : ℤ) : (scA z : AdelicGL2₂ F) ^ k = scA (z ^ k) := (map_zpow AutomorphicRepresentationsGL.scH z k).symm
theorem rational_diagonal_mul_scalar_zpow (a b : Fˣ) (z : IdeleGroup₃ F) (k : ℤ) :
    rationalToAdelicGL₄ F _ (d2 a b) * scA z ^ k = dA (principalIdele₂ F a * z ^ k) (principalIdele₂ F b * z ^ k) := by
  rw [adelicDiagonal_mul, dA_ratI_eq_ratG, dA_self_eq_scA, sc_zpow]
theorem _root_.IsUnit.mono_eq {M : Type} [Monoid M] {a b : M} (h : IsUnit a) (e : a = b) : IsUnit b := e ▸ h
theorem mem_A {a b : Fˣ} (h : a ≠ b) (k : ℤ) (t : AdelicGL2₂ F) : t ∈ ElementCentralizer (el (diagonalUnit₄ a b) k) ↔ ∃ x y, t = dA x y := by
  rw [mem_centralizer_singleton_iff]
  refine ⟨fun e => ?_, ?_⟩
  · have e' : t * rationalToAdelicGL₄ F _ (d2 a b) = rationalToAdelicGL₄ F _ (d2 a b) * t := by
      rw [el, sc_zpow, mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm _ t, ← mul_assoc, ← mul_assoc] at e
      exact mul_right_cancel e
    have u : IsUnit ((a : F) - b) := (sub_ne_zero.2 (Units.val_injective.ne h)).isUnit
    rw [← dA_ratI_eq_ratG] at e'
    choose x1 y1 e1 using fun w => exists_eq_diagonal_of_commute_diagonal (a := (principalIdele₂ F a).1.1 w) (b := (principalIdele₂ F b).1.1 w)
      (u.map (reE w) |>.mono_eq (map_sub _ _ _)) (congrFun (congrArg (·.1.1) e') w)
    choose x2 y2 e2 using fun w => exists_eq_diagonal_of_commute_diagonal (a := (principalIdele₂ F a).1.2 w) (b := (principalIdele₂ F b).1.2 w)
      (u.map (coE w) |>.mono_eq (map_sub _ _ _)) (congrFun (congrArg (·.1.2) e') w)
    obtain ⟨x3, y3, e3⟩ := exists_eq_diagonal_of_commute_diagonal (a := (principalIdele₂ F a).2) (b := (principalIdele₂ F b).2)
      (u.map (algebraMap F (FiniteAdeles₄ F)) |>.mono_eq (map_sub _ _ _)) (congrArg (·.2) e')
    exact ⟨((x1, x2), x3), ((y1, y2), y3), Prod.ext (Prod.ext (funext e1) (funext e2)) e3⟩
  · rintro ⟨x, y, rfl⟩
    rw [el, show diagonalUnit₄ a b = d2 a b from rfl, rational_diagonal_mul_scalar_zpow, adelicDiagonal_mul_comm]
theorem isClosed_adelicCentralizer (g : AdelicGL2₂ F) : IsClosed (ElementCentralizer g : Set (AdelicGL2₂ F)) := by
  have : (ElementCentralizer g : Set (AdelicGL2₂ F)) = {x | x * g = g * x} := by ext x; exact mem_centralizer_singleton_iff
  rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
theorem proper_centralizer_latticeElement_diagonal (hA : SimpleTraceFormula.AdelicToriProperties) {a b : Fˣ} (h : a ≠ b) (k : ℤ) : IsTwistedConjProperMod (ElementCentralizer (el (diagonalUnit₄ a b) k)).subtype id (el (diagonalUnit₄ a b) k) :=
  proper_centralizer_mul_central (fun x => by rw [sc_zpow, AutomorphicRepresentationsGL.adelicScalar_comm]) (prp_centralizer_ratG_of_separable hA (separable_charpoly_dia h))
theorem cnt (s : SimpleTraceFormula.Soft F 2) (T : Subgroup (AdelicGL2₂ F)) : Countable ((ΓA F).subgroupOf T) := by
  have := s.cnt (Real.log 2)
  exact Function.Injective.countable (f := fun y : (ΓA F).subgroupOf T => (⟨y.1.1, y.2⟩ : ΓA F))
    fun a b e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
theorem l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ex_fd (s : SimpleTraceFormula.Soft F 2) (g : AdelicGL2₂ F) (ν : Measure (ElementCentralizer g)) :
    ∃ E, IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer g)) E ν := by
  have := s.lgA
  have : LocallyCompactSpace (ElementCentralizer g) := (isClosed_adelicCentralizer g).locallyCompactSpace
  have := cnt s (ElementCentralizer g)
  have : DiscreteTopology ((ΓA F).subgroupOf (ElementCentralizer g)) := SymplecticTransfer.disc_of_inter (S := ((ΓA F).subgroupOf (ElementCentralizer g) : Set (ElementCentralizer g)))
    fun C hC => ((s.disc two_pos _ l2 _ (hC.image continuous_subtype_val)).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨⟨y, hy.1, rfl⟩, hy.2⟩
  obtain ⟨E, -, -, hfd⟩ := UnitaryTraceComparison.AdelicTopologyLemmas.exists_fd ((ΓA F).subgroupOf (ElementCentralizer g)) MeasurableSet.univ fun u => ⟨1, one_mem _, trivial⟩
  exact ⟨E, hfd ν⟩
theorem dpos : (0 : ℝ) < AutomorphicRepresentationsGL.dK F := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos (K := F)
def lg (x : IdeleGroup₃ F) : ℝ := Real.log (abI x)
theorem logIdeleNorm_mul (x y : IdeleGroup₃ F) : lg (x * y) = lg x + lg y := by
  rw [lg, AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']; rfl
theorem logIdeleNorm_rational (q : Fˣ) : lg (principalIdele₂ F q) = 0 := by simp [lg, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]
theorem logIdeleNorm_archimedeanExp (t : ℝ) : lg (aI t : IdeleGroup₃ F) = AutomorphicRepresentationsGL.dK F * t := by simp [lg, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar]
theorem logIdeleNorm_zpow (x : IdeleGroup₃ F) (k : ℤ) : lg (x ^ k) = k * lg x := by
  have := map_zpow (MonoidHom.mk' (fun x : IdeleGroup₃ F => Multiplicative.ofAdd (lg x)) fun a b => by rw [logIdeleNorm_mul]; rfl) x k
  simpa using congrArg Multiplicative.toAdd this
theorem exists_compact_of_log_norm_mem_Icc (a b : ℝ) : ∃ C : Set (IdeleGroup₃ F), IsCompact C ∧ ∀ x, lg x ∈ Icc a b → ∃ q : Fˣ, principalIdele₂ F q * x ∈ C := by
  obtain ⟨C, hC, -, h⟩ := AutomorphicRepresentationsGL.idele1_cpt (K := F)
  have d := dpos (F := F)
  refine ⟨_, hC.mul ((isCompact_Icc (a := a) (b := b)).image (f := fun t => (aI (t / AutomorphicRepresentationsGL.dK F) : IdeleGroup₃ F))
    (AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele.comp (continuous_id.div_const _))), fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := h (x * (aI (lg x / AutomorphicRepresentationsGL.dK F))⁻¹) (by
    rw [AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.ideleNorm_inv, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, mul_div_cancel₀ _ d.ne', lg, Real.exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ _),
      mul_inv_cancel₀ (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne'])
  exact ⟨q, _, hq, _, ⟨_, hx, rfl⟩, by simp [mul_assoc]⟩
theorem cover (a b : ℝ) : ∃ Q : Set (AdelicGL2₂ F), IsCompact Q ∧ ∀ x y : IdeleGroup₃ F, lg x - lg y ∈ Icc a b →
    ∃ x' y', dA x' y' ∈ ΓA F ∧ dA x' y' * dA x y ∈ Q := by
  set c : ℝ := AutomorphicRepresentationsGL.dK F * Real.log 2 with hc
  have c0 : 0 < c := mul_pos dpos l2
  obtain ⟨C, hC, h⟩ := exists_compact_of_log_norm_mem_Icc (F := F) a (b + c)
  obtain ⟨C', hC', h'⟩ := exists_compact_of_log_norm_mem_Icc (F := F) 0 c
  refine ⟨_, (hC.prod hC').image continuous_dA, fun x y hx => ?_⟩
  set m := ⌊lg y / c⌋
  have m1 : (m : ℝ) * c ≤ lg y := by have := Int.floor_le (lg y / c); rwa [le_div_iff₀ c0] at this
  have m2 : lg y < ((m : ℝ) + 1) * c := by have := Int.lt_floor_add_one (lg y / c); rwa [div_lt_iff₀ c0] at this
  have e : lg ((aI (Real.log 2) : IdeleGroup₃ F) ^ (-m)) = -(m * c) := by rw [logIdeleNorm_zpow, logIdeleNorm_archimedeanExp]; push_cast; ring
  obtain ⟨q, hq⟩ := h (aI (Real.log 2) ^ (-m) * x) (by
    rw [logIdeleNorm_mul, e]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨q', hq'⟩ := h' (aI (Real.log 2) ^ (-m) * y) (by rw [logIdeleNorm_mul, e]; exact ⟨by linarith, by linarith⟩)
  refine ⟨principalIdele₂ F q * aI (Real.log 2) ^ (-m), principalIdele₂ F q' * aI (Real.log 2) ^ (-m), ?_, (_, _), ⟨hq, hq'⟩, ?_⟩
  · rw [← rational_diagonal_mul_scalar_zpow]
    exact mul_mem (Subgroup.mem_sup_left (MonoidHom.mem_range.2 ⟨_, rfl⟩))
      (Subgroup.mem_sup_right (zpow_mem (Subgroup.mem_zpowers _) _))
  · rw [← adelicDiagonal_mul, mul_assoc, mul_assoc]
theorem exists_rational_of_adelicDiagonal_mem_lattice (s : SimpleTraceFormula.Soft F 2) (w : RP F) {x y : IdeleGroup₃ F} (h : dA x y ∈ ΓA F) :
    ∃ (a b : Fˣ) (z : IdeleGroup₃ F), dA x y = dA (principalIdele₂ F a * z) (principalIdele₂ F b * z) := by
  obtain ⟨⟨g, k⟩, e, -⟩ := (s.mem two_pos _ l2 _).1 h
  have e' : rationalToAdelicGL₄ F _ g = dA (x * (aI (Real.log 2) ^ k)⁻¹) (y * (aI (Real.log 2) ^ k)⁻¹) := by
    rw [adelicDiagonal_mul, e, dA_self_eq_scA, AutomorphicRepresentationsGL.adelicScalar_inv, sc_zpow, mul_inv_cancel_right]
  have e2 := congrArg (fun t : AdelicGL2₂ F => (t.1.1 w).val) e'
  obtain ⟨a, b, rfl⟩ := ex_d2 (g := g) ((map_eq_zero (reE w)).1 (congrFun (congrFun e2 0) 1))
    ((map_eq_zero (reE w)).1 (congrFun (congrFun e2 1) 0))
  exact ⟨a, b, _, e.trans (rational_diagonal_mul_scalar_zpow _ _ _ _)⟩
end QuaternionJacquetLanglands.DiagonalTorusHeights
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂ TwistedOrbitalIntegral₂)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.EllipticClassComparison
open Subgroup (mem_centralizer_singleton_iff)
theorem pi_smul {ι : Type} [Fintype ι] (c : ι → NNReal) :
    Measure.pi (fun u => c u • (volume : Measure ℝ)) = (∏ u, c u) • (volume : Measure (ι → ℝ)) := by
  have : ∀ u, SigmaFinite (c u • (volume : Measure ℝ)) := fun u => by infer_instance
  refine Measure.pi_eq (μ := fun u => c u • (volume : Measure ℝ)) fun s hs => ?_
  rw [volume_pi, Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, ENNReal.ofNNReal_finsetProd]
theorem map_core {T T' T₁ T₁' Z ι : Type} [Fintype ι] {T₂ : ι → Type} [MeasurableSpace T] [MeasurableSpace T']
    [MeasurableSpace T₁] [MeasurableSpace T₁'] [MeasurableSpace Z] [∀ u, MeasurableSpace (T₂ u)]
    (ν₁ : Measure T₁) [SFinite ν₁] (ν₂ : ∀ u, Measure (T₂ u)) [∀ u, SigmaFinite (ν₂ u)] (c : ι → NNReal) (g : ∀ u, T₂ u → ℝ)
    (mg : ∀ u, Measurable (g u)) (hc : ∀ u, (ν₂ u).map (g u) = c u • (volume : Measure ℝ))
    (z : T₁ → T₁') (mz : Measurable z) (o : (ι → ℝ) → Z) (mo : Measurable o) (l : Measure Z) (hl : l = volume.map o) [SFinite l]
    [SFinite (ν₁.map z)]
    (s : T ≃ᵐ T₁ × ∀ u, T₂ u) (s' : T' ≃ᵐ Z × T₁') (p : T → T') (mp : Measurable p)
    (hp : ∀ t, s' (p t) = (o fun u => g u ((s t).2 u), z (s t).1)) :
    ((ν₁.prod (Measure.pi ν₂)).map s.symm).map p = (∏ u, c u) • ((l.prod (ν₁.map z)).map s'.symm) := by
  set C := ∏ u, c u
  have hs : ∀ u, SigmaFinite ((ν₂ u).map (g u)) := fun u => by rw [hc]; infer_instance
  let L : (∀ u, T₂ u) → Z := fun b => o fun u => g u (b u)
  have mL : Measurable L := mo.comp (CompatibilityTheory.measurable_pi_lambda _ fun u => (mg u).comp (measurable_pi_apply u))
  have e1 : (Measure.pi ν₂).map L = C • l := by
    have : L = o ∘ fun b u => g u (b u) := rfl
    have mpi : Measurable fun (b : ∀ u, T₂ u) u => g u (b u) :=
      CompatibilityTheory.measurable_pi_lambda _ fun u => (mg u).comp (measurable_pi_apply u)
    rw [this, ← Measure.map_map mo mpi, Measure.pi_map_pi fun u => (mg u).aemeasurable]
    simp only [hc]
    rw [pi_smul, Measure.map_smul, hl]
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  have e2 : p ∘ s.symm = s'.symm ∘ Prod.swap ∘ Prod.map z L := funext fun q => by
    have := hp (s.symm q)
    rw [s.apply_symm_apply] at this
    show p (s.symm q) = s'.symm (L q.2, z q.1)
    rw [← this, s'.symm_apply_apply]
  rw [Measure.map_map mp s.symm.measurable, e2,
    ← Measure.map_map s'.symm.measurable (measurable_swap.comp (mz.prodMap mL)),
    ← Measure.map_map measurable_swap (mz.prodMap mL), ← Measure.map_prod_map _ _ mz mL, e1,
    Measure.prod_smul_right, Measure.map_smul, Measure.map_smul, Measure.prod_swap]
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
variable {F : Type} [Field F] [NumberField F]
variable (F) in
abbrev RealCenterPart : Type := Multiplicative (RP F → ℝ)
scoped instance (priority := high) mZ : MeasurableSpace (RealCenterPart F) := borel _
instance lgZ : LG (RealCenterPart F) :=
  { toIsTopologicalGroup := inferInstance
    toLocallyCompactSpace := inferInstanceAs (LocallyCompactSpace (RP F → ℝ))
    toT2Space := inferInstanceAs (T2Space (RP F → ℝ))
    toSecondCountableTopology := inferInstanceAs (SecondCountableTopology (RP F → ℝ))
    toBorelSpace := ⟨rfl⟩ }
variable (F) in
def realCenterLebesgueMeasure : Measure (RealCenterPart F) := (volume : Measure (RP F → ℝ)).map Multiplicative.ofAdd
instance uhZ : IsTwoSidedHaarMeasure (realCenterLebesgueMeasure F) := by
  have := NaturalCharacterExpressions.haar_mult (volume : Measure (RP F → ℝ))
  have h : (realCenterLebesgueMeasure F).IsHaarMeasure := this
  exact SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm _
theorem of_meas : Measurable (Multiplicative.ofAdd : (RP F → ℝ) → RealCenterPart F) := continuous_ofAdd.measurable
theorem to_meas : Measurable (Multiplicative.toAdd : RealCenterPart F → (RP F → ℝ)) := continuous_toAdd.measurable
variable (F) in
def eD : RealCenterTimesFiniteGL2 F ≃ₜ* RealCenterPart F × FiniteAdelicGL2 F := ContinuousMulEquiv.refl _
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem map_productEquiv_measure_eq_prod [LG (RealCenterTimesFiniteGL2 F)] [LG (FiniteAdelicGL2 F)] (μ' : Measure (RealCenterTimesFiniteGL2 F)) (mf : Measure (FiniteAdelicGL2 F)) [SFinite mf]
    (h : μ'.map (fun g => (g.1.toAdd, g.2)) = (volume : Measure (RP F → ℝ)).prod mf) :
    @Measure.map _ _ mHD Prod.instMeasurableSpace (eD F) μ' = (realCenterLebesgueMeasure F).prod mf := by
  have m1 : Measurable fun g : RealCenterTimesFiniteGL2 F => (g.1.toAdd, g.2) :=
    (Continuous.prodMk (continuous_toAdd.comp continuous_fst) continuous_snd).measurable
  have m2 : @Measurable _ _ Prod.instMeasurableSpace Prod.instMeasurableSpace
      (Prod.map Multiplicative.ofAdd id : (RP F → ℝ) × FiniteAdelicGL2 F → RealCenterPart F × FiniteAdelicGL2 F) := of_meas.prodMap measurable_id
  have e : (eD F : RealCenterTimesFiniteGL2 F → RealCenterPart F × FiniteAdelicGL2 F) = Prod.map Multiplicative.ofAdd id ∘ fun g : RealCenterTimesFiniteGL2 F => (g.1.toAdd, g.2) := rfl
  rw [e, ← Measure.map_map m2 m1, h, realCenterLebesgueMeasure, ← Measure.map_prod_map _ _ of_meas measurable_id, Measure.map_id]
theorem conj_fst_eq (δ' x : RealCenterTimesFiniteGL2 F) : (x⁻¹ * δ' * x).1 = δ'.1 := by
  show x.1⁻¹ * δ'.1 * x.1 = δ'.1
  rw [mul_comm x.1⁻¹, inv_mul_cancel_right]
def sD (δ' : RealCenterTimesFiniteGL2 F) : ElementCentralizer δ' ≃ₜ* RealCenterPart F × ElementCentralizer δ'.2 where
  toFun t := (t.1.1, ⟨t.1.2, mem_centralizer_singleton_iff.2 (congrArg Prod.snd (mem_centralizer_singleton_iff.1 t.2))⟩)
  invFun q := ⟨(q.1, q.2.1), mem_centralizer_singleton_iff.2 (Prod.ext (mul_comm _ _) (mem_centralizer_singleton_iff.1 q.2.2))⟩
  left_inv t := rfl
  right_inv q := rfl
  map_mul' s t := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _) <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
variable [IsTotallyReal F]
variable (F) in
def eH : AdelicGL2₂ F ≃ₜ* FiniteAdelicGL2 F × (RP F → RealGL2) where
  toFun g := (g.2, g.1.1)
  invFun p := ((p.2, 1), p.1)
  left_inv g := Prod.ext (Prod.ext rfl (funext fun w => (NaturalCharacterExpressions.complexPlaces_isEmpty.false w).elim)) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem map_eH_eq_prod [LG (AdelicGL2₂ F)] [LG (FiniteAdelicGL2 F)] [LG RealGL2] (μ : Measure (AdelicGL2₂ F)) (mw : RP F → Measure RealGL2) [∀ w, SigmaFinite (mw w)] (mf : Measure (FiniteAdelicGL2 F))
    [SFinite mf] (h : μ.map (fun g => (g.1.1, g.2)) = (Measure.pi mw).prod mf) : μ.map (eH F) = mf.prod (Measure.pi mw) := by
  have m1 : Measurable fun g : AdelicGL2₂ F => (g.1.1, g.2) :=
    (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd).measurable
  have e : (eH F : AdelicGL2₂ F → FiniteAdelicGL2 F × (RP F → RealGL2)) = Prod.swap ∘ fun g : AdelicGL2₂ F => (g.1.1, g.2) := rfl
  rw [e, ← Measure.map_map measurable_swap m1, h, Measure.prod_swap]
def pT (δ : AdelicGL2₂ F) (δ' : RealCenterTimesFiniteGL2 F) (y : FiniteAdelicGL2 F) (hy : δ'.2 = y * δ.2 * y⁻¹) : ElementCentralizer δ →* ElementCentralizer δ' where
  toFun t := ⟨(Multiplicative.ofAdd fun w => ls (t.1.1.1 w), y * t.1.2 * y⁻¹), mem_centralizer_singleton_iff.2 (by
    have h : t.1.2 * δ.2 = δ.2 * t.1.2 := congrArg Prod.snd (mem_centralizer_singleton_iff.1 t.2)
    refine Prod.ext (mul_comm _ _) ?_
    show y * t.1.2 * y⁻¹ * δ'.2 = δ'.2 * (y * t.1.2 * y⁻¹)
    rw [hy]
    calc _ = y * (t.1.2 * δ.2) * y⁻¹ := by group
      _ = y * (δ.2 * t.1.2) * y⁻¹ := by rw [h]
      _ = _ := by group)⟩
  map_one' := Subtype.ext (Prod.ext (by
    show Multiplicative.ofAdd (fun w => ls 1) = 1
    have : ls 1 = 0 := by simp [ls]
    simp only [this]
    rfl) (by
    show y * 1 * y⁻¹ = 1
    group))
  map_mul' a b := Subtype.ext (Prod.ext (by
    show Multiplicative.ofAdd (fun w => ls (a.1.1.1 w * b.1.1.1 w)) = Multiplicative.ofAdd (fun w => ls (a.1.1.1 w)) * Multiplicative.ofAdd (fun w => ls (b.1.1.1 w))
    simp only [EllipticOrbitalIntegrals.additiveMap_mul_realGL2]
    rfl) (by
    show y * (a.1.2 * b.1.2) * y⁻¹ = y * a.1.2 * y⁻¹ * (y * b.1.2 * y⁻¹)
    group))
theorem pT_cont (δ : AdelicGL2₂ F) (δ' : RealCenterTimesFiniteGL2 F) (y : FiniteAdelicGL2 F) (hy : δ'.2 = y * δ.2 * y⁻¹) [LG (AdelicGL2₂ F)] [LG (FiniteAdelicGL2 F)] : Continuous (pT δ δ' y hy) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_ofAdd.comp (continuous_pi fun w => continuous_ls.comp
      ((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))))
  · exact (continuous_const.mul (continuous_snd.comp continuous_subtype_val)).mul continuous_const
end QuaternionJacquetLanglands.EllipticClassComparison
end
end
