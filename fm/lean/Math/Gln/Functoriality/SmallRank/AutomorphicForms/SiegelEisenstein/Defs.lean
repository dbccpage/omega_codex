import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FredholmFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.IntegralLemmas
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev AdelicUnitaryNN (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := EvenUnitaryGroup n (AdeleRingProduct E)
abbrev LA (E : Type) [Field E] [NumberField E] (n : ℕ) := AutomorphicRepresentationsGL.GA E (Fin n)
abbrev AdelicMaximalCompactH (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := UnitaryAdelicMaximalCompact (EvenFormMatrix n (AdeleRingProduct E))
abbrev ΓH (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := ΓU (EvenFormMatrix n (AdeleRingProduct E))
def mA : LA E n →* AdelicUnitaryNN E n := mH.comp jG
def adL (a : LA E n) : ℝ := AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet a)
def stA (a : LA E n) : LA E n := tG (stU (jG a))
def hH (g : AdelicUnitaryNN E n) : ℝ := Classical.epsilon fun r => ∃ a, ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∃ k ∈ AdelicMaximalCompactH E n, g = mA a * u * k ∧ r = adL a
def Sec (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) (f : AdelicUnitaryNN E n → ℂ) : Prop := Continuous f ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f ∧
  (∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, f (u * x) = f x) ∧
  ∀ x, ∃ φ ∈ π.1, ∀ a, f (mA a * x) = (adL a ^ ((n : ℝ) / 2) : ℝ) * φ (if du then stA a else a)
def fl (s : ℂ) (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : ℂ := (hH x : ℂ) ^ s * f x
def PΓ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (ΓH E n) :=
  Subgroup.closure {γ | (UnitaryLift.mat γ.1).toBlocks₂₁ = 0}
abbrev RationalSiegelCosets (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := Quotient (QuotientGroup.rightRel (PΓ E n))
def eis (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : ℂ := ∑' q : RationalSiegelCosets E n, f (q.out.1 * x)
def SiegelHeightProperties (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop := Continuous (hH (E := E) (n := n)) ∧
  (∀ g : AdelicUnitaryNN E n, 0 < hH g) ∧ (∀ g : AdelicUnitaryNN E n, ∃ a, ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∃ k ∈ AdelicMaximalCompactH E n, g = mA a * u * k) ∧
  (∀ a, ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ g, hH (mA a * u * g) = adL a * hH g) ∧ (∀ g, ∀ k ∈ AdelicMaximalCompactH E n, hH (g * k) = hH g) ∧ hH (1 : AdelicUnitaryNN E n) = 1 ∧
  (∀ x > (n : ℝ), ∃ B r : ℝ, ∀ g : AdelicUnitaryNN E n, ∀ s : Finset (RationalSiegelCosets E n), ∑ q ∈ s, hH (q.out.1 * g) ^ x ≤ B * ht g.1 ^ r) ∧
  ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ g, hH ((w0 n _)⁻¹ * u * g) * hH g ≤ 1
def StEis (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop := ∀ π : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 →
  ∀ ν D₀, IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν D₀ →
  (∀ du f, Sec π du f → ∀ s : ℂ, (n : ℝ) / 2 < s.re → ∀ x, Summable fun q : RationalSiegelCosets E n => fl s f (q.out.1 * x)) ∧
  ∀ du f, Sec π du f → ∃ (D : ℂ → ℂ) (Et : ℂ → AdelicUnitaryNN E n → ℂ) (k : ℕ) (μ : Fin k → ℂ → ℂ) (f' : Fin k → AdelicUnitaryNN E n → ℂ) (X : ℝ),
    Differentiable ℂ D ∧ D ≠ 0 ∧ (∀ j, Differentiable ℂ (μ j) ∧ Sec π (!du) (f' j)) ∧
    (∀ x, Differentiable ℂ fun s => Et s x) ∧ (∀ s, Aut (Et s)) ∧
    (∀ s₀, ∃ B r : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ x, ‖Et s x‖ ≤ B * ht x.1 ^ r) ∧
    (∀ s : ℂ, X < s.re → ∀ x, Et s x = D s * eis (fl s f) x ∧ Integrable (fun u => fl s f ((w0 n _)⁻¹ * u.1 * x)) ν ∧
      D s * ∫ u, fl s f ((w0 n _)⁻¹ * u.1 * x) ∂ν = ∑ j, μ j s * fl (-s) (f' j) x) ∧
    ∀ s : ℂ, s.re < -X → ∀ x, Et s x = ∑ j, μ j s * eis (fl (-s) (f' j)) x
def onK (φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : AdelicMaximalCompactH E n → ℂ := fun k => φ (x * k.1)
def 𝒯 (f : AdelicUnitaryNN E n → ℂ) : Submodule ℂ (AdelicMaximalCompactH E n → ℂ) :=
  Submodule.span ℂ (Set.range fun p : AdelicUnitaryNN E n × AdelicMaximalCompactH E n => onK (rt p.2.1 f) p.1)
def HasCompactTypeInTranslateSpan (f φ : AdelicUnitaryNN E n → ℂ) : Prop := ∀ x, onK φ x ∈ 𝒯 f
def 𝒢 (f : AdelicUnitaryNN E n → ℂ) : Submodule ℂ (AdelicUnitaryNN E n → ℂ) where
  carrier := {φ | Continuous φ ∧ HasCompactTypeInTranslateSpan f φ}
  zero_mem' := ⟨continuous_const, fun _ => zero_mem _⟩
  add_mem' a b := ⟨a.1.add b.1, fun x => add_mem (a.2 x) (b.2 x)⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun x => Submodule.smul_mem _ c (a.2 x)⟩
def 𝒞 (f : AdelicUnitaryNN E n → ℂ) : Submodule ℂ (AdelicUnitaryNN E n → ℂ) where
  carrier := {φ | φ ∈ 𝒢 f ∧ ∀ γ ∈ ΓH E n, ∀ x, φ (γ * x) = φ x}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun γ h x => by simp [a.2 γ h x, b.2 γ h x]⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, fun γ h x => by simp [a.2 γ h x]⟩
def 𝒲 (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (f : AdelicUnitaryNN E n → ℂ) (du : Bool) : Submodule ℂ (AdelicUnitaryNN E n → ℂ) :=
  Submodule.span ℂ {w | Sec π du w ∧ HasCompactTypeInTranslateSpan f w}
abbrev L1 (E : Type) [Field E] [NumberField E] (n : ℕ) := AutomorphicRepresentationsGL.G1 E (Fin n)
def unitaryQuotientHeight (g : AdelicUnitaryNN E n) : ℝ := ⨅ γ : ΓH E n, ht (γ.1 * g).1
def leviQuotientHeight (a : L1 E n) : ℝ := ⨅ γ : AutomorphicRepresentationsGL.Γ1 E (Fin n), ht (mA (γ.1 * a).1).1
def Rapid (c : L1 E n → ℂ) : Prop := ∀ r : ℝ, ∃ B, ∀ a, ‖c a‖ ≤ B * leviQuotientHeight a ^ r
def restrictToSiegelLevi (Φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (a : L1 E n) : ℂ := Φ (mA a.1 * x)
abbrev PositiveIndexUpTo (n : ℕ) := {j : ℕ // 1 ≤ j ∧ j ≤ n}
def tx (t : EvenUnitaryIndex n → ℝ) (i : ℕ) : ℝ := if h : i < n then t (.inl ⟨i, h⟩) else 0
def gap (t : EvenUnitaryIndex n → ℝ) (j : ℕ) : ℝ := if j < n then tx t (j - 1) - tx t j else 2 * tx t (j - 1)
def siegelSplitCentreElement (t : ℝ) : AdelicUnitaryNN E n := mA (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (t / (n * Module.finrank ℚ E))))
structure Setup (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) where
  hn : 1 ≤ n
  cen : AutomorphicRepresentationsGL.Cen π.1 0
  μ : Measure (AdelicUnitaryNN E n)
  haar : μ.IsHaarMeasure
  D : Set (AdelicUnitaryNN E n)
  fd : IsSubgroupFundamentalDomain (ΓH E n) D μ
  μL : Measure (L1 E n)
  haarL : μL.IsHaarMeasure
  DL : Set (L1 E n)
  fdL : IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E _) DL μL
  cusp : CuspRep (AutomorphicRepresentationsGL.Γ1 E _) (AutomorphicRepresentationsGL.𝒩 E _) μL DL (π.1.map AutomorphicRepresentationsGL.res1)
  ν : ∀ j : PositiveIndexUpTo n, Measure (unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n j.1))
  F : ∀ j : PositiveIndexUpTo n, Set (unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n j.1))
  q : ∀ j, IsQ (ΓH E n) _ (ν j) (F j)
  Ω : Set (AdelicUnitaryNN E n)
  c : ℝ
  hΩ : (unitaryDatumH E n).IsΩ Ω
  cover : ∀ g, ∃ γ ∈ ΓH E n, ∃ t, (unitaryDatumH E n).Sieg Ω c (γ * g) t
variable {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
abbrev Setup.C2L (S : Setup π) := C2 (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E _) S.μL S.DL
def Setup.𝒟 (S : Setup π) (f : AdelicUnitaryNN E n → ℂ) : Submodule ℂ (AdelicUnitaryNN E n → ℂ) := Submodule.span ℂ
  {Φ | Φ ∈ 𝒢 f ∧ (∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, Φ (u * x) = Φ x) ∧ ∀ x, restrictToSiegelLevi Φ x ∈ S.C2L ∧ Rapid (restrictToSiegelLevi Φ x)}
def Setup.𝒵 (S : Setup π) : Set (L1 E n → ℂ) := {c | c ∈ S.C2L ∧ Rapid c ∧ ∀ φ ∈ π.1, ∀ du : Bool,
  ∫ a in S.DL, φ (if du then stA a.1 else a.1) * starRingEnd ℂ (c a) ∂S.μL = 0}
def IsTest (f h : AdelicUnitaryNN E n → ℂ) : Prop := h ∈ UnitaryTestFunctions _ ∧ ∀ y, (fun k : AdelicMaximalCompactH E n => h (k.1⁻¹ * y)) ∈ 𝒯 f
def Setup.data (S : Setup π) (f : AdelicUnitaryNN E n → ℂ) : EisensteinContinuation.Data (AdelicUnitaryNN E n) where
  Y := AdelicUnitaryNN E n
  μ := S.μ.restrict S.D
  σ := id
  nrm := unitaryQuotientHeight
  H x := Real.log (hH x)
  ρ := (n : ℝ) / 2
  𝒢 := 𝒢 f
  𝒞 := 𝒞 f
  𝒟 := S.𝒟 f
  𝒲₁ := 𝒲 π f false
  𝒲₂ := 𝒲 π f true
  J := PositiveIndexUpTo n
  p := ⟨n, S.hn, le_rfl⟩
  N j := unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n j.1)
  ν j := (S.ν j).restrict (S.F j)
  nn _ u x := u.1 * x
  cf _ _ := 1
  Γ := RationalSiegelCosets E n
  act q x := q.out.1 * x
  e _ := 1
  U := SiegelUnipotentRadical n (AdeleRingProduct E)
  νU := S.ν ⟨n, S.hn, le_rfl⟩
  wu u x := (w0 n _)⁻¹ * u.1 * x
  c0 := 1
  ℋ := {h // IsTest f h}
  R h := LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1
  z t x := siegelSplitCentreElement t * x
  Sieg y j a := ∃ t, (unitaryDatumH E n).Sieg S.Ω S.c y t ∧ a = Real.exp (gap t j.1) ∧ ∀ i : PositiveIndexUpTo n, gap t i.1 ≤ gap t j.1
  A := L1 E n
  μL := S.μL.restrict S.DL
  nL := leviQuotientHeight
  mm a x := mA a.1 * x
  γ _ := 1
  𝒵 := S.𝒵
def Base : Prop := IwasawaDecompositionAll ∧ UnitarySiegelSetAll ∧ THt ∧ UnitaryMeasureAll ∧ UnitaryAuxiliaryBoundAll ∧ TDec
def ForallCMFieldAndRank (Q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), Prop) : Prop :=
  Base → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), Unr E → 1 ≤ n → Q E n
def SiegelHeightPropertiesAll : Prop := ForallCMFieldAndRank SiegelHeightProperties
def ForallSiegelSectionData (Q : ∀ (X : Type), EisensteinContinuation.Data X → Prop) : Prop := ForallCMFieldAndRank fun E _ _ _ n => SiegelHeightProperties E n →
  ∀ (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (S : Setup π) du f, Sec π du f → Q _ (S.data f)
def SiegelSectionAdmissibility : Prop := ForallSiegelSectionData fun _ d => FiniteDimensional ℂ d.𝒲
def TBasic : Prop := ForallSiegelSectionData fun _ d => FiniteDimensional ℂ d.𝒲 → d.Basic ∧ d.Sections ∧ d.GodementBound₂ ∧ d.HeightWeylInequality ∧ d.Siegel ∧ d.Decay
def THecke : Prop := ForallSiegelSectionData fun _ d => FiniteDimensional ℂ d.𝒲 →
  (∀ w ∈ d.𝒲, ∃ B, ∀ x, ‖w x‖ ≤ B * Real.exp (d.ρ * d.H x)) → d.Hecke
def TBruhat : Prop := ForallSiegelSectionData fun _ d => FiniteDimensional ℂ d.𝒲 →
  (∀ w ∈ d.𝒲, ∃ B, ∀ x, ‖w x‖ ≤ B * Real.exp (d.ρ * d.H x)) → d.Bruhat
def SiegelLeviProperty : Prop := ForallSiegelSectionData fun _ d => FiniteDimensional ℂ d.𝒲 →
  (∀ w ∈ d.𝒲, ∃ B, ∀ x, ‖w x‖ ≤ B * Real.exp (d.ρ * d.H x)) → d.LeviCuspFormProperties
def SiegelEisensteinAssembly : Prop := SiegelHeightPropertiesAll → SiegelSectionAdmissibility → TBasic → THecke → TBruhat → SiegelLeviProperty → ForallCMFieldAndRank StEis
end UnitaryWhittaker
end
end
section
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer
section alg
variable {H : Type} [Group H] (K : Subgroup H)
def onK (φ : H → ℂ) (x : H) : K → ℂ := fun k => φ (x * k.1)
def CompactTranslateSpan₃ (f : H → ℂ) : Submodule ℂ (K → ℂ) :=
  Submodule.span ℂ (Set.range fun p : H × K => onK K (rt p.2.1 f) p.1)
def EF (f φ : H → ℂ) : Prop := ∀ x, onK K φ x ∈ CompactTranslateSpan₃ K f
variable {K} {f : H → ℂ}
theorem T_fin (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) : ∃ s : Set (H × H), s.Finite ∧
    CompactTranslateSpan₃ K f ≤ Submodule.span ℂ ((fun p => onK K (rt p.2 f) p.1) '' s) := by
  have e : Set.range (fun k : K => rt k.1 f) = (fun k => rt k f) '' (K : Set H) := by
    ext; simp
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => rt k.1 f)) := by
    rw [e]; exact hf
  obtain ⟨m, t, c, hc⟩ := E4.exists_lagrange_dual_expansion (fun k : K => rt k.1 f)
  have hk : ∀ k : K, rt k.1 f = ∑ j, ((c j).sum fun x a => a * rt k.1 f x) • rt (t j).1 f :=
    fun k => hc _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨(⋃ j, ((c j).support : Set H)) ×ˢ Set.range fun j => (t j).1,
    (Set.finite_iUnion fun j => Finset.finite_toSet _).prod (Set.finite_range _), Submodule.span_le.2 ?_⟩
  rintro _ ⟨⟨x, k2⟩, rfl⟩
  have : onK K (rt k2.1 f) x = ∑ i, ((c i).sum fun y a => a * rt k2.1 f y) •
      ∑ j, f (x * (t j).1) • ∑ y ∈ (c j).support, c j y • onK K (rt (t i).1 f) y := funext fun k => by
    have e1 := congrFun (hk k2) (x * k.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
    refine e1.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    have e2 := congrFun (hk (k * t i)) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, Finsupp.sum, ← mul_assoc,
      Subgroup.coe_mul] at e2
    simp only [rt, onK, e2, mul_comm (f (x * _))]
  dsimp only
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (sum_mem fun y hy =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(y, (t i).1), ⟨Set.mem_iUnion.2 ⟨j, hy⟩, i, rfl⟩, rfl⟩)))
theorem T_fd (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) : FiniteDimensional ℂ (CompactTranslateSpan₃ K f) := by
  obtain ⟨s, hs, h⟩ := T_fin hf
  have := FiniteDimensional.span_of_finite ℂ (hs.image fun p => onK K (rt p.2 f) p.1)
  exact Submodule.finiteDimensional_of_le h
theorem compactTranslateSpan_lagrange_interpolation (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) : ∃ (k : ℕ) (τ : Fin k → K → ℂ) (c : Fin k → K →₀ ℂ),
    (∀ j, τ j ∈ CompactTranslateSpan₃ K f) ∧ ∀ κ ∈ CompactTranslateSpan₃ K f, κ = ∑ j, ((c j).sum fun x a => a * κ x) • τ j := by
  have := T_fd hf
  obtain ⟨k, t, c, h⟩ := @E4.exists_lagrange_dual_expansion _ _ (fun p : H × K => onK K (rt p.2.1 f) p.1) this
  exact ⟨k, _, c, fun j => Submodule.subset_span ⟨_, rfl⟩, h⟩
theorem T_int (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) {U : Type} [MeasurableSpace U] {ν : Measure U} {g : U → K → ℂ}
    (h1 : ∀ u, g u ∈ CompactTranslateSpan₃ K f) (h2 : ∀ k, Integrable (fun u => g u k) ν) :
    (fun k => ∫ u, g u k ∂ν) ∈ CompactTranslateSpan₃ K f := by
  obtain ⟨k, τ, c, a, b⟩ := compactTranslateSpan_lagrange_interpolation hf
  have : (fun k => ∫ u, g u k ∂ν) = ∑ j, (∫ u, ∑ x ∈ (c j).support, c j x * g u x ∂ν) • τ j := funext fun k => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← integral_mul_const]
    rw [← integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun x _ => (h2 x).const_mul _).mul_const _]
    refine integral_congr_ae (.of_forall fun u => (congrFun (b _ (h1 u)) k).trans ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (a j)
theorem levelThetaFixedPoints_fd (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) {φ} (h : EF K f φ) : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) φ := by
  obtain ⟨k, τ, c, a, b⟩ := compactTranslateSpan_lagrange_interpolation hf
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range
    fun j x => (c j).sum fun y a => a * onK K φ x y)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range
    fun j x => (c j).sum fun y a => a * onK K φ x y)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have : rt k φ = ∑ j, τ j ⟨k, hk⟩ • fun x => (c j).sum fun y a => a * onK K φ x y := funext fun x => by
    refine (congrFun (b _ (h x)) ⟨k, hk⟩).trans ?_
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  dsimp only
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end alg
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
section conv
variable {μ : Measure H} [IsFiniteMeasureOnCompacts μ] {α φ : H → ℂ}
theorem integrable_mul_comp_mul_left (hα : Continuous α) (hs : HasCompactSupport α) (hφ : Continuous φ) (g : H) :
    Integrable (fun y => α y * φ (g * y)) μ :=
  (hα.mul (hφ.comp (by fun_prop))).integrable_of_hasCompactSupport hs.mul_right
theorem convolution_add_right₂ (hα : Continuous α) (hs : HasCompactSupport α) {φ' : H → ℂ} (hφ : Continuous φ)
    (hφ' : Continuous φ') : LocalHarmonicAnalysis.CuspFormDecay.cv μ α (φ + φ') = LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ + LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ' := funext fun g => by
  simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, Pi.add_apply, mul_add]
  exact integral_add (integrable_mul_comp_mul_left hα hs hφ g) (integrable_mul_comp_mul_left hα hs hφ' g)
theorem convolution_smul_right₂ (c : ℂ) (φ : H → ℂ) : LocalHarmonicAnalysis.CuspFormDecay.cv μ α (c • φ) = c • LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ := funext fun g => by
  simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
theorem continuous_convolution₂ (hα : Continuous α) (hs : HasCompactSupport α) (hφ : Continuous φ) :
    Continuous (LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ) := by
  refine continuousOn_univ.1 (continuousOn_integral_of_compact_support hs
    (Continuous.continuousOn (by
      show Continuous fun p : H × H => α p.2 * φ (p.1 * p.2)
      exact (hα.comp continuous_snd).mul (hφ.comp continuous_mul))) fun x g _ hg => ?_)
  rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]
end conv
variable {K : Subgroup H} [CompactSpace K] {f : H → ℂ}
theorem T_cont_ext (hc : Continuous f) {τ} (h : τ ∈ CompactTranslateSpan₃ K f) : ∃ G : H → ℂ, Continuous G ∧ onK K G 1 = τ ∧
    ∀ k0 ∈ K, onK K G k0 ∈ CompactTranslateSpan₃ K f := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨x, k⟩, rfl⟩ := h
    exact ⟨fun y => f (x * y * k.1), by fun_prop, funext fun _ => by simp [onK, rt],
      fun k0 _ => Submodule.subset_span ⟨(x * k0, k), funext fun _ => by simp [onK, rt, mul_assoc]⟩⟩
  | zero => exact ⟨0, continuous_zero, rfl, fun _ _ => zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨G, a1, rfl, a2⟩ := a
    obtain ⟨G', b1, rfl, b2⟩ := b
    exact ⟨G + G', a1.add b1, rfl, fun k h => add_mem (a2 k h) (b2 k h)⟩
  | smul c _ _ a =>
    obtain ⟨G, a1, rfl, a2⟩ := a
    exact ⟨c • G, a1.const_smul c, rfl, fun k h => Submodule.smul_mem _ c (a2 k h)⟩
theorem K_shift (ν : Measure K) [ν.IsHaarMeasure] (a : H → ℂ) {k0 : H} (h : k0 ∈ K) :
    ∫ k, a (k0 * k.1) ∂ν = ∫ k : K, a k.1 ∂ν :=
  integral_mul_left_eq_self (fun k : K => a k.1) (⟨k0, h⟩ : K)
theorem exists_idem (ν : Measure K) [ν.IsHaarMeasure] (hc : Continuous f) (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) :
    ∃ e : H → ℂ, Continuous e ∧ (∀ φ x, onK K φ x ∈ CompactTranslateSpan₃ K f → ∫ k : K, e k.1 * φ (x * k.1) ∂ν = φ x) ∧
    ∀ k ∈ K, (fun k' : K => e (k'.1⁻¹ * k)) ∈ CompactTranslateSpan₃ K f := by
  have := T_fd hf
  have cint : ∀ {g : K → ℂ}, Continuous g → Integrable g ν := fun h =>
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cT : ∀ a : CompactTranslateSpan₃ K f, Continuous a.1 := fun a => by
    obtain ⟨G, a1, a2, -⟩ := T_cont_ext hc a.2
    have e : a.1 = fun k : K => G k.1 := by rw [← a2]; exact funext fun k => by simp [onK]
    rw [e]
    exact a1.comp continuous_subtype_val
  have ci : ∀ a b : CompactTranslateSpan₃ K f, Continuous fun k => a.1 k * starRingEnd ℂ (b.1 k) := fun a b =>
    (cT a).mul (Complex.continuous_conj.comp (cT b))
  obtain ⟨e1, he⟩ := EisensteinContinuation.D.riesz (V := CompactTranslateSpan₃ K f) (fun a b => ∫ k, a.1 k * starRingEnd ℂ (b.1 k) ∂ν)
    (fun a b c => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (cint (ci a c)) (cint (ci b c)))
    (fun z a c => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (fun a b => by
      rw [← _root_.integral_conj]
      exact integral_congr_ae (.of_forall fun k => by
        dsimp only; rw [map_mul, Complex.conj_conj, mul_comm]))
    (fun a h => by
      have h0 := EisensteinContinuation.Data.ae_eq_zero_of_integral_mul_conj_eq_zero (cint (ci a a)) h
      exact Subtype.ext ((Continuous.ae_eq_iff_eq ν (cT a) continuous_zero).1 h0))
    (LinearMap.proj (1 : K) ∘ₗ (CompactTranslateSpan₃ K f).subtype)
  obtain ⟨E, a1, a2, a3⟩ := T_cont_ext hc e1.2
  have rep : ∀ φ x, onK K φ x ∈ CompactTranslateSpan₃ K f → ∫ k : K, starRingEnd ℂ (E k.1) * φ (x * k.1) ∂ν = φ x :=
    fun φ x h => by
      have := he ⟨_, h⟩
      simp only [← a2, onK, one_mul, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
        OneMemClass.coe_one, mul_one] at this
      exact (integral_congr_ae (.of_forall fun k => mul_comm _ _)).trans this.symm
  have sym : ∀ k ∈ K, starRingEnd ℂ (E k⁻¹) = E k := fun k hk => by
    have hk' : k⁻¹ ∈ K := inv_mem hk
    have := K_shift ν (fun y => starRingEnd ℂ (E (k⁻¹ * y)) * E y) hk
    simp only [inv_mul_cancel_left] at this
    rw [rep E k (a3 k hk)] at this
    rw [this, ← rep E k⁻¹ (a3 _ hk'), ← _root_.integral_conj]
    exact integral_congr_ae (.of_forall fun k => by
      dsimp only; rw [map_mul, Complex.conj_conj, mul_comm])
  refine ⟨_, Complex.continuous_conj.comp a1, rep, fun k hk => ?_⟩
  have hk' : k⁻¹ ∈ K := inv_mem hk
  convert a3 _ hk' using 2 with k'
  have := sym (k⁻¹ * k'.1) (mul_mem hk' k'.2)
  rwa [_root_.mul_inv_rev, inv_inv] at this
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
structure IsQuotientNormFunction (Γ : Subgroup H) (nrm : H → ℝ) : Prop where
  meas : Measurable nrm
  ge : ∀ g, 1 ≤ nrm g
  inv : ∀ γ ∈ Γ, ∀ g, nrm (γ * g) = nrm g
  mul : ∀ K, IsCompact K → ∃ c, 1 ≤ c ∧ ∀ g, ∀ y ∈ K, nrm (g * y) ≤ c * nrm g
  count : ∀ K, IsCompact K → ∃ B r : ℝ, ∀ g x, {γ : Γ | g⁻¹ * (γ.1 * x) ∈ K}.Finite ∧
    ({γ : Γ | g⁻¹ * (γ.1 * x) ∈ K}.ncard : ℝ) ≤ B * nrm g ^ r
  cpt : ∀ R, ∃ K, IsCompact K ∧ ∀ g, nrm g ≤ R → ∃ γ ∈ Γ, γ * g ∈ K
def weightAux (nrm : H → ℝ) (r : ℝ) (φ : H → ℂ) (y : H) : ℂ := φ y * (nrm y ^ (-r) : ℝ)
variable {Γ : Subgroup H} [Countable Γ] {nrm : H → ℝ} {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {D : Set H}
theorem IsQuotientNormFunction.pos (N : IsQuotientNormFunction Γ nrm) (g) : 0 < nrm g := one_pos.trans_le (N.ge g)
theorem IsQuotientNormFunction.rpow (N : IsQuotientNormFunction Γ nrm) {K : Set H} (hK : IsCompact K) (r : ℝ) : ∃ c, 0 ≤ c ∧ ∀ g, ∀ y ∈ K,
    nrm (g * y) ^ r ≤ c * nrm g ^ r := by
  have p := N.pos
  rcases le_total 0 r with h | h
  · obtain ⟨c, c1, hc⟩ := N.mul K hK
    exact ⟨c ^ r, by positivity, fun g y hy => by
      rw [← Real.mul_rpow (by positivity) (p g).le]; exact Real.rpow_le_rpow (p _).le (hc g y hy) h⟩
  · obtain ⟨c, c1, hc⟩ := N.mul _ hK.inv
    refine ⟨c⁻¹ ^ r, by positivity, fun g y hy => ?_⟩
    have := hc (g * y) y⁻¹ (Set.inv_mem_inv.2 hy)
    rw [mul_inv_cancel_right] at this
    rw [← Real.mul_rpow (by positivity) (p g).le]
    refine Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (p g)) ?_ h
    rwa [inv_mul_le_iff₀ (by positivity)]
theorem loc_L1 (N : IsQuotientNormFunction Γ nrm) (hD : IsFundamentalDomain Γ D μ) {K : Set H} (hK : IsCompact K) : ∃ B r : ℝ, 0 ≤ B ∧
    ∀ Φ : H → ℂ, Measurable Φ → (∀ γ ∈ Γ, ∀ g, ‖Φ (γ * g)‖ₑ = ‖Φ g‖ₑ) → ∀ g,
    ∫⁻ y in K, ‖Φ (g * y)‖ₑ ∂μ ≤ ENNReal.ofReal (B * nrm g ^ r) * eLpNorm Φ 2 (μ.restrict D) := by
  obtain ⟨B, r, hB⟩ := N.count K hK
  refine ⟨Real.sqrt (μ.real K) * Real.sqrt |B|, r / 2, by positivity, fun Φ hm hi g => ?_⟩
  have p := N.pos g
  have h1 := WhittakerL2Bounds.holder (μ := μ.restrict K) (u := fun _ => 1) (f := fun y => Φ (g * y))
    aestronglyMeasurable_const (hm.comp (measurable_const_mul g)).aestronglyMeasurable
  simp only [enorm_one, one_mul] at h1
  refine h1.trans ?_
  have mS : MeasurableSet {y | g⁻¹ * y ∈ K} := measurable_const_mul _ hK.measurableSet
  have h2 : ∫⁻ y in K, ‖Φ (g * y)‖ₑ ^ 2 ∂μ = ∫⁻ y in {y | g⁻¹ * y ∈ K}, ‖Φ y‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator mS,
      ← lintegral_mul_left_eq_self (μ := μ) (Set.indicator {y | g⁻¹ * y ∈ K} _) g]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ K <;> simp [Set.indicator, hy]
  have h3 := WhittakerL2Bounds.lint_count (Γ := Γ) hD mS (N := |B| * nrm g ^ r) (fun x => ⟨(hB g x).1, (hB g x).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.rpow_nonneg p.le _))⟩)
    (f := fun y => ‖Φ y‖ₑ ^ 2) (hm.enorm.pow_const 2) fun γ hγ y => by rw [hi γ hγ]
  rw [WhittakerL2Bounds.eL2 (fun _ : H => (1 : ℂ)) aestronglyMeasurable_const,
    WhittakerL2Bounds.eL2 (fun y => Φ (g * y)) (hm.comp (measurable_const_mul g)).aestronglyMeasurable,
    WhittakerL2Bounds.eL2 Φ hm.aestronglyMeasurable, h2]
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3 (by norm_num))).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
  congr 1
  simp only [enorm_one, one_pow, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg p.le _)) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg p.le _), ← Real.rpow_mul p.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    mul_assoc, Measure.real]
  congr 4; ring
theorem measurable_wtc (N : IsQuotientNormFunction Γ nrm) (r) {φ : H → ℂ} (h : Continuous φ) : Measurable (weightAux nrm r φ) := by
  unfold weightAux
  exact h.measurable.mul (Complex.measurable_ofReal.comp (N.meas.pow_const _))
theorem norm_eq_norm_wtc_mul_rpow (N : IsQuotientNormFunction Γ nrm) (r) (φ : H → ℂ) (x : H) : ‖φ x‖ = ‖weightAux nrm r φ x‖ * nrm x ^ r := by
  have p := N.pos x
  rw [weightAux, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg p.le _),
    mul_assoc, ← Real.rpow_add p, neg_add_cancel, Real.rpow_zero, mul_one]
theorem wtc_mul_left_invariant (N : IsQuotientNormFunction Γ nrm) (r) {φ : H → ℂ} (h : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) :
    ∀ γ ∈ Γ, ∀ g, weightAux nrm r φ (γ * g) = weightAux nrm r φ g := fun γ hγ g => by
  simp only [weightAux, h γ hγ, N.inv γ hγ]
theorem key_L1 (N : IsQuotientNormFunction Γ nrm) (hD : IsFundamentalDomain Γ D μ) {K : Set H} (hK : IsCompact K) :
    ∃ B r' : ℝ, 0 ≤ B ∧ ∀ r (φ : H → ℂ), Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) →
    MemLp (weightAux nrm r φ) 2 (μ.restrict D) → ∀ g,
    ∫⁻ y in K, ‖weightAux nrm r φ (g * y)‖ₑ ∂μ ≤
      ENNReal.ofReal (B * nrm g ^ r' * (eLpNorm (weightAux nrm r φ) 2 (μ.restrict D)).toReal) := by
  obtain ⟨B, r', B0, hB⟩ := loc_L1 N hD hK
  refine ⟨B, r', B0, fun r φ hc hi hL g => ?_⟩
  have b := hB _ (measurable_wtc N r hc) (fun γ hγ g => by rw [wtc_mul_left_invariant N r hi γ hγ]) g
  refine b.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (mul_nonneg B0 (Real.rpow_nonneg (N.pos g).le _)), ENNReal.ofReal_toReal hL.eLpNorm_ne_top]
theorem key_int (N : IsQuotientNormFunction Γ nrm) (hD : IsFundamentalDomain Γ D μ) {K : Set H} (hK : IsCompact K) (r : ℝ) :
    ∃ B r' : ℝ, 0 ≤ B ∧ ∀ φ : H → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) →
    MemLp (weightAux nrm r φ) 2 (μ.restrict D) → ∀ (x : H) (δ : ℝ)
    (κ : H → ℂ), 0 ≤ δ → (∀ y, ‖κ y‖ ≤ δ) → (∀ y, κ y ≠ 0 → y ∈ K) →
    ‖∫ y, κ y * φ (x * y) ∂μ‖ ≤ B * δ * (eLpNorm (weightAux nrm r φ) 2 (μ.restrict D)).toReal * nrm x ^ r' := by
  obtain ⟨B, r', B0, hB⟩ := key_L1 N hD hK
  obtain ⟨c, c0, hc⟩ := N.rpow hK r
  refine ⟨c * B, r + r', by positivity, fun φ hφ hi hL x δ κ δ0 h1 h2 => ?_⟩
  have p := N.pos x
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have : ∀ y, ‖κ y * φ (x * y)‖ₑ ≤ K.indicator (fun y => ENNReal.ofReal (δ * c * nrm x ^ r) *
      ‖weightAux nrm r φ (x * y)‖ₑ) y := fun y => by
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul,
        norm_eq_norm_wtc_mul_rpow N r φ]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul (h1 y) (mul_le_mul_of_nonneg_left (hc x y hy)
        (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (N.pos _).le _)) δ0).trans (le_of_eq ?_))
      ring
    · rw [not_not.1 (mt (h2 y) hy)]; simp
  refine (lintegral_mono this).trans ?_
  rw [lintegral_indicator hK.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hB r φ hφ hi hL x)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add p]
  congr 1; ring
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {nrm : H → ℝ} {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {D : Set H} {h : H → ℂ}
theorem test_bd (hc : Continuous h) (hs : HasCompactSupport h) : ∃ B, 0 ≤ B ∧ ∀ x, ‖h x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨B, (norm_nonneg _).trans (hB 1), hB⟩
theorem bd_L2 (N : IsQuotientNormFunction Γ nrm) (hD : IsFundamentalDomain Γ D μ) (hc' : Continuous h) (hs : HasCompactSupport h) (r : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ φ : H → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) →
    MemLp (weightAux nrm r φ) 2 (μ.restrict D) →
    eLpNorm (weightAux nrm r (LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ)) 2 (μ.restrict D) ≤ B * eLpNorm (weightAux nrm r φ) 2 (μ.restrict D) := by
  obtain ⟨B, B0, hB⟩ := test_bd hc' hs
  have hK : IsCompact (tsupport h) := hs
  obtain ⟨K, eK⟩ : ∃ K, K = tsupport h := ⟨_, rfl⟩
  rw [← eK] at hK
  obtain ⟨c, c0, hc⟩ := N.rpow hK r
  obtain ⟨B', r', -, hL1⟩ := key_L1 (μ := μ) N hD hK
  set α : H → ℂ := K.indicator fun _ => ((B * c : ℝ) : ℂ) with hα
  have αm : Measurable α := measurable_const.indicator hK.measurableSet
  have αi : Integrable α μ := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine ⟨∫⁻ y, ‖α y‖ₑ ∂μ, αi.2.ne, fun φ hφ hi hL => ?_⟩
  set Ψ : H → ℂ := fun g => (‖weightAux nrm r φ g‖ : ℝ) with hΨ
  have Ψm : Measurable Ψ := Complex.measurable_ofReal.comp (measurable_wtc N r hφ).norm
  have e1 : eLpNorm Ψ 2 (μ.restrict D) = eLpNorm (weightAux nrm r φ) 2 (μ.restrict D) :=
    eLpNorm_congr_norm_ae Ψm.aestronglyMeasurable hL.aestronglyMeasurable (.of_forall fun g => by simp [hΨ])
  refine le_trans (eLpNorm_mono (measurable_wtc N r (continuous_convolution₂ (μ := μ) hc' hs hφ)).aestronglyMeasurable fun g => ?_)
    (WhittakerL2Bounds.cs (ν := μ) αm.aestronglyMeasurable
    (F := fun y g => Ψ (g * y)) (Ψm.comp (measurable_snd.mul measurable_fst)) fun y _ => le_of_eq
    ((WhittakerL2Bounds.eLpNorm_mul_right_restrict (Γ := Γ) hD (fun γ hγ g => by simp only [hΨ, wtc_mul_left_invariant N r hi γ hγ]) y).trans e1))
  have p := N.pos g
  have e2 : (fun y => α y * Ψ (g * y)) = fun y => ((K.indicator (fun y => B * c * ‖weightAux nrm r φ (g * y)‖) y : ℝ) : ℂ) := by
    funext y; by_cases hy : y ∈ K <;> simp [hα, hΨ, hy]
  have i : Integrable (K.indicator fun y => B * c * ‖weightAux nrm r φ (g * y)‖) μ := by
    refine IntegrableOn.integrable_indicator (Integrable.const_mul (Integrable.norm ⟨((measurable_wtc N r hφ).comp
      (measurable_const_mul g)).aestronglyMeasurable, ?_⟩) _) hK.measurableSet
    exact lt_of_le_of_lt (hL1 r φ hφ hi hL g) ENNReal.ofReal_lt_top
  rw [e2, integral_complex_ofReal, Complex.norm_real, weightAux, LocalHarmonicAnalysis.CuspFormDecay.cv, ← integral_mul_const]
  refine (norm_integral_le_of_norm_le i (.of_forall fun y => ?_)).trans (le_abs_self _)
  by_cases hy : y ∈ K
  · rw [Set.indicator_of_mem hy, norm_mul, norm_mul, norm_eq_norm_wtc_mul_rpow N r φ,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg p.le _), Real.rpow_neg p.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos p _)]
    refine (mul_le_mul (hB _) (mul_le_mul_of_nonneg_left (hc g y hy) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (N.pos _).le _)) B0).trans (le_of_eq (by ring))
  · have : h y = 0 := image_eq_zero_of_notMem_tsupport (eK ▸ hy)
    simp [this, hy]
theorem R_shift (φ : H → ℂ) (x k : H) :
    LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ (x * k) = ∫ y, h (k⁻¹ * y) * φ (x * y) ∂μ := by
  rw [LocalHarmonicAnalysis.CuspFormDecay.cv, ← integral_mul_left_eq_self (fun y => h (k⁻¹ * y) * φ (x * y)) k]
  simp only [inv_mul_cancel_left, mul_assoc]
theorem unif (hc : Continuous h) (hs : HasCompactSupport h) : ∃ K, IsCompact K ∧ ∀ δ > (0 : ℝ),
    ∀ᶠ g in 𝓝 (1 : H), ∀ w, ‖h (g⁻¹ * w) - h w‖ ≤ δ ∧
      (h (g⁻¹ * w) - h w ≠ 0 → w ∈ K) ∧ (h (g⁻¹ * w) ≠ 0 → w ∈ K) := by
  have hK : IsCompact (tsupport h) := hs
  obtain ⟨K, eK⟩ : ∃ K, K = tsupport h := ⟨_, rfl⟩
  rw [← eK] at hK
  have e : ∀ x, h x ≠ 0 → x ∈ K := fun x hx => eK ▸ subset_tsupport _ hx
  obtain ⟨V, hV, V1⟩ := exists_compact_mem_nhds (1 : H)
  refine ⟨V * K ∪ K, (hV.mul hK).union hK, fun δ hδ => ?_⟩
  have cN : Continuous fun p : H × H => ‖h (p.1⁻¹ * p.2) - h p.2‖ := by fun_prop
  have ev : ∀ᶠ k in 𝓝 (1 : H), ∀ y ∈ V * K ∪ K, ‖h (k⁻¹ * y) - h y‖ < δ :=
    ((hV.mul hK).union hK).eventually_forall_of_forall_eventually fun y _ =>
      cN.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [ev, V1] with k a b w
  have s1 : h (k⁻¹ * w) ≠ 0 → w ∈ V * K ∪ K := fun h0 =>
    .inl ⟨_, b, _, e _ h0, by simp⟩
  have s2 : h (k⁻¹ * w) - h w ≠ 0 → w ∈ V * K ∪ K := fun h0 => by
    by_cases h1 : h w = 0
    · exact s1 (by simpa [h1] using h0)
    · exact .inr (e _ h1)
  refine ⟨?_, s2, s1⟩
  by_cases h0 : h (k⁻¹ * w) - h w = 0
  · rw [h0, norm_zero]; exact hδ.le
  · exact (a _ (s2 h0)).le
theorem convolution_equicontinuous_weighted (N : IsQuotientNormFunction Γ nrm) (hD : IsFundamentalDomain Γ D μ) (hc : Continuous h) (hs : HasCompactSupport h)
    (r Rad δ : ℝ) (hδ : 0 < δ) :
    ∃ xs : Finset H, ∀ x, nrm x ≤ Rad → ∃ x' ∈ xs, ∃ c : ℂ, ∀ φ : H → ℂ, Continuous φ →
    (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) → MemLp (weightAux nrm r φ) 2 (μ.restrict D) →
    ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ x - c * LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ x'‖ ≤ δ * (eLpNorm (weightAux nrm r φ) 2 (μ.restrict D)).toReal := by
  classical
  obtain ⟨K0, hK0, h0⟩ := N.cpt Rad
  obtain ⟨K, hK, hu⟩ := unif hc hs
  obtain ⟨B, r', B0, hB⟩ := key_int (μ := μ) N hD hK r
  obtain ⟨c, c0, hc'⟩ := N.rpow hK0 r'
  set A := B * (c * nrm 1 ^ r') + 1
  have A0 : 0 < A := by have := N.pos 1; positivity
  obtain ⟨t, tK, ht⟩ := hK0.elim_nhds_subcover (fun g0 => (g0⁻¹ * ·) ⁻¹' {g | ∀ w,
    ‖h (g⁻¹ * w) - h w‖ ≤ δ / A ∧ (h (g⁻¹ * w) - h w ≠ 0 → w ∈ K) ∧ (h (g⁻¹ * w) ≠ 0 → w ∈ K)})
    fun g0 _ => (continuous_const_mul _).continuousAt.preimage_mem_nhds (by
      rw [inv_mul_cancel]; exact hu _ (by positivity))
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨γ, hγ, hγK⟩ := h0 _ hx
  obtain ⟨g0, g0t, hw⟩ := Set.mem_iUnion₂.1 (ht hγK)
  obtain ⟨k, ek⟩ : ∃ k, k = g0⁻¹ * (γ * x) := ⟨_, rfl⟩
  rw [Set.mem_preimage, ← ek] at hw
  refine ⟨g0, g0t, 1, fun φ hφ hi hL => ?_⟩
  have e1 : LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ x = LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ (g0 * k) := by
    have : g0 * k = γ * x := by rw [ek, mul_inv_cancel_left]
    rw [this, LocalHarmonicAnalysis.CuspFormDecay.cv, LocalHarmonicAnalysis.CuspFormDecay.cv]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [mul_assoc γ, hi γ hγ]
  have i1 : Integrable (fun y => h (k⁻¹ * y) * φ (g0 * y)) μ :=
    integrable_mul_comp_mul_left (by fun_prop) (hs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)) hφ g0
  have i2 : Integrable (fun y => h y * φ (g0 * y)) μ := integrable_mul_comp_mul_left hc hs hφ g0
  rw [e1, one_mul, R_shift, LocalHarmonicAnalysis.CuspFormDecay.cv, ← integral_sub i1 i2]
  simp only [← sub_mul]
  refine (hB φ hφ hi hL g0 (δ / A) _ (by positivity) (fun y => (hw _).1)
    fun y hy => (hw _).2.1 hy).trans ?_
  have := hc' 1 g0 (tK g0 g0t)
  rw [one_mul] at this
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [mul_right_comm, ← mul_div_assoc, div_le_iff₀ A0, mul_comm δ]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left this B0).trans (le_add_of_nonneg_right zero_le_one))
    hδ.le
theorem pt_bd (N : IsQuotientNormFunction Γ nrm) (hD : IsFundamentalDomain Γ D μ) (hc : Continuous h) (hs : HasCompactSupport h) (r : ℝ) :
    ∃ C r' : ℝ, ∀ φ : H → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) →
    MemLp (weightAux nrm r φ) 2 (μ.restrict D) → ∀ x,
    ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ x‖ ≤ C * (eLpNorm (weightAux nrm r φ) 2 (μ.restrict D)).toReal * nrm x ^ r' := by
  obtain ⟨B, B0, hB⟩ := test_bd hc hs
  obtain ⟨B', r', -, h'⟩ := key_int (μ := μ) N hD hs r
  exact ⟨B' * B, r', fun φ hφ hi hL x => h' φ hφ hi hL x B _ B0 (fun y => hB _)
    fun y hy => subset_tsupport _ hy⟩
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {K : Subgroup H} [CompactSpace K] (ν : Measure K) [ν.IsHaarMeasure] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {f e h0 : H → ℂ}
def eH (e h0 : H → ℂ) (y : H) : ℂ := ∫ k : K, e k.1 * h0 (k.1⁻¹ * y) ∂ν
theorem integrable_of_continuous_compact {V : Type} [NormedAddCommGroup V] {g : K → V} (h : Continuous g) : Integrable g ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem K_cpt : IsCompact (K : Set H) := isCompact_iff_compactSpace.2 inferInstance
theorem continuous_eH (ce : Continuous e) (c0 : Continuous h0) : Continuous (eH ν e h0) := by
  refine continuousOn_univ.1 (continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
    (Continuous.continuousOn (by
      show Continuous fun p : H × K => e p.2.1 * h0 (p.2.1⁻¹ * p.1)
      fun_prop)) fun _ _ _ h => (h trivial).elim)
theorem hasCompactSupport_eH (hs : HasCompactSupport h0) : HasCompactSupport (eH ν e h0) := by
  refine HasCompactSupport.intro ((K_cpt (K := K)).mul hs) fun y hy => ?_
  rw [eH]
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) (.of_forall fun k => ?_)).trans (integral_zero _ _)
  by_contra hn
  exact hy ⟨_, k.2, _, subset_tsupport _ (right_ne_zero_of_mul hn), by simp⟩
theorem eH_inv_mul_mem_compactTranslateSpan (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) (ce : Continuous e) (c0 : Continuous h0)
    (lef : ∀ k ∈ K, (fun k' : K => e (k'.1⁻¹ * k)) ∈ CompactTranslateSpan₃ K f) (y) :
    (fun k' : K => eH ν e h0 (k'.1⁻¹ * y)) ∈ CompactTranslateSpan₃ K f := by
  have : (fun k' : K => eH ν e h0 (k'.1⁻¹ * y)) =
      fun k' => ∫ k : K, e (k'.1⁻¹ * k.1) * h0 (k.1⁻¹ * y) ∂ν := funext fun k' => by
    rw [← K_shift ν (fun w => e (k'.1⁻¹ * w) * h0 (w⁻¹ * y)) k'.2, eH]
    refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp only
    rw [inv_mul_cancel_left, _root_.mul_inv_rev, mul_assoc]
  rw [this]
  refine T_int hf (g := fun (k : K) (k' : K) => e (k'.1⁻¹ * k.1) * h0 (k.1⁻¹ * y)) (fun k => ?_) fun k' =>
    integrable_of_continuous_compact ν (by fun_prop)
  convert Submodule.smul_mem _ (h0 (k.1⁻¹ * y)) (lef _ k.2) using 2 with k'
  exact mul_comm _ _
theorem convolution_eH_eq_integral (ce : Continuous e) (c0 : Continuous h0) (hs : HasCompactSupport h0) {φ : H → ℂ} (cφ : Continuous φ) (x) :
    Integrable (fun k : K => e k.1 * LocalHarmonicAnalysis.CuspFormDecay.cv μ h0 φ (x * k.1)) ν ∧
    LocalHarmonicAnalysis.CuspFormDecay.cv μ (eH ν e h0) φ x = ∫ k : K, e k.1 * LocalHarmonicAnalysis.CuspFormDecay.cv μ h0 φ (x * k.1) ∂ν := by
  have c3 : Continuous fun p : K × H => e p.1.1 * h0 (p.1.1⁻¹ * p.2) * φ (x * p.2) := by fun_prop
  have i3 : Integrable (fun p : K × H => e p.1.1 * h0 (p.1.1⁻¹ * p.2) * φ (x * p.2)) (ν.prod μ) :=
    c3.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_univ.prod ((K_cpt (K := K)).mul hs))
      fun p hp => by
        by_contra hn
        exact hp ⟨trivial, _, p.1.2, _, subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn)), by simp⟩)
  have e0 : ∀ k : K, ∫ y, e k.1 * h0 (k.1⁻¹ * y) * φ (x * y) ∂μ =
      e k.1 * LocalHarmonicAnalysis.CuspFormDecay.cv μ h0 φ (x * k.1) := fun k => by
    rw [R_shift, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_assoc _ _ _)
  refine ⟨i3.integral_prod_left.congr (.of_forall e0), ?_⟩
  rw [← funext e0, integral_integral_swap i3, LocalHarmonicAnalysis.CuspFormDecay.cv]
  exact integral_congr_ae (.of_forall fun y => (integral_mul_const _ _).symm)
theorem R0_near {B : H → ℝ} (B0 : ∀ g, 0 ≤ B g) (Bi : Integrable B μ) (B1 : ∫ g, B g ∂μ = 1)
    {φ : H → ℂ} (cφ : Continuous φ) (x) {δ : ℝ} (BU : ∀ y, B y ≠ 0 → ‖φ (x * y) - φ x‖ ≤ δ)
    (i5 : Integrable (fun y => (B y : ℂ) * φ (x * y)) μ) :
    ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ (fun y => (B y : ℂ)) φ x - φ x‖ ≤ δ := by
  have i6 : Integrable (fun y => (B y : ℂ) * φ x) μ := Bi.ofReal.mul_const _
  have e1 : φ x = ∫ y, (B y : ℂ) * φ x ∂μ := by
    rw [integral_mul_const, integral_complex_ofReal, B1]; simp
  rw [LocalHarmonicAnalysis.CuspFormDecay.cv]
  conv_lhs => rw [e1]
  rw [← integral_sub i5 i6]
  refine (norm_integral_le_of_norm_le (Bi.mul_const δ) (.of_forall fun y => ?_)).trans ?_
  · by_cases hy : B y = 0
    · simp [hy]
    · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (B0 y)]
      exact mul_le_mul_of_nonneg_left (BU y hy) (B0 y)
  · rw [integral_mul_const, B1, one_mul]
theorem K_unif {φ : H → ℂ} (h : Continuous φ) (x) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ u in 𝓝 (1 : H),
    ∀ k : K, ‖φ (x * k.1 * u) - φ (x * k.1)‖ ≤ δ := by
  have cN : Continuous fun p : H × K => ‖φ (x * p.2.1 * p.1) - φ (x * p.2.1)‖ := by fun_prop
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : H)) (K := (Set.univ : Set K))
    (P := fun u k => ‖φ (x * k.1 * u) - φ (x * k.1)‖ < δ) fun k _ =>
      cN.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)] with u hu k
  exact (hu k trivial).le
theorem approx_gen (hc : Continuous f) (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) {ι : Type} (t : Finset ι) (φ : ι → H → ℂ)
    (x : ι → H) (hφ : ∀ i, Continuous (φ i)) (hE : ∀ i, EF K f (φ i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : H → ℂ) (U : Set H), U ∈ 𝓝 1 ∧ Continuous e ∧ (∀ k ∈ K, (fun k' : K => e (k'.1⁻¹ * k)) ∈ CompactTranslateSpan₃ K f) ∧
    ∀ B : H → ℝ, Continuous B → HasCompactSupport B → (∀ y, 0 ≤ B y) → (∀ y, B y ≠ 0 → y ∈ U) →
      ∫ y, B y ∂μ = 1 → ∀ i ∈ t, ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ (eH ν e fun y => (B y : ℂ)) (φ i) (x i) - φ i (x i)‖ ≤ δ := by
  obtain ⟨e, ce, rep, lef⟩ := exists_idem ν hc hf
  have cen : Continuous fun k : K => ‖e k.1‖ := by fun_prop
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ k : K, ‖e k.1‖ ∂ν + 1 := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) one_pos
  refine ⟨e, _, (eventually_all_finset t).2 fun i _ => K_unif (K := K) (hφ i) (x i) (δ := δ / A) (by positivity),
    ce, lef, fun B cB sB B0 BU B1 i hi => ?_⟩
  have cB' : Continuous fun y => (B y : ℂ) := Complex.continuous_ofReal.comp cB
  have sB' : HasCompactSupport fun y => (B y : ℂ) := sB.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  obtain ⟨i4, e1⟩ := convolution_eH_eq_integral (μ := μ) ν ce cB' sB' (hφ i) (x i)
  have e2 : ∀ k : K, ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ (fun y => (B y : ℂ)) (φ i) (x i * k.1) - φ i (x i * k.1)‖ ≤ δ / A := fun k =>
    R0_near B0 (cB.integrable_of_hasCompactSupport sB) B1 (hφ i) _ (fun y hy => BU y hy i hi k)
      (integrable_mul_comp_mul_left cB' sB' (hφ i) _)
  rw [e1, ← rep (φ i) (x i) (hE i _), ← integral_sub i4 (integrable_of_continuous_compact ν (by have := hφ i; fun_prop))]
  refine (norm_integral_le_of_norm_le (g := fun k : K => ‖e k.1‖ * (δ / A)) ((integrable_of_continuous_compact ν cen).mul_const _)
    (.of_forall fun k => ?_)).trans ?_
  · rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (e2 k) (norm_nonneg _)
  · rw [integral_mul_const, ← mul_div_assoc, div_le_iff₀ A0, mul_comm δ, hA]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
theorem inj_gen (hc : Continuous f) (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) (V : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ φ ∈ V, Continuous φ ∧ EF K f φ) :
    ∃ (e : H → ℂ) (U : Set H), U ∈ 𝓝 1 ∧ Continuous e ∧ (∀ k ∈ K, (fun k' : K => e (k'.1⁻¹ * k)) ∈ CompactTranslateSpan₃ K f) ∧
    ∀ B : H → ℝ, Continuous B → HasCompactSupport B → (∀ y, 0 ≤ B y) → (∀ y, B y ≠ 0 → y ∈ U) →
      ∫ y, B y ∂μ = 1 → ∀ φ ∈ V, LocalHarmonicAnalysis.CuspFormDecay.cv μ (eH ν e fun y => (B y : ℂ)) φ = 0 → φ = 0 := by
  obtain ⟨t, δ, hδ, ht⟩ := EisensteinContinuation.D.inj_of_close V
  obtain ⟨e, U, hU, ce, lef, hB⟩ := approx_gen (μ := μ) ν hc hf t (fun p => p.1.1) (fun p => p.2)
    (fun p => (hV _ p.1.2).1) (fun p => (hV _ p.1.2).2) hδ
  refine ⟨e, U, hU, ce, lef, fun B cB sB B0 BU B1 φ hφ h0 => ?_⟩
  have cB' : Continuous fun y => (B y : ℂ) := Complex.continuous_ofReal.comp cB
  have sB' : HasCompactSupport fun y => (B y : ℂ) := sB.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have c1 := continuous_eH ν ce cB'
  have s1 := hasCompactSupport_eH ν (e := e) sB'
  have := ht ⟨⟨fun φ => LocalHarmonicAnalysis.CuspFormDecay.cv μ (eH ν e fun y => (B y : ℂ)) φ.1, fun a b => by
    rw [Submodule.coe_add]; exact convolution_add_right₂ c1 s1 (hV _ a.2).1 (hV _ b.2).1⟩, fun c a => by
    simp only [Submodule.coe_smul, convolution_smul_right₂, RingHom.id_apply]⟩ (fun p hp => hB B cB sB B0 BU B1 p hp) ⟨φ, hφ⟩ h0
  exact congrArg Subtype.val this
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {h : H → ℂ}
theorem hasCompactTypeOf_convolution {K : Subgroup H} {f : H → ℂ} (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) (hc : Continuous h) (hs : HasCompactSupport h)
    (hl : ∀ y, (fun k : K => h (k.1⁻¹ * y)) ∈ CompactTranslateSpan₃ K f) {φ : H → ℂ} (cφ : Continuous φ) :
    EF K f (LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ) := fun x => by
  have := T_int hf (ν := μ) (g := fun y => φ (x * y) • fun k : K => h (k.1⁻¹ * y))
    (fun y => Submodule.smul_mem _ _ (hl y)) fun κ => by
      refine (integrable_mul_comp_mul_left (by fun_prop) (hs.comp_homeomorph (Homeomorph.mulLeft κ.1⁻¹)) cφ x).congr (.of_forall fun g => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  convert this using 1
  funext κ
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm (φ _)]
  exact R_shift φ x κ.1
theorem R_ent (hc : Continuous h) (hs : HasCompactSupport h) {L : H → ℝ} (cL : Continuous L) {w : H → ℂ}
    (cw : Continuous w) (x) :
    Differentiable ℂ fun s : ℂ => LocalHarmonicAnalysis.CuspFormDecay.cv μ h (fun z => Complex.exp (s * L z) * w z) x := by
  have hK : IsCompact (tsupport h) := hs
  have : IsFiniteMeasure (μ.restrict (tsupport h)) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have c : Continuous fun p : ℂ × H => h p.2 * (Complex.exp (p.1 * L (x * p.2)) * w (x * p.2)) := by fun_prop
  have : (fun s : ℂ => LocalHarmonicAnalysis.CuspFormDecay.cv μ h (fun z => Complex.exp (s * L z) * w z) x) =
      fun s => ∫ y in tsupport h, h y * (Complex.exp (s * L (x * y)) * w (x * y)) ∂μ := funext fun s => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]]
    rfl
  rw [this]
  refine GlobalIntertwining.holo_int (fun y => by fun_prop) (fun s => ?_) fun s => ?_
  · exact (c.comp (Continuous.prodMk_right s)).aestronglyMeasurable
  · obtain ⟨B, hB⟩ := ((isCompact_closedBall s 1).prod hK).exists_bound_of_continuousOn c.continuousOn
    refine ⟨max B 0, Filter.mem_of_superset (Metric.closedBall_mem_nhds s one_pos) fun t ht y => ?_⟩
    by_cases hy : y ∈ tsupport h
    · exact (hB (t, y) ⟨ht, hy⟩).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hy]
theorem R_eis (hc : Continuous h) (hs : HasCompactSupport h) {Q : Type} [Countable Q] (a : Q → H) {Φ : H → ℂ}
    (cΦ : Continuous Φ) {M : H → ℝ} (cM : Continuous M)
    (hM : ∀ g, ∀ t : Finset Q, ∑ q ∈ t, ‖Φ (a q * g)‖ ≤ M g) (x) :
    LocalHarmonicAnalysis.CuspFormDecay.cv μ h (fun z => ∑' q, Φ (a q * z)) x = ∑' q, LocalHarmonicAnalysis.CuspFormDecay.cv μ h Φ (a q * x) := by
  have i : ∀ q, Integrable (fun y => h y * Φ (a q * x * y)) μ := fun q => integrable_mul_comp_mul_left hc hs cΦ _
  have cb : Continuous fun y => ‖h y‖ * M (x * y) := by fun_prop
  have ib : Integrable (fun y => ‖h y‖ * M (x * y)) μ := cb.integrable_of_hasCompactSupport hs.norm.mul_right
  simp only [LocalHarmonicAnalysis.CuspFormDecay.cv]
  rw [integral_tsum_of_summable_integral_norm i (summable_of_sum_le (fun γ => integral_nonneg fun _ => norm_nonneg _)
    (c := ∫ y, ‖h y‖ * M (x * y) ∂μ) fun t => ?_)]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [← tsum_mul_left, mul_assoc]
  · rw [← integral_finsetSum _ fun γ _ => (i γ).norm]
    refine integral_mono (integrable_finsetSum _ fun γ _ => (i γ).norm) ib fun y => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM (x * y) t) (norm_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [norm_mul, mul_assoc]
theorem integral_convolution_comm_constantTerm (hc : Continuous h) (hs : HasCompactSupport h) {U : Subgroup H} {ν : Measure U} {F : Set U}
    [IsFiniteMeasure (ν.restrict F)] (hF : ∃ K, IsCompact K ∧ ∀ᵐ u ∂ν.restrict F, u ∈ K) {φ : H → ℂ}
    (cφ : Continuous φ) (x) :
    ∫ u, LocalHarmonicAnalysis.CuspFormDecay.cv μ h φ (u.1 * x) ∂ν.restrict F = LocalHarmonicAnalysis.CuspFormDecay.cv μ h (fun z => ∫ u, φ (u.1 * z) ∂ν.restrict F) x := by
  obtain ⟨K', hK', e'⟩ := hF
  have hK : IsCompact (tsupport h) := hs
  have c : Continuous fun p : U × H => h p.2 * φ (p.1.1 * x * p.2) := by fun_prop
  simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, ← integral_const_mul, mul_assoc]
  refine integral_integral_swap ?_
  obtain ⟨B, hB⟩ := (hK'.prod hK).exists_bound_of_continuousOn c.continuousOn
  have := ((integrable_const (1 : ℝ)).mul_prod (μ := ν.restrict F) (ν := μ) ((integrable_indicator_iff hK.measurableSet).2
    (integrableOn_const (C := B) hK.measure_lt_top.ne)))
  refine this.mono' (c.aestronglyMeasurable.congr (.of_forall fun p => ?_)) ?_
  · simp only [Function.uncurry, mul_assoc]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae e'] with q hq
  by_cases hg : q.2 ∈ tsupport h
  · rw [one_mul, Set.indicator_of_mem hg]
    have := hB q ⟨hq, hg⟩
    simpa only [Function.uncurry, mul_assoc] using this
  · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hg, hg]
theorem R_loc {L : H → ℝ} {c : ℝ} (hl : ∀ x, ∀ y ∈ tsupport h, L x - c ≤ L (x * y)) (T : ℝ) (Φ Φ' : H → ℂ)
    (e : ∀ x, T < L x → Φ x = Φ' x) (x) (hx : T + c < L x) : LocalHarmonicAnalysis.CuspFormDecay.cv μ h Φ x = LocalHarmonicAnalysis.CuspFormDecay.cv μ h Φ' x := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ tsupport h
  · rw [e _ (by have := hl x y hy; linarith)]
  · simp [image_eq_zero_of_notMem_tsupport hy]
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
def LeviRestrictionOrthogonal : Prop := ForallSiegelSectionData fun _ d => FiniteDimensional ℂ d.𝒲 → d.𝒲 ≤ d.𝒟 →
  (∀ w ∈ d.𝒲, ∀ x, ∀ c ∈ d.𝒵, d.leviInner (d.res w x) c = 0) ∧
  ∀ Φ ∈ d.𝒟, (∀ t x, Φ (d.z t x) = Real.exp (d.ρ * t) * Φ x) → ∃ w ∈ d.𝒲, ∀ x, d.res (Φ - w) x ∈ d.𝒵
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
noncomputable section
namespace UnitaryWhittaker
def IntertwiningExchangesSections : Prop := ForallSiegelSectionData fun _ d => FiniteDimensional ℂ d.𝒲 →
  (∀ w ∈ d.𝒲, ∃ B, ∀ x, ‖w x‖ ≤ B * Real.exp (d.ρ * d.H x)) →
  (∀ s : ℂ, d.ρ < s.re → ∀ w ∈ d.𝒲₁, d.flatSection s (d.IntertwiningOperator (d.flatSection s w)) ∈ d.𝒲₂) ∧
  (∀ s : ℂ, d.ρ < s.re → ∀ w ∈ d.𝒲₂, d.flatSection s (d.IntertwiningOperator (d.flatSection s w)) ∈ d.𝒲₁)
end UnitaryWhittaker
end
end
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SmoothedVectors
open SymplecticTransfer LocalHarmonicAnalysis.CuspFormDecay
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {μ : Measure H} {D : Set H} {𝒩 : Set (Subgroup H)}
def LatticeCountLocalBound (Γ : Subgroup H) (μ : Measure H) (D K : Set H) (w : H → ℝ) : Prop :=
  ∀ Φ : H → ℂ, Measurable Φ → (∀ γ ∈ Γ, ∀ g, Φ (γ * g) = Φ g) → ∀ g,
    ∫⁻ y in K, ‖Φ (g * y)‖ₑ ∂μ ≤ ENNReal.ofReal (w g) * eLpNorm Φ 2 (μ.restrict D)
structure Cl (Γ : Subgroup H) (μ : Measure H) (D : Set H) (σ : Submodule ℂ (H → ℂ)) (v : H → ℂ) : Prop where
  meas : Measurable v
  inv : ∀ γ ∈ Γ, ∀ g, v (γ * g) = v g
  cl : ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ' ∈ σ, eLpNorm (v - φ') 2 (μ.restrict D) < ε
section est
variable [μ.IsHaarMeasure]
theorem integrable_and_norm_cv_le_eLpNorm {α : H → ℂ} (ac : Continuous α) (as : HasCompactSupport α) {w : H → ℝ} (w0 : ∀ g, 0 ≤ w g)
    (hw : LatticeCountLocalBound Γ μ D (tsupport α) w) : ∃ A : ℝ, 0 ≤ A ∧ ∀ Φ : H → ℂ, Measurable Φ → (∀ γ ∈ Γ, ∀ g, Φ (γ * g) = Φ g) →
    eLpNorm Φ 2 (μ.restrict D) ≠ ⊤ → ∀ g, Integrable (fun x => α x * Φ (g * x)) μ ∧
      ‖cv μ α Φ g‖ ≤ A * w g * (eLpNorm Φ 2 (μ.restrict D)).toReal := by
  obtain ⟨A, A0, hA⟩ := UnitaryHeckeSmoothing.test_bd ac as
  refine ⟨A, A0, fun Φ hm hi hN g => ?_⟩
  have hK : IsCompact (tsupport α) := as
  have key : ∫⁻ x, ‖α x * Φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A * ∫⁻ y in tsupport α, ‖Φ (g * y)‖ₑ ∂μ := by
    rw [← lintegral_indicator hK.measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ tsupport α
    · rw [Set.indicator_of_mem hx, enorm_mul, ← ofReal_norm (α x)]
      gcongr
      exact hA x
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have b := key.trans (mul_le_mul' le_rfl (hw Φ hm hi g))
  have e : ENNReal.ofReal A * (ENNReal.ofReal (w g) * eLpNorm Φ 2 (μ.restrict D)) =
      ENNReal.ofReal (A * w g * (eLpNorm Φ 2 (μ.restrict D)).toReal) := by
    rw [ENNReal.ofReal_mul (mul_nonneg A0 (w0 g)), ENNReal.ofReal_mul A0, ENNReal.ofReal_toReal hN, mul_assoc]
  rw [e] at b
  refine ⟨⟨ac.aestronglyMeasurable.mul (hm.comp (measurable_const_mul g)).aestronglyMeasurable,
    b.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg A0 (w0 g)) ENNReal.toReal_nonneg), ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm _).trans b
end est
theorem exists_seq {σ : Submodule ℂ (H → ℂ)} {v : H → ℂ}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ' ∈ σ, eLpNorm (v - φ') 2 (μ.restrict D) < ε) :
    ∃ φ : ℕ → H → ℂ, (∀ k, φ k ∈ σ) ∧ (∀ k, eLpNorm (v - φ k) 2 (μ.restrict D) ≤ 1) ∧
      Tendsto (fun k => eLpNorm (v - φ k) 2 (μ.restrict D)) atTop (𝓝 0) := by
  have p : ∀ k : ℕ, 0 < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := fun k => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  choose φ h1 h2 using fun k => h _ (p k)
  refine ⟨φ, h1, fun k => (h2 k).le.trans ?_, ?_⟩
  · rw [ENNReal.inv_le_one]
    exact_mod_cast Nat.succ_pos k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero) (fun _ => bot_le) fun k => (h2 k).le
namespace Cl
variable {σ : Submodule ℂ (H → ℂ)} {v : H → ℂ}
theorem memLp (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) : MemLp v 2 (μ.restrict D) := by
  obtain ⟨φ, hφ, e⟩ := h.cl 1 one_pos
  have c := hσ.1 hφ
  have m : MemLp (v - φ) 2 (μ.restrict D) :=
    memLp_iff.2 (e.trans ENNReal.one_lt_top)
  simpa using m.add c.2.2.1
theorem sub (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) {φ : H → ℂ} (hφ : φ ∈ σ) :
    Measurable (v - φ) ∧ (∀ γ ∈ Γ, ∀ g, (v - φ) (γ * g) = (v - φ) g) ∧ eLpNorm (v - φ) 2 (μ.restrict D) ≠ ⊤ :=
  have c := hσ.1 hφ
  ⟨h.meas.sub c.1.measurable, fun γ hγ g => by simp [h.inv γ hγ, c.2.1 γ hγ], (h.memLp hσ |>.sub c.2.2.1).eLpNorm_ne_top⟩
theorem nrm (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) {φ : H → ℂ} (hφ : φ ∈ σ)
    (hb : eLpNorm (v - φ) 2 (μ.restrict D) ≤ 1) :
    (eLpNorm φ 2 (μ.restrict D)).toReal ≤ (eLpNorm v 2 (μ.restrict D)).toReal + 1 := by
  have c := hσ.1 hφ
  have m := h.memLp hσ
  have e : φ = v - (v - φ) := by simp
  have l : eLpNorm φ 2 (μ.restrict D) ≤ eLpNorm v 2 (μ.restrict D) + 1 := by
    conv_lhs => rw [e]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add_right hb _)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m.eLpNorm_ne_top, ENNReal.one_ne_top⟩) l
  rwa [ENNReal.toReal_add m.eLpNorm_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at this
variable [μ.IsHaarMeasure] {α : H → ℂ} {w : H → ℝ}
theorem diff (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) (ac : Continuous α) (as : HasCompactSupport α)
    (w0 : ∀ g, 0 ≤ w g) (hw : LatticeCountLocalBound Γ μ D (tsupport α) w) : ∃ A : ℝ, 0 ≤ A ∧ ∀ φ ∈ σ, ∀ g,
    cv μ α (v - φ) g = cv μ α v g - cv μ α φ g ∧
    ‖cv μ α v g - cv μ α φ g‖ ≤ A * w g * (eLpNorm (v - φ) 2 (μ.restrict D)).toReal := by
  obtain ⟨A, A0, hA⟩ := integrable_and_norm_cv_le_eLpNorm ac as w0 hw
  refine ⟨A, A0, fun φ hφ g => ?_⟩
  have c := hσ.1 hφ
  obtain ⟨s1, s2, s3⟩ := h.sub hσ hφ
  have e : cv μ α (v - φ) g = cv μ α v g - cv μ α φ g := by
    simp only [cv, Pi.sub_apply, mul_sub]
    exact integral_sub (hA v h.meas h.inv (h.memLp hσ).eLpNorm_ne_top g).1 (UnitaryHeckeSmoothing.integrable_mul_comp_mul_left ac as c.1 g)
  exact ⟨e, e ▸ (hA _ s1 s2 s3 g).2⟩
theorem unif (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) (ac : Continuous α) (as : HasCompactSupport α)
    (wc : Continuous w) (w0 : ∀ g, 0 ≤ w g) (hw : LatticeCountLocalBound Γ μ D (tsupport α) w) {φ : ℕ → H → ℂ} (hφ : ∀ k, φ k ∈ σ)
    (ht : Tendsto (fun k => eLpNorm (v - φ k) 2 (μ.restrict D)) atTop (𝓝 0)) {K : Set H} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ g ∈ K, ‖cv μ α v g - cv μ α (φ k) g‖ < ε := by
  obtain ⟨A, A0, hA⟩ := h.diff hσ ac as w0 hw
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn wc.continuousOn
  have t : Tendsto (fun k => (A * |C| + 1) * (eLpNorm (v - φ k) 2 (μ.restrict D)).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).const_mul (A * |C| + 1)
  filter_upwards [t.eventually_lt_const hε] with k hk g hg
  have n0 := (ENNReal.toReal_nonneg (a := eLpNorm (v - φ k) 2 (μ.restrict D)))
  refine ((hA _ (hφ k) g).2.trans ?_).trans_lt hk
  refine mul_le_mul_of_nonneg_right ?_ n0
  have : w g ≤ |C| := (le_abs_self _).trans ((hC g hg).trans (le_abs_self _))
  nlinarith
theorem lim (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) (ac : Continuous α) (as : HasCompactSupport α)
    (wc : Continuous w) (w0 : ∀ g, 0 ≤ w g) (hw : LatticeCountLocalBound Γ μ D (tsupport α) w) {φ : ℕ → H → ℂ} (hφ : ∀ k, φ k ∈ σ)
    (ht : Tendsto (fun k => eLpNorm (v - φ k) 2 (μ.restrict D)) atTop (𝓝 0)) (g : H) :
    Tendsto (fun k => cv μ α (φ k) g) atTop (𝓝 (cv μ α v g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.unif hσ ac as wc w0 hw hφ ht isCompact_singleton hε] with k hk
  rw [dist_comm, dist_eq_norm]; exact hk g rfl
theorem cont (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) (ac : Continuous α) (as : HasCompactSupport α)
    (wc : Continuous w) (w0 : ∀ g, 0 ≤ w g) (hw : LatticeCountLocalBound Γ μ D (tsupport α) w) : Continuous (cv μ α v) := by
  obtain ⟨φ, h1, -, h2⟩ := exists_seq h.cl
  have : TendstoLocallyUniformly (fun k => cv μ α (φ k)) (cv μ α v) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h.unif hσ ac as wc w0 hw h1 h2 hK hε] with k hk g hg
    rw [dist_eq_norm]; exact hk g hg
  exact this.continuous (Eventually.of_forall fun k => UnitaryHeckeSmoothing.continuous_convolution₂ ac as (hσ.1 (h1 k)).1).frequently
theorem cusp (h : Cl Γ μ D σ v) (hσ : ClosedInv Γ 𝒩 μ D σ) (ac : Continuous α) (as : HasCompactSupport α)
    (wc : Continuous w) (w0 : ∀ g, 0 ≤ w g) (hw : LatticeCountLocalBound Γ μ D (tsupport α) w) : Cuspidal Γ 𝒩 (cv μ α v) := by
  intro U hU ν E q g
  obtain ⟨φ, h1, -, h2⟩ := exists_seq h.cl
  have wcv := h.cont hσ ac as wc w0 hw
  obtain ⟨K, hK, hE⟩ := q.2.2.2
  have := q.1
  have fin : IsFiniteMeasure (ν.restrict E) := ⟨by simp [q.2.2.1]⟩
  have hK' : IsCompact ((fun u : U => u.1 * g) '' K) := hK.image (continuous_subtype_val.mul continuous_const)
  have iw : ∀ {f : H → ℂ}, Continuous f → Integrable (fun u : U => f (u.1 * g)) (ν.restrict E) := fun hf =>
    (ContinuousOn.integrableOn_compact hK (hf.comp (continuous_subtype_val.mul continuous_const)).continuousOn).mono_set hE
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨k, hk⟩ := (h.unif hσ ac as wc w0 hw h1 h2 hK' hε).exists
  have c := hσ.1 (h1 k)
  have z : ∫ u in E, cv μ α (φ k) (u.1 * g) ∂ν = 0 :=
    WhittakerL2Bounds.conv_cusp (ν := μ) (j := id) measurable_id (ac.integrable_of_hasCompactSupport as) c.1
      (WhittakerL2Bounds.LocallyBoundedOnSupport.of_cpt as c.1) c.2.2.2 U hU ν E q g
  have e : ∫ u in E, cv μ α v (u.1 * g) ∂ν = ∫ u in E, (cv μ α v (u.1 * g) - cv μ α (φ k) (u.1 * g)) ∂ν := by
    rw [integral_sub (iw wcv) (iw (UnitaryHeckeSmoothing.continuous_convolution₂ ac as c.1)), z, sub_zero]
  rw [e, zero_add]
  refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans (by simp [Measure.real, q.2.2.1])
  filter_upwards [ae_restrict_mem₀ q.2.1.nullMeasurableSet] with u hu
  exact (hk _ ⟨u, hE hu, rfl⟩).le
theorem mem [Countable Γ] [μ.IsMulRightInvariant] (hD : IsFundamentalDomain Γ D μ) (h : Cl Γ μ D σ v)
    (hσ : ClosedInv Γ 𝒩 μ D σ) (ac : Continuous α) (as : HasCompactSupport α)
    (wc : Continuous w) (w0 : ∀ g, 0 ≤ w g) (hw : LatticeCountLocalBound Γ μ D (tsupport α) w) : cv μ α v ∈ σ := by
  have wcv := h.cont hσ ac as wc w0 hw
  have αi := ac.integrable_of_hasCompactSupport (μ := μ) as
  obtain ⟨φ, h1, -, h2⟩ := exists_seq h.cl
  have L2 : ∀ f : H → ℂ, Measurable f → (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) →
      eLpNorm (fun y => ∫ x, α x * f (y * x) ∂μ) 2 (μ.restrict D) ≤
        (∫⁻ x, ‖α x‖ₑ ∂μ) * eLpNorm f 2 (μ.restrict D) := fun f hf hi =>
    WhittakerL2Bounds.cs (F := fun x y => f (y * x)) αi.1 (hf.comp (measurable_snd.mul measurable_fst)) fun x _ => (WhittakerL2Bounds.eLpNorm_mul_right_restrict hD hi x).le
  refine hσ.2.2 _ ⟨wcv, fun γ hγ => WhittakerL2Bounds.conv_inv (ν := μ) (j := id) (α := α) (h.inv γ hγ),
    memLp_iff.2 ((L2 _ h.meas h.inv).trans_lt (ENNReal.mul_lt_top αi.2 (h.memLp hσ).eLpNorm_lt_top)),
    h.cusp hσ ac as wc w0 hw⟩ fun ε hε => ?_
  have t : Tendsto (fun k => (∫⁻ x, ‖α x‖ₑ ∂μ) * eLpNorm (v - φ k) 2 (μ.restrict D)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr αi.2.ne)
  obtain ⟨k, hk⟩ := (t.eventually_lt_const hε).exists
  obtain ⟨A, A0, hA⟩ := h.diff hσ ac as w0 hw
  obtain ⟨s1, s2, -⟩ := h.sub hσ (h1 k)
  refine ⟨cv μ α (φ k), WhittakerL2Bounds.conv_mem hD measurable_id αi (WhittakerL2Bounds.LocallyBoundedOnSupport.of_cpt as (hσ.1 (h1 k)).1) hσ (h1 k), ?_⟩
  have e : cv μ α v - cv μ α (φ k) = fun y => ∫ x, α x * (v - φ k) (y * x) ∂μ :=
    funext fun g => ((hA _ (h1 k) g).1).symm
  rw [e]
  exact (L2 _ s1 s2).trans_lt hk
end Cl
theorem appr {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
    (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ} (hc : Continuous φ) (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g)
    (h2 : MemLp φ 2 (μ.restrict D)) {Ω : Set H} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) : ∃ U ∈ 𝓝 (1 : H),
    ∀ α : H → ℝ, Continuous α → HasCompactSupport α → Function.support α ⊆ U → (∀ x, 0 ≤ α x) → ∫ x, α x ∂μ = 1 →
    eLpNorm (φ - cv μ (fun x => (α x : ℂ)) φ) 2 (μ.restrict D) ≤ ENNReal.ofReal ε ∧
      ∀ g ∈ Ω, ‖φ g - cv μ (fun x => (α x : ℂ)) φ g‖ ≤ ε := by
  have u1 := WhittakerL2Bounds.eventually_eLpNorm_sub_mul_right_le hD hc hf h2 (ENNReal.ofReal ε) (by simpa using hε)
  have u2 : ∀ᶠ y in 𝓝 (1 : H), ∀ g ∈ Ω, ‖φ g - φ (g * y)‖ < ε :=
    hΩ.eventually_forall_of_forall_eventually (x₀ := (1 : H)) (P := fun y g => ‖φ g - φ (g * y)‖ < ε) fun g _ => by
      have cN : Continuous fun p : H × H => ‖φ p.2 - φ (p.2 * p.1)‖ := by fun_prop
      exact cN.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  refine ⟨_, u1.and u2, fun α ac as sU a0 a1 => ?_⟩
  have ai := ac.integrable_of_hasCompactSupport (μ := μ) as
  set β : H → ℂ := fun x => (α x : ℂ) with hβ
  have bc : Continuous β := Complex.continuous_ofReal.comp ac
  have bs : HasCompactSupport β := as.comp_left Complex.ofReal_zero
  have bi : Integrable β μ := bc.integrable_of_hasCompactSupport bs
  have b1 : ∫ x, β x ∂μ = 1 := by rw [hβ, integral_complex_ofReal, a1]; rfl
  have e : ∀ g, φ g - cv μ β φ g = ∫ x, β x * (φ g - φ (g * x)) ∂μ := fun g => by
    simp only [mul_sub]
    rw [integral_sub (bi.mul_const _) (UnitaryHeckeSmoothing.integrable_mul_comp_mul_left bc bs hc g), integral_mul_const, b1, one_mul]; rfl
  have nb : ∀ x, ‖β x‖ = α x := fun x => by rw [hβ, Complex.norm_real, Real.norm_of_nonneg (a0 x)]
  have hU : ∀ x, β x ≠ 0 → x ∈ {y | eLpNorm (φ - fun x => φ (x * y)) 2 (μ.restrict D) ≤ ENNReal.ofReal ε ∧
      ∀ g ∈ Ω, ‖φ g - φ (g * y)‖ < ε} := fun x hx => sU fun h => hx (by simp [hβ, h])
  constructor
  · have hm : Measurable (Function.uncurry fun (x y : H) => φ y - φ (y * x)) :=
      (hc.comp continuous_snd).measurable.sub (hc.measurable.comp (measurable_snd.mul measurable_fst))
    have c := WhittakerL2Bounds.cs (ν := μ) (μ := μ.restrict D) bi.1 hm (B := ENNReal.ofReal ε) fun x hx => (hU x hx).1
    have l1 : ∫⁻ x, ‖β x‖ₑ ∂μ = 1 := by
      have := ofReal_integral_eq_lintegral_ofReal ai (Eventually.of_forall a0)
      rw [a1, ENNReal.ofReal_one] at this
      rw [this]
      exact lintegral_congr fun x => by rw [← ofReal_norm, nb]
    rw [l1, one_mul] at c
    have e' : φ - cv μ β φ = fun y => ∫ x, β x * (φ y - φ (y * x)) ∂μ := funext e
    rw [e']; exact c
  · intro g hg
    rw [e]
    refine (norm_integral_le_of_norm_le (ai.mul_const ε) (Eventually.of_forall fun x => ?_)).trans
      (by rw [integral_mul_const, a1, one_mul])
    by_cases hx : β x = 0
    · simp [hx, show α x = 0 by simpa [hβ] using hx]
    · rw [norm_mul, nb]
      exact mul_le_mul_of_nonneg_left ((hU x hx).2 g hg).le (a0 x)
theorem rt_cv_eq_cv_translate {μ : Measure H} [μ.IsHaarMeasure] (α φ : H → ℂ) (y : H) :
    rt y (cv μ α φ) = cv μ (fun z => α (y⁻¹ * z)) φ := funext fun g => convolution_mul_right α φ g y
theorem latticeCountLocalBound_of_ncard_le {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
    (hD : IsFundamentalDomain Γ D μ) {K : Set H} (hK : IsCompact K) {N : H → ℝ} (N0 : ∀ g, 0 ≤ N g)
    (hN : ∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ K}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ K}.ncard : ℝ) ≤ N g) :
    LatticeCountLocalBound Γ μ D K fun g => Real.sqrt (μ.real K) * Real.sqrt (N g) := fun Φ hm hi g => by
  have h1 := WhittakerL2Bounds.holder (μ := μ.restrict K) (u := fun _ => 1) (f := fun y => Φ (g * y))
    aestronglyMeasurable_const (hm.comp (measurable_const_mul g)).aestronglyMeasurable
  simp only [enorm_one, one_mul] at h1
  refine h1.trans ?_
  have mS : MeasurableSet {y | g⁻¹ * y ∈ K} := measurable_const_mul _ hK.measurableSet
  have h2 : ∫⁻ y in K, ‖Φ (g * y)‖ₑ ^ 2 ∂μ = ∫⁻ y in {y | g⁻¹ * y ∈ K}, ‖Φ y‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator mS,
      ← lintegral_mul_left_eq_self (μ := μ) (Set.indicator {y | g⁻¹ * y ∈ K} _) g]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ K <;> simp [Set.indicator, hy]
  have es : ∀ x, {γ : Γ | γ.1 * x ∈ {y | g⁻¹ * y ∈ K}} = {γ : Γ | g⁻¹ * γ.1 * x ∈ K} := fun x =>
    Set.ext fun γ => by simp [mul_assoc]
  have h3 := WhittakerL2Bounds.lint_count (Γ := Γ) hD mS (N := N g) (fun x => by rw [es]; exact hN g x)
    (f := fun y => ‖Φ y‖ₑ ^ 2) (hm.enorm.pow_const 2) fun γ hγ y => by rw [hi γ hγ]
  rw [WhittakerL2Bounds.eL2 (fun _ : H => (1 : ℂ)) aestronglyMeasurable_const,
    WhittakerL2Bounds.eL2 (fun y => Φ (g * y)) (hm.comp (measurable_const_mul g)).aestronglyMeasurable,
    WhittakerL2Bounds.eL2 Φ hm.aestronglyMeasurable, h2]
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3 (by norm_num))).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
  congr 1
  simp only [enorm_one, one_pow, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (N0 g) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Measure.real]
end UnitaryWhittaker.SmoothedVectors
end
end
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SmoothedVectors
open SymplecticTransfer LocalHarmonicAnalysis.CuspFormDecay
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
section W
variable {μ : Measure H} [μ.IsHaarMeasure] {U : Subgroup H} {ρ : Measure U} [ρ.IsHaarMeasure] {F K : Set U}
  {c : U → ℂ} {φ : H → ℂ}
theorem W_int (hF : ρ F = 1) (hK : IsCompact K) (hFK : F ⊆ K) (cc : Continuous c) (hc : Continuous φ) (g : H) :
    Integrable (fun u : U => φ (u.1 * g) * c u) (ρ.restrict F) :=
  (ContinuousOn.integrableOn_compact hK ((hc.comp (continuous_subtype_val.mul
    continuous_const)).mul cc).continuousOn).mono_set hFK
theorem W_cont (hF : ρ F = 1) (hK : IsCompact K) (hFK : F ⊆ K) (hFm : NullMeasurableSet F ρ) (cc : Continuous c)
    (c1 : ∀ u, ‖c u‖ ≤ 1) (hc : Continuous φ) : Continuous fun g => ∫ u in F, φ (u.1 * g) * c u ∂ρ := by
  have : IsFiniteMeasure (ρ.restrict F) := ⟨by simp [hF]⟩
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨L, hL, hg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, hC⟩ := ((hK.image continuous_subtype_val).mul hL).exists_bound_of_continuousOn hc.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => C) (Eventually.of_forall fun g =>
    (W_int hF hK hFK cc hc g).1) ?_ (integrable_const C) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hg] with g hg
    filter_upwards [ae_restrict_mem₀ hFm] with u hu
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (c1 u)).trans (hC _ (Set.mul_mem_mul ⟨u, hFK hu, rfl⟩ hg))
  · exact ((hc.comp (continuous_const_mul _)).mul continuous_const).continuousAt
theorem W_ne (hF : ρ F = 1) (hK : IsCompact K) (hFK : F ⊆ K) (hFm : NullMeasurableSet F ρ) (cc : Continuous c)
    (c1 : ∀ u, ‖c u‖ ≤ 1) (hc : Continuous φ) (h0 : ∫ u in F, φ (u.1 * 1) * c u ∂ρ ≠ 0) : ∃ V ∈ 𝓝 (1 : H),
    ∀ α : H → ℝ, Continuous α → HasCompactSupport α → Function.support α ⊆ V → (∀ x, 0 ≤ α x) → ∫ x, α x ∂μ = 1 →
    ∫ u in F, cv μ (fun x => (α x : ℂ)) φ (u.1 * 1) * c u ∂ρ ≠ 0 := by
  set W : H → ℂ := fun g => ∫ u in F, φ (u.1 * g) * c u ∂ρ with hW
  have Wc : Continuous W := W_cont hF hK hFK hFm cc c1 hc
  have p := norm_pos_iff.2 h0
  refine ⟨_, (Wc.continuousAt (x := 1)).eventually
    (Metric.ball_mem_nhds _ (half_pos p)), fun α ac as sU a0 a1 e => ?_⟩
  have ai := ac.integrable_of_hasCompactSupport (μ := μ) as
  set β : H → ℂ := fun x => (α x : ℂ) with hβ
  have bc : Continuous β := Complex.continuous_ofReal.comp ac
  have bs : HasCompactSupport β := as.comp_left Complex.ofReal_zero
  have bi : Integrable β μ := bc.integrable_of_hasCompactSupport bs
  have b1 : ∫ x, β x ∂μ = 1 := by rw [hβ, integral_complex_ofReal, a1]; rfl
  have fub := WhittakerL2Bounds.fubini_integral_conv_mul_swap (ν := μ) (j := id) measurable_id bi hc (WhittakerL2Bounds.LocallyBoundedOnSupport.of_cpt bs hc) hF hK hFK hFm
    cc.measurable c1 (1 : H)
  have z : ∫ x, β x * W x ∂μ = 0 := by
    have := fub.symm.trans e
    simpa [hW] using this
  have i2 : Integrable (fun x => β x * W x) μ := (bc.mul Wc).integrable_of_hasCompactSupport bs.mul_right
  have e2 : W 1 = ∫ x, β x * (W 1 - W x) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub (bi.mul_const _) i2, z, sub_zero, integral_mul_const, b1, one_mul]
  have le : ‖W 1‖ ≤ ‖W 1‖ / 2 := by
    calc ‖W 1‖ = ‖∫ x, β x * (W 1 - W x) ∂μ‖ := by rw [← e2]
      _ ≤ ∫ x, α x * (‖W 1‖ / 2) ∂μ := norm_integral_le_of_norm_le (ai.mul_const _) (Eventually.of_forall fun x => ?_)
      _ = ‖W 1‖ / 2 := by rw [integral_mul_const, a1, one_mul]
    by_cases hx : α x = 0
    · simp [hβ, hx]
    · have : W x ∈ Metric.ball (W 1) (‖W 1‖ / 2) := sU hx
      rw [norm_mul, hβ]
      simp only [Complex.norm_real, Real.norm_of_nonneg (a0 x)]
      refine mul_le_mul_of_nonneg_left ?_ (a0 x)
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.1 this).le
  have p' : 0 < ‖W 1‖ := p
  linarith
end W
end UnitaryWhittaker.SmoothedVectors
end
end
