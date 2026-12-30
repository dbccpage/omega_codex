import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AdelicPoints
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.QuasiSplitUnitaryReduction
open NumberField Matrix MeasureTheory Filter IsDedekindDomain ArtinGalois.UGrp
open scoped QuadraticAlgebra

variable {Kp : Type} [Field Kp] [NumberField Kp] (d : Kp) {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev AKd : Type := Q (A Kp) (algebraMap Kp (A Kp) d)
def φd : Q Kp d →+* AKd d := quadraticRingMap (algebraMap Kp (A Kp)) d

def atW (w : InfinitePlace Kp) (z : AKd d) : w.Completion × w.Completion := (z.re.1 w, z.im.1 w)

def hsq (w : InfinitePlace Kp) (x : ι → AKd d) : ℝ := ∑ i, (‖(atW d w (x i)).1‖ ^ 2 + w d * ‖(atW d w (x i)).2‖ ^ 2)

def IntAt (v : HeightOneSpectrum (𝓞 Kp)) (z : AKd d) : Prop :=
  2 * pv v z.re ∈ v.adicCompletionIntegers Kp ∧
    pv v z.re * pv v z.re - pv v (algebraMap Kp (A Kp) d) * pv v z.im * pv v z.im ∈ v.adicCompletionIntegers Kp

def Lat (x : ι → AKd d) : Prop := ∀ v i, IntAt d v (x i)

def AdelicMaximalCompactGL : Subgroup (GL ι (AKd d)) where
  carrier := {g | (∀ x, Lat d x → Lat d ((g : Matrix ι ι (AKd d)) *ᵥ x)) ∧
    (∀ x, Lat d x → Lat d (((g⁻¹ : GL ι (AKd d)) : Matrix ι ι (AKd d)) *ᵥ x)) ∧
    ∀ w x, hsq d w ((g : Matrix ι ι (AKd d)) *ᵥ x) = hsq d w x}
  one_mem' := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun w x => ?_⟩ <;> simpa using hx
  mul_mem' := by
    rintro g h ⟨g1, g2, g3⟩ ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun w x => ?_⟩
    · simpa [Units.val_mul, ← Matrix.mulVec_mulVec] using g1 _ (h1 x hx)
    · simpa [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec] using h2 _ (g2 x hx)
    · simp only [Units.val_mul, ← Matrix.mulVec_mulVec, g3, h3]
  inv_mem' := by
    rintro g ⟨g1, g2, g3⟩
    refine ⟨g2, fun x hx => by simpa using g1 x hx, fun w x => ?_⟩
    have := g3 w (((g⁻¹ : GL ι (AKd d)) : Matrix ι ι (AKd d)) *ᵥ x)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
    exact this.symm


section red
variable {N : ℕ} (D : Datum Kp (Fin N))

abbrev adelicUnitaryTopology : TopologicalSpace (UnitaryAdelicPoints₂ D) := TopologicalSpace.induced
  (fun g : UnitaryAdelicPoints₂ D => (fun i j => (((g : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).re, fun i j => (((g : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).im,
    fun i j => ((((g⁻¹ : UnitaryAdelicPoints₂ D) : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).re,
    fun i j => ((((g⁻¹ : UnitaryAdelicPoints₂ D) : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).im)) inferInstance
abbrev borelAdelicGroup : MeasurableSpace (UnitaryAdelicPoints₂ D) := @borel _ (adelicUnitaryTopology D)
attribute [local instance] adelicUnitaryTopology borelAdelicGroup

structure QuasiSplitBorel where
  n : ℕ
  τ : Fin N → Fin N
  wt : Fin N → ℤ
  hS : ∀ i j, D.H i j = if j = τ i then 1 else 0
  inj : Function.Injective wt
  neg : ∀ i, wt (τ i) = -wt i
  bd : ∀ i, |wt i| ≤ n
  rng : ∀ z : ℤ, z ≠ 0 → |z| ≤ n → ∃ i, wt i = z

def ΓU : Subgroup (UnitaryAdelicPoints₂ D) := (rat D).range
def UnitaryMaximalCompact₂ : Subgroup (UnitaryAdelicPoints₂ D) := (AdelicMaximalCompactGL D.d).subgroupOf (UnitaryAdelicPoints₂ D)
def mat (g : UnitaryAdelicPoints₂ D) : Matrix (Fin N) (Fin N) (AKd D.d) := ((g : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d))
def Up (wt : Fin N → ℤ) (g : UnitaryAdelicPoints₂ D) : Prop := ∀ a b, wt a < wt b → mat D g a b = 0
def unitaryUnipotentRadical₂ (wt : Fin N → ℤ) : Subgroup (UnitaryAdelicPoints₂ D) := (SymplecticTransfer.unipotentRadicalGL wt (AKd D.d)).subgroupOf (UnitaryAdelicPoints₂ D)

variable {D}
def QuasiSplitBorel.maximalParabolicCocharacter₃ (u : QuasiSplitBorel D) (j : ℕ) (i : Fin N) : ℤ :=
  if (u.n : ℤ) - j < u.wt i then 1 else if u.wt i < j - (u.n : ℤ) then -1 else 0
def QuasiSplitBorel.𝒩 (u : QuasiSplitBorel D) : Set (Subgroup (UnitaryAdelicPoints₂ D)) := {U | ∃ j, 1 ≤ j ∧ j ≤ u.n ∧ U = unitaryUnipotentRadical₂ D (u.maximalParabolicCocharacter₃ j)}

def IsArchDiagonalExp (t : Fin N → ℝ) (a : UnitaryAdelicPoints₂ D) : Prop := ∀ i j, (i ≠ j → mat D a i j = 0) ∧ (i = j → (mat D a i i).im = 0 ∧
  (mat D a i i).re.2 = 1 ∧ ∀ w, InfinitePlace.Completion.extensionEmbedding w ((mat D a i i).re.1 w) = (Real.exp (t i) : ℂ))

def QuasiSplitBorel.Sieg (u : QuasiSplitBorel D) (Ω : Set (UnitaryAdelicPoints₂ D)) (c : ℝ) (g : UnitaryAdelicPoints₂ D) (t : Fin N → ℝ) : Prop := ∃ o ∈ Ω, ∃ a : UnitaryAdelicPoints₂ D, ∃ k ∈ UnitaryMaximalCompact₂ D,
  g = o * a * k ∧ IsArchDiagonalExp t a ∧ ∀ i j, u.wt j < u.wt i → t j - t i ≤ c
def QuasiSplitBorel.IsΩ (u : QuasiSplitBorel D) (Ω : Set (UnitaryAdelicPoints₂ D)) : Prop := IsCompact Ω ∧ ∀ o ∈ Ω, Up D u.wt o

def HasIwasawaDecomposition₃ (u : QuasiSplitBorel D) : Prop := IsCompact (UnitaryMaximalCompact₂ D : Set (UnitaryAdelicPoints₂ D)) ∧ ∀ g : UnitaryAdelicPoints₂ D, ∃ b, ∃ k ∈ UnitaryMaximalCompact₂ D, Up D u.wt b ∧ g = b * k

def StSieg (u : QuasiSplitBorel D) : Prop := ∃ Ω c, u.IsΩ Ω ∧ ∀ g, ∃ γ ∈ ΓU D, ∃ t, u.Sieg Ω c (γ * g) t

def StMeas (u : QuasiSplitBorel D) : Prop := Countable (ΓU D) ∧
  (∀ K, IsCompact K → (K ∩ (ΓU D : Set (UnitaryAdelicPoints₂ D))).Finite) ∧
  (∀ μ : Measure (UnitaryAdelicPoints₂ D), μ.IsHaarMeasure →
    μ.IsMulRightInvariant ∧ (∃ F, SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU D) F μ) ∧ ∀ F, SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU D) F μ → μ F < ⊤) ∧
  ∀ wt : Fin N → ℤ, (∀ i, wt (u.τ i) = -wt i) → (∀ i j, u.wt i ≤ u.wt j → wt i ≤ wt j) →
    (∃ (ν : Measure (unitaryUnipotentRadical₂ D wt)) (F : Set (unitaryUnipotentRadical₂ D wt)), SymplecticTransfer.IsQ (ΓU D) (unitaryUnipotentRadical₂ D wt) ν F) ∧
    ∀ ν : Measure (unitaryUnipotentRadical₂ D wt), ν.IsHaarMeasure → ν.IsMulRightInvariant


def infiniteCoordinates (g : UnitaryAdelicPoints₂ D) : Fin N → Fin N → InfinitePlace Kp → ℂ × ℂ := fun i j w =>
  (InfinitePlace.Completion.extensionEmbedding w ((mat D g i j).re.1 w),
   InfinitePlace.Completion.extensionEmbedding w ((mat D g i j).im.1 w))
def finiteCoordinates (g : UnitaryAdelicPoints₂ D) : Fin N → Fin N → FiniteAdeleRing (𝓞 Kp) Kp × FiniteAdeleRing (𝓞 Kp) Kp := fun i j =>
  ((mat D g i j).re.2, (mat D g i j).im.2)

variable (D) in
def UnitaryTestFunctions₂ : Submodule ℂ (UnitaryAdelicPoints₂ D → ℂ) := Submodule.span ℂ {α | HasCompactSupport α ∧
  ∃ (a : (Fin N → Fin N → InfinitePlace Kp → ℂ × ℂ) → ℂ) (b : (Fin N → Fin N → FiniteAdeleRing (𝓞 Kp) Kp × FiniteAdeleRing (𝓞 Kp) Kp) → ℂ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ IsLocallyConstant b ∧ ∀ g, α g = a (infiniteCoordinates g) * b (finiteCoordinates g)}
def Aut (φ : UnitaryAdelicPoints₂ D → ℂ) : Prop := Continuous φ ∧ ∀ γ ∈ ΓU D, ∀ g, φ (γ * g) = φ g
def LocBd (μ : Measure (UnitaryAdelicPoints₂ D)) (Ω : Set (UnitaryAdelicPoints₂ D)) (B r : ℝ) (φ : UnitaryAdelicPoints₂ D → ℂ) : Prop :=
  ∀ g, ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (B * ArtinGalois.SmallHeckeOperators.adelicSize D g ^ r)

def StDec (u : QuasiSplitBorel D) : Prop := ∀ μ : Measure (UnitaryAdelicPoints₂ D), μ.IsHaarMeasure →
  (∀ α ∈ UnitaryTestFunctions₂ D, ∃ K2, IsCompact K2 ∧ ∀ Ω c (r M : ℝ), u.IsΩ Ω → ∃ C : ℝ, ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B r φ →
    SymplecticTransfer.Cuspidal (ΓU D) u.𝒩 φ → ∀ g t, u.Sieg Ω c g t → ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ g‖ ≤ C * B * Real.exp (-M * ‖t‖)) ∧
  (∀ F, SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU D) F μ → ∀ K2, IsCompact K2 → ∃ C r : ℝ, 0 ≤ C ∧ ∀ φ, Aut φ → MemLp φ 2 (μ.restrict F) →
    LocBd μ K2 (C * (eLpNorm φ 2 (μ.restrict F)).toReal) r φ) ∧
  (∀ U ∈ nhds (1 : UnitaryAdelicPoints₂ D), ∃ α : UnitaryAdelicPoints₂ D → ℝ, (fun g => (α g : ℂ)) ∈ UnitaryTestFunctions₂ D ∧ Function.support α ⊆ U ∧
    (∀ x, 0 ≤ α x) ∧ ∫ x, α x ∂μ = 1) ∧
  ∀ F, SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU D) F μ → LocalHarmonicAnalysis.Smoother (ΓU D) u.𝒩 μ F ∧ LocalHarmonicAnalysis.SpecAbs (ΓU D) u.𝒩 μ F

variable (D) in
def IsUnramifiedAtFinitePlaces : Prop := ∀ v : HeightOneSpectrum (𝓞 Kp), ∃ x y : Kv v,
  IsIntegralQuadratic D v ⟨x, y⟩ ∧ Valued.v (4 * pv v (algebraMap Kp (A Kp) D.d) * y * y) = 1

def ForallQuasiSplit (P : ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)), QuasiSplitBorel D → Prop) :
    Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)) (u : QuasiSplitBorel D), IsUnramifiedAtFinitePlaces D → P Kp N D u
def QuasiSplitIwasawa : Prop := ForallQuasiSplit fun _ _ _ _ _ u => HasIwasawaDecomposition₃ u
def QuasiSplitSiegelSets : Prop := ForallQuasiSplit fun _ _ _ _ _ u => StSieg u
def QuasiSplitMeasures : Prop := ForallQuasiSplit fun _ _ _ _ _ u => StMeas u
def TDec : Prop := ForallQuasiSplit fun _ _ _ _ _ u => StDec u

end red
end ArtinGalois.QuasiSplitUnitaryReduction
