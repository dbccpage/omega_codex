import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
section
open NumberField Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc
section lc
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (m n : ℕ)
def maximalParabolicCocharacter : Fin (m + n) → ℤ := fun i => if (i : ℕ) < m then 1 else 0
abbrev MaximalParabolicRadical₂ : Subgroup (Sp (m + n) (Fv F v)) := localUnipotentRadicalSp v (maximalParabolicCocharacter m n)
abbrev MaximalParabolicLevi : Subgroup (Sp (m + n) (Fv F v)) := leviSp v (maximalParabolicCocharacter m n)
def w0 : Sp (m + n) (Fv F v) := Classical.epsilon fun w =>
  (∀ u ∈ MaximalParabolicRadical₂ v m n, w⁻¹ * u * w ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n)) ∧ (∀ u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n), w⁻¹ * u * w ∈ MaximalParabolicRadical₂ v m n) ∧
  ∀ u ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v), u ∈ MaximalParabolicLevi v m n →
    w⁻¹ * u * w ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v) ∧ genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u
def dN : Measure (MaximalParabolicRadical₂ v m n) := normalizedHaar _ {u | u.1 ∈ Kv (m + n) v}
variable {v m n}
def Lev (a : GLv (Fin m) v) (h : Sp n (Fv F v)) (l : Sp (m + n) (Fv F v)) : Prop := l ∈ MaximalParabolicLevi v m n ∧
  (∀ i j, l.val (.inl (i.castAdd n)) (.inl (j.castAdd n)) = a.val i j) ∧
  ∀ x y, l.val (Sum.map (Fin.natAdd m) (Fin.natAdd m) x) (Sum.map (Fin.natAdd m) (Fin.natAdd m) y) = h.val x y
variable (ψ : AddChar (Fv F v) Circle) (ρ : Rp (GLv (Fin m) v)) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
def Sec (w : Sp (m + n) (Fv F v)) (z : ℂ) : Set (Sp (m + n) (Fv F v) → ℂ) := {f | FSmooth f ∧
  (∀ u ∈ MaximalParabolicRadical₂ v m n, ∀ g, f (u * g) = f g) ∧ ∀ g, ∃ W ∈ Submodule.span ℂ
    {W : GLv (Fin m) v × Sp n (Fv F v) → ℂ | ∃ W₁ ∈ Wh ρ ψ⁻¹, ∃ W₂ ∈ 𝒲, W = fun p => W₁ p.1 * W₂ p.2},
    ∀ a h l, Lev a h l → f (w * l * w⁻¹ * g) = (‖a.val.det‖ : ℂ) ^ z * W (a, h)}
def IsWF (I : Set (Sp (m + n) (Fv F v) → ℂ)) (Λ : (Sp (m + n) (Fv F v) → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f ∈ I,
  (∀ u ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v), Λ (rt u f) = (ψ (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹ * Λ f) ∧
  ((∃ C : Set (MaximalParabolicRadical₂ v m n), IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ p ∈ parabolicSp v (maximalParabolicCocharacter m n), ∃ u ∈ C,
      g = p * (w0 v m n)⁻¹ * u.1) →
    Λ f = ∫ u, f ((w0 v m n)⁻¹ * u.1) * (ψ (genericCharacterArg 2⁻¹ u.1) : ℂ) ∂dN v m n)
def intertwiningIntegral (f : Sp (m + n) (Fv F v) → ℂ) (g : Sp (m + n) (Fv F v)) : ℂ :=
  ∫ u, f ((w0 v m n)⁻¹ * u.1 * g) ∂dN v m n
def lcoef (s : ℂ) : ℂ := Classical.epsilon fun C => ∀ Λ Λ',
  IsWF ψ (Sec ψ ρ 𝒲 1 (s + (n + (m + 1) / 2))) Λ → IsWF ψ (Sec ψ ρ 𝒲 (w0 v m n) (s - (n + (m + 1) / 2))) Λ' →
  ∀ f ∈ Sec ψ ρ 𝒲 1 (s + (n + (m + 1) / 2)), Λ f = C * Λ' (intertwiningIntegral f)
def gammaFactorRatio (v : Pl F) (P Pd : Polynomial ℂ) (s : ℂ) : ℂ :=
  Pd.eval ((qv v : ℂ) ^ (-s)) / P.eval ((qv v : ℂ) ^ (-(1 - s)))
def GamEq {N : ℕ} (Pi : Rp (GLv (Fin N) v)) : Prop := ∀ (m : ℕ) (τ ρ : Rp (GLv (Fin m) v)) P Pd ε Q Qd η,
  SC τ → SC ρ → IsDual τ ρ → HasPairLAndEpsilonFactors Pi τ ψ P Pd ε → HasPairLAndEpsilonFactors (triv (GLv (Fin 1) v)) τ ψ Q Qd η →
  ∃ (c : ℂ) (k : ℤ) (x₀ : ℝ), c ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re →
    lcoef ψ ρ 𝒲 s * gammaFactorRatio v Q Qd s / lcoef (n := 0) ψ ρ ⊤ s = c * (qv v : ℂ) ^ (k * s) * gammaFactorRatio v P Pd s
end lc
def IsLocalGenericLiftParameter (x : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) {n : ℕ} (𝒲 : Submodule ℂ (Sp n x.K → ℂ)) (φ : WeilDeligneTheory.Par x) : Prop :=
  (n = 0 → φ = {((WeilDeligneTheory.locOf x).one, 0)}) ∧ (0 < n → ∃ Pi : Rp (GLv (Fin (2 * n + 1)) x.v), Pi.Good ∧
    AutomorphicRepresentationsGL.Generic Pi ψ ∧ GamEq ψ 𝒲 Pi ∧ rec' x _ Pi = φ)
section real
variable {m n : ℕ}
def standardModuleSp (β : Blocks m) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (E₀ : URep (Sp n ℝ)) :
    Submodule ℂ (Sp (m + n) ℝ → E₀.E) := Submodule.span ℂ {f | Continuous f ∧
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' Kre (m + n))) ∧
  (∀ (p : Sp (m + n) ℝ) (h : Sp n ℝ) g,
    (∀ x y, wtL (fun i : Fin (m + n) => ((m - i : ℕ) : ℤ)) x < wtL (fun i : Fin (m + n) => ((m - i : ℕ) : ℤ)) y →
      p.val x y = 0) →
    (∀ x y, p.val (Sum.map (Fin.natAdd m) (Fin.natAdd m) x) (Sum.map (Fin.natAdd m) (Fin.natAdd m) y) = h.val x y) →
    f (p * g) = (∏ i : Fin m, realInducingCharacter β a ε i (p.val (.inl (i.castAdd n)) (.inl (i.castAdd n))) *
      (|p.val (.inl (i.castAdd n)) (.inl (i.castAdd n))| ^ (m + n - i) : ℝ)) • E₀.ρ h (f g)) ∧
  ∀ i j c x, i < j → β.blk i = β.blk j → a (β.blk i) = (.inr c, x) → ∀ r : ℝ → GL (Fin (m + n)) ℝ,
    (∀ θ, IsRot (i.castAdd n) (j.castAdd n) θ (r θ)) → ∀ (k : ℤ) g, |k| ≤ (c.1 : ℕ) →
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-(k * θ * Complex.I)) • f (mS (r θ) * g) = 0}
def IsQuotientSp {N : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (P : Submodule ℂ (Sp N ℝ → X))
    (E : URep (Sp N ℝ)) : Prop := ∃ T : (Sp N ℝ → X) →ₗ[ℂ] E.E, (∃ f ∈ P, T f ≠ 0) ∧ ∀ f ∈ P,
  (∀ k ∈ Kre N, T (rt k f) = E.ρ k (T f)) ∧ ∀ (X : 𝔤 N) (γ : ℝ → Sp N ℝ), ∀ f' ∈ P,
    (∀ t, (γ t).val = NormedSpace.exp (t • X.val)) → (∀ g, HasDerivAt (fun t => f (g * γ t)) (f' g) 0) →
      HasDerivAt (fun t => E.ρ (γ t) (T f)) (T f') 0
def IsParameterSp {N : ℕ} (E : URep (Sp N ℝ)) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  (∀ lam, Reg lam → IsDiscreteSeries E lam → φ = discreteSeriesSumParameter lam) ∧ ((¬∃ lam, Reg lam ∧ IsDiscreteSeries E lam) →
    ∃ (m n : ℕ) (h : N = m + n) (β : Blocks m) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ)
      (E₀ : URep (Sp n ℝ)) (lam : Fin n → ℕ), 0 < m ∧ (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧
      (Antitone fun i => (a i).2) ∧ (∀ i, 0 ≤ (a i).2) ∧ Reg lam ∧ IsDiscreteSeries E₀ lam ∧ IsQuotientSp (standardModuleSp β a ε E₀) (h ▸ E) ∧
      φ = Finset.univ.val.map a + discreteSeriesSumParameter lam + Finset.univ.val.map fun i => ((a i).1.dual, -(a i).2))
end real
section aut
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {N : ℕ}
def htA (g : AutomorphicRepresentationsGL.GA K.K (Fin N)) : ℝ :=
  (∏ w, max ‖fun a b => (g.1.1 w).val a b‖ ‖fun a b => (g.1.1 w)⁻¹.val a b‖) *
    ∏ᶠ v, max ‖fun a b => AutomorphicRepresentationsGL.ev v (g.2.val a b)‖ ‖fun a b => AutomorphicRepresentationsGL.ev v (g.2⁻¹.val a b)‖
def Stab (U : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)) : Prop := ∀ f ∈ U, (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N, rt k f ∈ U) ∧
  (∀ h, rt (1, h) f ∈ U) ∧ ∀ w X, lieDerivativeAlong (jR w) X f ∈ U
attribute [local instance 100] LieRing.ofAssociativeRing in
def AFs (V : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)) : Prop := (∀ f ∈ V, (∀ γ g, f (rationalToAdelicGL₄ K.K _ γ * g) = f g) ∧
    Continuous f ∧ (∀ w g, SmoothG fun x => f (g * jR w x)) ∧ IsRightTranslationFinite (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N) f ∧
    ∃ C r : ℝ, ∀ g, ‖f g‖ ≤ C * htA g ^ r) ∧
  ∀ w, ∃ L : Matrix (Fin N) (Fin N) ℝ →ₗ⁅ℝ⁆ Module.End ℝ V, (∀ X f, (L X f).1 = lieDerivativeAlong (jR w) X f.1) ∧
    ∀ f : V, FiniteDimensional ℝ (Submodule.span ℝ ((fun z => UniversalEnvelopingAlgebra.lift ℝ L z f) ''
      Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ))))
structure Aut (K : SymmetricPowerDeduction.TotallyRealSubfield) (N : ℕ) where
  V : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)
  W : Submodule ℂ (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ)
  af : AFs V
  lt : W < V
  sV : Stab V
  sW : Stab W
  irr : ∀ U, Stab U → W ≤ U → U ≤ V → U = W ∨ U = V
def Aut.Loc (Pi : Aut K N) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (ρ : Rp (GLv (Fin N) v)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ), (∃ y, j y ∉ Pi.W) ∧ ∀ y, j y ∈ Pi.V ∧
    ∀ g, j (ρ.π g y) - rt (finitePlaceEmbeddingGL v g) (j y) ∈ Pi.W
def Aut.Par (Pi : Aut K N) (w : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  ∃ (β : Blocks N) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ (Antitone fun i => (a i).2) ∧ φ = Finset.univ.val.map a ∧
  ∃ T : (GL (Fin N) ℝ → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ), (∃ f ∈ realStandardModule β a ε, T f ∉ Pi.W) ∧ ∀ f ∈ realStandardModule β a ε,
    T f ∈ Pi.V ∧ (∀ k ∈ UnitaryMaximalCompact ℝ (Fin N), T (rt k f) - rt (jR ⟨w, K.tr.isReal w⟩ k) (T f) ∈ Pi.W) ∧
    ∀ X, T (lieDerivativeAlong (MonoidHom.id _) X f) - lieDerivativeAlong (jR ⟨w, K.tr.isReal w⟩) X (T f) ∈ Pi.W
def Aut.Box (Pi : Aut K N) (S : Multiset (UC K.K)) : Prop :=
  (∀ v ρ, Pi.Loc v ρ → rec' (WeilDeligneTheory.pt K v) _ ρ = parI S (.inl v)) ∧ ∀ w φ, Pi.Par w φ → φ = parI S (.inr w)
end aut
open SymmetricPowerDeduction
section
variable {K : TotallyRealSubfield} {S0 : Finset (TotallyRealFieldFinitePlace K)} {n : ℕ} (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n)
  (σ : Submodule ℂ (SymplecticTransfer.GA K.K S0 n → ℂ))
def IsUnramifiedSatakeParameter {x : WeilDeligneTheory.Pt} (t : Fin n → ℂˣ) (φ : WeilDeligneTheory.Par x) : Prop := Unr φ ∧ sat φ = Finset.univ.val.map (soEig t)
def IsFunctorialLift₃ (Pi : Aut K (2 * n + 1)) : Prop := (∀ w E, Contains m σ E (realPlaceEmbeddingSp w) → ∃ φ, IsParameterSp E φ ∧ Pi.Par w φ) ∧
  ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, ∀ 𝒲 t, IsWhittakerComponent ψ m σ v 𝒲 → (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries v t) 𝒲 →
    ∃ ρ, Pi.Loc v ρ ∧ IsUnramifiedSatakeParameter t (rec' (WeilDeligneTheory.pt K v) _ ρ)
def IsIsobaricFunctorialLift (S : Multiset (UC K.K)) : Prop := (∀ w E, Contains m σ E (realPlaceEmbeddingSp w) → IsParameterSp E (parI S (.inr w))) ∧
  ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, ∀ 𝒲 t, IsWhittakerComponent ψ m σ v 𝒲 → (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries v t) 𝒲 →
    IsUnramifiedSatakeParameter (x := WeilDeligneTheory.pt K v) t (parI S (.inl v))
end
def Red (x : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) {n₀ : ℕ} (𝒲₀ : Submodule ℂ (Sp n₀ x.K → ℂ)) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P)
    (s : ℝ) : Prop := ∃ (n : ℕ) (D : SymplecticLeviDatum x.v n) (h : D.n0 = n₀), positiveWeightValues D.lam = {1} ∧
  rec' x _ (D.δ 1) = {((a, 0), 0)} ∧ HasWhittakerModel ψ D.σ (h ▸ 𝒲₀) ∧ ¬ IsIrreducibleFunctionSpace (D.Ind fun _ => s)
def Sub72r (x : WeilDeligneTheory.Pt) {n : ℕ} (ψ : AddChar x.K Circle) (ρ : Rp (Sp n x.K)) (D : SymplecticLeviDatum x.v n) (τ : LeviSquareIntegrable x.v D.lam)
    (r : ℤ → ℝ) (𝒲₀ : Submodule ℂ (Sp D.n0 x.K → ℂ)) : Prop := D.IsLeviTensorProduct (sqL τ) ∧ D.SqG ∧ SymplecticBlockSupercuspidal τ ∧ HasWhittakerModel ψ D.σ 𝒲₀ ∧
  EmbedsInFunctionSpace (NormalizedParabolicInduction x.v τ r) ρ ∧ ∃ (k : ℤ) (s : ℤ → WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P), Set.InjOn s {c | c ∈ positiveWeightValues D.lam ∧ c ≤ k} ∧
    ∀ c ∈ positiveWeightValues D.lam, dualP (l := WeilDeligneTheory.locOf x) {((s c, 0), 0)} = {((s c, 0), 0)} ∧ ∃ a b : ℕ,
      if k < c then 0 < b ∧ b < a ∧ a % 2 = b % 2 ∧
        shift (r c) (rec' x _ (D.δ c)) = {((s c, (a + b) / 2 - 1), ((a : ℝ) - b) / 4)}
      else 2 ≤ a ∧ shift (r c) (rec' x _ (D.δ c)) = {((s c, a / 2 - 1), ((a + a % 2 : ℕ) : ℝ) / 4)} ∧
        Red x ψ 𝒲₀ (s c) (if Even a then 1 / 2 else 1)
def CKa : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ, 0 < n →
  SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → ∃ Pi, IsFunctorialLift₃ ψ m σ Pi
def CKb : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ Pi, 0 < n →
  SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → IsFunctorialLift₃ ψ m σ Pi → ∃ S, Form' n S ∧ Pi.Box S
def CKc : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) S, 0 < n →
  Form' n S → ∃ σ, SymplecticTransfer.IsCusp m σ ∧ SymplecticTransfer.Generic ψ m σ ∧ IsIsobaricFunctorialLift ψ m σ S
def CKd : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ S, 0 < n →
  SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → Form' n S → IsIsobaricFunctorialLift ψ m σ S →
  ∀ v 𝒲, IsWhittakerComponent ψ m σ v 𝒲 → IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲 (parI S (.inl v))
def CKe : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) v 𝒲 t (Pi : Rp (GLv (Fin (2 * n + 1)) v)), 0 < n →
  IsWhittakerModel₂ (locPsi ψ v) 𝒲 → OddUnram v (locPsi ψ v) → (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries (n := n) v t) 𝒲 →
  Pi.Good → IsUnramifiedSatakeParameter t (rec' (WeilDeligneTheory.pt K v) _ Pi) → AutomorphicRepresentationsGL.Generic Pi (locPsi ψ v) → GamEq (locPsi ψ v) 𝒲 Pi
def CKf : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v 𝒲 t
  (Pi : Rp (GLv (Fin (2 * n + 1)) v)), 0 < n → SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 →
  (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries v t) 𝒲 → Pi.Good → IsUnramifiedSatakeParameter t (rec' (WeilDeligneTheory.pt K v) _ Pi) →
  AutomorphicRepresentationsGL.Generic Pi (locPsi ψ v)
def CKg : Prop := ∀ (K : TotallyRealSubfield) S0 (ψ : GlobalAddCharacter K.K S0) v n ρ 𝒲, 0 < n → HasWhittakerModel (locPsi ψ v) ρ 𝒲 → IsSymplecticDiscreteSeries ρ →
  ∃ D τ r 𝒲₀, Sub72r (WeilDeligneTheory.pt K v) (n := n) (locPsi ψ v) ρ D τ r 𝒲₀
def CKh : Prop := ∀ (K : TotallyRealSubfield) S0 (ψ : GlobalAddCharacter K.K S0) v n ρ 𝒲 D τ r 𝒲₀, 0 < n → HasWhittakerModel (locPsi ψ v) ρ 𝒲 → IsSymplecticDiscreteSeries ρ →
  Sub72r (WeilDeligneTheory.pt K v) (n := n) (locPsi ψ v) ρ D τ r 𝒲₀ → ∃ φ₀ φ, IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲₀ φ₀ ∧
    GenCon (WeilDeligneTheory.pt K v) (locPsi ψ v) (2 * n + 1) (liftParameterList _ D r φ₀) φ ∧ IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲 φ ∧ IsTemperedParameter₂ φ
def CKi : Prop := ∀ (K : TotallyRealSubfield) S0 (ψ : GlobalAddCharacter K.K S0) v n ρ 𝒲 (D : SymplecticLeviDatum v n) 𝒲₀, 0 < n →
  HasWhittakerModel (locPsi ψ v) ρ 𝒲 → D.SqG → IsSymplecticDiscreteSeries D.σ → HasWhittakerModel (locPsi ψ v) D.σ 𝒲₀ → EmbedsInFunctionSpace (D.Ind 0) ρ →
  ∃ φ₀ φ, IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲₀ φ₀ ∧ FullInd (WeilDeligneTheory.pt K v) (2 * n + 1) (liftParameterList _ D 0 φ₀) φ ∧
    IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲 φ
def CKj : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v ρ 𝒲 D Y r 𝒲₀,
  0 < n → SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 → HasWhittakerModel (locPsi ψ v) ρ 𝒲 →
  IsGenericStandardModuleIso (locPsi ψ v) ρ D Y r 𝒲₀ → ∃ φ₀ φ, IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲₀ φ₀ ∧
    FullInd (WeilDeligneTheory.pt K v) (2 * n + 1) (liftParameterList _ D r φ₀) φ ∧ IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲 φ
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField MeasureTheory
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc
def IsDirectSummandOf {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (P : Set (H → X)) (ρ : Rp H) : Prop :=
  ∃ (T : ρ.Y →ₗ[ℂ] (H → X)) (R : (H → X) →ₗ[ℂ] ρ.Y), (∀ y, T y ∈ P) ∧ (∀ g y, T (ρ.π g y) = rt g (T y)) ∧
    (∀ y, R (T y) = y) ∧ ∀ g, ∀ f ∈ P, R (rt g f) = ρ.π g (R f)
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def IsTemperedSp (ρ : Rp (Sp n (Fv F v))) : Prop := IsTemperedLeviRep (lam := 0) ⟨ρ.Y, ρ.π.comp (leviSp v 0).subtype⟩ ∧
  IsIrreducibleTempered (lam := 0) ⟨ρ.Y, ρ.π.comp (leviSp v 0).subtype⟩
def IsTemperedGL {ι : Type} [Fintype ι] [DecidableEq ι] (δ : Rp (GLv ι v)) : Prop := δ.Good ∧
  ∃ ip : δ.Y →ₗ⋆[ℂ] δ.Y →ₗ[ℂ] ℂ, (∀ x, x ≠ 0 → 0 < (ip x x).re) ∧ (∀ x y, ip y x = starRingEnd ℂ (ip x y)) ∧
  (∀ g x y, ip (δ.π g x) (δ.π g y) = ip x y) ∧ ∀ p : ℝ, 2 < p → ∀ x y,
    ∫⁻ g in {g : GLv ι v | ‖g.val.det‖ = 1}, ‖ip x (δ.π g y)‖ₑ ^ p ∂normalizedHaar _ (IntegralGLSubgroup v ι) < ⊤
end
def CKh' : Prop := ∀ (K : TotallyRealSubfield) S0 (ψ : GlobalAddCharacter K.K S0) v n ρ 𝒲 D τ r 𝒲₀, 0 < n → HasWhittakerModel (locPsi ψ v) ρ 𝒲 → IsSymplecticDiscreteSeries ρ →
  Sub72r (WeilDeligneTheory.pt K v) (n := n) (locPsi ψ v) ρ D τ r 𝒲₀ → ∃ φ₀ φ, IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲₀ φ₀ ∧
    GenCon (WeilDeligneTheory.pt K v) (locPsi ψ v) (2 * n + 1) (liftParameterList _ D r φ₀) φ ∧ IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲 φ ∧
    ∃ Pi : Rp (GLv (Fin (2 * n + 1)) v), IsTemperedGL Pi ∧ rec' (WeilDeligneTheory.pt K v) _ Pi = φ
def CKi' : Prop := ∀ (K : TotallyRealSubfield) S0 (ψ : GlobalAddCharacter K.K S0) v n ρ 𝒲 (D : SymplecticLeviDatum v n) 𝒲₀, 0 < n →
  HasWhittakerModel (locPsi ψ v) ρ 𝒲 → IsTemperedSp ρ → D.SqG → IsSymplecticDiscreteSeries D.σ → HasWhittakerModel (locPsi ψ v) D.σ 𝒲₀ → IsDirectSummandOf (D.Ind 0) ρ →
  ∃ φ₀ φ, IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲₀ φ₀ ∧ FullInd (WeilDeligneTheory.pt K v) (2 * n + 1) (liftParameterList _ D 0 φ₀) φ ∧
    IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲 φ
def CKj' : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v ρ 𝒲 D Y r 𝒲₀,
  0 < n → SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 → HasWhittakerModel (locPsi ψ v) ρ 𝒲 →
  IsGenericStandardModuleIso (locPsi ψ v) ρ D Y r 𝒲₀ → IsIrreducibleTempered Y → (∀ c ∈ positiveWeightValues D.lam, IsTemperedGL (D.δ c)) → IsTemperedSp D.σ →
  ∃ φ₀ φ, IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲₀ φ₀ ∧
    FullInd (WeilDeligneTheory.pt K v) (2 * n + 1) (liftParameterList _ D r φ₀) φ ∧ IsLocalGenericLiftParameter (WeilDeligneTheory.pt K v) (locPsi ψ v) 𝒲 φ
end AutomorphicRepresentationsGL.Sp
end
end
