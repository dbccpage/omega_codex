import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlacePrimitiveSubspaces
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.PrimitivePartAssembly
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateRepresentation
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

open Matrix

namespace PadicSections
namespace B

def CutGood (p : ℕ) (k : Type) [Field k] (FY : Type) [Field FY] [Algebra (AlgebraicClosure k) FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (g₀ : ℕ) : Prop :=
  ∃ (O : ValuationSubring (AlgebraicClosure k)) (Fb : Type) (_ : Field Fb)
    (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : V.GoodRed (AlgebraicClosure k) O FY Fb),
    O.valuation (p : (AlgebraicClosure k)) < 1 ∧ G.genus = g₀ ∧ G.NoDefect ∧
    ∃ U : Subgroup (AbsGaloisGroup k), IsOpen (U : Set (AbsGaloisGroup k)) ∧
      ∀ γ ∈ U, (∀ z : (AlgebraicClosure k), z ∈ O ↔ γ z ∈ O) → ∀ f : FY, f ∈ G.A ↔ (act γ).σ f ∈ G.A

def PicardPointsLemma (p : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk] [Field FY] [Algebra k FYk]
    [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ) (pts : ℕ → HPlace k FYk) : Prop :=
  ∀ y : ℕ → HPlace (AlgebraicClosure k) FY, (∀ i (a : FYk), algebraMap FYk FY a ∈ (y i).1 ↔ a ∈ (pts i).1) →
  ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
  ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∀ a : ℕ, ∃ i₀, ∀ i, i₀ ≤ i →
    ∃ b : PicardZero (AlgebraicClosure k) FY,
      (∀ γ : AbsGaloisGroup k, (∀ x ∈ Pic0Tors (AlgebraicClosure k) FY p,
          PicardZero.push placeDegreeAutInvariant_holds (act γ) x = x) →
        PicardZero.push placeDegreeAutInvariant_holds (act γ) b = b) ∧
      ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY, (D : HDiv (AlgebraicClosure k) FY) =
          Finsupp.single (HPlace.push τ' (y (φ i))) 1 - Finsupp.single (y (φ i)) 1 →
        p ^ a • b = q • (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)

def NumberFieldCoverData (p : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk] [Field FY] [Algebra k FYk]
    [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ) (pts : ℕ → HPlace k FYk) : Prop :=
  5 ≤ p ∧ q.Prime ∧ q ≠ p ∧ 1 ≤ m ∧ IsFunField k FYk ∧ IsFunField (AlgebraicClosure k) FY ∧
  (∃ g₀ : ℕ, 4 ≤ g₀ ∧ IsGenus k FYk (g₀ : ℤ) ∧ CutGood p k FY act g₀) ∧
  V.IsConstantFieldExtension k FYk (AlgebraicClosure k) FY ∧
  (∀ z : k, algebraMap FYk FY (algebraMap k FYk z) = algebraMap (AlgebraicClosure k) FY (algebraMap k (AlgebraicClosure k) z)) ∧
  (∀ (γ : AbsGaloisGroup k) (z : (AlgebraicClosure k)), (act γ).σ (algebraMap (AlgebraicClosure k) FY z) = algebraMap (AlgebraicClosure k) FY (γ z)) ∧
  (∀ (γ : AbsGaloisGroup k) (f : FYk), (act γ).σ (algebraMap FYk FY f) = algebraMap FYk FY f) ∧
  (∀ (γ γ' : AbsGaloisGroup k) (f : FY), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) ∧
  (∀ z : (AlgebraicClosure k), δ.σ (algebraMap (AlgebraicClosure k) FY z) = algebraMap (AlgebraicClosure k) FY z) ∧
  (∀ (γ : AbsGaloisGroup k) (f : FY), (act γ).σ (δ.σ f) = δ.σ ((act γ).σ f)) ∧
  δ.σ ^ (q ^ m) = 1 ∧ δ.σ ^ (q ^ (m - 1)) ≠ 1 ∧ Function.Injective pts ∧ (∀ i, (pts i).deg = 1)

def NumberFieldCoverWithPoints (p : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk] [Field FY] [Algebra k FYk]
    [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ) (pts : ℕ → HPlace k FYk) : Prop :=
  NumberFieldCoverData p k FYk FY act δ q m pts ∧ PicardPointsLemma p k FYk FY act δ q m pts

def CutTate (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (FY : Type) [Field FY]
    [Algebra (AlgebraicClosure k) FY] (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ) : Prop :=
  IsTateBasis p φ ∧ (∀ γ, ActsBy p φ (act γ) (ρ γ)) ∧ ActsBy p φ δ Dt ∧
  (∀ (γ : AbsGaloisGroup k) (n : ℕ) (z : AlgebraicClosure k), z ^ (p ^ n) = 1 → ∃ e : ℕ,
    ((e : ℤ_[p]) - (χ γ : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧ γ z = z ^ e) ∧
  Continuous ρ ∧ Continuous (fun γ => (χ γ : ℤ_[p]))

def CutWeil (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (FY : Type) [Field FY]
    [Algebra (AlgebraicClosure k) FY] (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p]))
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) : Prop :=
  ∃ (Bz : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ε : ℕ → (AlgebraicClosure k))
    (e : ℕ → PicardZero (AlgebraicClosure k) FY → PicardZero (AlgebraicClosure k) FY → (AlgebraicClosure k)),
    B = Bz.map L9_toΩ ∧ IsUnit Bz.det ∧ (∀ n, IsPrimitiveRoot (ε n) (p ^ n)) ∧ (∀ n, ε (n + 1) ^ p = ε n) ∧
    (∀ n, V.IsWeilPairingOfLevel (p ^ n) (e n)) ∧
    ∀ (x y : TateMod (AlgebraicClosure k) FY p) (n : ℕ), ∃ r : ℕ,
      ((r : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
        e n (x.1 n) (y.1 n) = ε n ^ r

def KummerDictionary (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (pts : ℕ → HPlace k FYk)
    (Fg : Type) [Group Fg] (α : AbsGaloisGroup k →* MulAut Fg) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) (δF : MulAut Fg)
    (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p])) : Prop :=
  ∃ (ε ε' : ℤ_[p]) (P : ℕ → HPlace (AlgebraicClosure k) FY), ε ^ 2 = 1 ∧ ε' ^ 2 = 1 ∧
    (∀ i (a : FYk), algebraMap FYk FY a ∈ (P i).1 ↔ a ∈ (pts i).1) ∧
    (∀ (i i' : ℕ) (D : DegreeZeroDivisors (AlgebraicClosure k) FY),
      (D : HDiv (AlgebraicClosure k) FY) = Finsupp.single (P i) 1 - Finsupp.single (P i') 1 →
    ∃ b : ℕ → PicardZero (AlgebraicClosure k) FY,
      (∀ n, p ^ n • b n = (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)) ∧
      (∀ n, p • b (n + 1) = b n) ∧
      ∀ γ : AbsGaloisGroup k, ∃ x : TateMod (AlgebraicClosure k) FY p,
        (∀ n, x.1 n = PicardZero.push placeDegreeAutInvariant_holds (act γ) (b n) - b n) ∧
        φ x = ε • (ab (c i γ) - ab (c i' γ))) ∧
    ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
    ∀ (i : ℕ) (D : DegreeZeroDivisors (AlgebraicClosure k) FY),
      (D : HDiv (AlgebraicClosure k) FY) = Finsupp.single (HPlace.push τ' (P i)) 1 - Finsupp.single (P i) 1 →
    ∃ b : ℕ → PicardZero (AlgebraicClosure k) FY,
      (∀ n, p ^ n • b n = (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)) ∧
      (∀ n, p • b (n + 1) = b n) ∧
      ∀ γ : AbsGaloisGroup k, ρ γ = 1 → ∀ ξ : Fg,
        (∀ f, α γ ((δF ^ q ^ (m - 1)) f) = ξ * (δF ^ q ^ (m - 1)) (α γ f) * ξ⁻¹) →
        ∃ x : TateMod (AlgebraicClosure k) FY p,
          (∀ n, x.1 n = PicardZero.push placeDegreeAutInvariant_holds (act γ) (b n) - b n) ∧
          φ x = ε' • (ab (c i γ) + ab ξ - Dt ^ q ^ (m - 1) *ᵥ ab (c i γ))

def GroupCurveDictionary (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (pts : ℕ → HPlace k FYk) (S : Finset ℕ) (Fg : Type)
    [Group Fg] [TopologicalSpace Fg] (α : AbsGaloisGroup k →* MulAut Fg) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ) (δF : MulAut Fg)
    (Cr : ContinuousAutomorphismCorner p g Fg ab) (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p])) : Prop :=
  IsContinuousDeckTransformation α ab Dt q m δF ∧
  (∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ' : ℕ → ℕ),
    IsUnramifiedSectionLimit S α c c₀ α' φ' → InnerCornersFormSubmoduleCts Cr α' ρ) ∧
  SectionClassesContinuity c ab ρ ∧
  Submodule.span ℤ_[p] (Set.range fun uv : S9T p g × S9T p g => Cr.ad uv.1 uv.2) = ⊤ ∧
  KummerDictionary p g k FYk FY act δ pts Fg α c ab ρ Dt q m δF φ

def WildCoverExists : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsFunField K F →
    GenusGeTwo K F → {V : HPlace K F | V.deg = 1}.Infinite →
  ∃ (p : ℕ) (_ : Fact p.Prime) (k : Type) (_ : Field k) (_ : NumberField k) (FYk FY : Type)
    (_ : Field FYk) (_ : Field FY) (_ : Algebra k FYk) (_ : Algebra (AlgebraicClosure k) FY)
    (_ : Algebra FYk FY) (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ) (pts : ℕ → HPlace k FYk),
    NumberFieldCoverWithPoints p k FYk FY act δ q m pts ∧
    ∀ (g : ℕ) (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p]))
      (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ),
      CutTate p g k FY act δ φ ρ Dt χ →
      ∃ (m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
        (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
        (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
        WildOut p g k ρ χ q m m0 Dt ζ P d κ w ∧ NoMapToPrimitivePartModP ρ P Dt q m

def CoverPresentedGroupExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → HPlace k FYk), NumberFieldCoverWithPoints p k FYk FY act δ q m pts →
  ∃ (g : ℕ) (S : Finset ℕ) (Fg : Type) (_ : Group Fg) (_ : TopologicalSpace Fg)
    (_ : IsTopologicalGroup Fg) (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type)
    (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p])) (δF : MulAut Fg)
    (Cr : ContinuousAutomorphismCorner p g Fg ab),
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ ∧ CutTate p g k FY act δ φ ρ Dt χ ∧
      CutWeil p g k FY φ B ∧ GroupCurveDictionary p g k FYk FY act δ pts S Fg α c ab ρ Dt q m δF Cr φ

def NonexistenceInsidePrimitivePart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → HPlace k FYk) (g : ℕ) (S : Finset ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg)
    (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type) (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p])) (δF : MulAut Fg)
    (Cr : ContinuousAutomorphismCorner p g Fg ab) (m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    NumberFieldCoverWithPoints p k FYk FY act δ q m pts → CutTate p g k FY act δ φ ρ Dt χ →
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → CutWeil p g k FY φ B →
    GroupCurveDictionary p g k FYk FY act δ pts S Fg α c ab ρ Dt q m δF Cr φ →
    WildOut p g k ρ χ q m m0 Dt ζ P d κ w → NoMapToPrimitivePartModP ρ P Dt q m →
    PrimitiveStableSubmoduleExclusion p g k ρ χ q m d Dt w

def CornerIdempotents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → HPlace k FYk) (g : ℕ) (S : Finset ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg)
    (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type) (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p])) (δF : MulAut Fg)
    (Cr : ContinuousAutomorphismCorner p g Fg ab) (m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    NumberFieldCoverWithPoints p k FYk FY act δ q m pts → CutTate p g k FY act δ φ ρ Dt χ →
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → CutWeil p g k FY φ B →
    GroupCurveDictionary p g k FYk FY act δ pts S Fg α c ab ρ Dt q m δF Cr φ →
    WildOut p g k ρ χ q m m0 Dt ζ P d κ w → NoMapToPrimitivePartModP ρ P Dt q m →
    CornerModuleIdempotentConditionCts Cr α ρ P Dt q m δF

def KummerGeometricInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → HPlace k FYk) (g : ℕ) (S : Finset ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg)
    (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type) (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg)
    (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p])) (δF : MulAut Fg)
    (Cr : ContinuousAutomorphismCorner p g Fg ab) (m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    NumberFieldCoverWithPoints p k FYk FY act δ q m pts → CutTate p g k FY act δ φ ρ Dt χ →
    W_In p g k S Fg x α Y pt c ab ρ Dt B χ → CutWeil p g k FY φ B →
    GroupCurveDictionary p g k FYk FY act δ pts S Fg α c ab ρ Dt q m δF Cr φ →
    WildOut p g k ρ χ q m m0 Dt ζ P d κ w → NoMapToPrimitivePartModP ρ P Dt q m →
    KummerConditionOnKernel S α c ab ρ Dt q m δF

def GaloisKernelConditions : Prop := PrimitivePartDeckConjunction ∧ NonexistenceInsidePrimitivePart ∧ CornerIdempotents ∧ KummerGeometricInput

theorem arithShape3b_of_cut (hP : CoverPresentedGroupExists) (hW : WildCoverExists) (hG : GaloisKernelConditions) : ArithShape3b := by
  intro K F _ _ _ _ hF hg hinf
  obtain ⟨p, _, k, _, _, FYk, FY, _, _, _, _, _, act, δ, q, m, pts, hY, hT⟩ := hW K F hF hg hinf
  obtain ⟨g, S, Fg, _, _, _, x, α, Y, pt, c, ab, ρ, Dt, B, χ, φ, δF, Cr, hI, hTa, hPf, hD⟩ :=
    hP p k FYk FY act δ q m pts hY
  obtain ⟨m0, ζ, P, d, κ, w, hWO, hW1⟩ := hT g φ ρ Dt χ hTa
  refine ⟨p, inferInstance, g, k, inferInstance, inferInstance, S, Fg, inferInstance, inferInstance,
    inferInstance, x, α, Y, pt, c, ab, ρ, Dt, B, χ, q, m, m0, ζ, P, d, κ, w, hI, hWO, ?_⟩
  obtain ⟨hS, hNO, hId, hKu⟩ := hG
  have hNO' := hNO p k FYk FY act δ q m pts g S Fg x α Y pt c ab ρ Dt B χ φ δF Cr m0 ζ P d κ w
    hY hTa hI hPf hD hWO hW1
  have hId' := hId p k FYk FY act δ q m pts g S Fg x α Y pt c ab ρ Dt B χ φ δF Cr m0 ζ P d κ w
    hY hTa hI hPf hD hWO hW1
  have hKu' := hKu p k FYk FY act δ q m pts g S Fg x α Y pt c ab ρ Dt B χ φ δF Cr m0 ζ P d κ w
    hY hTa hI hPf hD hWO hW1
  obtain ⟨hDk, hCl, hTop, -, -⟩ := hD
  exact galOut_of_continuousDeckTransformation hS p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δF Cr hI hWO hNO' hDk
    hId' hCl hTop hKu' hW1

theorem arithShape_innerModuleDataPrimitive_of_cover (hP : CoverPresentedGroupExists) (hW : WildCoverExists) (hG : GaloisKernelConditions) : ArithShape InnerModuleDataPrimitive :=
  arithShape_of_three2 (arithShape3b_of_cut hP hW hG)

end B
end PadicSections
