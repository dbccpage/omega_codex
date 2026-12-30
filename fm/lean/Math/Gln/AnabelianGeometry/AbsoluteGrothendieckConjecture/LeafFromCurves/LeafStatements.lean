import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

def cur {R σ τ : Type} [CommRing R] (f : MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries τ (MvPowerSeries σ R) :=
  fun I : τ →₀ ℕ => (fun J : σ →₀ ℕ => coeff (Finsupp.sumElim J I) f : MvPowerSeries σ R)

def CurveStatement : Prop :=
  ∀ (R σ τ : Type) [CommRing R] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ],
    (∃ c : MvPowerSeries (σ ⊕ τ) R →+* MvPowerSeries τ (MvPowerSeries σ R),
      ∀ f : MvPowerSeries (σ ⊕ τ) R, c f = cur f) ∧
    (∀ f : MvPowerSeries σ R,
      cur (subst (fun s : σ => (X (Sum.inl s) : MvPowerSeries (σ ⊕ τ) R)) f) = C f) ∧
    (∀ f : MvPowerSeries τ R,
      cur (subst (fun t : τ => (X (Sum.inr t) : MvPowerSeries (σ ⊕ τ) R)) f) =
        MvPowerSeries.map (C : R →+* MvPowerSeries σ R) f) ∧
    (∀ (w : σ → MvPowerSeries σ R) (u : τ → MvPowerSeries τ R),
      (∀ s : σ, constantCoeff (w s) = 0) → (∀ t : τ, constantCoeff (u t) = 0) →
      ∀ f : MvPowerSeries (σ ⊕ τ) R,
        cur (subst (Sum.elim
            (fun s : σ => subst (fun s' : σ => (X (Sum.inl s') : MvPowerSeries (σ ⊕ τ) R)) (w s))
            (fun t : τ => subst (fun t' : τ => (X (Sum.inr t') : MvPowerSeries (σ ⊕ τ) R)) (u t))) f) =
          subst (fun t : τ => MvPowerSeries.map (C : R →+* MvPowerSeries σ R) (u t))
            ((fun I : τ →₀ ℕ => subst w (coeff I (cur f))) : MvPowerSeries τ (MvPowerSeries σ R))) ∧
    (∀ f : MvPowerSeries (σ ⊕ τ) R, constantCoeff (cur f) =
      subst (Sum.elim (fun s : σ => (X s : MvPowerSeries σ R)) (fun _ : τ => 0)) f) ∧
    (∀ (f : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ), constantCoeff (coeff I (cur f)) =
      coeff I (subst (Sum.elim (fun _ : σ => (0 : MvPowerSeries τ R)) (fun t : τ => X t)) f)) ∧
    (∀ (f : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) (s : σ),
      coeff I (cur (pderiv (R := R) (Sum.inl s) f)) = pderiv (R := R) s (coeff I (cur f))) ∧
    (∀ (f : MvPowerSeries (σ ⊕ τ) R) (t : τ),
      coeff (Finsupp.single t 1) (cur f) = constantCoeff (cur (pderiv (R := R) (Sum.inr t) f)))

def SubAuxiliaryStatement : Prop :=
  ∀ (K σ τ : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [Fintype σ] [Fintype τ]
    (ρ : σ → ℝ) (ρ' : τ → ℝ) (u : σ → MvPowerSeries τ K) (f : MvPowerSeries σ K),
    (∀ s : σ, 0 < ρ s) → (∀ t : τ, 0 < ρ' t) → (∀ s : σ, constantCoeff (u s) = 0) →
    (∀ s : σ, IsRestricted ρ' (u s)) →
    (∀ s : σ, gaussNorm (fun a : K => ‖a‖) ρ' (u s) ≤ ρ s) → IsRestricted ρ f →
    IsRestricted ρ' (subst u f) ∧
      gaussNorm (fun a : K => ‖a‖) ρ' (subst u f) ≤ gaussNorm (fun a : K => ‖a‖) ρ f

def CoordinateSystemHasInverse : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] (g : ℕ) (Z : Fin g → MvPowerSeries (Fin g) K), Coord Z →
    ∃ W : Fin g → MvPowerSeries (Fin g) K, (∀ i : Fin g, constantCoeff (W i) = 0) ∧
      (∀ i : Fin g, subst W (Z i) = X i) ∧ (∀ i : Fin g, subst Z (W i) = X i)

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure FormalLogarithmData (S : W4Base p Cp G) where
  l : Fin S.g → S.PS
  li : Fin S.g → S.PS
  coord : Coord l
  inverse_constantCoeff : ∀ i : Fin S.g, constantCoeff (li i) = 0
  subst_inverse_left : ∀ i : Fin S.g, subst li (l i) = (X i : S.PS)
  subst_inverse_right : ∀ i : Fin S.g, subst l (li i) = (X i : S.PS)
  shape_zero : ∀ (j : Fin S.g) (I : Fin S.g →₀ ℕ),
    (∀ (i : Fin S.g) (n : ℕ), I ≠ Finsupp.single i (p ^ n)) → coeff I (l j) = 0
  shape_bound : ∃ B : ℝ, ∀ (i j : Fin S.g) (n : ℕ),
    ‖coeff (Finsupp.single i (p ^ n)) (l j)‖ ≤ B * (p : ℝ) ^ n
  int : ∀ a ∈ S.lat 0, HasIntegralCoeffs₃ (subst l (S.expLin (S.lin a)) : S.PS)
  cl : ∀ (τ : Type) [Fintype τ] (z : Fin S.g → MvPowerSeries τ Cp),
    (∀ i : Fin S.g, constantCoeff (z i) = 0) →
    (∀ a ∈ S.lat 0, HasIntegralCoeffs₃ (subst (fun i : Fin S.g => subst z (l i)) (S.expLin (S.lin a)) :
      MvPowerSeries τ Cp)) → ∀ i : Fin S.g, HasIntegralCoeffs₃ (z i)

def DiscAt (S : W4Base p Cp G) (n : ℕ) : Prop :=
  (∀ x ∈ S.A n ⊤, ainfExpMap S x = 0 → x = 0) ∧
  (∀ x ∈ S.A (n + 1) ⊤, ∃ y ∈ S.A n ⊤, ainfExpMap S y = scale (p : Cp) (ainfExpMap S x)) ∧
  ∃ (Z : Fin S.g → S.PS) (F : Fin S.g → MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp),
    Coord Z ∧ Law Z F ∧ Tri F ∧
    (∀ x ∈ S.A n ⊤, ∃ f : S.PS, IsInUnitTateAlgebra f ∧ ainfExpMap S x = subst Z f) ∧
    (∀ f : S.PS, IsInUnitTateAlgebra f → ∃ x ∈ S.A n ⊤, ainfExpMap S x = subst Z f) ∧
    (∀ x ∈ S.A n ⊤, ∀ f : S.PS, IsInUnitTateAlgebra f → ainfExpMap S x = subst Z f → S.snorm x = gn f) ∧
    (∀ i : Fin S.g, ∃ f : S.PS, IsInUnitTateAlgebra f ∧ gn f < 1 ∧ subst Z f = scale ((p : Cp) ^ S.g) (Z i))

def DiscAll (S : W4Base p Cp G) : Prop :=
  ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) → DiscAt S n

namespace FormalLogarithmData

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

def pp (i : Fin S.g) : S.PS := subst (fun j : Fin S.g => (C (p : Cp) * D.l j : S.PS)) (D.li i)

def FormalGroupLawOfLog (i : Fin S.g) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp :=
  subst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) (D.li i)

def TranslateCoefficient (I : Fin S.g →₀ ℕ) (f : S.PS) : S.PS := coeff I (cur (subst D.FormalGroupLawOfLog f))

def ua (a : padicRationalSpace p S.h) : S.PS := subst D.l (S.expLin (S.lin a))

def dX (i : Fin S.g) : S.PS := subst D.l (pderiv (R := Cp) (0 : Fin S.g) (D.li i))

def ds : Derivation Cp S.PS S.PS := vectorFieldDerivation D.dX

def act (σ : G) (f : S.PS) : S.PS := subst D.l (S.semilinearActPowerSeries σ (subst D.li f))

def k (n : ℕ) (x : S.Ainf) : S.PS :=
  subst (fun j : Fin S.g => (C ((p : Cp) ^ n) * D.l j : S.PS)) (ainfExpMap S x)

def Pua : Prop :=
  (∀ (i : Fin S.g) (I : Fin S.g →₀ ℕ), ‖coeff I (D.pp i)‖ ≤ 1) ∧
  (∀ i : Fin S.g, constantCoeff (D.pp i) = 0) ∧
  (∀ i j : Fin S.g, coeff (Finsupp.single j 1) (D.pp i) = if i = j then (p : Cp) else 0) ∧
  (∀ j : Fin S.g, subst D.pp (D.l j) = (C (p : Cp) * D.l j : S.PS)) ∧
  (∀ a ∈ S.lat 0, D.ua a ∈ S.integralPowerSeries) ∧
  (∀ a : padicRationalSpace p S.h, constantCoeff (D.ua a) = 1) ∧
  D.ua 0 = 1 ∧
  (∀ a b : padicRationalSpace p S.h, D.ua (a + b) = D.ua a * D.ua b) ∧
  (∀ a : padicRationalSpace p S.h, subst D.pp (D.ua a) = D.ua ((p : ℚ_[p]) • a))

def Pds : Prop :=
  (∀ f : S.PS, D.ds (subst D.l f) = subst D.l (pderiv (R := Cp) (0 : Fin S.g) f)) ∧
  (∀ a : padicRationalSpace p S.h, D.ds (D.ua a) = C (S.be a) * D.ua a) ∧
  (∀ f : S.PS, D.ds (subst D.pp f) = C (p : Cp) * subst D.pp (D.ds f)) ∧
  D.ds (D.l 0) = 1 ∧ (∀ m : Fin S.e, D.ds (D.l (Fin.succ m)) = 0) ∧
  (∀ r : ℝ, 0 < r → r < 1 → ∀ j : Fin S.g, D.l j ∈ tateAlgebraEqualRadius Cp S.g r)

def ActionProperty : Prop :=
  (∃ A : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries), (∀ (σ : G) (f : S.integralPowerSeries), (A σ f : S.PS) = D.act σ f) ∧
    semilinearActionLaws S A) ∧
  (∀ (σ : G) (f : S.PS), D.act σ f = subst (fun i : Fin S.g => D.act σ (X i))
    ((fun I : Fin S.g →₀ ℕ => σ • coeff I f : MvPowerSeries (Fin S.g) Cp))) ∧
  (∀ (σ : G) (f : S.PS), D.act σ (D.ds f) =
    C (S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * D.ds (D.act σ f)) ∧
  (∀ (σ : G) (f : S.PS), D.act σ (subst D.pp f) = subst D.pp (D.act σ f)) ∧
  (∀ (σ : G) (a : padicRationalSpace p S.h), D.act σ (D.ua a) = D.ua (S.act σ a)) ∧
  (∀ (n : ℕ) (σ : G) (x : S.Ainf), D.k n (ainfAction S σ x) = D.act σ (D.k n x))

def PDe : Prop :=
  (∀ i : Fin S.g, HasIntegralCoeffs₃ (D.FormalGroupLawOfLog i) ∧ constantCoeff (D.FormalGroupLawOfLog i) = 0) ∧
  (∀ j : Fin S.g, subst D.FormalGroupLawOfLog (D.l j) = inL (D.l j) + inR (D.l j)) ∧
  (∃ De : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries, taylorMapLaws S De ∧
    ∀ (f : S.integralPowerSeries) (I : Fin S.g →₀ ℕ), ((coeff I (De f) : S.integralPowerSeries) : S.PS) = D.TranslateCoefficient I f) ∧
  (∀ f : S.PS, D.TranslateCoefficient 0 f = f) ∧
  (∀ (c : Cp) (f : S.PS) (I : Fin S.g →₀ ℕ), D.TranslateCoefficient I (C c * f) = C c * D.TranslateCoefficient I f) ∧
  (∀ (f : S.PS) (I : Fin S.g →₀ ℕ), D.TranslateCoefficient I (D.ds f) = D.ds (D.TranslateCoefficient I f)) ∧
  (∀ (a : padicRationalSpace p S.h) (I : Fin S.g →₀ ℕ), D.TranslateCoefficient I (D.ua a) = C (coeff I (D.ua a)) * D.ua a) ∧
  (∃ w : Fin S.g → Cp, ∀ f : S.PS, D.ds f = ∑ i : Fin S.g, C (w i) * D.TranslateCoefficient (Finsupp.single i 1) f)

def RestrictionMapIdentities₂ : Prop :=
  ∀ n : ℕ,
    (∀ x y : S.Ainf, D.k n (x + y) = D.k n x + D.k n y) ∧
    (∀ x y : S.Ainf, D.k n (x * y) = D.k n x * D.k n y) ∧
    (∀ c : Cp, D.k n (S.mono 0 (C c)) = C c) ∧
    (∀ x : S.Ainf, D.k (n + 1) x = subst D.pp (D.k n x)) ∧
    (∀ x : S.Ainf, D.k n (ainfDerivation S n x) = D.ds (D.k n x)) ∧
    (∀ a : padicRationalSpace p S.h, D.k n (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1) = D.ua a) ∧
    (∀ j : Fin S.g, D.k n (S.mono 0 (C (((p : Cp) ^ n)⁻¹) * X j)) = D.l j) ∧
    (∀ x : S.Ainf, constantCoeff (D.k n x) = ainfConstantTermEval S x) ∧
    (∀ x : S.Ainf, D.k n x = 0 → ainfExpMap S x = 0)

def KAt (n : ℕ) (r : ℝ) : Prop :=
  ∀ x ∈ S.A n ⊤, D.k n x ∈ tateAlgebraEqualRadius Cp S.g r ∧
    polyradiusGaussNorm (fun _ : Fin S.g => r) (D.k n x) ≤ S.snorm x

def RestrictionNormBounded : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → D.KAt n r

def Pjt : Prop :=
  ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) → ∃ ρ ∈ admissibleNormRadii Cp p,
    ∀ f ∈ tateAlgebraEqualRadius Cp S.g ρ, ∃ x ∈ S.A n ⊤, D.k n x = f ∧
      S.snorm x ≤ polyradiusGaussNorm (fun _ : Fin S.g => ρ) f

def Ptb : Prop :=
  ∀ (n : ℕ) (r : ℝ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) → 0 < r → r < 1 → D.KAt n r →
    ∀ x ∈ S.A n ⊤, ∀ I : Fin S.g →₀ ℕ, ∃ y ∈ S.A n ⊤, D.k n y = D.TranslateCoefficient I (D.k n x) ∧
      S.snorm y ≤ r⁻¹ ^ multiIndexTotalDegree I * S.snorm x

def TaylorMapProperty : Prop :=
  ∀ (n0 : ℕ) (rk : ℕ → ℝ), S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h)) →
    (∀ n : ℕ, 0 < rk n ∧ rk n < 1) → (∀ n : ℕ, n0 ≤ n → D.KAt n (rk n)) →
    ∃ tau : (n : ℕ) → n0 ≤ n → (S.A n ⊤ →+* MvPowerSeries (Fin S.g) S.Ainf),
      (∀ (n : ℕ) (hn : n0 ≤ n) (x : S.A n ⊤) (I : Fin S.g →₀ ℕ), coeff I (tau n hn x) ∈ S.A n ⊤) ∧
      (∀ (n : ℕ) (hn : n0 ≤ n) (x : S.A n ⊤), constantCoeff (tau n hn x) = x) ∧
      (∀ (n : ℕ) (hn : n0 ≤ n) (x : S.A n ⊤) (I : Fin S.g →₀ ℕ),
        S.snorm (coeff I (tau n hn x)) ≤ (rk n)⁻¹ ^ multiIndexTotalDegree I * S.snorm x) ∧
      (∀ (n : ℕ) (hn : n0 ≤ n) (x : S.A n ⊤) (I : Fin S.g →₀ ℕ),
        D.k n (coeff I (tau n hn x)) = D.TranslateCoefficient I (D.k n x)) ∧
      (∀ (m n : ℕ) (hm : n0 ≤ m) (hn : n0 ≤ n) (hmn : m ≤ n) (x : S.A m ⊤),
        tau n hn ⟨x, S.A_mono hmn ⊤ x.2⟩ =
          subst (fun i : Fin S.g => MvPowerSeries.map (algebraMap Cp S.Ainf) (S.powerSeriesFamilyIterate D.pp (n - m) i))
            (tau m hm x))

end FormalLogarithmData

variable (p)

def LogarithmOverBase : Prop :=
  CoordinateSystemHasInverse → CurveLogarithmExistence p → ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G), Nonempty (FormalLogarithmData S)

def CurveUnitsProperty : Prop := ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), D.Pua

def CurveDerivationProperty : Prop := ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), D.Pua → D.Pds

def RestrictionMapIdentitiesTheorem : Prop :=
  ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), D.Pua → D.Pds → D.RestrictionMapIdentities₂

def ActionOnCurveDatum : Prop :=
  ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), D.Pua → D.Pds → D.ActionProperty

def CurveTaylorMapProperty : Prop :=
  CurveStatement → ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), D.Pua → D.Pds → D.PDe

def CurveRestrictionNormProperty : Prop :=
  SubAuxiliaryStatement → ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), W4Norm S → DiscAll S →
    D.Pua → D.Pds → D.RestrictionMapIdentities₂ → D.RestrictionNormBounded

def CurveSectionProperty : Prop :=
  SubAuxiliaryStatement → CoordinateSystemHasInverse → ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), W4Norm S →
    DiscAll S → D.Pua → D.RestrictionMapIdentities₂ → D.Pjt

def CurveTaylorBoundProperty : Prop :=
  SubAuxiliaryStatement → CurveStatement → ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), W4Norm S →
    DiscAll S → D.Pua → D.RestrictionMapIdentities₂ → D.PDe → D.Ptb

def CurveLevelTaylorProperty : Prop :=
  CurveStatement → ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), W4Norm S →
    DiscAll S → D.Pua → D.RestrictionMapIdentities₂ → D.PDe → D.Ptb → D.TaylorMapProperty

def AssemblyStatement : Prop :=
  ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (D : FormalLogarithmData S), W4Norm S → DiscAll S →
    D.Pua → D.Pds → D.ActionProperty → D.PDe → D.RestrictionMapIdentities₂ → D.RestrictionNormBounded → D.Pjt → D.Ptb → D.TaylorMapProperty →
    ∃ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0

end

end AbsoluteGrothendieck.TiltCurvesLeaf
