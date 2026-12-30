import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.Par
open ArtinGalois.Aut ArtinGalois.Pair
open LocalCorrespondence (lf WD)
abbrev RealParameter₄ : Type := Multiset (SymmetricPowerDeduction.RI × ℝ)
abbrev ComplexParameter₅ : Type := Multiset (ℤ × ℂ)

section loc
variable {x : LocalCorrespondence.LF} {n : ℕ}
def SmallF (U : WD x n) : Prop := ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)) (t : Fin k → ℝ),
  (∀ i, (V i).IsEssentiallyDiscreteParameter 0 ∧ |t i| < 1 / 2) ∧ WD.IsSum V (fun i => (t i : ℂ)) U ∧ WD.IsSum V (fun i => (-t i : ℂ)) U
def SmallR (P : RealParameter₄) : Prop := (∀ c ∈ P, |c.2| < 1 / 2) ∧ P.map (fun c => (c.1, -c.2)) = P
def SmallC (P : ComplexParameter₅) : Prop := (∀ c ∈ P, |c.2.re| < 1 / 2) ∧ P.map (fun c => (c.1, -star c.2)) = P
def mult (V : WD x n) (μ : x.W →* ℂˣ) : ℕ :=
  Module.finrank ℂ (⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ))
def Abel (V : WD x n) : Prop := ∀ w w', V.ρ w * V.ρ w' = V.ρ w' * V.ρ w
def IsWeilUnramified (V : WD x n) : Prop := V.inv = ⊤
def invLFactorReal (P : RealParameter₄) (s : ℂ) : ℂ := SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := WeilDeligneTheory.locR) P s
def epsilonReal (P : RealParameter₄) : ℂ := SymmetricPowerDeduction.Loc.parameterEpsilon (l := WeilDeligneTheory.locR) P 0
def dualReal (P : RealParameter₄) : RealParameter₄ := SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) P
def tensorReal (P Q : RealParameter₄) : RealParameter₄ := SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) P Q
def invLFactorComplex (P : ComplexParameter₅) (s : ℂ) : ℂ := (P.map fun c => (Gammaℂ (s + c.2 + (c.1.natAbs : ℂ) / 2))⁻¹).prod
def epsilonComplex (P : ComplexParameter₅) : ℂ := (P.map fun c => I ^ c.1.natAbs).prod
def dualComplex (P : ComplexParameter₅) : ComplexParameter₅ := P.map fun c => (-c.1, -c.2)
def tensorComplex (P Q : ComplexParameter₅) : ComplexParameter₅ := P.bind fun c => Q.map fun d => (c.1 + d.1, c.2 + d.2)
def detReal (P : RealParameter₄) : ℤ × ℂ :=
  ((P.map fun c => Sum.elim (fun b : Bool × ℝ => if b.1 then (-1 : ℤ) else 1) (fun b : ℕ+ × ℝ => (-1) ^ ((b.1 : ℕ) + 1)) c.1).prod,
   (P.map fun c => Sum.elim (fun b : Bool × ℝ => (c.2 : ℂ) + b.2 * I) (fun b : ℕ+ × ℝ => 2 * ((c.2 : ℂ) + b.2 * I)) c.1).sum)
def detComplex (P : ComplexParameter₅) : ℤ × ℂ := P.sum
end loc

structure Fam (F : Type) [Field F] [NumberField F] where
  n : ℕ
  fin : ∀ v : RamanujanSelberg.Pl F, WD (lf v) n
  re : ∀ w : InfinitePlace F, w.IsReal → RealParameter₄
  co : ∀ w : InfinitePlace F, w.IsComplex → ComplexParameter₅
  dimR : ∀ w hw, ((re w hw).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = n
  dimC : ∀ w hw, (co w hw).card = n
  unr : ∀ᶠ v in cofinite, (fin v).Unr
section fam
variable {F : Type} [Field F] [NumberField F]
section xt
variable {n : ℕ}
def RepOf (f : RamanujanSelberg.Form F) (π : AutomorphicRepresentation.Rep F f.n) : Prop :=
  π.Cuspidal ∧ π.Unitary ∧ ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ π.HasSatakeParameters v a
def HasRealParameter₂ {τ : F →+* ℂ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (P : RealParameter₄) : Prop :=
  ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ) (u : Fin n → ℂ) (e : Fin n → ℕ) (j : ArchimedeanLanglandsParameter.W τ),
    j.1.val = ⟨0, 0, 1, 0⟩ ∧ ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u ∧ (∀ i, l i = 0 → a j (b i) = (-1 : ℂ) ^ e i • b i) ∧
    P = ∑ i, if h : 0 < (l i).toNat then {(.inr (⟨(l i).toNat, h⟩, (u i).im), (u i).re)}
      else if l i = 0 then {(.inl (decide (Odd (e i)), (u i).im), (u i).re)} else 0
def HasComplexParameter₂ {τ : F →+* ℂ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (P : ComplexParameter₅) : Prop :=
  ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ) (u : Fin n → ℂ), ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u ∧ P = ∑ i, {(l i, u i)}
def IsSameParameterFamily (φ : Fam F) (ψ : AutomorphicRepresentation.Fam F φ.n) : Prop := (∀ v, (φ.fin v).Iso (ψ.fin v)) ∧
  (∀ τ hw, HasRealParameter₂ (ψ.inf τ) (φ.re (InfinitePlace.mk τ) hw)) ∧
  ∀ τ hw, HasComplexParameter₂ (ψ.inf τ) (if τ = (InfinitePlace.mk τ).embedding then φ.co (InfinitePlace.mk τ) hw
    else (φ.co (InfinitePlace.mk τ) hw).map fun c => (-c.1, c.2))
end xt
def OfForm (r : LocalCorrespondence.Rec) (f : RamanujanSelberg.Form F) (φ : Fam F) : Prop :=
  ∃ (h : f.n = φ.n) (π : AutomorphicRepresentation.Rep F f.n) (ψ : AutomorphicRepresentation.Fam F f.n), RepOf f π ∧ π.Rec r ψ ∧ IsSameParameterFamily φ (h ▸ ψ)
def OfSum (r : LocalCorrespondence.Rec) (S : RamanujanSelberg.RealIsobaricSum F) (φ : Fam F) : Prop := ∃ θ : Fin S.r → Fam F, (∀ i, OfForm r (S.f i) (θ i)) ∧
  (∀ v, WD.IsSum (fun i => (θ i).fin v) (fun i => (S.x i : ℂ)) (φ.fin v)) ∧
  (∀ w hw, φ.re w hw = ∑ i, ((θ i).re w hw).map fun c => (c.1, c.2 + S.x i)) ∧
  ∀ w hw, φ.co w hw = ∑ i, ((θ i).co w hw).map fun c => (c.1, c.2 + (S.x i : ℂ))
def single (f : RamanujanSelberg.Form F) : RamanujanSelberg.RealIsobaricSum F := ⟨1, fun _ => f, fun _ => 0⟩
def HasAutomorphicDeterminant (r : LocalCorrespondence.Rec) (φ : Fam F) : Prop := ∃ (S : RamanujanSelberg.RealIsobaricSum F) (ω : Fam F), S.rank = 1 ∧ OfSum r S ω ∧
  (∀ v w, ((φ.fin v).ρ w).det = ((ω.fin v).ρ w).det) ∧ (∀ w hw, detReal (φ.re w hw) = detReal (ω.re w hw)) ∧
  ∀ w hw, detComplex (φ.co w hw) = detComplex (ω.co w hw)
def Small (φ : Fam F) : Prop := (∀ v, SmallF (φ.fin v)) ∧ (∀ w hw, SmallR (φ.re w hw)) ∧ ∀ w hw, SmallC (φ.co w hw)
def Near (φ ψ : Fam F) : Prop := ∀ᶠ v in cofinite, (φ.fin v).tr = (ψ.fin v).tr
def InfEq (φ ψ : Fam F) : Prop := φ.re = ψ.re ∧ φ.co = ψ.co
def SameSemisimplification (φ ψ : Fam F) : Prop := (∀ v, (φ.fin v).tr = (ψ.fin v).tr) ∧ InfEq φ ψ
def IsLocallyIsomorphicFamily (φ ψ : Fam F) : Prop := InfEq φ ψ ∧ ∃ h : φ.n = ψ.n, ∀ v, (h ▸ φ.fin v : WD (lf v) ψ.n).Iso (ψ.fin v)
def Add (φ ψ η : Fam F) : Prop := (∀ v, WD.IsSum (ι := Bool) (d := fun b => (cond b φ ψ).n) (fun b => (cond b φ ψ).fin v) 0 (η.fin v)) ∧
  (∀ w hw, η.re w hw = φ.re w hw + ψ.re w hw) ∧ ∀ w hw, η.co w hw = φ.co w hw + ψ.co w hw
def Poly (φ : Fam F) : Prop := ∃ B : ℝ, ∀ᶠ v in cofinite, ∀ w, ‖(φ.fin v).tr w‖ ≤ φ.n * RamanujanSelberg.q v ^ (B * |(LocalCorrespondence.LF.deg w : ℝ)|)
def SumEq {ι κ : Type} [Fintype ι] [Fintype κ] (φ : ι → Fam F) (ψ : κ → Fam F) : Prop :=
  (∀ v, ∑ i, ((φ i).fin v).tr = ∑ j, ((ψ j).fin v).tr) ∧ (∀ w hw, ∑ i, (φ i).re w hw = ∑ j, (ψ j).re w hw) ∧
  ∀ w hw, ∑ i, (φ i).co w hw = ∑ j, (ψ j).co w hw
def IsTensorFamily₃ (φ ψ η : Fam F) : Prop := (∀ v, (φ.fin v).IsTensorProductWD (ψ.fin v) (η.fin v)) ∧
  (∀ w hw, η.re w hw = tensorReal (φ.re w hw) (ψ.re w hw)) ∧ ∀ w hw, η.co w hw = tensorComplex (φ.co w hw) (ψ.co w hw)
def Dual (φ ψ : Fam F) : Prop := ∃ h : φ.n = ψ.n, (∀ v, (h ▸ φ.fin v : WD (lf v) ψ.n).IsDual (ψ.fin v)) ∧
  (∀ w hw, ψ.re w hw = dualReal (φ.re w hw)) ∧ ∀ w hw, ψ.co w hw = dualComplex (φ.co w hw)
def HasDat (φ : Fam F) (a : Dat F) : Prop := ∀ᶠ v in cofinite, ∀ (w : (lf v).W) (m : ℕ), LocalCorrespondence.LF.deg w = -m →
  0 < m → (φ.fin v).tr w = a v m
def StdPsi (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) : Prop :=
  (∀ᶠ v in cofinite, ∀ y : (lf v).K, ‖y‖ ≤ 1 → (D v).ψ y = 1) ∧
  ∀ y : F, (∏ᶠ v, ((D v).ψ (algebraMap F (lf v).K y) : ℂ)) * exp (2 * Real.pi * I * (Algebra.trace ℚ F y : ℚ)) = 1
def IsGeometricFrobeniusFamily (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) : Prop := ∀ v, LocalCorrespondence.LF.deg (Φ v) = -1
def invLFactorInfinite (φ : Fam F) (s : ℂ) : ℂ := ∏ w : InfinitePlace F,
  if h : w.IsReal then invLFactorReal (φ.re w h) s else invLFactorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h)) s
def epsilonInfinite (φ : Fam F) : ℂ := ∏ w : InfinitePlace F,
  if h : w.IsReal then epsilonReal (φ.re w h) else epsilonComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h))
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W)
def num (S : Finset (RamanujanSelberg.Pl F)) (φ : Fam F) (s : ℂ) : ℂ :=
  (∏ v ∈ S, (φ.fin v).eps ε (Φ v) (D v).ψ s * (φ.fin v).WeilDeligneLFactorInv (Φ v) s) * (epsilonInfinite φ * invLFactorInfinite φ s)
def den (S : Finset (RamanujanSelberg.Pl F)) (φ' : Fam F) (s : ℂ) : ℂ := (∏ v ∈ S, (φ'.fin v).WeilDeligneLFactorInv (Φ v) (1 - s)) * invLFactorInfinite φ' (1 - s)
def IsPartialLFunction₃ (S : Finset (RamanujanSelberg.Pl F)) (φ : Fam F) (Λ : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re →
  HasProd (fun v : {v // v ∉ S} => ((φ.fin v.1).WeilDeligneLFactorInv (Φ v.1) s)⁻¹) (Λ s) ∧ Λ s ≠ 0
end fam
section fun_
variable {F : Type} [Field F] [NumberField F] (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec)
def FamilySelfFunctionalEquation (φ : Fam F) : Prop := ∀ D Φ φ', StdPsi D → IsGeometricFrobeniusFamily Φ → Dual φ φ' → ∀ᶠ S : Finset (RamanujanSelberg.Pl F) in atTop,
  ∃ Λ Λ' : ℂ → ℂ, MeromorphicOn Λ Set.univ ∧ MeromorphicOn Λ' Set.univ ∧ IsPartialLFunction₃ Φ S φ Λ ∧ IsPartialLFunction₃ Φ S φ' Λ' ∧
    ∀ᶠ s in codiscrete ℂ, Λ s * den Φ S φ' s = num ε D Φ S φ s * Λ' (1 - s)
def IsHeckeCharacterTwist (φ η : Fam F) : Prop := ∃ (χ : RamanujanSelberg.Form F) (c : Fam F), χ.n = 1 ∧ OfForm r χ c ∧ IsTensorFamily₃ φ c η
def Functional (φ : Fam F) : Prop := ∀ η, IsHeckeCharacterTwist r φ η → FamilySelfFunctionalEquation ε η
def GamEq (φ ψ : Fam F) : Prop := ∀ (χ : RamanujanSelberg.Form F) (c φ₁ φ₂ ψ₁ ψ₂ : Fam F) D Φ, χ.n = 1 → OfForm r χ c →
  IsTensorFamily₃ φ c φ₁ → Dual φ₁ φ₂ → IsTensorFamily₃ ψ c ψ₁ → Dual ψ₁ ψ₂ → StdPsi D → IsGeometricFrobeniusFamily Φ → ∀ᶠ S : Finset (RamanujanSelberg.Pl F) in atTop,
    ∀ s, num ε D Φ S φ₁ s * den Φ S ψ₂ s = num ε D Φ S ψ₁ s * den Φ S φ₂ s
def BoundedInVerticalStrips (Λ : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Λ s‖ ≤ C
def Nice (φ : Fam F) : Prop := ∀ D Φ φ', StdPsi D → IsGeometricFrobeniusFamily Φ → Dual φ φ' → ∃ Λ Λ' : ℂ → ℂ,
  Differentiable ℂ Λ ∧ Differentiable ℂ Λ' ∧ BoundedInVerticalStrips Λ ∧ BoundedInVerticalStrips Λ' ∧ IsPartialLFunction₃ Φ ∅ φ (fun s => Λ s * invLFactorInfinite φ s) ∧
  IsPartialLFunction₃ Φ ∅ φ' (fun s => Λ' s * invLFactorInfinite φ' s) ∧
  ∀ s, Λ s = (∏ᶠ v, (φ.fin v).eps ε (Φ v) (D v).ψ s) * epsilonInfinite φ * Λ' (1 - s)
end fun_
section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def Ind (φ' : Fam K) (φ : Fam F) : Prop :=
  (∀ (v : RamanujanSelberg.Pl F) (ι : Type) [Fintype ι] (w : ι ≃ {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v})
    (e : ∀ i, LocalCorrespondence.Ext (lf v) (lf (w i).1)), (∀ i, (e i).Over) → WD.IsInd e (fun i => φ'.fin (w i).1) (φ.fin v)) ∧
  (∀ v hv, φ.re v hv = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
    if h : w.1.IsReal then φ'.re w.1 h else AutomorphicRepresentationsGL.weilInductionComplexReal (φ'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h))) ∧
  ∀ v hv, φ.co v hv = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
    if h : w.1.IsComplex then orient v w.1 (φ'.co w.1 h) else 0
def Res (φ : Fam F) (φ' : Fam K) : Prop := ∃ h : φ.n = φ'.n,
  (∀ (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over →
    WD.IsRes e (h ▸ φ.fin (w.under (𝓞 F)) : WD _ φ'.n) (φ'.fin w)) ∧
  (∀ w hw hv, φ'.re w hw = φ.re (w.comap (algebraMap F K)) hv) ∧
  (∀ w hw hv, φ'.co w hw = AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re (w.comap (algebraMap F K)) hv)) ∧
  ∀ w hw hv, φ'.co w hw = orient (w.comap (algebraMap F K)) w (φ.co (w.comap (algebraMap F K)) hv)
end two
def OfArtin (F : DworkFamily.St.Fld) [NumberField F] {n : ℕ} (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin n) ℂ) (A : Fam F) : Prop := A.n = n ∧
  (∀ (v : RamanujanSelberg.Pl F) (i : DworkFamily.St.Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i → (A.fin v).N = 0 ∧
    ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g → (A.fin v).tr w = (ρ g).val.trace) ∧
  (∀ (w : InfinitePlace F) (hw : w.IsReal) (c : DworkFamily.St.AbsGaloisRat) (j : DworkFamily.St.Qb →+* ℂ), c ∈ DworkFamily.St.Gal F → (∀ z, j (c z) = star (j z)) →
    w = InfinitePlace.mk (j.comp (algebraMap F DworkFamily.St.Qb)) →
    A.re w hw = (ρ c).val.charpoly.roots.map fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))) ∧
  ∀ w hw, A.co w hw = Multiset.replicate n ((0 : ℤ), (0 : ℂ))
def AllL (P : LocalCorrespondence.ArtinMapFamily → LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → Prop) : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → P a ε r
def AllF (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F], P F
section exact
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def ExI (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F) : Prop := WeakInd f S ∧
  AllL fun _ _ r => ∃ (φ : Fam K) (θ : Fam F), OfForm r f φ ∧ Ind φ θ ∧ OfSum r S θ
def ExB (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K) : Prop := WeakBC f S ∧
  AllL fun _ _ r => ∃ (φ : Fam F) (θ : Fam K), OfForm r f φ ∧ Res φ θ ∧ OfSum r S θ
end exact
def IsArtinParameterOf (F : DworkFamily.St.Fld) [NumberField F] {n : ℕ} (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin n) ℂ) (f : RamanujanSelberg.Form F) : Prop :=
  AllL fun _ _ r => ∃ A, OfArtin F ρ A ∧ OfForm r f A
def StrongArtinUpToDimension (F : DworkFamily.St.Fld) [NumberField F] (d : ℕ) : Prop := ∀ (n : ℕ) (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin n) ℂ), n ≤ d →
  ArtinRep F ρ → ArtinIrr F ρ → ∃ f : RamanujanSelberg.Form F, Sph f.φ ∧ IsArtinParameterOf F ρ f
end ArtinGalois.Par
