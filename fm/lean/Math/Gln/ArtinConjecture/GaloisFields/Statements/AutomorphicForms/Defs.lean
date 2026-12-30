import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open NumberField.InfinitePlace.Completion
open scoped Classical Matrix
noncomputable section
namespace ArtinGalois.Aut
open LocalCorrespondence (lf)

section local_
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def Sph (φ : RamanujanSelberg.G F n → ℂ) : Prop := ∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v φ a
def Loc (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F n → ℂ) (σ : LocalCorrespondence.Irr (lf v) n) : Prop := Sph φ ∧
  ∃ T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ), T ≠ 0 ∧ (∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) ∧
    ∀ y, T y ≠ 0 → RamanujanSelberg.IsCuspForm (T y) ∧ ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u (T y) a
def HasFiniteLocalParameter (r : LocalCorrespondence.Rec) (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F n → ℂ) (V : LocalCorrespondence.WD (lf v) n) : Prop :=
  ∃ σ, Loc v φ σ ∧ LocalCorrespondence.WD.Iso (r _ n σ) V
def IsSupercuspidalAt (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F n → ℂ) : Prop := ∃ σ, Loc v φ σ ∧ σ.SC
def NoMon (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F n → ℂ) : Prop := Sph φ ∧
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ σ, Loc v φ σ → (r _ n σ).N = 0
def SatakeSpan (φ : RamanujanSelberg.G F n → ℂ) : Submodule ℂ (RamanujanSelberg.G F n → ℂ) :=
  Submodule.span ℂ {ψ | Sph φ ∧ RamanujanSelberg.IsCuspForm ψ ∧ ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a}
def Unr (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F n → ℂ) : Prop := Sph φ ∧ ∃ ψ ∈ SatakeSpan φ, ψ ≠ 0 ∧ ∃ a, RamanujanSelberg.Sat v ψ a
def HasRealLocalParameter (w : InfinitePlace F) (hw : w.IsReal) (φ : RamanujanSelberg.G F n → ℂ) (P : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  AutomorphicRepresentationsGL.HasRealParameter (RamanujanSelberg.infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) (SatakeSpan φ) P
def HasComplexLocalParameter (w : InfinitePlace F) (hw : w.IsComplex) (φ : RamanujanSelberg.G F n → ℂ) (P : Multiset (ℤ × ℂ)) : Prop :=
  AutomorphicRepresentationsGL.HasComplexParameter (RamanujanSelberg.infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) (SatakeSpan φ) P
def IsobaricHasSatakeParameter (S : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) : Prop := ∃ b : Fin S.r → Multiset ℂ,
  (∀ i, ∃ ψ ∈ SatakeSpan (S.f i).φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ (b i)) ∧ a = ∑ i, (b i).map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-S.x i) : ℝ)
def IsobaricHasFiniteParameter (r : LocalCorrespondence.Rec) (v : RamanujanSelberg.Pl F) (S : RamanujanSelberg.RealIsobaricSum F) {m : ℕ} (V : LocalCorrespondence.WD (lf v) m) : Prop :=
  ∃ U : ∀ i, LocalCorrespondence.WD (lf v) (S.f i).n, (∀ i, HasFiniteLocalParameter r v (S.f i).φ (U i)) ∧ LocalCorrespondence.WD.IsSum U (fun i => (S.x i : ℂ)) V
def IsobaricHasRealParameter (w : InfinitePlace F) (hw : w.IsReal) (S : RamanujanSelberg.RealIsobaricSum F) (P : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  ∃ Q : Fin S.r → Multiset (SymmetricPowerDeduction.RI × ℝ), (∀ i, HasRealLocalParameter w hw (S.f i).φ (Q i)) ∧
    P = ∑ i, (Q i).map fun a => (a.1, a.2 + S.x i)
def IsobaricHasComplexParameter (w : InfinitePlace F) (hw : w.IsComplex) (S : RamanujanSelberg.RealIsobaricSum F) (P : Multiset (ℤ × ℂ)) : Prop :=
  ∃ Q : Fin S.r → Multiset (ℤ × ℂ), (∀ i, HasComplexLocalParameter w hw (S.f i).φ (Q i)) ∧
    P = ∑ i, (Q i).map fun a => (a.1, a.2 + (S.x i : ℂ))
end local_

section transfer
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def WeakInd (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F) : Prop := Sph f.φ ∧ S.Unitary ∧ S.rank = f.n * Module.finrank F K ∧
  ∀ᶠ v in Filter.cofinite, ∀ b : RamanujanSelberg.Pl K → Multiset ℂ,
    (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.Sat w f.φ (b w)) →
    S.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v},
      (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))
def WeakBC (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K) : Prop := Sph f.φ ∧ S.Unitary ∧ S.rank = f.n ∧
  ∀ᶠ w in Filter.cofinite, ∀ a, RamanujanSelberg.Sat (w.under (𝓞 F)) f.φ a →
    S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))
def orient (v : InfinitePlace F) (w : InfinitePlace K) (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  if w.embedding.comp (algebraMap F K) = v.embedding then P else P.map fun a => (-a.1, a.2)
def ExIndF (r : LocalCorrespondence.Rec) (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  ∀ (v : RamanujanSelberg.Pl F) (ι : Type) [Fintype ι] (w : ι ≃ {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v})
    (e : ∀ i, LocalCorrespondence.Ext (lf v) (lf (w i).1)), (∀ i, (e i).Over) →
    ∀ U : ∀ i, LocalCorrespondence.WD (lf (w i).1) f.n, (∀ i, HasFiniteLocalParameter r (w i).1 f.φ (U i)) →
    ∃ (m : ℕ) (V : LocalCorrespondence.WD (lf v) m), IsobaricHasFiniteParameter r v S V ∧ LocalCorrespondence.WD.IsInd e U V
def ExIndI (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  (∀ (v : InfinitePlace F) (hv : v.IsReal) (PR : ∀ w : InfinitePlace K, w.IsReal → Multiset (SymmetricPowerDeduction.RI × ℝ))
      (PC : ∀ w : InfinitePlace K, w.IsComplex → Multiset (ℤ × ℂ)),
      (∀ w hw, HasRealLocalParameter w hw f.φ (PR w hw)) → (∀ w hw, HasComplexLocalParameter w hw f.φ (PC w hw)) →
      IsobaricHasRealParameter v hv S (∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
        if h : w.1.IsReal then PR w.1 h else AutomorphicRepresentationsGL.weilInductionComplexReal (PC w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)))) ∧
  ∀ (v : InfinitePlace F) (hv : v.IsComplex) (PC : ∀ w : InfinitePlace K, w.IsComplex → Multiset (ℤ × ℂ)),
      (∀ w hw, HasComplexLocalParameter w hw f.φ (PC w hw)) →
      IsobaricHasComplexParameter v hv S (∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
        if h : w.1.IsComplex then orient v w.1 (PC w.1 h) else 0)
def IsExactBaseChangeAtFinitePlaces (r : LocalCorrespondence.Rec) (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K) : Prop :=
  ∀ (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over →
    ∀ U : LocalCorrespondence.WD (lf (w.under (𝓞 F))) f.n, HasFiniteLocalParameter r (w.under (𝓞 F)) f.φ U →
    ∃ V : LocalCorrespondence.WD (lf w) f.n, IsobaricHasFiniteParameter r w S V ∧ LocalCorrespondence.WD.IsRes e U V
def IsExactBaseChangeAtInfinity (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K) : Prop :=
  (∀ (w : InfinitePlace K) (hw : w.IsReal) (hv : (w.comap (algebraMap F K)).IsReal) P,
      HasRealLocalParameter _ hv f.φ P → IsobaricHasRealParameter w hw S P) ∧
  (∀ (w : InfinitePlace K) (hw : w.IsComplex) (hv : (w.comap (algebraMap F K)).IsReal) P,
      HasRealLocalParameter _ hv f.φ P → IsobaricHasComplexParameter w hw S (AutomorphicRepresentationsGL.restrictRealParameterToComplex P)) ∧
  ∀ (w : InfinitePlace K) (hw : w.IsComplex) (hv : (w.comap (algebraMap F K)).IsComplex) P,
      HasComplexLocalParameter _ hv f.φ P → IsobaricHasComplexParameter w hw S (orient (w.comap (algebraMap F K)) w P)
def ExInd (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  WeakInd f S ∧ (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ExIndF r f S) ∧ ExIndI f S
def IsExactBaseChange (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K) : Prop :=
  WeakBC f S ∧ (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → IsExactBaseChangeAtFinitePlaces r f S) ∧ IsExactBaseChangeAtInfinity f S
end transfer

section pol
variable {F : Type} [Field F] [NumberField F]
def Polarised [IsCMField F] (f : RamanujanSelberg.Form F) : Prop := Sph f.φ ∧ UnitaryTraceFormula.RegAlg f ∧ UnitaryTraceFormula.ConjSelfDual f
def stepPar (b : ℕ) (κ : ℤ) : Multiset (ℤ × ℂ) := (Finset.Icc (-(b : ℤ)) b).val.map fun j => (2 * j * κ, 0)
def Step (κ : ℤ) (f : RamanujanSelberg.Form F) : Prop := ∃ b : ℕ, f.n = 2 * b + 1 ∧
  ∀ w : InfinitePlace F, ∃ hw : w.IsComplex, HasComplexLocalParameter w hw f.φ (stepPar b κ)
def Tempered (S : RamanujanSelberg.RealIsobaricSum F) : Prop := S.Unitary ∧ (∀ i, Sph (S.f i).φ) ∧ ∀ i, (S.f i).Tempered
end pol
section gal
open DworkFamily.St
variable {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime]
def Belongs (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F) (ρ : Rep p f.n) : Prop :=
  Sph f.φ ∧ IsRep F ρ ∧ RegularReciprocity.St.IsSemisimpleOver F ρ ∧ ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (lf v) f.n)
    (i : Qb →+* (lf v).Kb), Loc v f.φ σ → RegularReciprocity.St.Over v i →
    ((p : 𝓞 F) ∉ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i (r _ _ σ) 0) ∧
    ((p : 𝓞 F) ∈ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i (r _ _ σ) 0)
def Matches (ι : Ql p ≃+* ℂ) {n : ℕ} (S : RamanujanSelberg.RealIsobaricSum F) (ρ : Rep p n) (P : Ideal Zb) (v : RamanujanSelberg.Pl F) : Prop :=
  S.Unitary ∧ P.IsMaximal ∧ v.asIdeal = P.under (𝓞 F) ∧ RegularReciprocity.St.UnrAt F P ρ ∧ ∃ a, IsobaricHasSatakeParameter S v a ∧
    ∀ g, IsFrob F P g → (ρ g⁻¹).val.charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom
end gal

section layers
open DworkFamily.St
def Layer (K : Fld) : Prop := ∃ (F₀ N : Fld) (_ : NumberField F₀), IsTotallyReal F₀ ∧ F₀ ≤ K ∧
  CharactersWithLocalConditions.SolStep K N ∧ CharactersWithLocalConditions.GalOver F₀ N
def Inducible (K : Fld) [NumberField K] : Prop := ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd f S
end layers

section artin
open DworkFamily.St
variable {n : ℕ}
def ArtinRep (F : Fld) (ρ : AbsGaloisRat → GL (Fin n) ℂ) : Prop :=
  (∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) ∧ ContinuousOn (fun g => (ρ g).val) (Gal F)
def ArtinIrr (F : Fld) (ρ : AbsGaloisRat → GL (Fin n) ℂ) : Prop := 0 < n ∧
  ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g ∈ Gal F, ∀ y ∈ W, (ρ g).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤
def ArtinExact (F : Fld) [NumberField F] (ρ : AbsGaloisRat → GL (Fin n) ℂ) (φ : RamanujanSelberg.G F n → ℂ) : Prop :=
  (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (v : RamanujanSelberg.Pl F) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i →
     ∃ V : LocalCorrespondence.WD (lf v) n, HasFiniteLocalParameter r v φ V ∧ V.N = 0 ∧ ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g → V.ρ w = (ρ g).val) ∧
  (∀ (w : InfinitePlace F) (hw : w.IsReal) (c : AbsGaloisRat) (j : Qb →+* ℂ), c ∈ Gal F → (∀ z, j (c z) = star (j z)) →
     w = InfinitePlace.mk (j.comp (algebraMap F Qb)) →
     HasRealLocalParameter w hw φ ((ρ c).val.charpoly.roots.map fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ)))) ∧
  ∀ (w : InfinitePlace F) (hw : w.IsComplex), HasComplexLocalParameter w hw φ (Multiset.replicate n ((0 : ℤ), (0 : ℂ)))
end artin
end ArtinGalois.Aut
