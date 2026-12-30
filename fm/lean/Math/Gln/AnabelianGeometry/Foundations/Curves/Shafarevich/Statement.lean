import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.UnramifiedSection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LowerCentralSeries
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.TraceFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.Finiteness

namespace PadicSections.G.ShafarevichCurves
open _root_.PadicSections.B _root_.PadicSections.V PadicSections.G.MultiplicityOne₂ PadicSections.G.Fin1 IsLocalRing

section
variable (Ω L : Type) {M : Type} [Field Ω] [Field L] [Field M] [Algebra Ω L] [Algebra L M]
def IsPlaceOverConstants₄ (W : ValuationSubring M) : Prop := W ≠ ⊤ ∧ ∀ c : Ω, algebraMap L M (algebraMap Ω L c) ∈ W
variable (M) in
def ActsFreelyOnPlaces : Prop := ∀ W : ValuationSubring M, IsPlaceOverConstants₄ Ω L W → ∀ σ : M ≃ₐ[L] M, (∀ a : M, σ a ∈ W ↔ a ∈ W) → σ = 1
variable {Ω L} {O : ValuationSubring Ω} {Fb Mb : Type} [Field Fb] [Field Mb] [Algebra (ResidueField O) Fb] [Algebra Fb Mb]
def ReductionOfPlacesSetup (G : GoodRed Ω O L Fb) (w : ValuationSubring M) (res : w →+* Mb) (b : (M ≃ₐ[L] M) ≃ₜ* (Mb ≃ₐ[Fb] Mb))
    (rp : ValuationSubring M → ValuationSubring Mb) : Prop :=
  Function.Surjective res ∧ (∀ x : w, res x = 0 ↔ w.valuation (x : M) < 1) ∧ (∀ B : ValuationSubring M, (∀ f : L, algebraMap L M f ∈ B ↔ f ∈ G.A) ↔ B = w) ∧
  (∀ (f : L) (x : w), (x : M) = algebraMap L M f → res x = algebraMap Fb Mb (G.red f)) ∧ (∀ (σ : M ≃ₐ[L] M) (x y : w), (y : M) = σ x → res y = b σ (res x)) ∧
  ∀ P : ValuationSubring M, IsPlaceOverConstants₄ Ω L P → IsPlaceOverConstants₄ (ResidueField O) Fb (rp P) ∧ (∀ (V : HPlace Ω L) (W : HPlace (ResidueField O) Fb),
      P.comap (algebraMap L M) = V.1 → (rp P).comap (algebraMap Fb Mb) = W.1 → G.RedAt V W) ∧
    ∀ (θ : M ≃+* M) (θb : Mb ≃+* Mb) (s : Ω ≃+* Ω) (t : L ≃+* L), (∀ c : Ω, t (algebraMap Ω L c) = algebraMap Ω L (s c)) →
      (∀ f : L, θ (algebraMap L M f) = algebraMap L M (t f)) → (∀ x : M, θ x ∈ w ↔ x ∈ w) → (∀ x y : w, (y : M) = θ x → res y = θb (res x)) →
      (∀ x : M, θ x ∈ P ↔ x ∈ P) → ∀ y : Mb, θb y ∈ rp P ↔ y ∈ rp P
end
def FiniteLayerGoodReduction : Prop := ∀ (l a : ℕ) (Ω L N Fb : Type) [Field Ω] [Field L] [Field N] [Field Fb] [Algebra Ω L] [Algebra L N] [Algebra Ω N] [IsScalarTower Ω L N]
    (O : ValuationSubring Ω) [Algebra (ResidueField O) Fb] (G : GoodRed Ω O L Fb), l.Prime → ClosedRk1 Ω O → (l : ResidueField O) ≠ 0 → G.NoDefect →
  IsGalois L N → Module.finrank L N = l ^ a → ActsFreelyOnPlaces Ω L N → ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra (ResidueField O) Fb') (G' : GoodRed Ω O N Fb') (ι : Fb →+* Fb'),
    G'.NoDefect ∧ (∀ B : ValuationSubring N, (∀ f : L, algebraMap L N f ∈ B ↔ f ∈ G.A) ↔ B = G'.A) ∧ (∀ f ∈ G.A, G'.red (algebraMap L N f) = ι (G.red f)) ∧
    Module.finrank ι.fieldRange Fb' = l ^ a ∧ (∀ (V : HPlace Ω L) (V' : HPlace Ω N) (W : HPlace (ResidueField O) Fb) (W' : HPlace (ResidueField O) Fb'),
      V'.1.comap (algebraMap L N) = V.1 → G.RedAt V W → G'.RedAt V' W' → W'.1.comap ι = W.1) ∧
    ∀ (σ : N ≃ₐ[L] N) (W' : HPlace (ResidueField O) Fb'), (∀ x ∈ G'.A, G'.red (σ x) ∈ W'.1 ↔ G'.red x ∈ W'.1) → σ = 1
def AuxiliaryStatementSixteen : Prop := ∀ (l : ℕ) (Ω L M Fb : Type) [Field Ω] [Field L] [Field M] [Field Fb] [Algebra Ω L] [Algebra L M] (O : ValuationSubring Ω)
    [Algebra (ResidueField O) Fb] (G : GoodRed Ω O L Fb), l.Prime → ClosedRk1 Ω O → (l : ResidueField O) ≠ 0 → G.NoDefect → IsGalois L M →
  IsProP l (M ≃ₐ[L] M) → ActsFreelyOnPlaces Ω L M → ∃ (Mb : Type) (_ : Field Mb) (_ : Algebra Fb Mb) (w : ValuationSubring M) (res : w →+* Mb)
    (b : (M ≃ₐ[L] M) ≃ₜ* (Mb ≃ₐ[Fb] Mb)) (rp : ValuationSubring M → ValuationSubring Mb), IsGalois Fb Mb ∧ ActsFreelyOnPlaces (ResidueField O) Fb Mb ∧ ReductionOfPlacesSetup G w res b rp
def FreeSurfaceExtensionEqTower : Prop := ∀ (l g : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (Mb : Type) [Field Mb] [Algebra C.L Mb] (x : Fin g × Bool → Mb ≃ₐ[C.L] Mb),
  S = ∅ → 2 ≤ g → IsGenus C.k C.L (g : ℤ) → IsGalois C.L Mb → ActsFreelyOnPlaces C.k C.L Mb → IsPresented l (Mb ≃ₐ[C.L] Mb) x {surfaceWord g} →
    Nonempty (Mb ≃ₐ[C.L] twT C.k C.L C.A l S)
section
variable {K : Type} (F : Type) {L A : Type} [Field K] [Field F] [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra F L] [Algebra L A]
def IsTowerExtensionGroup (l : ℕ) {E : Type} [Group E] [TopologicalSpace E] (π : E →* HE.GK K) (act : E →* (TowerField₂ K L A l ≃+* TowerField₂ K L A l)) (j : TowGrp K L A l ≃ₜ* π.ker) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Function.Injective act ∧ (∀ e : E, TowLifts (FL := F) l (π e).toRingEquiv (act e)) ∧
  (∀ (g : HE.GK K) (θ : TowerField₂ K L A l ≃+* TowerField₂ K L A l), TowLifts (FL := F) l g.toRingEquiv θ → θ ∈ act.range) ∧
  (∀ (σ : TowGrp K L A l) (m : TowerField₂ K L A l), act (j σ : E) m = σ m) ∧ ∀ m : TowerField₂ K L A l, IsOpen {e : E | act e m = m}
def IsDescendedGoodReduction {u : ValuationSubring (HE.Cl K)} {Fb : Type} [Field Fb] [Algebra (ResidueField u) Fb] (G : GoodRed (HE.Cl K) u L Fb) : Prop :=
  G.NoDefect ∧ IntermediateField.adjoin (ResidueField u) (G.red '' (Set.range (algebraMap F L) ∩ (G.A : Set L))) = ⊤ ∧
  ∀ B : ValuationSubring L, (∀ c : HE.Cl K, algebraMap (HE.Cl K) L c ∈ B ↔ c ∈ u) → (∀ f : F, algebraMap F L f ∈ B ↔ algebraMap F L f ∈ G.A) → B = G.A
variable (L) in
def GoodOff (S : Set (ValuationSubring K)) : Prop := ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
  ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (ResidueField u) Fb) (G : GoodRed (HE.Cl K) u L Fb), IsDescendedGoodReduction F G
end
def ShafarevichPrimeLevelStatement : Prop := ∀ (l : ℕ) (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (HE.Cl K) L] [Algebra F L] [Algebra L A], TowHyp K F L A → l.Prime → IsGalois L (TowerField₂ K L A l) ∧ ActsFreelyOnPlaces (HE.Cl K) L (TowerField₂ K L A l) ∧
  ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E)
    (π : E →* HE.GK K) (act : E →* (TowerField₂ K L A l ≃+* TowerField₂ K L A l)) (j : TowGrp K L A l ≃ₜ* π.ker), IsTowerExtensionGroup F l π act j
def GoodPlaceDecompositionLift : Prop := ∀ (l g : ℕ) [Fact l.Prime] (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (HE.Cl K) L] [Algebra F L] [Algebra L A], TowHyp K F L A → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K)
    (act : E →* (TowerField₂ K L A l ≃+* TowerField₂ K L A l)) (j : TowGrp K L A l ≃ₜ* π.ker), IsTowerExtensionGroup F l π act j →
  ∀ (u : ValuationSubring (HE.Cl K)) (Fb : Type) [Field Fb] [Algebra (ResidueField u) Fb] (G : GoodRed (HE.Cl K) u L Fb), u ≠ ⊤ → (l : ResidueField u) ≠ 0 →
    IsDescendedGoodReduction F G → 2 ≤ g → IsGenus (HE.Cl K) L (g : ℤ) → IsGenus (ResidueField u) Fb (g : ℤ) ∧ ∃ (h : _) (w : ValuationSubring (TowerField₂ K L A l))
    (res : w →+* twT (ResidueField u) Fb (AlgebraicClosure Fb) l (Set.range (Fin.elim0 : Fin 0 → HPlace (ResidueField u) Fb))) (b : _) (rp : _), ReductionOfPlacesSetup G w res b rp ∧
    ∀ e : E, (∀ c : HE.Cl K, π e c ∈ u ↔ c ∈ u) → ∃ ph, (∀ x : TowerField₂ K L A l, act e x ∈ w ↔ x ∈ w) ∧ (∀ x y : w, (y : TowerField₂ K L A l) = act e x → res y = ph (res x)) ∧
      (HE.InertAt (π e) u → ∃ σ : TowGrp K L A l, ∀ y, ph y = b σ y) ∧ ∀ p D : ℕ, p.Prime → 1 ≤ D → HE.Fr p (π e) u D →
        FrobeniusMarkingWitness π (Fin.elim0 : Fin 0 → π.ker) (⟨ResidueField u, Fb, AlgebraicClosure Fb, h⟩ : Cv l) (Set.range (Fin.elim0 : Fin 0 → HPlace (ResidueField u) Fb)) Fin.elim0 (p ^ D) (b.symm.trans j) ph e
def CurvePointsGiveSections : Prop := ∀ (l g : ℕ) [Fact l.Prime] (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (HE.Cl K) L] [Algebra F L] [Algebra L A], TowHyp K F L A → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K)
    (act : E →* (TowerField₂ K L A l ≃+* TowerField₂ K L A l)) (j : TowGrp K L A l ≃ₜ* π.ker), IsTowerExtensionGroup F l π act j →
  ∀ S : Set (ValuationSubring K), Fin0.ContainsPlacesOverPrime l S → GoodOff F L S → 2 ≤ g → IsGenus (HE.Cl K) L (g : ℤ) → GenusFrobeniusHypotheses l g S π (Fin.elim0 : Fin 0 → π.ker) ∧
    ∀ V : HPlace K F, V.deg = 1 → ∃ (s : HE.GK K →* E) (P : ValuationSubring (TowerField₂ K L A l)), TowOver l V P ∧ TowIsSec (FL := F) l (act.comp s) P ∧
      Kal.IsUnramifiedSection S π s ∧ Kal.SectionFrobeniusCondition l S π (Fin.elim0 : Fin 0 → π.ker) s
def InjectivityProperty : Prop := ∀ (l g : ℕ) [Fact l.Prime] (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (HE.Cl K) L] [Algebra F L] [Algebra L A], TowHyp K F L A → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K)
    (act : E →* (TowerField₂ K L A l ≃+* TowerField₂ K L A l)) (j : TowGrp K L A l ≃ₜ* π.ker), IsTowerExtensionGroup F l π act j →
  2 ≤ g → IsGenus (HE.Cl K) L (g : ℤ) → ∀ (s : HE.GK K →* E) (V V' : HPlace K F) (P P' : ValuationSubring (TowerField₂ K L A l)), Continuous s → V.deg = 1 → V'.deg = 1 →
    TowOver l V P → TowOver l V' P' → TowIsSec (FL := F) l (act.comp s) P → TowIsSec (FL := F) l (act.comp s) P' → V = V'
def ShafarevichGenusStatement : Prop := ∀ (g : ℕ) (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (HE.Cl K) L] [Algebra F L] [Algebra L A], TowHyp K F L A → 2 ≤ g → IsGenus (HE.Cl K) L (g : ℤ) → {V : HPlace K F | V.deg = 1}.Finite
def FillLastCuspOfGoodReduction : Prop := FiniteLayerGoodReduction → AuxiliaryStatementSixteen
def DecompositionLiftOfShafarevich : Prop := ShafarevichPrimeLevelStatement → AuxiliaryStatementSixteen → FreeSurfaceExtensionEqTower → GoodPlaceDecompositionLift
def SpecOf : Prop := HermiteFrobeniusOpenSubgroup → ShafarevichPrimeLevelStatement → GoodPlaceDecompositionLift → CurvePointsGiveSections
def MorOf : Prop := Kal.UnramifiedSectionTheorem → ShafarevichPrimeLevelStatement → CurvePointsGiveSections → InjectivityProperty → ShafarevichGenusStatement


end PadicSections.G.ShafarevichCurves
