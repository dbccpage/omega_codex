import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.GroupInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def TowerGroupProLFinitelyGenerated : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → S.Nonempty → CgProL l (towerGaloisGroup₂ C.k C.L C.A l S) ∧ IsTopologicallyFG₃ (towerGaloisGroup₂ C.k C.L C.A l S) ∧
    (∀ m, IsOpen (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m : Set (towerGaloisGroup₂ C.k C.L C.A l S))) ∧ (⨅ m, FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m) = ⊥ ∧
    ∀ z : towerGaloisGroup₂ C.k C.L C.A l S, (∀ y, z * y = y * z) → z = 1
def FrobeniusPowersTranslates : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G) (n : ℕ) (c : Fin n → π.ker) lab Q al ph e,
    FrobeniusMarkingWitness π c C S lab Q al ph e → 2 ≤ Q ∧ (∀ j : ℕ, 1 ≤ j → FrobeniusMarkingWitness π c C S lab (Q ^ j) al ((ph : RingAut (twT C.k C.L C.A l S)) ^ j) (e ^ j)) ∧
    (∀ ga : towerGaloisGroup₂ C.k C.L C.A l S, FrobeniusMarkingWitness π c C S lab Q al (ph.trans ga.toRingEquiv) ((al ga : E) * e)) ∧
    (∀ ph' : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S, (∀ a : C.L, ph' (algebraMap _ _ a) = ph (algebraMap _ _ a)) →
      ∃ ga : towerGaloisGroup₂ C.k C.L C.A l S, ph' = ph.trans ga.toRingEquiv) ∧ (∀ σ, ∃ σ', twIsConj ph σ σ') ∧
    ∀ y : HPlace C.k C.L, ∃ j : ℕ, 1 ≤ j ∧ CurveTraceFormula.phFix ((ph : RingAut (twT C.k C.L C.A l S)) ^ j) y
def BurnsideFrattiniOrder : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F], CgProL l F → ∀ φ : MulAut F,
    (∀ x, x⁻¹ * φ x ∈ FrattiniFrame.frattiniSeries₂ F l 1) → ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → (∀ x, x ∈ N ↔ φ x ∈ N) →
    ∃ a : ℕ, ∀ x, (φ ^ l ^ a) x * x⁻¹ ∈ N
def CuspExponent₂ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G) (n : ℕ) (c : Fin n → π.ker) lab Q al ph e,
    FrobeniusMarkingWitness π c C S lab Q al ph e → ∀ i, c i ≠ 1 ∧ ∃ w ∈ π.ker, e * (c i : E) * e⁻¹ = w * (c i : E) ^ Q * w⁻¹
def FrobeniusWeightClause : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G) (n : ℕ) (c : Fin n → π.ker) lab Q al ph e,
    FrobeniusMarkingWitness π c C S lab Q al ph e → ∀ N : Subgroup E, N ≤ π.ker → IsOpen {x : π.ker | (x : E) ∈ N} → (∀ x ∈ N, e * x * e⁻¹ ∈ N) →
    ∃ P : Polynomial ℤ, P.Monic ∧ (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ^ 2 = (Q : ℝ)) ∧
      ∀ (m : ℕ) (χ : E → ZMod (l ^ m)), vcChar N χ → IsOpen {x : π.ker | (x : E) ∈ N ∧ χ x = 0} →
        (∀ x ∈ N, ∀ (i : Fin n) (w : E), w * x * w⁻¹ ∈ closedCyclicSubgroup (fun j => (c j : E)) i → χ x = 0) →
        ∀ x ∈ N, ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ZMod (l ^ m)) * χ ((fun y => e * y * e⁻¹)^[k] x) = 0
def ChebotarevOnCurve : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) Q (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twHypS S → twFrob Q ph →
  ∀ U : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), IsOpen (U : Set (towerGaloisGroup₂ C.k C.L C.A l S)) → (∀ σ σ', twIsConj ph σ σ' → (σ ∈ U ↔ σ' ∈ U)) → ∀ N : ℕ, 1 ≤ N →
    ∃ j : ℕ, 1 ≤ j ∧ j % N = 1 % N ∧ ∃ u ∈ U, ∃ y, y ∉ S ∧ ∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ((ph : RingAut (twT C.k C.L C.A l S)) ^ j) u W
def HasFullDatumAt {l n : ℕ} (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (y : HPlace C.k C.L) (f : SdFull l) (eb : DatumQuotientGroup f.D ≃ₜ* towerGaloisGroup₂ C.k C.L C.A l S) : Prop :=
  ∃ (z : ℕ → C.k) (W : towerPlace C.k C.L C.A l (insert y S)) (Wc : Fin f.D.r → towerPlace C.k C.L C.A l (insert y S))
    (ed : f.D.E ≃ₜ* towerGaloisGroup₂ C.k C.L C.A l (insert y S))
    (php : twT C.k C.L C.A l (insert y S) ≃+* twT C.k C.L C.A l (insert y S)) (hr : f.D.r = n),
    towerDatumHypotheses S y z W Wc ∧ isTowerDatum z W Wc f.D ed rfl eb ∧ (∀ i, CurveTraceFormula.lies (Wc i) (lab (Fin.cast hr i))) ∧
    twFrob Q php ∧ W.1.comap php.toRingHom = W.1 ∧
    (∀ (u : twT C.k C.L C.A l S) (u' : twT C.k C.L C.A l (insert y S)), (u' : C.A) = (u : C.A) → (php u' : C.A) = (ph u : C.A)) ∧
    (∀ g g', twIsConj php (ed g) (ed g') → f.rho 1 1 g = g') ∧ (∀ g, twIsConj ph (eb g) (eb (f.ph g))) ∧ f.q = Q
def FullDatumAtNewPoint : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (n : ℕ) (lab : Fin n → HPlace C.k C.L) Q (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S),
    Function.Injective lab → Set.range lab = S → twHypS S → twFrob Q ph → Q % l = 1 →
    (∀ N : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ C.k C.L C.A l S)) → (∀ σ σ', twIsConj ph σ σ' → (σ ∈ N ↔ σ' ∈ N)) →
      ∃ a : ℕ, ∀ σ σ', twIsConj ((ph : RingAut (twT C.k C.L C.A l S)) ^ l ^ a) σ σ' → σ' * σ⁻¹ ∈ N) →
    ∀ y, y ∉ S → (∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) → ∃ f eb, HasFullDatumAt C S lab Q ph y f eb

end MultiplicityOne₂
end G
end PadicSections
