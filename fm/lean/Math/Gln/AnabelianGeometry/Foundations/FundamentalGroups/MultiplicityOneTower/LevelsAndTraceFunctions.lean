import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B
variable {l : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {n : ℕ} {Qm : Type} [Group Qm]

structure FramedCuspidalLevel (C : I → Cv l) (n : ℕ) (Qm : Type) [Group Qm] (G : Type) [Group G] [TopologicalSpace G] where
  E : Type
  [gE : Group E] [tE : TopologicalSpace E] [tgE : IsTopologicalGroup E] [cE : CompactSpace E] [hE : T2Space E]
  [dE : TotallyDisconnectedSpace E]
  π : E →* G
  cont : Continuous π
  onto : Function.Surjective π
  c : Fin n → π.ker
  nu : π.ker →* Qm
  keeps : GenusZeroNumberField.Keeps π c
  inn : ∀ e : E, ∃ q : Qm, ∀ x, nu (MulAut.conjNormal e x) = q * nu x * q⁻¹
  pl : ∀ e : E, ∃ a : ℕ, ∀ x : π.ker, x⁻¹ * MulAut.conjNormal (e ^ l ^ a) x ∈ FrattiniFrame.frattiniSeries₂ π.ker l 1
  dense : Dense {g | ∃ i S lab Q al ph e, π e = g ∧ FrobeniusMarkingWitness π c (C i) S lab Q al ph e}
attribute [instance] FramedCuspidalLevel.gE FramedCuspidalLevel.tE FramedCuspidalLevel.tgE FramedCuspidalLevel.cE FramedCuspidalLevel.hE FramedCuspidalLevel.dE

variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

def IsNextLevel (V : FramedCuspidalLevel C n Qm G) (V₁ : FramedCuspidalLevel C (n + 1) Qm V.E) : Prop :=
  ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → ∀ y, y ∉ S →
    (∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) → ∀ S₁, S₁ = insert y S →
    ∃ al₁ ph₁ e₁, FrobeniusMarkingWitness V₁.π V₁.c (C i) S₁ (Fin.snoc lab y) Q al₁ ph₁ e₁ ∧ V₁.π e₁ = e ∧
      (∀ σ₁ σ, FrattiniFrame.IsRes l σ₁ σ → V₁.nu (al₁ σ₁) = V.nu (al σ)) ∧
      ∀ a b : (C i).L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph₁ (algebraMap _ _ a) = algebraMap _ _ b

def IsTracePair (V : FramedCuspidalLevel C n Qm G) (V' : FramedCuspidalLevel C n Qm G') (H : Subgroup G) (H' : Subgroup G') (f : G → ℤ_[l]) (f' : G' → ℤ_[l]) : Prop :=
  f ∈ TT l H ∧ f' ∈ TT l H' ∧ ∀ i S lab Q al al' ph e e', FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e →
    FrobeniusMarkingWitness V'.π V'.c (C i) S lab Q al' ph e' → (∃ q : Qm, ∀ σ, V'.nu (al' σ) = q * V.nu (al σ) * q⁻¹) → f (V.π e) = f' (V'.π e')

def Sim (V : FramedCuspidalLevel C n Qm G) (V' : FramedCuspidalLevel C n Qm G') (H : Subgroup G) (H' : Subgroup G') (g : G) (g' : G') : Prop :=
  ∀ f f', IsTracePair V V' H H' f f' → f g = f' g'

def twoFrameTowerFamily (C : Cv l) {n₀ : ℕ} (lab : Fin n₀ → B.HPlace C.k C.L) (g m : ℕ) (nu : Bool → towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) →* Qm) :
    FrattiniFrame.Fam :=
  { I := Bool, k := C.k, L := fun _ => C.L, A := fun _ => C.A, p := ringChar C.k, g := g, l := l, n := n₀, m := m, b := 0,
    Q := Qm, S := fun _ => lab, nu := nu, ze := fun _ => 1 }

def CarriesFramedWitness {n₀ r : ℕ} (V : FramedCuspidalLevel C (n₀ + r) Qm G) (i : I) (lab : Fin n₀ → B.HPlace (C i).k (C i).L) {g₀ m : ℕ} {nu : Bool → towerGaloisGroup₂ (C i).k (C i).L (C i).A l (Set.range lab) →* Qm}
    (o : FrattiniFrame.MarkedFamilyMember (twoFrameTowerFamily (C i) lab g₀ m nu)) (Q : ℕ) (g : G) : Prop :=
  ∃ (hs : o.s = r) (al : _) (ph : _) (e : V.E), V.π e = g ∧
    FrobeniusMarkingWitness V.π V.c (C i) (FrattiniFrame.labelledPlaces lab o.P) (Fin.append lab fun a => o.P (Fin.cast hs.symm a)) Q al ph e ∧
    ∀ σ₁ σ, FrattiniFrame.IsRes l σ₁ σ → V.nu (al σ₁) = nu o.i σ
end MultiplicityOne₂
open MultiplicityOne₂

def LevelStep₂ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n : ℕ), 1 ≤ n → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (V : FramedCuspidalLevel C n Qm G), ∃ V₁ : FramedCuspidalLevel C (n + 1) Qm V.E, IsNextLevel V V₁

def LevelLefschetz : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n : ℕ), 1 ≤ n → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (V : FramedCuspidalLevel C n Qm G) (H₁ : Subgroup V.E), H₁.Normal → IsOpen (H₁ : Set V.E) → ∃ H : Subgroup G, H.Normal ∧ IsOpen (H : Set G) ∧
  ∀ f₁ ∈ TT l H₁, ∃ f ∈ TT l H, ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e →
    ∀ (W : B.HPlace (C i).k (C i).L → towerPlace (C i).k (C i).L (C i).A l S) (gx : B.HPlace (C i).k (C i).L → towerGaloisGroup₂ (C i).k (C i).L (C i).A l S),
      (∀ x, x ∉ S → CurveTraceFormula.phFix ph x → CurveTraceFormula.lies (W x) x ∧ CurveTraceFormula.keeps ph (gx x) (W x)) →
      ∑ᶠ x ∈ {x | x ∉ S ∧ CurveTraceFormula.phFix ph x}, f₁ ((al (gx x) : V.E) * e) = (Q : ℤ_[l]) * f (V.π e)

def TowerGame (R : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n₀ r m j : ℕ), 1 ≤ n₀ → ∀ (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [T2Space G'] (V : FramedCuspidalLevel C (n₀ + r) Qm G) (V' : FramedCuspidalLevel C (n₀ + r) Qm G'),
  ∃ (H : Subgroup G) (H' : Subgroup G'), H.Normal ∧ IsOpen (H : Set G) ∧ H'.Normal ∧ IsOpen (H' : Set G') ∧
  ∀ (i : I) (lab : Fin n₀ → B.HPlace (C i).k (C i).L) (g₀ : ℕ) (nu : Bool → towerGaloisGroup₂ (C i).k (C i).L (C i).A l (Set.range lab) →* Qm), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (twoFrameTowerFamily (C i) lab g₀ m nu) → ∀ (o o' : FrattiniFrame.MarkedFamilyMember (twoFrameTowerFamily (C i) lab g₀ m nu)) (Q : ℕ) (g : G) (g' : G'), CarriesFramedWitness V i lab o Q g → CarriesFramedWitness V' i lab o' Q g' →
    Sim V V' H H' g g' → GradedDefinability.Lev (FrattiniFrame.Ext _) (fun a b => LabelledGroupData.Same (FrattiniFrame.objectDatum _ j a) (FrattiniFrame.objectDatum _ j b)) R o o'

def TowerGameStep : Prop := PadicFunctionSubalgebraStatement → CharacterIndependence₂ → LevelStep₂ → LevelLefschetz → TowerGame 0 → ∀ R, TowerGame R → TowerGame (R + 1)

def FrameSeparation : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (Qm : Type) [Group Qm] (n g m : ℕ), 1 ≤ n → ∀ (lab : Fin n → B.HPlace C.k C.L) (nu : Bool → towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) →* Qm), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (twoFrameTowerFamily C lab g m nu) →
  ∀ o o' : FrattiniFrame.MarkedFamilyMember (twoFrameTowerFamily C lab g m nu), o.s = 0 → o'.s = 0 →
    (∀ R, GradedDefinability.Lev (FrattiniFrame.Ext _) (fun a b => LabelledGroupData.Same (FrattiniFrame.objectDatum _ (m + R) a) (FrattiniFrame.objectDatum _ (m + R) b)) R o o') →
  ∃ (Th : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)) (th : C.L ≃+* C.L) (si : C.k ≃+* C.k),
    (∀ y, Th (algebraMap _ _ y) = algebraMap _ _ (th y)) ∧ (∀ c, th (algebraMap _ _ c) = algebraMap _ _ (si c)) ∧
    (∀ i x, th x ∈ (lab i).1 ↔ x ∈ (lab i).1) ∧ ∃ q : Qm, ∀ σ σ', twIsConj Th σ σ' → nu o'.i σ' = q * nu o.i σ * q⁻¹

def FrattiniRigidity : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (B.HPlace C.k C.L)), S.Nonempty → twHypS S → ∀ (Q : ℕ) (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twFrob Q ph →
  ∀ (a : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (a₀ : C.L ≃ₐ[C.k] C.L), (∀ y, a (algebraMap _ _ y) = algebraMap _ _ (a₀ y)) →
    (∀ V ∈ S, ∀ x, a₀ x ∈ V.1 ↔ x ∈ V.1) → (∀ σ σ', twIsConj a σ σ' → σ⁻¹ * σ' ∈ FrattiniFrame.frattiniSeries₂ _ l 3) → a₀ = 1

def MultiplicityOneOfParts : Prop := PadicFunctionSubalgebraStatement → CompactGroupSpanStatement → LimitOfMatches → (∀ R, TowerGame R) → FrameSeparation → FrattiniRigidity → MultiplicityOneOuterAction

end G
end PadicSections
