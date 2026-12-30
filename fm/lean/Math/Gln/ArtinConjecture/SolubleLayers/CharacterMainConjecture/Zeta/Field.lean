import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Types
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Defs

noncomputable section
namespace ArtinSoluble.C.Zeta
open NumberField Z Filter Topology
variable (F : IntermediateField ℚ Qb) [NumberField F]

abbrev grp : Subgroup GQ := F.fixingSubgroup

def emb (g : GQ) : F →+* ℂ := Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap F Qb))

def pl (v : QPlace) : Pl F :=
  have h : (v.ideal.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under _ _
  ⟨v.ideal.under (𝓞 F), h.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h (RingOfIntegers.not_isField F)⟩

structure IsRecip (a : QPlace → Fˣ → GQ) (A : Type) [CommGroup A] [TopologicalSpace A] : Prop where
  loc : ∀ v (l : GQ → A), Z.IsChar (v.D ⊓ grp F) .univ l → ∃ r : Fˣ →* A, SmoothAt (pl F v) r ∧ ∀ x, l (a v x) = r x
  exists_loc : ∀ v (r : Fˣ →* A), SmoothAt (pl F v) r → ∃ l, Z.IsChar (v.D ⊓ grp F) .univ l ∧ ∀ x, l (a v x) = r x
  dense : ∀ v (l : GQ → A), Z.IsChar (v.D ⊓ grp F) .univ l → ∀ g ∈ v.D ⊓ grp F,
    ∃ x, l (a v x) = l g ∧ (g ∈ v.I → ord (pl F v) x = 0)
  glob [IsTotallyComplex F] : ∀ S (χ : GQ → A), IsFinitePlaceSet (grp F) S → Z.IsChar (grp F) S χ →
    ∃ r : Ray (pl F '' S) A, ∀ v x, χ (a v x) = r.loc (pl F v) x
  exists_glob : ∀ S (r : Ray (pl F '' S) A), IsFinitePlaceSet (grp F) S →
    ∃ χ, Z.IsChar (grp F) S χ ∧ ∀ v x, χ (a v x) = r.loc (pl F v) x

structure IsArt (a : QPlace → Fˣ → GQ) : Prop where
  mem : ∀ v x, a v x ∈ v.D ⊓ grp F
  inertia : ∀ v (x : Fˣ), ord (pl F v) x = 0 → a v x ∈ v.I
  frob : ∀ v (x : Fˣ), ord (pl F v) x = 1 → Z.IsFrob (grp F) v (a v x)
  recip : ∀ (A : Type) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A], IsRecip F a A

abbrev ArtinReciprocity.pt (v : QPlace) : WeilDeligneTheory.Pt := ⟨F, inferInstance, pl F v, v.ideal, v.isMaximal, rfl⟩

def art (v : QPlace) (x : Fˣ) : GQ :=
  (Function.invFun (WeilDeligneTheory.weilReciprocityMap (ArtinReciprocity.pt F v)) (Units.map (algebraMap F ((pl F v).adicCompletion F)).toMonoidHom x)).1

variable {p : ℕ} [Fact p.Prime] (B : Base p)

def logs {d : ℕ} (σ : Fin d → GQ) (x : Fˣ) (i : Fin d) : ℂ_[p] := P.padicLogarithm (B.ι (emb F (σ i) x))

variable {B} (t : Typ B)

def residue : ℂ_[p] := B.ι (vol (pl F '' t.conn) / Units.torsionOrder F)

def heckeSeq {d : ℕ} (σ : Fin d → GQ) (φ : F × UnitsAt (pl F '' t.conn) → ℂ) (j : ℕ) : ℂ_[p] :=
  B.ι (hecke _ (emb F ∘ σ) φ j.factorial) / (∏ i, t.Ω (σ i)) ^ j.factorial

def HasCochains : Prop :=
  ∀ n : ℕ, ∃ C : ℕ → ℝ, ∀ (F : IntermediateField ℚ Qb) [NumberField F] (σ : Fin (n + 1) → GQ),
    grp F ≤ t.k → t.IsEnum (grp F) σ →
    ∃ (E : _) (Θ : (F × UnitsAt (pl F '' t.conn) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (u : _) (s : ℤˣ),
      IsCochain (pl F '' t.conn) (pl F '' t.mixed) C ((s : ℤ) * residue F t) (logs F B σ) E ∧
      (∀ φ, IsTest _ ∅ 0 φ → (∀ y, φ (0, y) = 0) →
        (∀ g : UnitsAt (pl F '' t.conn), g.1 ∈ UnitsAt .univ → pull g φ = φ) →
          Tendsto (heckeSeq F t σ φ) atTop (𝓝 (Θ (B.ι ∘ φ)))) ∧
      (∀ N > 0, ∀ φ : _ → ℂ_[p], (∀ y, φ (0, y) = 0) → (∀ g : UnitsAt (pl F '' t.conn), g.1 ∈ UnitsAt .univ → pull g φ = φ) →
        IsTest _ (pl F '' t.mixed) N φ → (N = 1 → Θ φ = E u φ) ∧ ∀ r : ℝ, (∀ z, ‖φ z‖ ≤ r) → ‖Θ φ‖ ≤ C N * r) ∧
      IsUnitBasis ∅ fun i => (u i).1

end ArtinSoluble.C.Zeta
