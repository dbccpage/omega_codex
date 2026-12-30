import Gln.ArtinConjecture.AllFields.Complexes.Statement
noncomputable section
namespace ArtinAllFields.Theory
open ArtinSoluble Iwasawa Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O : Type} [CommRing O] [PComplete p O] (Th : Theory E O)

structure _root_.ArtinAllFields.Fld.Lev.HasStep {F F' : Fld E} (S : F.Lev) (S' : F'.Lev) (ψ : F.G → ZMod p) : Prop where
  step : F.IsStep F' ψ
  set_eq : S.set = S'.set
  mem : ψ ∈ S.homs (ZMod p)
  deep : S.IsDeep
  large : S.Large
  large' : S'.Large

def Levels : Prop :=
  ∀ {F : Fld E} {S T : F.Lev}, S.Large → T.Large → S ≤ T →
  ∀ {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor (n + 1)) R), T.Near x → T.Unr S x →
  ∀ x₀, x₀ = x.pull (S.toTor T _ le_rfl) → S.Near x₀ → Th.Lowers x x₀

def BaseChange : Prop :=
  ∀ {F F' : Fld E} {S : F.Lev} {S' : F'.Lev} {ψ} (h : S.HasStep S' ψ) {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R]
    (x : Pt O (S.Tor (n + 1)) R), Th.IsPointOfSheet x → S.IsTransverse (S.ratios x.centre) ψ →
  ∀ x', x' = x.pull (S'.toTor S _ h.step.le) → S'.IsSeedPt x'.centre →
    Th.IsPointOfSheet x' ∧ ∀ w ∉ S, w.Split F.G F'.G → Th.hecke x' (F'.prime w) = Th.hecke x (F.prime w)

def Artin : Prop :=
  ∀ {F F' : Fld E} {S : F.Lev} {S' : F'.Lev} {ψ} (h : S.HasStep S' ψ) {n : ℕ} {𝔰 : Ideal (S.𝔸 O (n + 1))}
    {𝔰' : Ideal (S'.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} {θ' : S'.BoundedMeasures 𝔰'}, Th.IsKatz θ → Th.IsKatz θ' →
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔰 →
    tors O _ ≤ RingHom.ker y.snd → S.IsTransverse (S.ratios y.fst.centre) ψ →
  ∀ y', y' = y.pull ((S'.toTor S _ h.step.le).prodMap (Cl.map h.step.le h.set_eq.le)) →
    S'.IsSeedPt y'.fst.centre → y'.fst.centre ≤ 𝔰' →
  ∀ (z : R) (η : S.LevelClassGroup →* Rˣ), ∑ i ∈ .range p, z ^ i = 0 → (∀ g, (η (S.toCl g) : R) = z ^ (ψ g).val) →
    Associated (θ'.val S' y') (∏ i ∈ .range p, θ.val S (y.twist ((η ^ i).comp (.snd _ _))))

def _root_.ArtinAllFields.Fld.Lev.InfOrder {F : Fld E} (S T V : F.Lev) : Prop :=
  ∀ w ∈ V, w ∉ T → ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g)

def KatzUnique : Prop :=
  ∀ {F : Fld E} {S T V : F.Lev}, S.Large → T.Large → S ≤ T → T ≤ V → V.IsDeep → S.InfOrder T V →
  ∀ {n : ℕ} {𝔰 : Ideal (S.𝔸 O (n + 1))} {𝔱 : Ideal (T.𝔸 O (n + 1))} {θ₀ : S.BoundedMeasures 𝔰} {θ : T.BoundedMeasures 𝔱}, Th.IsKatz θ₀ → Th.IsKatz θ →
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔱 →
    T.Unr S y.fst → tors O _ ≤ RingHom.ker y.snd →
  ∀ y₀, y₀ = y.pull ((S.toTor T _ le_rfl).prodMap (.id _)) → Th.IsPointOfSheet y₀.fst → y₀.fst.centre ≤ 𝔰 →
    Associated (θ.val V y) (θ₀.val V y₀)

structure BaseChangeTheorems : Prop where
  levels : Th.Levels
  baseChange : Th.BaseChange
  artin : Th.Artin
  katzUnique : Th.KatzUnique

end ArtinAllFields.Theory
