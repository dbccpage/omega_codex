import Gln.GaussianModel.ArthurParameters.Tower.RegularSheaves
import Gln.GaussianModel.Ramanujan.Averaging.LiftJets
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Defs
import Gln.GaussianModel.Ramanujan.Averaging.ClassOperations
import Gln.GaussianModel.Ramanujan.Sheaf.Class
import Gln.GaussianModel.Ramanujan.Averaging.CornerDescent
import Gln.GaussianModel.Ramanujan.Lifting.LabelColours

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Average Descent Spectator
open RamanujanBound.Lift (under underMap)
open scoped RamanujanBound.Pairing.Corner

variable {k K : Type} [Field k] [Field K] [Algebra k K] {P X : Variety k} [P.Projective] [X.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω]
  [MulAction Γ Ω] (π : P.Covering Γ) (𝒞 : Colours Ω) [𝒞.Invariant Γ] {B : P.Params} (R : Roots B) {r : ℕ} (𝔏 : (base k r).Alg) {ℜ : (base k r).Alg}

structure Lifts (β : B.generic.CMBound) (b : ℕ) (d : P.Point → P.Mod → ℝ) (w : ℝ) (C : LenCat K) where
  a : Fin R.s → K
  inj : a.Injective
  E : Spectator.Sheaf 𝔏 ⥤ P.Sheaf C
  [additive : E.Additive]
  scalar (N) (c : k) (g) : (E.map (c • 𝟙 N)).app g = algebraMap k K c • 𝟙 _
  below (N) : R.Below (E.obj N) a
  generic (N) : (E.obj N).OnGeneric B β
  col (N) : (E.obj N).Colouring π 𝒞
  natural {M N} (f : M ⟶ N) (V : π.Compact) (A) : (col M).e V A ≫ (E.map f).sec V.V = (E.map f).sec V.V ≫ (col N).e V A
  dense (N) : ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, |(col N).cls x V A| ≤ N.size b / w * d x V * 𝒞.mass A
  mono {M N} {f : M ⟶ N} : Sheaf.InjOn (.Iic b) f → ∀ g, Mono ((E.map f).app g)
  exact {L M N} {u : L ⟶ M} {v : M ⟶ N} : Sheaf.LeftExact (.Iic b) u v → ∀ g, Lift.Exact ((E.map u).app g) ((E.map v).app g)
  onto {L M N} {u : L ⟶ M} {v : M ⟶ N} : Sheaf.Short (.Iic b) u v → P.SurjOn .univ (E.map v).el.hom

attribute [instance] Lifts.additive

variable {π 𝒞} (O : π.Operators 𝒞) (f : Map X P)

structure Corner {Z : Set X.Point} {h : X.G} (bound : X.PoleBound Z h) (ε : ℝ) (σ : Z → X.Form)
    (l : Spectator.Sheaf 𝔏 → P.Point → P.Mod → 𝒞 → ℝ) (D : LenCat K) where
  Φ : Spectator.Sheaf 𝔏 ⥤ GrMod (O.toAlg.comap f).deg D
  [additive : Φ.Additive]
  scalar (N) (c : k) (g) : (Φ.map (c • 𝟙 N)).app g = (Φ.obj N).act g g (algebraMap k _ c)
  exact {L M N} {u : L ⟶ M} {v : M ⟶ N} : Sheaf.LeftExact .univ u v → ∀ g, Mono ((Φ.map u).app g) ∧ Lift.Exact ((Φ.map u).app g) ((Φ.map v).app g)
  saturated (N) : X.SaturatedOn .univ (under (Φ.obj N)).el
  split {L M N} {u : L ⟶ M} {v : M ⟶ N} (w : Z) (e : Enlargement D) : Sheaf.Short .univ u v →
    ∃ s ∈ ((under (Φ.obj N)).mod e.F).homDeg ((under (Φ.obj M)).mod e.F) (σ w).deg, ∀ m, GrMod.modMap e.F (underMap (Φ.map v)) (s m) = (σ w).val • m
  inverts (w : X.Point) : f.pt w ∈ π.Z → w ∉ Z → ∃ s : X.Form, s.val ∈ w.ideal ∧ ∀ N, Axes.Inverts s.deg (algebraMap X.A _ s.val) (Φ.obj N)
  poles (N) (e : Enlargement D) : bound.Holds ε ((under (Φ.obj N)).mod e.F)
  cls (N flat inj) (c : Pairing.Coords X) (e : Enlargement D) : (O.colouredBaseOfFlat flat inj c).Near (((c.axes _).of e.R).obj ((Φ.obj N).map e.F)) ∧
    (O.colouredBaseOfFlat flat inj c).cls (((c.axes _).of e.R).obj ((Φ.obj N).map e.F)) = l N

attribute [instance] Corner.additive

variable {𝔏} {𝒜 : X.Alg} {D : LenCat K} {s : ℕ}

structure Glues (N : GrMod ℜ.deg (GrMod 𝒜.deg D)) : Prop where
  scalar (c : k) (j g) : (N.act j j (algebraMap k _ c)).app g = (N.obj j).act g g (algebraMap k _ c)
  out (e : Enlargement D) (j n : ℕ) (g) : Set.BijOn (fun x i => e.F.map ((N.act (j : ℤ) (j + n : ℤ) (coord ℜ i ^ n)).app g) x) .univ
    {y | ∀ i i', e.F.map ((N.act (j + n : ℤ) (j + n + n : ℤ) (coord ℜ i ^ n)).app g) (y i') =
      e.F.map ((N.act (j + n : ℤ) (j + n + n : ℤ) (coord ℜ i' ^ n)).app g) (y i)}

structure IsCube (L : Fin s → X.System (Fin 2)) (S : Finset X.G) (j₀ : ℕ) (M : ℝ) (η : ℕ → ℝ) (ρ : ℕ → ℕ) (T : Fin s → Bool → Finset K)
    (N : Cube s ⥤ GrMod ℜ.deg (GrMod 𝒜.deg D)) : Prop where
  glues (v) : Glues (N.obj v)
  roofs (j : ℤ) : IsRoofCube L (if 0 ≤ j ∧ j ≤ j₀ then S else ∅) M η ρ T
    (N ⋙ GrMod.eval _ _ j ⋙ GrMod.restrictF (𝒜' := X.deg) D (.id _) (algebraMap X.A 𝒜.B) fun _ _ => 𝒜.algebraMap_mem)

open Classical in
variable (𝔏 ℜ) in
def Matches {p : ℕ} [Fact p.Prime] (𝔽 : Fld p) (F : P.Frames p π.I) (nonneg : ∀ j < (0 : ℤ), ℜ.deg j = ⊥) (β : B.generic.CMBound) (b : ℕ)
    (d : P.Point → P.Mod → ℝ) : Prop :=
  ∃ q H, (R.stage q).Polarises H ∧ ∀ ε > 0, ∀ n ≠ (0 : ℕ), ∃ (bound : (R.stage q).PoleBound ((R.toBase q).pt ⁻¹' horizontal B π.I) (n • H))
    (σ : (R.toBase q).pt ⁻¹' horizontal B π.I → (R.stage q).Form), (∀ w, (σ w).val ∉ w.1.ideal) ∧
  ∀ (S : Finset (R.stage q).G) (j₀ l m : ℕ) (s : ℝ), ∃ M, ∀ η : ℕ → ℝ, (∀ i, 0 < η i) → ∃ (ρ : ℕ → ℕ) (n : ℕ),
  ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K}, C.Over 𝔽 → ∀ t : Fin R.s → Fin n → K, (∀ i, (t i).Injective) →
  ∀ (N : BimoduleSheaf 𝔏 ℜ) (w : ℝ), 0 < w → N.size (b + j₀) ≤ s * w → Network N (b + j₀) l m (s * w) →
  ∀ c : Spectator.Sheaf 𝔏 → P.Point → P.Mod → 𝒞 → ℝ, (∀ a : Fin R.s → Fin n, ∃ L : Lifts π 𝒞 R 𝔏 β b d w C, (∀ i, L.a i = t i (a i)) ∧
    ∀ N, ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, (L.col N).cls x V A = c N x V A) →
  ∃ (D : LenCat K) (Φ : Corner 𝔏 O (R.toBase q) bound ε σ (fun N x V A => if x ∈ π.Z ∧ V.Over x then F.limit (c N) x V A else 0) D) (X : _) (T : _),
    IsCube (R.lines q) S j₀ M η ρ T X ∧ Nonempty (X.obj .corner ≅ (N.toRight nonneg).family.map Φ.Φ)

end ArthurParameters.Tower
