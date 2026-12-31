import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ExactFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.BlockPoles
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx Sh
variable (p : ℕ) {N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R]

structure Split {U V W : Rep.{0} R (GA K N)} (f : U ⟶ V) (g : V ⟶ W) : Prop where
  left : IsAt (wild p K) U
  mid : IsAt (wild p K) V
  right : IsAt (wild p K) W
  split : ∃ (r : V →ₗ[R] U) (s : W →ₗ[R] V), (∀ u, r (f.hom u) = u) ∧ (∀ w, g.hom (s w) = w) ∧ ∀ v, f.hom (r v) + s (g.hom v) = v

structure IsInd (V : Rep.{0} R (GA K N)) (J : Subgroup (GA K N)) (P : GA K N ⧸ J.comap (part (wild p K)) → Module.End R V) : Prop where
  at_ : IsAt (wild p K) V
  co : IsCompactOpenSubgroupAt (wild p K) J
  eqv : ∀ (g : GA K N) q v, P (g • q) (V.ρ g v) = V.ρ g (P q v)
  sum : ∀ v, ∑ᶠ q, P q v = v
  fg : (LinearMap.range (P (1 : GA K N))).FG

inductive Thick : Rep.{0} R (GA K N) → Prop
  | ind {V J P} : IsInd p V J P → Thick V
  | ext {U V W} (f : U ⟶ V) (g : V ⟶ W) : Split p f g → Thick U → Thick W → Thick V
  | coker {U V W} (f : U ⟶ V) (g : V ⟶ W) : Split p f g → Thick U → Thick V → Thick W
  | retract {U V} (f : U ⟶ V) (g : V ⟶ U) : f ≫ g = 𝟙 _ → Thick V → Thick U

structure IsFiniteTypeUpTo (u : R) (b : ℕ) (π : RepCochainComplex R (GA K N)) : Prop where
  within : Within b π
  mod : ∀ k, IsMod (wild p K) (π.X k)
  slope : ∀ k, ∃ V, Thick p V ∧ ∃ (f : _ ⟶ V) (g α β : _), u • 𝟙 (π.X k) = f ≫ g + α ≫ π.d (k - 1) k + π.d k (k + 1) ≫ β

variable {p} (X : Side p K) {S : Set (Pl K)} (n : ℕ)

def Small (s : List (SubspaceFlagVertex K N)) (f : GA K N → W) : Prop := ∀ v ∈ s, ∀ u, part (wild p K) u = u → (X.emb v.g)⁻¹ * u * X.emb v.g ∈ cong (p ^ n) K N →
  (∀ v' ∈ s, (X.emb v'.g)⁻¹ * u * X.emb v'.g ∈ cong p K N) ∧ ∀ a, f (u * a) = f a

variable {X} in
def IsFar (T : Oper N R X S) : Prop := ∀ A, A = ∅ ∨ A = .univ → ∃ T', NaturallyHomotopic (T.nat (idRel N R S) A) T' ∧
  ∀ V i (x : (functionChainComplex X S (indSub (idRel N R S) V) A).X i) s, ∀ f ∈ coef S (cong p K N) (indSub (idRel N R S) V), Small X n s f →
    IsDifferentialGraded.val _ i x = (sysOf X S (idRel N R S) V A).of s f → ((T'.app V).f i).hom x = 0

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

def Steady (V : Tower N K (TruncatedStageRing Λ)) : Prop := ∀ e (i : StageIndex₂) (φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e), Nonempty (ComplexBaseChangeData φ.toRingHom (V i) (V (e, 0)))

def FarMod {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Num F} {S : F.Lev} (e : ℕ) (T : D.Ops N S (TruncatedStageRing Λ)) : Prop :=
  ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e, IsFar n ((T i).push φ.toRingHom (D.lev S i.2))

end ArtinAllFields.EF.Op.BlockPoles
