import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFields.GaloisPoints.Defs
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [PComplete p O] [CommRing R] {n : ℕ}

def Pt.ContOver {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] (x : Pt O Γ R) (A : Type) [CommRing A] [Algebra A R] : Prop :=
  ∃ x₀ : Pt O Γ A, IsLocalHom x₀ ∧ ∀ μ, ¬ IsUnit (x μ - algebraMap A R (x₀ μ))

structure Gal.GPt.Above (P : GPt F n R) {S : F.Lev} (x : Pt O (S.Tor (n + 1)) R) : Prop where
  t_mem : ∀ j, ¬ IsUnit (P.t j)
  span : Submodule.span R (Set.range fun g => (P.x g).y) = ⊤
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, P.δ v i g = x.chr (S.emb i (S.loc v.place g))
  tame : ∀ v ∈ S.primes, ¬ Wild v → ∃ k, IsUni false k ∧ ∀ g ∈ Dec v,
    (unipotentConj P.t k (P.x g)).y ∈ tri n R true ∧ ∀ i, (unipotentConj P.t k (P.x g)).y i i = x.chr (S.emb i (S.loc v.place g))
  diag : ∀ g i, ¬ IsUnit (P.χ i g - x.chr (S.glob i (S.toCl g)))

namespace Theory
variable (Th : Theory E O) (S : F.Lev) (n : ℕ)

variable {S n} in
def Matches [IsLocalRing R] (x : Pt O (S.Tor (n + 1)) R) (P : GPt F n R) : Prop :=
  ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → Th.hecke x (F.prime w) = (P.mat φ).charpolyRev

def Carries : Prop :=
  ∀ {R : Type} [CommRing R] [CA.IsCNL R] (x : Pt O (S.Tor (n + 1)) R), Th.IsPointOfSheet x → S.IsChain (S.ratios x.centre) →
  ∀ a : Fin n → S.H, (∀ j, a j ∈ S.U₀ ∧ S.zetaDifferential (S.kummerClass (a j)) ∉ S.ratios x.centre j.castSucc j.succ) →
    ∃ P : GPt F n R, P.Above x ∧ Th.Matches x P ∧ (∀ j, P.t j = (x.chr fun i => if j.succ ≤ i then a j else 1 : Rˣ) - 1) ∧
      ∀ {R' : Type} [CommRing R'] (g : R →+* R') (k : ℕ), S.eis O _ ^ k ≤ RingHom.ker (x.map g) →
        letI := (x.map g).toAlgebra; IsFlagged S (S.𝔸 O (n + 1)) (P.map g)

def Fills : Prop :=
  ∀ (A : Type) [CommRing A] [CA.IsCNL A] {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra A R]
    (x : Pt O (S.Tor (n + 1)) R) (P : GPt F n R), S.IsSeedPt x.centre → S.IsChain (S.ratios x.centre) → x.ContOver A →
    IsFlagged S A P → P.Above x → Th.IsPointOfSheet x ∧ Th.Matches x P

variable {S n} in
def GeneratesXiIdeal {𝔰 : Ideal (S.𝔸 O (n + 1))} (θ : S.BoundedMeasures 𝔰) (T : F.Lev) : Prop :=
  ∀ (A : Type) [CommRing A] [CA.IsCNL A] {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra A R]
    (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (P : GPt F n R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔰 → S.IsChain (S.ratios y.fst.centre) →
    y.ContOver A → tors O _ ≤ RingHom.ker y.snd → IsFlagged S A P → P.Above y.fst →
  ∀ ρ : MatRep F.G (Fin (n + 1)) R, (∀ g, ρ g = (y.snd.chr (T.toCl g) : R) • P.mat g) →
    Ideal.span {θ.val T y} = ρ.selmerDetIdeal A T.set (T.set \ E.P)

def KatzXi (T : F.Lev) : Prop := ∀ {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰}, Th.IsKatz θ → Th.GeneratesXiIdeal θ T

variable {S n} in
def Extends {𝔰 : Ideal (S.𝔸 O (n + 1))} (θ : S.BoundedMeasures 𝔰) : Prop :=
  ∀ T, S.DeepLE T → T.Large → ∀ V, T.DeepLE V → ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R),
  Th.IsPointOfSheet y.fst → T.Unr S y.fst → T.IsRegularPt y.fst.centre →
  ∀ x₀, x₀ = y.fst.pull (S.toTor T _ le_rfl) → Th.IsPointOfSheet x₀ → S.IsRegularPt x₀.centre → x₀.centre ≤ 𝔰 →
    ∃ θ' : T.BoundedMeasures y.fst.centre, Th.IsKatz θ' ∧ Associated (θ'.val V y) (θ.val V (y.pull ((S.toTor T _ le_rfl).prodMap (.id _))))

structure IsGalois : Prop where
  carries : Th.Carries S n
  fills : Th.Fills S n
  katz : ∀ T, S.DeepLE T → S.InfOrder S T → Th.KatzXi S n T

def EisensteinDivisorTheorem : Prop := ∀ {F : Fld E}, F.F1 → ∀ {S : F.Lev}, S.IsDeep → S.Large → ∀ n, Th.IsGalois S n

end Theory
end ArtinAllFields
