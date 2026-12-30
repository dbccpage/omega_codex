import Gln.ArtinConjecture.AllFields.Assembly.Support.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageDefs
noncomputable section
namespace ArtinAllFields.Top
open ArtinSoluble Ch
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {Z B : Type} [CommRing Z]

def IsNullOnChains {K : Type} [Field K] [NumberField K] (Ψ : Cx.OrdinaryCoefficientSystem N K Z Z) (v : F.Prime → Cx.Pl K) (t : Terms S B) (c : B → Z) (k : ℤ) : Prop :=
  ∃ h : Module.End Z Ψ.Ch, Deg 1 h ∧ ∀ y ∈ DifferentialGrading.X k,
    t.eval (fun b => algebraMap Z (Module.End Z Ψ.Ch) (c b)) (fun w i => Cx.hecke (v w) i Ψ) y = d (h y) + h (d y)

def IsNullAtAlmostAllStages (χ : S.Tor N →* Zˣ) (t : Terms S B) (c : B → Z) (k : ℤ) : Prop :=
  ∀ (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (ψ : Z →+* Λ) (a : ℕ), (Set.range ψ).Finite → (∀ h, ψ (χ h) ^ p ^ a = 1) →
  ∀ δ : Fin N → ∀ m, (Cx.Af (F.StageField m))ˣ →* Λˣ, (∀ m, Cx.IsChar p (S.st m) (δ · m)) →
    (∀ i (x : F.IdeleSequence), ∀ᶠ m in NatHyperfilter, δ i m (x m) = ψ (χ (S.emb i (S.localArtinSymbol x)))) →
    ∀ᶠ m in NatHyperfilter, IsNullOnChains ((F.side m).ord (S.st m) (δ · m) Set.univ Λ) (·.st m) t (fun b => ψ (c b)) k

theorem Terms.map_eval {A A' : Type} [Semiring A] [Semiring A'] (t : Terms S B) (f : A →+* A') {c c' h h'} (hc : ∀ b, f (c b) = c' b)
    (hh : ∀ a ∈ t, ∀ w ∈ a.2, f (h w.1.1 w.2) = h' w.1.1 w.2) : f (t.eval c h) = t.eval c' h' := by
  rw [eval, eval, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun a m => ?_)
  rw [Function.comp_apply, map_mul, hc, map_list_prod, List.map_map]
  exact congrArg (_ * List.prod ·) (List.map_congr_left (hh a m))
end ArtinAllFields.Top
