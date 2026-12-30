import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.RankModuloIdeal
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.ModelComparison
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
noncomputable section
namespace ArtinAllFields.GaloisLifts.Fn
open CategoryTheory
variable {Λ G : Type} [CommRing Λ] [Group G] (I : Ideal Λ) (D : Λ) {N : ℕ}

inductive Tower (M : Rep.{0} Λ G) : ℕ → ∀ V : Rep.{0} Λ G, (V ⟶ V) → Prop
  | thru {m} {V : Rep.{0} Λ G} {φ : V ⟶ V} (a : Fin m → (V ⟶ M)) (b : Fin m → (M ⟶ V)) : (∀ x, ∑ l, (b l).hom ((a l).hom x) = φ.hom x) → Tower M m V φ
  | coker {m} {V V' : Rep.{0} Λ G} {φ φ'} (f : V ⟶ V) (g : V ⟶ V') (r : V.V →ₗ[Λ] V.V) (s : V'.V →ₗ[Λ] V.V) : Tower M m V φ →
    (∀ x, r (f.hom x) = x) → (∀ y, g.hom (s y) = y) → (∀ x, f.hom (r x) + s (g.hom x) = x) → f ≫ φ = φ ≫ f → g ≫ φ' = φ ≫ g → Tower M (m + 1) V' φ'

def Step (m : ℕ) (V V' : Rep.{0} Λ G) : Prop := ∃ φ, Tower V m V' φ ∧ ∀ x, φ.hom x = D • x

inductive Built (M : Rep.{0} Λ G) : ℕ → Rep.{0} Λ G → Prop
  | base (n) : Built M n M
  | step {n m n' V V'} : Built M n V → Step D m V V' → n + m < n' → Built M n' V'

def Near (V V' : Rep.{0} Λ G) : Prop := ∃ α : V.V ≃ₗ[Λ] V'.V, ∀ g x, α (V.ρ g x) - V'.ρ g (α x) ∈ I • (⊤ : Submodule Λ V'.V)

def Raise (n : ℕ) (V₀ V : Rep.{0} Λ G) : Prop := ∃ M, Near I M V₀ ∧ Built D M n V

def leftRep {Y W : Type} [Group Y] [AddCommGroup W] [Module Λ W] (e : G →* Y) (M : Submodule Λ (Y → W))
    (h : ∀ g, ∀ f ∈ M, (fun y => f ((e g)⁻¹ * y)) ∈ M) : Representation Λ G M where
  toFun g := (LinearMap.funLeft Λ W ((e g)⁻¹ * ·)).restrict (h g)
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp))
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp [mul_assoc]))

variable (Λ) in
def cosetRep (H : Subgroup G) : Representation Λ G (G ⧸ H →₀ Λ) where
  toFun g := Finsupp.lmapDomain Λ Λ (g • ·)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_smul]

section
variable {F : Type} [NormedField F] (χ : Fin N → Fˣ →* Λˣ)

def lps : Submodule Λ (GL (Fin N) F → Λ) where
  carrier := {f | IsLocallyConstant f ∧ (∀ g, ∀ n ∈ Loc.unip (Fin N) F, f (g * n) = f g) ∧ ∀ g t, (∏ i, (χ i (t i) : Λ)) * f (g * Loc.diag t) = f g}
  zero_mem' := ⟨.const _, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g n h => congrArg₂ (· + ·) (a.2.1 g n h) (b.2.1 g n h), by simp [mul_add, a.2.2, b.2.2]⟩
  smul_mem' r _ a := ⟨a.1.comp (r * ·), fun g n h => congrArg (r * ·) (a.2.1 g n h), by simp [mul_left_comm _ r, a.2.2]⟩

def smoothPrincipalSeriesRep : Representation Λ (GL (Fin N) F) (lps χ) := leftRep (.id _) _ fun x _ h =>
  ⟨h.1.comp_continuous (continuous_const_mul _), fun g => by simpa [mul_assoc] using h.2.1 (x⁻¹ * g), fun g => by simpa [mul_assoc] using h.2.2 (x⁻¹ * g)⟩

def Chart : Prop := ∃ (U : Subgroup Fˣ) (ϖ : Fˣ) (e : Loc.units F →* Polynomial Λ), Loc.IsDeep Λ U ∧ Loc.IsUniformizer ϖ ∧
  (∀ u k, (e u - 1).coeff k ∈ I) ∧ (∀ u : Loc.units F, u.1 ∈ U → e u = 1) ∧ (∀ i (u : Loc.units F), (χ i u.1 : Λ) = (e u).eval (χ i ϖ : Λ)) ∧
  Top.disc (fun i => (χ i ϖ : Λ)) ∣ D
end

open ArtinAllFields.Cx Ch
variable {p : ℕ} [Fact p.Prime] {K W : Type} [Field K] [NumberField K] [Algebra ℤ_[p] Λ] [AddCommGroup W] [Module Λ W] (X : Side p K) (S Q : Set (Pl K))
  (U : Subgroup (GA K N)) (δ : Fin N → (Af K)ˣ →* Λˣ) (π : Submodule Λ (GA K N → W))

theorem valid : (X.sys (coef S U π) .univ).Valid := X.valid_sys

def coefRep : Representation Λ (GeneralLinearOver K N) (coef S U π) := leftRep X.emb _ fun γ => (valid X S U π).sub_act γ []

abbrev cx : OperatorCalculus.Cx Λ := (valid X S U π).isDifferentialGraded₂.cx

def withPs : Submodule Λ (GA K N → W) := X.principalSeriesAt W Q δ ⊓ ⨅ x : GA K N, π.comap (LinearMap.funLeft Λ W fun a => x * part S a)

structure IsAux (s : ℕ) : Prop where
  ne : I ≠ ⊤
  card : Q.encard ≤ s
  new : Disjoint S Q
  full : ∀ w ∈ Q, ∀ u ∈ cong 1 K N, part {w} u ∈ U
  chart : ∀ w ∈ Q, Chart I D fun i => (δ i).comp (Top.idele w)

def Unram : Prop := ∀ i x, IsSUnit ∅ x → (δ i (part S x) : Λ) - 1 ∈ I

end ArtinAllFields.GaloisLifts.Fn
