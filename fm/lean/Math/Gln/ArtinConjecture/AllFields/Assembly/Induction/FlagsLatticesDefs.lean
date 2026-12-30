import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.Defs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
noncomputable section
open CategoryTheory NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top

structure Chr (K : Type) [Field K] [NumberField K] (N : ℕ) (Λ : Type) where
  S : Finset (Pl K)
  A : ∀ v : Pl K, Subgroup (Fv K v)ˣ
  χ : ∀ v : Pl K, Fin N → (Fv K v)ˣ → Λ

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Λ : Type} [CommRing Λ] (c : Chr K N Λ) (M : Type) [AddCommGroup M] [Module Λ M]

variable {M} in
def hecke (v : Pl K) (i : Fin N) (f : GLa K N → M) (g : GLa K N) : M :=
  ∑ᶠ h ∈ MulAction.orbit (Loc.maxCompact (Fin N) (Fv K v))
    (((Loc.diag (Loc.onSet (Classical.epsilon Loc.IsUniformizer) (Finset.Iic i)))⁻¹ : GL (Fin N) (Fv K v)) :
      GL (Fin N) (Fv K v) ⧸ Loc.maxCompact (Fin N) (Fv K v)), f (g * localToAdelicGL v h.out)

namespace Chr
structure IsBorelAt (h : GLa K N) (t : ∀ v : Pl K, Fin N → (Fv K v)ˣ) : Prop where
  off : ∀ v ∉ c.S, localComponentGL v h ∈ Loc.maxCompact (Fin N) (Fv K v)
  tri : ∀ v ∈ c.S, ∀ i j, j < i → (localComponentGL v h).val i j = 0
  diag : ∀ v ∈ c.S, ∀ i, (localComponentGL v h).val i i = t v i ∧ t v i ∈ c.A v

def ind : Submodule Λ (GLa K N → M) where
  carrier := {f | IsLocallyConstant f ∧ (∀ h t, c.IsBorelAt h t → ∀ g, (∏ v ∈ c.S, ∏ i, c.χ v i (t v i)) • f (g * h) = f g) ∧
    ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ h t, c.IsBorelAt h t ∧ g * h ∈ C}
  zero_mem' := ⟨.const _, by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, C, hC, d⟩ ⟨a', b', C', hC', d'⟩
    refine ⟨a.add a', fun h t H g => by simp only [Pi.add_apply, smul_add, b h t H, b' h t H], _, hC.union hC', fun g hg => ?_⟩
    by_cases e : f g = 0
    · obtain ⟨h, t, H, m⟩ := d' g (by simpa [e] using hg); exact ⟨h, t, H, .inr m⟩
    · obtain ⟨h, t, H, m⟩ := d g e; exact ⟨h, t, H, .inl m⟩
  smul_mem' := by
    rintro r f ⟨a, b, C, hC, d⟩
    exact ⟨a.comp (r • ·), fun h t H g => by rw [Pi.smul_apply, smul_comm, b h t H]; rfl, C, hC,
      fun g hg => d g fun e => hg (by simp [e])⟩

theorem left_mem {f : GLa K N → M} (hf : f ∈ c.ind M) (x : GLa K N) : (fun g => f (x * g)) ∈ c.ind M := by
  obtain ⟨a, b, C, hC, d⟩ := hf
  refine ⟨a.comp_continuous (continuous_const_mul x), fun h t H g => by simpa only [mul_assoc] using b h t H (x * g), _,
    hC.image (continuous_const_mul x⁻¹), fun g hg => ?_⟩
  obtain ⟨h, t, H, m⟩ := d _ hg
  exact ⟨h, t, H, _, m, by simp [mul_assoc]⟩

def rho : Representation Λ (GLq K N) (c.ind M) where
  toFun γ := (LinearMap.funLeft Λ M ((rationalToAdelicGL₅ K N γ)⁻¹ * ·)).restrict fun _ h => c.left_mem M h _
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp))
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp [mul_assoc]))

abbrev rep : Rep.{0} Λ (GLq K N) := Rep.of (c.rho M)

def op (T : MvPolynomial (Pl K × Fin N) Λ) : End (c.rep M) :=
  if h : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then 0 else hecke v i f.1 then h.choose T else 1

def Kills (T : MvPolynomial (Pl K × Fin N) Λ) (k : ℕ) : Prop := (groupHomology.functor Λ (GLq K N) k).map (c.op M T) = 0

structure Absent (θ : Pl K × Fin N → Λ) (k : ℕ) : Prop where
  finite : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Finite (groupHomology (c.rep M) k)
  kills : ∃ T : MvPolynomial (Pl K × Fin N) Λ, (∀ x ∈ T.vars, x.1 ∉ c.S) ∧ MvPolynomial.eval θ T ≠ 0 ∧
    ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], c.Kills M T k
end Chr

def CompactOpen (S : Finset (Pl K)) (A : ∀ v : Pl K, Subgroup (Fv K v)ˣ) : Prop :=
  ∀ v ∈ S, IsCompact (A v : Set (Fv K v)ˣ) ∧ IsOpen (A v : Set (Fv K v)ˣ)

variable (K N Λ) in
abbrev Chars : Type := ∀ v : Pl K, Fin N → (Fv K v)ˣ →* Λ

abbrev Chars.on (χ : Chars K N Λ) (S : Finset (Pl K)) (A : ∀ v : Pl K, Subgroup (Fv K v)ˣ) : Chr K N Λ := ⟨S, A, fun v i => χ v i⟩

def disc (x : Fin N → Λ) : Λ := ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (x i.1 - x i.2)
end ArtinAllFields.Top
