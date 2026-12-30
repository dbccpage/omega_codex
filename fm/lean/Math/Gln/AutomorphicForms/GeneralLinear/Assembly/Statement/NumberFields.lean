import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.UnitaryProductLifts
import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

def toWeil : ℂˣ →ₜ* WeilReal where
  toMonoidHom := (Units.map (Quaternion.ofComplex.toRingHom : ℂ →* Quaternion ℝ)).codRestrict WeilReal fun _ => Or.inl ⟨rfl, rfl⟩
  continuous_toFun := (Continuous.units_map _ Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional).subtype_mk _
def expUnit₃ (ζ : ℂ) : ℂˣ := Units.mk0 (exp ζ) (exp_ne_zero ζ)
def ex (z ζ : ℂ) : ℂ := exp (2 * (z.re * ζ.im - z.im * ζ.re) * I)
def inducedClassFunction {G : Type} [Group G] {H : Subgroup G} (f : H → ℂ) (z : G) : ℂ :=
  ∑ᶠ c : G ⧸ H, if h : c.out⁻¹ * z * c.out ∈ H then f ⟨c.out⁻¹ * z * c.out, h⟩ else 0
def HasWeight {Z : Type} [Group Z] [TopologicalSpace Z] {H : Subgroup Z} {d : ℕ} (ι : WeilReal →ₜ* Z) (ρ : Param H d) (a : ℕ) : Prop :=
  ∀ g : Z, ∃ h : Fin d → ℕ, (∀ i, h i ≤ a) ∧ ∀ u : ℂˣ, ∃ x : H, x.val = g * ι (toWeil u) * g⁻¹ ∧
    (‖u.val‖ : ℂ) ^ a * (ρ x).val.trace = ∑ i, u.val ^ h i * conj u.val ^ (a - h i)
def IsIrreducible {G : Type} {d : ℕ} (r : G → GL (Fin d) ℂ) : Prop := ∀ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ x ∈ V, (r g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤
def pol (a : Multiset ℂ) : ℂ[X] := (a.map fun z => X - C z).prod
abbrev GaloisGroup (K : Type) [Field K] : Type := Gal(AlgebraicClosure K/K)

section
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
def HasEig {H : Type} [Group H] [TopologicalSpace H] (Fr : Pl K → H → Prop) (ρ : Param H d) (α : Sys K) : Prop :=
  ∀ᶠ v in cofinite, ∀ u, Fr v u → (ρ u).val.charpoly.roots = α v
def HasPolynomial (r : GaloisGroup K → GL (Fin d) ℂ) (v : Pl K) (P : ℂ[X]) : Prop := ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
  ∀ σ : GaloisGroup K, ((∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ 𝔓) → r σ = 1) ∧
    ((∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → (r σ).val.charpoly = P)
def IsArtin (α : Sys K) (d : ℕ) : Prop := ∃ r : GaloisGroup K →ₜ* GL (Fin d) ℂ, (Set.range r).Finite ∧ ∀ᶠ v in cofinite, HasPolynomial r v (pol (α v))
end

structure Frame4 : Type 1 extends Frame3 where
  tg : IsTopologicalGroup Z
  dense : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (γ : Z →ₜ* G) (C : Set G), IsClosed C →
    (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ → γ θ ∈ C) → ∀ z, γ z ∈ C
  sub : ∀ (E : Type) [Field E] [NumberField E], Subgroup Z
  indexK : ∀ (E : Type) [Field E] [NumberField E], (sub E).index = Module.finrank ℚ E
  Frob : ∀ (E : Type) [Field E] [NumberField E], Pl E → sub E → Prop
  exK : ∀ (E : Type) [Field E] [NumberField E], ∀ᶠ v in cofinite, ∃ u, Frob E v u
  repIff : ∀ (E : Type) [Field E] [NumberField E] α, RepK E α ↔ ∃ (d : ℕ) (ρ : Param (sub E) d), HasEig (Frob E) ρ α
  conj_mem : ∀ (E : Type) [Field E] [NumberField E] g u, g * ι (toWeil u) * g⁻¹ ∈ sub E
  induced : ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (ρ : Param (sub E) d) α, HasEig (Frob E) ρ α → ∃ (e : ℕ) (σ : Param Z e),
    (∀ z, (σ z).val.charpoly.roots.sum = inducedClassFunction (fun u => (ρ u).val.charpoly.roots.sum) z) ∧ ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ →
      ∀ T : Finset (Pl E), (∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 E) ∈ v.asIdeal) → ∀ x : ℂ,
        ((σ θ).val.charpoly.roots.map fun z => 1 - z * x).prod = ∏ v ∈ T, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod
  finite : ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (ρ : Param (sub E) d), (∀ g u (x : sub E), x.val = g * ι (toWeil u) * g⁻¹ → ρ x = 1) → (Set.range ρ).Finite
  artin : ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (ρ : Param (sub E) d) α, HasEig (Frob E) ρ α → (Set.range ρ).Finite → IsArtin α d

section
variable (F : Frame4) (K : Type) [Field K] [NumberField K]
def Frame4.Galois : Prop := ∀ (d : ℕ) (r : Param (GaloisGroup K) d), (Set.range r).Finite →
  ∃ α, F.RepK K α ∧ ∀ᶠ v in cofinite, HasPolynomial (fun σ => Unitary.toUnits (r σ)) v (pol (α v))
def AtInfinity : Prop := ∃ b : F.Z ⧸ F.sub K ≃ (K →+* ℂ), ∀ (d : ℕ) (ρ : Param (F.sub K) d) α L, HasEig (F.Frob K) ρ α → HasIsobaricInfinitesimalCharacter₂ α L →
  ∀ (g : F.Z) (ζ : ℂ) (x : F.sub K), x.val = g⁻¹ * F.ι (toWeil (expUnit₃ ζ)) * g → (ρ x).val.charpoly.roots = (L (b g)).map (ex · ζ)
def OfWeight (a : ℕ) (l : Multiset ℂ) : Prop := ∀ z ∈ l, ∃ h : ℕ, h ≤ a ∧ z = (h : ℂ) - (a : ℂ) / 2
def Weights : Prop := ∀ (α : Sys K) (d a : ℕ), (∃ ρ : Param (F.sub K) d, HasWeight F.ι ρ a ∧ HasEig (F.Frob K) ρ α) ↔
  ∃ Y : RealIsobaricSum K, Y.Unitary ∧ Y.rank = d ∧ (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (α v)) ∧ ∀ τ, ∃ l, Y.HasIsobaricInfinitesimalCharacter τ l ∧ OfWeight a l
def LiftsAtInfinity : Prop := ∀ (s : ℕ) (f : Fin s → Form K), (∀ i, Eigen (f i)) → ∀ (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m) (Y : RealIsobaricSum K),
  (∀ᶠ v in cofinite, LiftAt f r Y v) → ∀ τ (l : Fin s → Multiset ℂ) l', (∀ i, HasInfinitesimalCharacter τ (f i).φ (l i)) → Y.HasIsobaricInfinitesimalCharacter τ l' →
    ∀ (ζ : ℂ) (U : UnitaryGroupProduct fun i => (f i).n), (∀ i, (U i).val.charpoly.roots = (l i).map (ex · ζ)) → (r U).val.charpoly.roots = l'.map (ex · ζ)
def ArtinIrreducible : Prop := ∀ (f : Form K) S a (r : GaloisGroup K →ₜ* GL (Fin f.n) ℂ), Par f S a → (Set.range r).Finite →
  (∀ᶠ v in cofinite, HasPolynomial r v (pol (a v))) → IsIrreducible r
def ArtinEverywhere : Prop := ∀ f : Form K, Eigen f → (∀ τ, HasInfinitesimalCharacter τ f.φ (Multiset.replicate f.n 0)) →
  ∃ r : GaloisGroup K →ₜ* GL (Fin f.n) ℂ, (Set.range r).Finite ∧ ∀ v a, Sat v f.φ a → HasPolynomial r v (pol a)
end

def EndInf : Prop := ∀ (F : Frame4) (K : Type) [Field K] [NumberField K],
  (WeakInduction ℚ K → WeakBaseChange ℚ K → AtInfinity F K ∧ LiftsAtInfinity K ∧ Weights F K ∧ (F.Galois K → ArtinIrreducible K)) ∧
  (AllWeakTransfers → ArtinEverywhere K)

end GeneralLinearForms.LanglandsGroupStatements
