import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main

noncomputable section

namespace PadicSections
namespace G

def FiniteKummerKernelBasis : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t) →
    ∃ (m : ℕ) (xs : Finset D.Om), (∀ x ∈ xs, x ∈ D.Omm m ∧ x ≠ 0) ∧
      ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup, (∀ x ∈ xs, HE.InKummerKernel p l D m x g) →
      ∀ (n m' : ℕ), m ≤ m' → ∀ y ∈ D.Omm m', y ≠ 0 → ∀ γ ∈ (D.Km m').fixingSubgroup,
        HE.InKummerKernel p l D m' y ((g ^ n)⁻¹ * γ * g ^ n * γ⁻¹)

def KummerCharactersOfElement : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ x ∈ D.Omm m, x ≠ 0 → ∃ Xi : ℕ → HE.GK K → HE.Cl K,
      (∀ c, ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup, Xi c g ^ (l ^ c) = 1) ∧
      (∀ c, ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        ∀ h ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup, Xi c (g * h) = Xi c g * Xi c h) ∧
      (∀ c, ∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧
        ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup, g ∈ N → Xi c g = 1) ∧
      (∀ c, ∀ s ∈ (D.Km m).fixingSubgroup, ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        Xi c (s * g * s⁻¹) = s (Xi c g)) ∧
      ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
        (HE.InKummerKernel p l D m x g ↔ ∀ c, 1 ≤ c → Xi c g = 1)

def CommutatorOffKummerKernel : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ (m m' : ℕ), m ≤ m' → ∀ h ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
    ∀ w ∈ D.Omm m', w ≠ 0 → ∀ ζ : D.Om, IsPrimitiveRoot ζ l → h • w = ζ * w →
      ∃ γ ∈ (D.Km m').fixingSubgroup, ¬ HE.InKummerKernel p l D m' w (h⁻¹ * γ * h * γ⁻¹)

def HilbertNinetyPrimeOrder : Prop :=
  ∀ (Om : Type) [Field Om] (S : Subfield Om) (σ : Om →+* Om) (l : ℕ), l.Prime →
    (∀ x ∈ S, σ x ∈ S) → (∀ x ∈ S, σ^[l] x = x) → (∃ x ∈ S, σ x ≠ x) →
    ∀ ζ ∈ S, IsPrimitiveRoot ζ l → σ ζ = ζ → ∃ w ∈ S, w ≠ 0 ∧ σ w = ζ * w

def ProPrimePowerActsWithPrimeOrder : Prop :=
  ∀ (l : ℕ) (K : Type) [Field K] (D : HE.Datum K), HE.OmAx l D → ∀ g : HE.GK K, HE.IsProLElement l g →
    ∀ m, ∀ y ∈ D.Omm m, g • y ≠ y → ∃ a : ℕ, (∃ y ∈ D.Omm m, (g ^ l ^ a) • y ≠ y) ∧
      ∀ y ∈ D.Omm m, (g ^ l ^ a) ^ l • y = y

def ExistsFixedPrimitiveRoot : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l → ∀ (K : Type) [Field K] (D : HE.Datum K), HE.OmAx l D →
    ∀ io, HE.IsEquivariantConstantEmbedding p D io →
    ∃ (m : ℕ) (ζ : D.Om), ζ ∈ D.Omm m ∧ IsPrimitiveRoot ζ l ∧
      ∀ g : HE.GK K, (∀ x ∈ HE.kSet (K := K) p, g x = x) → g • ζ = ζ

theorem pow_fixes_kSet {K : Type} [Field K] (p : ℕ) (g : HE.GK K)
    (hg : ∀ x ∈ HE.kSet (K := K) p, g x = x) (n : ℕ) : ∀ x ∈ HE.kSet (K := K) p, (g ^ n) x = x := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply, hg x hx, ih x hx]

theorem degenerateOfKummerVanishing_of_hilbertNinety (hA : FiniteKummerKernelBasis) (hB : KummerCharactersOfElement) (hC : CommutatorOffKummerKernel)
    (hD : HilbertNinetyPrimeOrder) (hE : ProPrimePowerActsWithPrimeOrder) (hF : ExistsFixedPrimitiveRoot) : DegenerateOfKummerVanishing := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hP0
  obtain ⟨m, xs, hxs, hker⟩ := hA p l hp hl hpl ka K hK D hR io ch hKo hP0
  have hOm : HE.OmAx l D := hR.2.1
  obtain ⟨m₁, ζ, hζm, hζ, hζfix⟩ := hF p l hp hl hpl K D hOm io hKo.1
  refine ⟨m, xs, hxs, fun x hx =>
    hB p l hp hl hpl ka K hK D hR io ch hKo m x (hxs x hx).1 (hxs x hx).2, ?_⟩
  intro g hg hgl hgx y
  by_contra hy
  obtain ⟨m₂, hym₂⟩ := hOm.2.2.1 y
  have hmono : Monotone D.Omm := hOm.2.1
  have hy' : y ∈ D.Omm (max m (max m₁ m₂)) := hmono (by omega) hym₂
  have hζ' : ζ ∈ D.Omm (max m (max m₁ m₂)) := hmono (by omega) hζm
  obtain ⟨a, ⟨y₀, hy₀, hmove⟩, hord⟩ := hE l K D hOm g hgl _ y hy' hy
  have hgk : ∀ x ∈ HE.kSet (K := K) p, g x = x := hg.2
  have hhk := pow_fixes_kSet p g hgk (l ^ a)
  have hhbar : g ^ l ^ a ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
    ⟨Subgroup.pow_mem _ hg.1 _, hhk⟩
  let σ : D.Om →+* D.Om := MulSemiringAction.toRingHom (HE.GK K) D.Om (g ^ l ^ a)
  have hσ : (⇑σ) = fun x => (g ^ l ^ a) • x := rfl
  have hS : ∀ x ∈ D.Omm (max m (max m₁ m₂)), σ x ∈ D.Omm (max m (max m₁ m₂)) :=
    fun x hx => hOm.2.2.2.1 _ (g ^ l ^ a) x hx
  have hit : ∀ x ∈ D.Omm (max m (max m₁ m₂)), σ^[l] x = x := by
    intro x hx
    rw [hσ, smul_iterate]
    exact hord x hx
  obtain ⟨w, hwS, hw0, hw⟩ := hD D.Om (D.Omm (max m (max m₁ m₂))) σ l hl hS hit
    ⟨y₀, hy₀, hmove⟩ ζ hζ' hζ (hζfix _ hhk)
  obtain ⟨γ, hγ, hnot⟩ := hC p l hp hl hpl ka K hK D hR io ch hKo m _ (by omega) _ hhbar
    w hwS hw0 ζ hζ hw
  exact hnot (hker g hg hgx (l ^ a) _ (by omega) w hwS hw0 γ hγ)

end G
end PadicSections
