import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.FieldMaps

noncomputable section

namespace PadicSections
namespace G

def ChebotarevWeilReciprocityCore : Prop :=
  WeakChebotarevFunctionField →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    ∀ N : Subgroup (HE.RatFuncZModGaloisGroup p), IsOpenNormalSubgroup N → ∀ E : Set (ValuationSubring (RatFunc (ZMod p))),
      E.Finite → (∀ q : HE.ActivePlaces p l D e1 t m, HE.DecompositionGroupsClosure p (HE.psiOf p l D e1 t m q) ≤ N →
        HE.psiOf p l D e1 t m q ∈ E) →
      ∀ q₀ q₁ : HE.ActivePlaces p l D e1 t m, ¬ HE.CSameK p D e1 q₀.1.2.2 q₁.1.2.2 →
      ∃ (P Q : Polynomial D.Om) (m' : ℕ), m ≤ m' ∧
        (∀ n, P.coeff n ∈ HE.algebraicConstants p D ∧ Q.coeff n ∈ HE.algebraicConstants p D) ∧
        P.eval t ≠ 0 ∧ Q.eval t ≠ 0 ∧ P.eval t / Q.eval t ∈ D.Omm m' ∧
        (∀ q : HE.ActivePlaces p l D e1 t m, ∃ c, HE.CValAt p D e1 q.1.2.2 P Q c) ∧
        ∀ c₀ c₁, HE.CValAt p D e1 q₀.1.2.2 P Q c₀ → HE.CValAt p D e1 q₁.1.2.2 P Q c₁ →
          ¬ HE.COneLPart l c₀ c₁

theorem blockM_of (hA : ChebotarevWeilReciprocityCore) : BlockM := by
  intro hCh p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg N hN
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hE : ∀ q : HE.ActivePlaces p l D e1 t m, HE.DecompositionGroupsClosure p (HE.psiOf p l D e1 t m q) ≤ N →
      HE.psiOf p l D e1 t m q ∈ {w | w ∈ Set.range (HE.psiOf p l D e1 t m) ∧ HE.DecompositionGroupsClosure p w ≤ N} :=
    fun q hq => ⟨⟨q, rfl⟩, hq⟩
  have hD : ∃ q₀ q₁ : HE.ActivePlaces p l D e1 t m, ¬ HE.CSameK p D e1 q₀.1.2.2 q₁.1.2.2 := by
    by_contra hno
    push_neg at hno
    apply hDeg
    intro s ta W s' ta' W' h1 h2 h3 h4
    exact hno ⟨(s, ta, W), h1, h2⟩ ⟨(s', ta', W'), h3, h4⟩
  obtain ⟨q₀, q₁, hne⟩ := hD
  obtain ⟨P, Q, m', hm, hco, hP, hQ, hOm, hval, hsep⟩ :=
    hA hCh p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo N hN _ hfin hE q₀ q₁ hne
  obtain ⟨-, -, -, hH3, hHz, -⟩ := hHo
  have hKa := hHz m' hm P Q hco hP hQ hOm (fun s ta W h1 h2 => hval ⟨(s, ta, W), h1, h2⟩)
  obtain ⟨c₀, hc₀⟩ := hval q₀
  obtain ⟨c₁, hc₁⟩ := hval q₁
  exact hsep c₀ c₁ hc₀ hc₁ (hH3 _ _ _ _ _ _ q₀.2.1 q₀.2.2 q₁.2.1 q₁.2.2 m' hm P Q hco hP hQ hOm
    hKa c₀ c₁ hc₀ hc₁)

end G
end PadicSections

end
