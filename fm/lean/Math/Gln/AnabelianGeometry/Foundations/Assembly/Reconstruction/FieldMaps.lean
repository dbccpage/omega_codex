import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.Conclusion

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

def abOf (b : ℕ) : ℕ+ := Nat.toPNat' (Nat.log p (Qb l D b))

def DecompositionGroupsClosure (w : ValuationSubring (RatFunc (ZMod p))) : Subgroup (RatFuncZModGaloisGroup p) :=
  Subgroup.closure {c | ∃ W : ValuationSubring (RatFuncZModClosure p),
    W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) = w ∧ CKeeps c W}

def ActivePlaces (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (m : ℕ) : Type :=
  {q : ValuationSubring (Cl K) × GK K × ValuationSubring (RatFuncZModClosure p) //
    IsInertiaSylowGenerator l D m q.1 q.2.1 ∧ CServes p l D e1 t m q.2.1 q.2.2}

def psiOf (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (m : ℕ) (q : ActivePlaces p l D e1 t m) :
    ValuationSubring (RatFunc (ZMod p)) :=
  q.1.2.2.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))

end HE

def BlockC : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∃ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD

def BlockH : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1

def BlockM : Prop :=
  WeakChebotarevFunctionField →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1 → ¬ HE.PlacesMeetInOnePlace p l D e1 t m →
    InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m)

def BlockT : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (hl : l.Prime), p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1 → ¬ HE.PlacesMeetInOnePlace p l D e1 t m →
    InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m) →
    ExistsDegreeCompatibleHom l hl (HE.abOf p l D) MD

def BlockL : Prop :=
  LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement → WeakChebotarevFunctionField →
  ∀ (p l : ℕ) [Fact p.Prime] (hl : l.Prime), p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1 → ¬ HE.PlacesMeetInOnePlace p l D e1 t m →
    InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m) →
    ∀ th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p)), Continuous th → DegreeCompCongrModuli (HE.abOf p l D) MD th → ∀ a, IsDegreeScaledSection MD th a →
      (∀ k : ℕ, a.1 ⟨l ^ k, pow_pos hl.pos k⟩ = 1) → GraphDegreeKummerCompatible p D m MD th

def BlockG : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    ∀ th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p)), Continuous th → GraphDegreeKummerCompatible p D m MD th → HE.GOut p l D io ch t

theorem blockCG_of (hC : BlockC) (hH : BlockH) (hM : BlockM) (hT : BlockT) (hL : BlockL)
    (hG : BlockG) : BlockCG := by
  intro hCh hN hHH h0 p l hp hl hpl ka K _ _ _ _ _ hK' D hR io ch hKo m t htm htk
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e1, MD, hCo⟩ := hC p l hl hpl ka K hK' D hR io ch hKo m t htm htk
  have hHo := hH p l hl hpl ka K hK' D hR io ch hKo m t htm htk e1 MD hCo
  by_cases hd : HE.PlacesMeetInOnePlace p l D e1 t m
  · exact Or.inl (hHo.2.2.2.2.2 hd)
  · right
    have hMo := hM hCh p l hl hpl ka K hK' D hR io ch hKo m t htm htk e1 MD hCo hHo hd
    obtain ⟨th, hc, h6, a, hf, ha⟩ := hT p l hl hpl ka K hK' D hR io ch hKo m t htm htk e1 MD hCo hHo hd hMo
    exact hG p l hl hpl ka K hK' D hR io ch hKo m t htm htk e1 MD hCo th hc
      (hL hN hHH h0 hCh p l hl hpl ka K hK' D hR io ch hKo m t htm htk e1 MD hCo hHo hd hMo th hc h6 a hf ha)

end G
end PadicSections
