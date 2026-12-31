import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.FixedFieldOfComplex
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UClW
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem archimedeanParameters_dual (I : T.LocInf) (π : Cusp K (Fin n)) (τ) :
    π.dual.parameterAtEmbedding τ = (π.parameterAtEmbedding τ).map fun a => (-a.1, -a.2) := by
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real _ h, embeddingParam_real _ h, ((I K n π).1 _).2.1, res_dual]
  · simp [embeddingParam_complex, ((I K n π).2 w).2.1]
  · simp [embeddingParam_conj_complex, ((I K n π).2 w).2.1]
theorem inf_dual (I : T.LocInf) (π : Cusp K (Fin n)) (τ) : π.dual.inf τ = (π.inf τ).map (-·) := by
  simp only [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, archimedeanParameters_dual I, pz, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]; push_cast; ring
theorem wt_uniq {a b : Fin n → ℤ} (ha : Antitone a) (hb : Antitone b)
    (h : (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB n i)) = Finset.univ.val.map fun i => -((b i : ℂ) + rhoB n i)) :
    a = b := by
  have wt : ∀ a : Fin n → ℤ, (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB n i)) =
      (Finset.univ.val.map fun i : Fin n => (i : ℤ) - a i - (n - 1)).map fun j : ℤ => (j : ℂ) + ((n : ℂ) - 1) / 2 :=
    fun a => by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      simp only [rhoB, Function.comp]; push_cast; ring
  have inj : Function.Injective fun j : ℤ => (j : ℂ) + ((n : ℂ) - 1) / 2 := fun i j h => by simpa using h
  have sm : ∀ {a : Fin n → ℤ}, Antitone a → StrictMono fun i : Fin n => (i : ℤ) - a i - (n - 1) :=
    fun h i j ij => by have := h ij.le; have : (i : ℕ) < j := ij; simp only; omega
  have e := Multiset.map_injective inj (((wt _).symm.trans h).trans (wt _))
  have := ((sm ha).range_inj (sm hb)).1 (Set.ext fun x => by
    simpa using iff_of_eq (congrArg (x ∈ ·) e))
  exact funext fun i => by have := congrFun this i; beta_reduce at this; omega
end UnitaryBaseChange.UClW
namespace UnitaryBaseChange.ClozelConjugateForm
open AutomorphicRepresentationsGL in
theorem wcj : ConjSelfDualWeight := by
  intro E _ _ N Pi a hc hw τ i
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  let c := (IsCMField.complexConj E).toRingEquiv
  have e : ComplexEmbedding.conjugate τ = τ.comp c.toRingHom := by
    ext x; exact (IsCMField.complexEmbedding_complexConj E τ x).symm
  have h1 : Pi.dual.inf (ComplexEmbedding.conjugate τ) = Pi.inf τ := by
    rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, e, ← BaseChangeAndInduction.Ar.embeddingParam_galoisConj I Pi c τ]
    exact congrArg (fun π : Cusp E (Fin N) => pz (π.parameterAtEmbedding (τ.comp c.toRingHom))) (Eq.symm hc)
  have h2 : Pi.inf (ComplexEmbedding.conjugate τ) = (Pi.inf τ).map (-·) := by
    rw [← h1, UClW.inf_dual I, Multiset.map_map]; simp
  have h3 := UClW.wt_uniq (a := a (ComplexEmbedding.conjugate τ)) (b := fun i => -a τ i.rev)
    (hw _).1 (fun i j h => neg_le_neg ((hw τ).1 (Fin.rev_le_rev.2 h))) (by
      rw [← (hw _).2, h2, (hw τ).2]
      refine (Loc.map_rev _ _).trans (Multiset.map_congr rfl fun i _ => ?_)
      simp only [rhoB, Fin.val_rev, Nat.cast_sub (show i.val + 1 ≤ N from i.2)]; push_cast; ring)
  exact congrFun h3 i
end UnitaryBaseChange.ClozelConjugateForm
