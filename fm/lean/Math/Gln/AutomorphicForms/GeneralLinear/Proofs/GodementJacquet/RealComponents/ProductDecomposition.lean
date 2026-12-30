import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealComponentsDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem infinitePart_eq_of_realComponent_eq [IsTotallyReal k] {g h : G k n} (hg : ∀ τ : k →+* ℂ, gr τ g = gr τ h) : glInfiniteComponent g = glInfiniteComponent h := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  change pinf (g.val i j) = pinf (h.val i j)
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have hw : (⟨InfinitePlace.mk w.1.embedding, IsTotallyReal.isReal _⟩ : {w : InfinitePlace k // w.IsReal}) = w :=
      Subtype.ext (InfinitePlace.mk_embedding _)
    have := congrArg (fun u : GL (Fin n) ℝ => u.val i j) (hg w.1.embedding)
    change (pinf (g.val i j)).1 ⟨InfinitePlace.mk w.1.embedding, IsTotallyReal.isReal _⟩ =
      (pinf (h.val i j)).1 ⟨InfinitePlace.mk w.1.embedding, IsTotallyReal.isReal _⟩ at this
    rwa [hw] at this
  · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.mpr w.2)

theorem prod_single {M ι : Type} [Monoid M] (f : ι → M) (i : ι) :
    ∀ l : List ι, l.Nodup → i ∈ l → (∀ j ∈ l, j ≠ i → f j = 1) → (l.map f).prod = f i
  | [], _, hi, _ => absurd hi List.not_mem_nil
  | a :: t, hl, hi, h1 => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    by_cases ha : a = i
    · subst ha
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact h1 j (List.mem_cons_of_mem _ hj) fun e => hl.1 (e ▸ hj)
    · rw [h1 a List.mem_cons_self ha, one_mul]
      exact prod_single f i t hl.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm ha))
        fun j hj => h1 j (List.mem_cons_of_mem _ hj)

theorem main : ConverseTheoremPreliminaries.St_base → RealPlaceAdelicEmbedding → St_dec := by
  intro hb hg k _ _ _ n
  choose e ι hι using fun τ : k →+* ℂ => hg k τ
  refine ⟨e, fun g hv => ?_⟩
  have hj : ∀ τ (x : GL (Fin n) ℝ), infinitePlaceEmbedding _ (e τ) x = emb (ι τ) x := fun τ x => by rw [((hι τ).1 n).1]
  have hgv : ∀ v, gv v (Finset.univ.toList.map fun τ => infinitePlaceEmbedding _ (e τ) (gr τ g)).prod = 1 := by
    intro v
    rw [map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hx
    show gv v (infinitePlaceEmbedding _ (e τ) (gr τ g)) = 1
    rw [hj]
    exact ((hι τ).2.pr.2 n _).2.1 v (by simp)
  have hgr : ∀ τ0, gr τ0 (Finset.univ.toList.map fun τ => infinitePlaceEmbedding _ (e τ) (gr τ g)).prod = gr τ0 g := by
    intro τ0
    rw [map_list_prod, List.map_map]
    refine (prod_single _ τ0 _ (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ _)) ?_).trans ?_
    · intro τ _ hne
      show gr τ0 (infinitePlaceEmbedding _ (e τ) (gr τ g)) = 1
      rw [hj]
      exact ((hι τ).1 n).2 τ0 (Ne.symm hne) _
    · show gr τ0 (infinitePlaceEmbedding _ (e τ0) (gr τ0 g)) = gr τ0 g
      rw [hj]
      exact ((hι τ0).2.pr.2 n _).1
  exact (hb.cmp k n).ext _ _ (infinitePart_eq_of_realComponent_eq fun τ => (hgr τ).symm) fun v => (hv v).trans (hgv v).symm

end GeneralLinearForms.GodementJacquet.RealComponentsDecomposition
