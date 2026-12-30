import Gln.GaussianModel.AllRanks.Descent.DilatedCoordinates
import Gln.GaussianModel.AllRanks.Descent.AperiodicStep
import Gln.GaussianModel.AllRanks.ShtukaField.FrameComparison

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology MeasureTheory HaarGroup
open GaussianFoundations.Integers (constants)
open Maass.Line (Problem)

variable {k L : Lin} [Tensor k] [Complete k] [IsRich k] [World L]

omit [Complete k] [IsRich k] in
theorem invariants_rich_of_hasCopies [HasCopies L] {B Λ : Type} (j : SitedFieldEmbedding (constants L).lin k) (T : B → Λ → k.Sub Unit) : (invariants j T).Rich :=
  have := (Integers.rich (L := L) le_rfl).isRich_lin
  have l : j.range ≤ invariants j T := j.range_le.2 fun _ _ => invariants_const j T
  ⟨j.rich_range.packings.mono l, (swaps_invariants j T).mono l le_rfl⟩

theorem exists_over {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] [Divisible G] (C : Curve k G P) [C.IsLine] (f : C.IsFull) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : IsRich Ω) (P' : Type) (_ : MulAction G P') (_ : Points G P') (C' : Curve Ω G P') (e : C.Ext C') (v : C'.Var),
      C'.IsLine ∧ C'.IsFull ∧ IsOver e v := by
  have := noncompact_of_points G P
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  obtain ⟨Ω, _, _, A, _, _, _, _, Φ, l, -, f, -⟩ := Curve.IsLine.exists_functionField C f x
  exact ⟨Ω, _, inferInstance, ‹_›, A, _, _, _, Φ.ext, Φ.var, l, f, Φ.const_eq, fun T m => Φ.frames_eq ▸ ⟨T, m, rfl⟩, Φ.rational⟩

variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasureSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
  [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

def shiftEquiv (a : V ≃ₜ+ V) : Shift V ≃ₜ* Shift V := { shift.symm.trans (a.toHomeomorph.trans shift) with map_mul' := map_add a }

@[simp] theorem shiftEquiv_shift (a : V ≃ₜ+ V) (u) : shiftEquiv a (shift u) = shift (a u) := rfl

@[simps] def relabel (a : V ≃ₜ+ V) (t : ℝ) (p : 0 < t) : (Level.ofEquiv (shiftEquiv a) t p).Quotient V V where
  proj := a
  surjective := a.surjective
  proj_smul {g} y _ := map_add a (shift.symm g) y
  exists_smul e := ⟨1, trivial, by simp, by simpa using e⟩
  free _ e _ := by simpa using e

variable [NoncompactSpace V] [Module ℚ V] [ContinuousConstSMul ℚ V] [Divisible (Shift V)] [HasCopies L] [Motives.HasReadings L] {C : Curve k (Shift V) V} [C.IsLine]

theorem IsModel.exists_frame_over {T B n} {j : SitedFieldEmbedding (constants L).lin k} (h : IsModel C T) (f : C.IsFull)
    (s : ∀ t : {w : ℝ // 0 < w}, SameCounts j T j fun w E => T (t * w) (t.1 • E)) (many : ∀ c > 0, ∃ R, HasMany j T B n R c) (some : HasSlabs B .univ)
    (slabs : ∀ K : Submodule ℚ V, IsCompact (K : Set V) → K ≠ ⊥ → HasSlabs B K) {w : ℝ} (p : 0 < w) : ∃ U ∈ C.frames, U.width = w ∧ U.Over (invariants j T) 0 := by
  have := (invariants_rich_of_hasCopies j T).isRich_lin
  obtain ⟨φ, sc⟩ := h.exists_frobenius s
  obtain ⟨Ω, _, _, _, P, _, _, C', e, v, _, f', above⟩ := exists_over C f
  have (M : {M : Problem (constants L).lin (Shift V) V // Finite M}) : ∃ A b, A 0 = v.markedStep (pushed e (Prod.map id (j ·) '' M.1)) ⊤ (5 / 8) ∧
      IsCoordinate v (e.emb.comp (invariants j T).incl) φ (e.pt 0) A b := by
    obtain ⟨M, _⟩ := M
    have eq : Prod.map id ((invariants j T).incl ·) '' (Prod.map id (j.codRestrict _ (fun _ _ => invariants_const j T) ·) '' M) = Prod.map id (j ·) '' M := by
      simp [Set.image_image, Prod.map]
    obtain ⟨A, z, c⟩ := above.isCoordinate_step sc (M := Prod.map id (j.codRestrict _ (fun _ _ => invariants_const j T) ·) '' M) (w := 5 / 8) (by norm_num)
      (U := fun y => (invariants j T).toLin (stepValue C (Prod.map id (j ·) '' M) (5 / 8) y)) ((Maass.Line.eventually_unmarked (Prod.map id (j ·) '' M)).mono fun y u => by
        rw [eq, SubField.incl_toLin (h.invariants_of_isValue (by norm_num) (isValue_stepValue u))]) 0
    exact ⟨A, _, eq ▸ z, c⟩
  choose A b zero coord using this
  obtain ⟨A', c, -⟩ := exists_areCoordinates coord f' (above.rational 0) (fun _ => above.const _) fun K closed per => by
    obtain ⟨γ, -, M, m, moves⟩ := h.exists_moving above many some
    rw [← zero ⟨M, m⟩] at moves
    have := (isCompact_periods ((coord ⟨M, m⟩).bdl 0).1 fun c => moves fun _ => by rw [v.val_const _ c, v.val_const _ c]).of_isClosed_subset closed (per _)
    by_contra ne
    obtain ⟨γ, i, M, m, moves⟩ := h.exists_moving above many (slabs K this ne)
    exact moves (zero ⟨M, m⟩ ▸ per _ γ i)
  simpa using c.exists_frame_over f f' p

end Grand.Descent
