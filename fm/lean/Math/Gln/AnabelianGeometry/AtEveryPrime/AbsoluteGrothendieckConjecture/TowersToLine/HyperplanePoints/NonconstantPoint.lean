import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.NonconstantPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pt_cntAlg_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)] (hc : OrbitCountBound (Qb p) (T.M M.V))
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) (L : Subfield z.G.CC)
    (hL : ∀ c : Qb p, z.G.io (algebraMap (Qb p) ℂ_[p] c) ∈ L) (hθ : ∀ j, z.G.θ j ∈ L) :
    ∀ a ∈ T.M M.V, isAlgebraicOverSubfield L (io a) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, characterDifferential_mem_atEveryPrime hg ho T hV (hw l) (h l)⟩
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M M.V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g0)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g0)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g0))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · refine (hne (funext fun l => ?_)).elim
      have : g0 l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      have h1 : g0 l = 0 := by simpa using this
      have h2 := congrArg (fun y : T.M M.V => (y : T.KK)) h1
      simpa [g0] using h2
    · exact hpos
  let φ : T.M M.V →ₐ[Qb p] z.G.CC := { io.comp (algebraMap (T.M M.V) T.KK) with commutes' := hio }
  obtain ⟨-, -, halg⟩ := hc z.G.CC (M.d + 1) m g0 z.G.θ f (algebraicIndependent_theta_over_algClosure z.G) hf hm hsp
  have hφ : φ ∈ HyperplanePointSet (Qb p) g0 z.G.θ := h0
  intro a ha
  exact halg φ hφ L hL hθ ⟨a, ha⟩

theorem embedding_coordinate_notMem_constants_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)]
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) : io T.toPre0AtEveryPrime.x ∉ z.G.C' := by
  classical
  intro hx
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  let E : IntermediateField (Qb p) T.KK := (z.G.C'.comap io).toIntermediateField fun s => by
    rw [Subfield.mem_comap, hio]
    exact (z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) T.KK RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr hx
  have hr : ∀ r : RatFunc (Qb p), io (algebraMap (RatFunc (Qb p)) T.KK r) ∈ z.G.C' := fun r =>
    hle (pt_rat r)
  have hmem : ∀ j, io (g j) ∈ z.G.C' := by
    intro j
    refine pt_mem_of_alg _ z.G.C'_alg ?_
    let g0 : T.M M.V := ⟨g j, characterDifferential_mem_atEveryPrime hg ho T hV (hw j) (h j)⟩
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) g0
    let ψ : T.M M.V →+* z.G.CC := io.comp (algebraMap (T.M M.V) T.KK)
    refine ⟨Q.map (ψ.comp (algebraMap (RatFunc (Qb p)) (T.M M.V))), (hQm.map _).ne_zero, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hr _
    · rw [Polynomial.eval_map, show io (g j) = ψ g0 from rfl, ← Polynomial.hom_eval₂, hQ, map_zero]
  have hli := (algebraicIndependent_theta_over_constants z.G (k := z.G.C') fun c => c.2).linearIndependent
  have hz := Fintype.linearIndependent_iff.mp hli (fun j => ⟨io (g j), hmem j⟩) (by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl)
  refine hne (funext fun j => ?_)
  have := congrArg Subtype.val (hz j)
  exact io.injective (by simpa using this)

end

end AbsoluteGrothendieck.TowerFormsPoints.PT
