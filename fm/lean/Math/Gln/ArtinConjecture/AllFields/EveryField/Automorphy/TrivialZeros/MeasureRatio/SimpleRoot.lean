import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.GenericUnit
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} [Fact (7 ≤ p)]
  {𝔜 : Chain O A}
open NearRatio

theorem mult_one {z : PlainUniversalRingEmpty O D n →ₐ[O] N.Λ} {q : TamePrime D.K} {α} (r : (xQ q z).IsRoot (α - 1)) {m} {z' : PlainUniversalRingEmpty O D m →ₐ[O] N.Λ} (d : xQ q z ∣ xQ q z') (h : RetractionPrimitivity.dsc (RetractionPrimitivity.mx z' (frob q.1)) ≠ 0) :
    (RetractionPrimitivity.mx z (frob q.1)).charpoly.rootMultiplicity α = 1 := by
  have ne := (RetractionPrimitivity.mx z (frob q.1)).charpoly_monic.ne_zero
  refine le_antisymm (not_lt.1 fun l => RetractionPrimitivity.charpoly_derivative_eval_ne_zero_of_dsc h ((RetractionPrimitivity.root_iff z' q).1 (r.dvd d)) ?_) ((Polynomial.rootMultiplicity_pos ne).2 ((RetractionPrimitivity.root_iff z q).1 r))
  obtain ⟨a, b⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot ne).1 l
  obtain ⟨Q, e⟩ := d
  rw [RetractionPrimitivity.xQ_eq_charpoly_comp, RetractionPrimitivity.xQ_eq_charpoly_comp] at e
  simpa [Polynomial.derivative_comp, a.eq_zero, b.eq_zero] using congrArg (·.derivative.eval (α - 1)) e

theorem simple_root {σ : Site k u} {P : Pt S N B} {a : CommonLineData N σ} {τ : Line k S} (via : a.Via P) (o : a.MatchesLineData τ) :
    (((uP O D Empty _).map (P.a.comp (toK O D Empty _))).mat (frob τ.q.1)).charpoly.rootMultiplicity a.α = 1 ∧
    ∀ j y z', Apart (E := N.E) (frob P.v) z' → Linked (E := N.E) 𝔜 S u j y (P.z.comp (toK O D Empty _)) z' → IsUnobstructed₃ (𝔜.pt 0 (2 * D.b + 2 * D.b + 1)) S →
      (((uP O D Empty _).map z').mat (frob τ.q.1)).charpoly.rootMultiplicity a.α = 1 := by
  refine ⟨mult_one ?_ ?_ (RetractionPrimitivity.dsc_frob_ne_zero_of_apart (E := N.E) via o ⟨RetractionPrimitivity.isLocal (E := N.E) P.z, _, Lo.std, le_sup_left.trans P.flag⟩ P.apart), fun j y z' ap l U => ?_⟩
  · rw [xQ_comp_toK]; exact RetractionPrimitivity.root via o
  · rw [xQ_comp_toK]; exact ⟨_, RetractionPrimitivity.xQ_eq_mul_halves τ.q P.z (RetractionPrimitivity.t_zero (E := N.E) P.flag rfl)⟩
  have h := (TrivialZeroProductFormula.conditionSolutionIdeal_le U _).trans l.mem
  refine mult_one (RetractionPrimitivity.root_up (E := N.E) h rfl ?_) dvd_rfl (RetractionPrimitivity.dsc_frob_ne_zero_of_apart (E := N.E) via o ⟨l.loc, _, ⟨isAssociativeExponents_zero, .inl rfl⟩, le_sup_left.trans h⟩ ap)
  rw [l.first, AlgHom.comp_assoc, toK_comp_subSolutionHom (by omega), ← AlgHom.comp_assoc, xQ_comp_toK]
  exact RetractionPrimitivity.root via o

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
