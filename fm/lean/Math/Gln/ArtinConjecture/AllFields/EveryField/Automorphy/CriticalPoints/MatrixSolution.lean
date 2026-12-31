import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.Model
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.Characters
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem sym_mul {R : Type} [CommRing R] (s : Fin n → R) {a b c : El n R} (h : c.y = triangularAlgebraMul (s ^ 2) a.y b.y) : sym s c = sym s a * sym s b := by
  simp only [CriticalJets.sym_eq, h, CriticalJets.symLinearMap_mul]

theorem exists_carried {Y} (U : Pins D Y 𝒦) : ∃ U : Pins D Y 𝒦, Carried U := CriticalJets.carried U

theorem model_good (hC : Bounded O C) (B : Bases O A) : ∀ᶠ S in far A, ∃ X : Set _, X.Countable ∧ ∀ z : _ →ₐ[O] C, General (B.P 0 (2 * D.b) 0 S) X z →
    ∀ M : Model S z, (blk D 0).ideal O (uP O D Empty _).toLoc ≤ RingHom.ker z ∧
      EveryFieldAutomorphy.IsParPt D S M.sol ∧ (∀ v, EveryFieldAutomorphy.IsTriQ (M.sol.c v)) ∧ ∀ Y (𝒦 : PField p) (U : Pins D Y 𝒦), Carried U →
      ∃ V₀ : EveryFieldAutomorphy.MatrixFunctionTuple D.toConst 𝒦 (InV D), (∀ u, EveryFieldAutomorphy.IsOrd D.toConst (V₀ u)) ∧ ∀ (v : InV D) s, EveryFieldAutomorphy.side (M.sol.c v) (U.e v s) = V₀ (U.π v) s := by
  have base := B.isBase 0 (2 * D.b)
  obtain ⟨u, nu, sp⟩ := TwistedMatrixFreeness.spans_nakayama base.prime base.spans
  filter_upwards [Lo.eventually_far_un base, (eventually_map.2 (.of_forall Subtype.prop) : ∀ᶠ S in far A, D.IsLevel A.set S)] with S un lev
  have L := un.isLocus (Lo.par_blk (b := 0)) (Lo.blk_core.trans un.core)
  choose! g hg using fun v i k (h : i ≠ k) => L.avoids v h
  let P := uP O D Empty (2 * D.b)
  let Q (v : D.K.Prime) := P.charpoly 0 (frob v)
  refine ⟨insert u ((fun v => (Q v).resultant (Q v).derivative) '' S.primes ∪ .range fun (v, i, k) => P.δ v (g v i k) i - epow O (g v i k).1 1 * P.δ v (g v i k) k),
    (((S.primes.finite_toSet.image _).union (Set.finite_range _)).insert _).countable, fun z gen M => ?_⟩
  have fl := le_sup_right.trans (L.min.1.2.trans gen.le)
  have tri := CriticalJets.isTriQ M fl hC fun v i k h => ⟨g v i k, mt (gen.out _ (.inr (.inr ⟨(v, i, k), rfl⟩))) (hg v i k h)⟩
  refine ⟨fl, CriticalJets.isParPt M (fun e => nu (L.le (gen.out _ (.inl rfl) e))) sp fun v m w => ?_, tri, fun Y 𝒦 U hU => ?_⟩
  · have := base.prime
    have s := base.sep v ((lev.mem _ (S.mem_primes.1 m)).resolve_left w)
    rw [← show (Q v).map (TwistedMatrixFreeness.toFrac (B.pt 0 _)) = (atP _).charpoly 0 (frob v) from TwistedMatrixFreeness.map_charpoly ..] at s
    have mo : (Q v).Monic := Matrix.charpoly_monic _
    exact (TwistedMatrixFreeness.sep_iff mo _).2 fun e => (TwistedMatrixFreeness.sep_iff mo _).1 s (TwistedMatrixFreeness.toFrac_eq_zero.2 (L.le (gen.out _ (.inr (.inl ⟨v, m, rfl⟩)) e)))
  refine ⟨fun v s => EveryFieldAutomorphy.side (M.sol.c v) (U.e v s), fun v => (U.pin v).isOrd (tri v) fun g m i => ?_, fun v s => ?_⟩
  · have w (g) := CriticalJets.sol_wt M fl hC v g i _ (CriticalJets.blk_wt v i)
    unfold EveryFieldAutomorphy.side
    split_ifs at w ⊢
    · exact w g m
    · exact (w g⁻¹ (inv_mem m)).trans (by rw [← CriticalJets.toQ_zpow, Subgroup.coe_inv, map_inv, inv_zpow', neg_neg, CriticalJets.toQ_zpow])
  · have := CriticalJets.side_link M v (U.e v s)
    rw [← (hU v).1] at this
    exact this _ ((hU v).2 s)

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
