import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ActionCompatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ConjugationAndRatios

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem characterForm_conj_eq_act_mul_deriv_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) (hV' : IsOpen (crossedConjSubgroupAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) V : Set X.F)) :
    characterForm₂AtEveryPrime T.toPre0AtEveryPrime (crossedConjSubgroupAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) V) (e3_tr_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) w) =
      T.act e (characterForm₂AtEveryPrime T.toPre0AtEveryPrime V w) * Dx (T.act e T.x) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (characterForm_spec_atEveryPrime hGal hOm T hV hw)).2.2.2.2 e (crossedConjSubgroupAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) V)
    (e3_tr_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) w) Dx hDx (fun v v' hv => e3_tr_cond_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) V w v v' hv)
  exact characterForm_eq_atEveryPrime hGal hOm T hV' h.1 h.2

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {T : PreAtEveryPrime A} {ac : GroupCrossedProductAtEveryPrime A →* RingAut T.KK}

theorem exists_stabiliser_le_cusp_group_atEveryPrime (O : Place (Qb p) T.KK) :
    ∃ (c : Fin X.n) (t : X.F), ∀ d, T.SendsPlaceTo d O O → d ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, h⟩ := T.cusp O
  refine ⟨c, t, fun d hd => ?_⟩
  have hE : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
  refine h ⟨_, hE⟩ rfl fun z => ?_
  have := hd.2 z
  rwa [Pre0AtEveryPrime.a, dif_pos hE] at this

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {T : PreAtEveryPrime A} {ac : GroupCrossedProductAtEveryPrime A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

theorem e3_eq_inl_atEveryPrime {e : GroupCrossedProductAtEveryPrime A} (he : e.right = 1) : e = CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl e.left :=
  CrossedProductTowers.GroupCrossedProductAtEveryPrime.ext rfl he

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_int_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨h1, h2, -⟩ := hGal X A T ⊤ isOpen_univ
  have : Algebra.IsIntegral (RatFunc (Qb p)) (T.M ⊤) := Algebra.IsIntegral.of_finite _ _
  exact isIntegral_trans (A := T.M ⊤) z (Algebra.IsIntegral.isIntegral z)

theorem embedding_mem_constants_of_coord_mem_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : io T.x ∈ G.C') (z : T.KK) : io z ∈ G.C' := by
  have hC := G.C'_alg
  let j : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hp : ∀ q : Polynomial (Qb p), j (algebraMap _ (RatFunc (Qb p)) q) ∈ G.C' := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      have : j (algebraMap _ (RatFunc (Qb p)) (Polynomial.C a)) = io (algebraMap (Qb p) T.KK a) := by
        rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]; rfl
      rw [this, hio]; exact (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial k a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem ha ?_
      rw [RatFunc.algebraMap_X]; exact hx
  have hj : ∀ r, j r ∈ G.C' := fun r => by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact div_mem (hp _) (hp _)
  obtain ⟨q, hqm, hq⟩ := e3_int_atEveryPrime hGal T z
  have hi : IsIntegral G.C' (io z) := by
    refine ⟨q.map (j.codRestrict G.C' hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one G.C' _
    (IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi))
  rw [← ha]; exact a.2

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end
