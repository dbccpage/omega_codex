import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.WeightFunctionTransport

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem formOfWeightFunction_transport (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃ A V) (hV' : IsOpen (conjugateSubgroup₃ (e : CrossedProductGroup A) V : Set X.F)) :
    formOfWeightFunction T.toPre0 (conjugateSubgroup₃ (e : CrossedProductGroup A) V) (e3_tr (e : CrossedProductGroup A) w) =
      T.act e (formOfWeightFunction T.toPre0 V w) * Dx (T.act e T.x) := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (formOfWeightFunction_spec hGal hOm T hV hw)).2.2.2.2 e (conjugateSubgroup₃ (e : CrossedProductGroup A) V)
    (e3_tr (e : CrossedProductGroup A) w) Dx hDx (fun v v' hv => e3_tr_cond (e : CrossedProductGroup A) V w v v' hv)
  exact formOfWeightFunction_eq hGal hOm T hV' h.1 h.2

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

variable {T : Pre A} {ac : CrossedProductGroup A →* RingAut T.KK}

theorem exists_cusp_group_containing_stabiliser (O : Place (Qb p) T.KK) :
    ∃ (c : Fin X.n) (t : X.F), ∀ d, T.GaussTowerMapsPlace d O O → d ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, h⟩ := T.cusp O
  refine ⟨c, t, fun d hd => ?_⟩
  have hE : CrossedProductTowers.CrossedProductGroup.inl d ∈ T.E := hd.1
  refine h ⟨_, hE⟩ rfl fun z => ?_
  have := hd.2 z
  rwa [Pre0.a, dif_pos hE] at this

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

variable {T : Pre A} {ac : CrossedProductGroup A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

theorem e3_eq_inl {e : CrossedProductGroup A} (he : e.right = 1) : e = CrossedProductTowers.CrossedProductGroup.inl e.left :=
  CrossedProductTowers.CrossedProductGroup.ext rfl he

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem e3_int (hGal : GaloisTheoryStatement p) (T : Pre0 A) (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨h1, h2, -⟩ := hGal X A T ⊤ isOpen_univ
  have : Algebra.IsIntegral (RatFunc (Qb p)) (T.M ⊤) := Algebra.IsIntegral.of_finite _ _
  exact isIntegral_trans (A := T.M ⊤) z (Algebra.IsIntegral.isIntegral z)

theorem embedding_mem_constants_of_coordinate_mem (hGal : GaloisTheoryStatement p) (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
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
  obtain ⟨q, hqm, hq⟩ := e3_int hGal T z
  have hi : IsIntegral G.C' (io z) := by
    refine ⟨q.map (j.codRestrict G.C' hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one G.C' _
    (IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi))
  rw [← ha]; exact a.2

variable {T : Pre A} {ac : CrossedProductGroup A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end
