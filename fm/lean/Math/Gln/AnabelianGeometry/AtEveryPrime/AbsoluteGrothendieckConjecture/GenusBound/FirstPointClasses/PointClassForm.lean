import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.PointClassForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.RatiosAgree


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_z0_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) {z' : PtAtEveryPrime M'} (J : Set (Fin (M'.d + 1))) (hz : (z'.scale J 0).Alg A)
    {g1 : Fin (M'.d + 1) → T.KK} (hg1 : OmZAtEveryPrime T.toPre0AtEveryPrime (z'.scale J 0) g1) :
    (∀ l, (fun v => form (z'.c l) (M'.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M'.V) ∧ OmZAtEveryPrime T.toPre0AtEveryPrime z' g1 := by
  have e : ∀ l, (fun v => form ((z'.scale J 0).c l) (M'.ab v)) = fun v => form (z'.c l) (M'.ab v) := fun l => by
    funext v
    rw [form_scale₂_atEveryPrime]
    have : scaledLatticeFactor p J 0 l = 1 := by
      unfold scaledLatticeFactor
      split_ifs <;> simp
    rw [this, map_one, one_mul]
  refine ⟨fun l => e l ▸ (algebraicFormsSpan_holds₉_atEveryPrime p h X A M' _ hz).1 l, fun l => ?_⟩
  have := hg1 l
  rw [e l] at this
  exact this

theorem exists_mem_fix_of_class_at_point_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M'} {g : Fin (M'.d + 1) → T.KK} {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} (hd : DatAtEveryPrime T.toPre0AtEveryPrime z g B U) (norms_le_uniformBound : BigAtEveryPrime T.toPre0AtEveryPrime M'.V)
    (hext : ∀ (Ω : Type) [Field Ω] (io io' : T.KK →+* Ω), BigAtEveryPrime T.toPre0AtEveryPrime M'.V → (∀ a ∈ T.CoverFunctionField M'.V, io' a = io a) →
      ∃ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime M'.V, ∀ a, io' a = io (T.a m a))
    {io io' : T.KK →+* z.G.CC} {x' : z.G.CC} {q' : z.G.De → X.F} (c' : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q')
    (hz : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io) (hz' : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io') (hat : z.HasBlockPointAt x' (fun l => io (g l))) :
    ∃ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime M'.V, ∀ a, io' a = io (T.a m a) := by
  obtain ⟨hat', hE, -⟩ := CuspMultiplicityOne.weight_one_coordinates_of_hypotheses_atEveryPrime h X A T M' z g B U io' x' q' hd.2.1 hd.2.2.1 hd.2.2.2.1 c'
  exact hext _ io io' norms_le_uniformBound (CuspMultiplicityOne.embeddings_agree_on_ratios_atEveryPrime h.w T z hd.1 hd.2.1 hd.2.2.1 hz.1 hz'.1 hE hat hat')

theorem eta_eq_of_class_at_point_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M'} {g : Fin (M'.d + 1) → T.KK} {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} (hd : DatAtEveryPrime T.toPre0AtEveryPrime z g B U) (norms_le_uniformBound : BigAtEveryPrime T.toPre0AtEveryPrime M'.V)
    (hext : ∀ (Ω : Type) [Field Ω] (io io' : T.KK →+* Ω), BigAtEveryPrime T.toPre0AtEveryPrime M'.V → (∀ a ∈ T.CoverFunctionField M'.V, io' a = io a) →
      ∃ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime M'.V, ∀ a, io' a = io (T.a m a))
    (hfx : ∀ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime M'.V, ∀ g ∈ T.Frm M'.V, T.a m g = g)
    {io io' : T.KK →+* z.G.CC} {x x' : z.G.CC} {q q' : z.G.De → X.F} (c : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q)
    (c' : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q') (hz : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io) (hz' : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io')
    (hat : z.HasBlockPointAt x' (fun l => io (g l))) : z.eta x' = z.eta x := by
  obtain ⟨m, hm, he⟩ := exists_mem_fix_of_class_at_point_atEveryPrime h T hd norms_le_uniformBound hext c' hz hz' hat
  obtain ⟨-, -, h3⟩ := CuspMultiplicityOne.weight_one_coordinates_of_hypotheses_atEveryPrime h X A T M' z g B U io x q hd.2.1 hd.2.2.1 hd.2.2.2.1 c
  refine h3 io' x' q' c' (fun l => ?_) ?_
  · rw [he, hfx m hm _ ⟨_, (algebraicFormsSpan_holds₉_atEveryPrime p h.w X A M' z hd.2.1).1 l, hd.2.2.1 l⟩]
  · rw [he, hm T.x (norms_le_uniformBound _ ((T.M ⊤).algebraMap_mem RatFunc.X))]

end

end AbsoluteGrothendieck.W83.FirstPointClasses
