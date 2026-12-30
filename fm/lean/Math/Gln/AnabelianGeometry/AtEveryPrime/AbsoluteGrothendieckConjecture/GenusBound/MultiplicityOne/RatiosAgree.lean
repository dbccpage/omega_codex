import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.RatiosAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaloisExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.ActionOnRoots
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main


namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem frm_sc_atEveryPrime (z : PtAtEveryPrime M) (J : Set (Fin (M.d + 1))) (N : ℕ) (l : Fin (M.d + 1)) (y : Fin M.h → z.G.CC) :
    z.G.frm ((z.scale J N).c l) y = z.G.io (algebraMap (Qb p) ℂ_[p] (scaledLatticeFactor p J N l)) * z.G.frm (z.c l) y := by
  simp only [GaussField₂.frm, PtAtEveryPrime.scale, scaledLatticeFactor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · simp
  · simp; ring

theorem mem_of_fixes_fixedField_atEveryPrime (hG : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) {U : Subgroup X.F} (hU : IsOpen (U : Set X.F))
    {m : X.F} (hm : ∀ a ∈ T.M U, T.a m a = a) : m ∈ U := by
  obtain ⟨-, -, h3, -⟩ := hG X A T U hU
  obtain ⟨d', ⟨h1, h2⟩, -⟩ := h3 { LN.lnAAtEveryPrime T hE m with commutes' := fun a => (LN.action_eq_lineAction_atEveryPrime T hE m a).symm.trans (hm a a.2) }
  rw [LN.eq_of_lineAction_eq_atEveryPrime T hE (d := m) (d' := d') fun z => (h2 z).trans (LN.action_eq_lineAction_atEveryPrime T hE d' z)]
  exact h1.2

theorem norm_block_entry_le_of_small_coordinates_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (N : ℕ) {μ C : ℝ} (hf : (s.scale N).Fine μ C) (T : Pre0AtEveryPrime A)
    (g : Fin (M'.d + 1) → T.KK) (io : T.KK →+* z'.G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T z'.G io) {x' : z'.G.CC}
    (hx' : (s.pt N).Cl x')
    (hat : (s.pt N).HasBlockPointAt x' fun l => io (algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g l))
    {l : Fin (M'.d + 1)} (hl : g l ≠ 0) (j k : Fin (M.d + 1)) :
    ‖(s.pt N).E x' (s.ι j) (s.ι k)‖ ≤ ‖io (g (s.ι j) / g l)‖ * (‖z'.c l‖ * max C 0) := by
  obtain ⟨κ, a1, -⟩ := hf.2.2.2.1 x' hx'
  have hb0 := (hf.2.2.2.2.2 x' κ hx' ⟨κ, a1, 0, by simp [PtAtEveryPrime.β, form]⟩).2.2
  obtain ⟨η, la, hb, hla, hE⟩ : ∃ (η : Fin M'.h → z'.G.CC) (la : z'.G.CC), (∀ i, ‖η i‖ ≤ C) ∧
      (∀ l, z'.G.frm ((z'.scale (Set.range s.ι) N).c l) η =
        la * io (algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g l)) ∧
      ‖(s.pt N).E x' (s.ι j) (s.ι k)‖ = ‖z'.G.frm ((z'.scale (Set.range s.ι) N).c (s.ι j)) η‖ := by
    obtain ⟨la, hla⟩ := hat.2 (s.ι k)
    exact ⟨fun i => (s.pt N).eta x' i (s.ι k), la, fun i => hb0 i _, hla, rfl⟩
  have h1 : z'.G.frm (z'.c l) η = la * io (g l) := by
    have h2 := (frm_sc_atEveryPrime z' (Set.range s.ι) N l _).symm.trans (hla l)
    rw [map_mul, hio, mul_left_comm] at h2
    exact mul_left_cancel₀ ((map_ne_zero _).mpr ((map_ne_zero _).mpr (scaledLatticeFactor_ne_zero _ N l))) h2
  have h3 : z'.G.frm ((z'.scale (Set.range s.ι) N).c (s.ι j)) η = io (g (s.ι j) / g l) * z'.G.frm (z'.c l) η := by
    have h4 : io (g l) ≠ 0 := (map_ne_zero _).mpr hl
    rw [hla, h1, scaledLatticeFactor, if_pos ⟨j, rfl⟩, map_one, one_mul, map_div₀]
    field_simp
  rw [hE, h3, norm_mul]
  exact mul_le_mul_of_nonneg_left (frm_le _ _ _ (le_max_right _ _) fun i => (hb i).trans (le_max_left _ _))
    (norm_nonneg _)

theorem embeddings_agree_on_ratios_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hf : M.IsFull) (hz : z.Alg A)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) {io io' : T.KK →+* z.G.CC} (h1 : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h2 : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io') {x : z.G.CC} (hE : ∃ j k, z.E x j k ≠ 0) (a1 : z.HasBlockPointAt x fun j => io (g j))
    (a2 : z.HasBlockPointAt x fun j => io' (g j)) : ∀ a ∈ T.CoverFunctionField M.V, io' a = io a := by
  obtain ⟨j0, k, h0⟩ := hE
  obtain ⟨la, hla⟩ := a1.2 k
  obtain ⟨la', hla'⟩ := a2.2 k
  have b1 : la ≠ 0 := fun e => h0 (by rw [hla, e, zero_mul])
  have b2 : la' ≠ 0 := fun e => h0 (by rw [hla', e, zero_mul])
  have h4 : ∀ a ∈ T.Frm M.V, la' * io' a = la * io a := fun a ha => by
    obtain ⟨b, rfl⟩ := exists_eq_sum_of_mem_forms_atEveryPrime h (algebraicFormsSpan_holds₉_atEveryPrime p h) T z hf hz hg ha
    simp only [map_sum, map_mul, Finset.mul_sum, h1 _, h2 _]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, ← hla', hla, mul_left_comm]
  have h5 : T.CoverFunctionField M.V ≤ (RingHom.eqLocusField io' io).toIntermediateField fun s => (h2 s).trans (h1 s).symm := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change io' (a / b) = io (a / b)
    rw [map_div₀, map_div₀, ← mul_div_mul_left _ _ b2, h4 a ha, h4 b hb, mul_div_mul_left _ _ b1]
  exact fun a ha => h5 ha

end

end AbsoluteGrothendieck.W83.CuspMultiplicityOne
