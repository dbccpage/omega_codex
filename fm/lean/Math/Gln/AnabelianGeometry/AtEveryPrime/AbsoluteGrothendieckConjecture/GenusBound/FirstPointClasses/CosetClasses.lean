import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.CosetClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.MultiplicityBound


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_all_atEveryPrime (h : InAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ C : ℝ} (hf : s.Fine μ C)
    {x : z.G.CC} (hx : z.m x = 1) {Q : Type} [Fintype Q] (v : Q → X.F) (hvV : ∀ q, v q ∈ M.V)
    (hcos : ∀ w ∈ M.V, ∃ q, (v q)⁻¹ * w ∈ M'.V) (xq : Q → z'.G.CC) (yq : Q → Fin (M'.d + 1) → z'.G.CC)
    (hcq : ∀ q, z'.Cl (xq q)) (hat : ∀ q, z'.HasBlockPointAt (xq q) (yq q))
    (hpar : ∀ q x'', z'.Cl x'' → z'.HasBlockPointAt x'' (yq q) → s.Par x'' x)
    (hdis : ∀ q q', Eqv z'.β (xq q) (xq q') → q = q') (XX : Finset z'.G.CC) (hX : z'.Reps XX) :
    ∀ x' ∈ XX, s.Par x' x → z'.m x' = 1 ∧ ∃ q, Eqv z'.β (xq q) x' := by
  classical
  choose f hfX hfE using fun q => hX.2.2 (xq q) (hcq q)
  have hfpar : ∀ q, s.Par (f q) x := fun q => hpar q (f q) (hX.1 _ (hfX q)) (CuspMultiplicityOne.at_eqv_atEveryPrime h z' (hfE q) (hat q))
  have hinj : Function.Injective f := fun q q' e =>
    hdis q q' (eqv_beta_trans₂_atEveryPrime z' (eqv_beta_symm₂_atEveryPrime z' (hfE q)) (e ▸ hfE q'))
  have himg : Finset.univ.image f ⊆ XX.filter (fun x' => s.Par x' x) := by
    intro y hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨hfX q, hfpar q⟩
  have hcardimg : (Finset.univ.image f).card = Fintype.card Q := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hsum : ∑ x' ∈ XX.filter (fun x' => s.Par x' x), z'.m x' ≤ Fintype.card Q := by
    refine (fs_count_atEveryPrime h.w.cl s hf XX hX hx (Finset.univ.image v) (fun r hr => ?_) (fun w hw => ?_)).trans
      (Finset.card_image_le.trans (by simp))
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hr
      exact hvV q
    · obtain ⟨q, hq⟩ := hcos w hw
      exact ⟨v q, Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩
  have hle1 : ∀ x' ∈ XX.filter (fun x' => s.Par x' x), 1 ≤ z'.m x' := fun x' hx' =>
    hX.1 x' (Finset.mem_filter.mp hx').1
  have hcardS : (XX.filter (fun x' => s.Par x' x)).card ≤ ∑ x' ∈ XX.filter (fun x' => s.Par x' x), z'.m x' := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hle1
  have hSeq : Finset.univ.image f = XX.filter (fun x' => s.Par x' x) :=
    Finset.eq_of_subset_of_card_le himg (by omega)
  have e : ∑ x' ∈ XX.filter (fun x' => s.Par x' x), 1 = ∑ x' ∈ XX.filter (fun x' => s.Par x' x), z'.m x' := by
    rw [← Finset.card_eq_sum_ones]
    have hc : (XX.filter (fun x' => s.Par x' x)).card = Fintype.card Q := hSeq ▸ hcardimg
    omega
  have hm1 := (Finset.sum_eq_sum_iff_of_le hle1).mp e
  intro x' hx' hp
  have hxS : x' ∈ XX.filter (fun x' => s.Par x' x) := Finset.mem_filter.mpr ⟨hx', hp⟩
  refine ⟨(hm1 x' hxS).symm, ?_⟩
  rw [← hSeq] at hxS
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hxS
  exact ⟨q, eqv_beta_symm₂_atEveryPrime z' (hfE q)⟩

end

end AbsoluteGrothendieck.W83.FirstPointClasses
