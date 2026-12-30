import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.BasePointForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Main


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_bound_atEveryPrime (h : InAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {x : z.G.CC} {Q : Type} (v : Q → X.F)
    (xq : Q → z'.G.CC) (q0 : Q) (y : Fin (M'.d + 1) → z'.G.CC) (W : Subgroup X.F)
    [Finite (W ⧸ M'.V.subgroupOf W)]
    (hall : ∀ XX, z'.Reps XX → ∀ x' ∈ XX, s.Par x' x → z'.m x' = 1 ∧ ∃ q, Eqv z'.β (xq q) x')
    (hpar : ∀ x'', z'.Cl x'' → z'.HasBlockPointAt x'' y → s.Par x'' x)
    (hW : ∀ q, z'.HasBlockPointAt (xq q) y → (v q0)⁻¹ * v q ∈ W) (hinj : ∀ q q', (v q)⁻¹ * v q' ∈ M'.V → q = q')
    (XX : Finset z'.G.CC) (hX : z'.Reps XX) : wAtAtEveryPrime z' XX y ≤ M'.V.relIndex W := by
  classical
  have hS : ∀ x' ∈ XX.filter (fun x' => z'.HasBlockPointAt x' y), z'.m x' = 1 ∧ ∃ q, Eqv z'.β (xq q) x' := fun x' hx' =>
    hall XX hX x' (Finset.mem_filter.mp hx').1 (hpar x' (hX.1 x' (Finset.mem_filter.mp hx').1)
      (Finset.mem_filter.mp hx').2)
  have hw : wAtAtEveryPrime z' XX y = (XX.filter (fun x' => z'.HasBlockPointAt x' y)).card := by
    rw [wAtAtEveryPrime, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun x' hx' => (hS x' hx').1
  rw [hw]
  have : Nonempty Q := ⟨q0⟩
  choose! qf hqf using fun x' hx' => (hS x' hx').2
  have hmem : ∀ x' ∈ XX.filter (fun x' => z'.HasBlockPointAt x' y), (v q0)⁻¹ * v (qf x') ∈ W := fun x' hx' =>
    hW _ (CuspMultiplicityOne.at_eqv_atEveryPrime h z' (hqf x' hx') (Finset.mem_filter.mp hx').2)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun c : {x' // x' ∈ XX.filter (fun x' => z'.HasBlockPointAt x' y)} =>
    (QuotientGroup.mk (⟨_, hmem c.1 c.2⟩ : W) : W ⧸ M'.V.subgroupOf W)) fun c c' e => ?_
  have e1 := QuotientGroup.eq.mp e
  rw [Subgroup.mem_subgroupOf] at e1
  have e2 : (v (qf c.1))⁻¹ * v (qf c'.1) ∈ M'.V := by
    convert e1 using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have e3 := hinj _ _ e2
  have hc := hqf c.1 c.2
  have hc' := hqf c'.1 c'.2
  rw [← e3] at hc'
  exact Subtype.ext (hX.2.1 _ (Finset.mem_filter.mp c.2).1 _ (Finset.mem_filter.mp c'.2).1
    (eqv_beta_trans₂_atEveryPrime z' (eqv_beta_symm₂_atEveryPrime z' hc) hc'))

theorem fs_eta_atEveryPrime (h : InAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {x : z.G.CC} {Q : Type}
    (xq : Q → z'.G.CC) (q0 : Q) (y : Fin (M'.d + 1) → z'.G.CC)
    (hall : ∀ XX, z'.Reps XX → ∀ x' ∈ XX, s.Par x' x → z'.m x' = 1 ∧ ∃ q, Eqv z'.β (xq q) x')
    (hpar : ∀ x'', z'.Cl x'' → z'.HasBlockPointAt x'' y → s.Par x'' x)
    (heta : ∀ q, z'.HasBlockPointAt (xq q) y → z'.eta (xq q) = z'.eta (xq q0)) :
    ∀ x'', z'.Cl x'' → z'.HasBlockPointAt x'' y → z'.eta x'' = z'.eta (xq q0) := by
  intro x'' hc ha
  obtain ⟨XX, hX⟩ := (h.w.cl X M' z').2.2.2.1
  obtain ⟨x', hx', he⟩ := hX.2.2 x'' hc
  have ha' := CuspMultiplicityOne.at_eqv_atEveryPrime h z' he ha
  obtain ⟨-, q, hq⟩ := hall XX hX x' hx' (hpar x' (hX.1 x' hx') ha')
  have e1 := (((h.w.cl X M' z').2.2.2.2.2.2.1 x').2.2.2.1 x'' he).2
  have e2 := (((h.w.cl X M' z').2.2.2.2.2.2.1 (xq q)).2.2.2.1 x' hq).2
  rw [e1, e2, heta q (CuspMultiplicityOne.at_eqv_atEveryPrime h z' hq ha')]

end

end AbsoluteGrothendieck.W83.FirstPointClasses
