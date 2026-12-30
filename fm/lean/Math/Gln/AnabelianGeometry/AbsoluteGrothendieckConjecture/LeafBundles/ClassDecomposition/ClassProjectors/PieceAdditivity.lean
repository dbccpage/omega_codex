import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PiecesPullbackLinear

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem componentsInCoordinates_add (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {m k : ℕ} (eqv : Fin m ≃ Fin k × (Fin S.h → Fin (p ^ j))) {v v' : Fin k → MvPowerSeries (Fin S.g) Cp}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hv' : ∀ i, v' i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    componentsInCoordinates Y j eqv (v + v') = componentsInCoordinates Y j eqv v + componentsInCoordinates Y j eqv v' := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr0
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  funext q
  show isogenyComponents Y j (v (eqv q).1 + v' (eqv q).1) (eqv q).2 =
    isogenyComponents Y j (v (eqv q).1) (eqv q).2 + isogenyComponents Y j (v' (eqv q).1) (eqv q).2
  rw [isogenyComponents_add hW j (fun κ => mem_tateAlgebraEqualRadius_of_radius_le h0 hr0 ((hC _ (hv _)).1 κ)) (hC _ (hv _)).2.2
    (fun κ => mem_tateAlgebraEqualRadius_of_radius_le h0 hr0 ((hC _ (hv' _)).1 κ)) (hC _ (hv' _)).2.2]
  rfl

variable (N : leafBundle S L Y) (j : ℕ) {k : ℕ}
    (eqv : Fin k ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))
    (XP : Finset Cp) (EP : Cp → ℝ → Matrix (Fin k) (Fin k) (MvPowerSeries (Fin S.g) Cp))

theorem projectedPiece_add (hW : W4Norm S) (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {v v' : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hv' : ∀ i, v' i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (r' : ℝ) (x : Cp) :
    projectedPiece N j eqv EP r' x (v + v') =
      projectedPiece N j eqv EP r' x v + projectedPiece N j eqv EP r' x v' := by
  unfold projectedPiece
  rw [componentsInCoordinates_add hW j n hjn hr0 eqv hv hv', Matrix.mulVec_add]
  exact directImageSection_add j _ _

theorem classSumVector_add (hW : W4Norm S) (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {v v' : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hv' : ∀ i, v' i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (μ r' : ℝ) (c : Cp) :
    classSumVector N j eqv XP EP μ r' c (v + v') =
      classSumVector N j eqv XP EP μ r' c v + classSumVector N j eqv XP EP μ r' c v' := by
  unfold classSumVector
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => projectedPiece_add N j eqv EP hW n hjn hr0 hv hv' r' x

theorem classSumVector_sum (hW : W4Norm S) (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {ι : Type*} (s : Finset ι) (v : ι → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hv : ∀ l ∈ s, ∀ i, v l i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (μ r' : ℝ) (c : Cp) :
    classSumVector N j eqv XP EP μ r' c (∑ l ∈ s, v l) =
      ∑ l ∈ s, classSumVector N j eqv XP EP μ r' c (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ∀ i, (0 : Fin N.B.n → MvPowerSeries (Fin S.g) Cp) i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      fun i => (tateAlgebraEqualRadius Cp S.g (Y.rho n)).zero_mem
    have h := classSumVector_add N j eqv XP EP hW n hjn hr0 h0 h0 μ r' c
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | insert a s ha ih =>
    have hs : ∀ i, (∑ l ∈ s, v l) i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun i => by
      rw [Finset.sum_apply]
      exact Subring.sum_mem _ fun l hl => hv l (Finset.mem_insert_of_mem hl) i
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      classSumVector_add N j eqv XP EP hW n hjn hr0 (hv a (Finset.mem_insert_self a s)) hs,
      ih fun l hl => hv l (Finset.mem_insert_of_mem hl)]

theorem splittingIdempotent_mul_e_of_le {g : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {act : H → MvPowerSeries (Fin g) Cp → MvPowerSeries (Fin g) Cp}
    {d : Derivation Cp (MvPowerSeries (Fin g) Cp) (MvPowerSeries (Fin g) Cp)}
    {B : polydiscConnectionBundle p Cp g act d} {X : Finset Cp}
    {E : Cp → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) Cp)} (hB : splittingConclusions B X E)
    {r R : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hR : R ∈ admissibleNormRadii Cp p) (hrR : r ≤ R) {x : Cp} (hx : x ∈ X) :
    E x r * B.e R = E x R := by
  rw [← hB.2.2.2.1 R hR, Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => ?_]
  · exact (hB.2.2.1 R hR r hr hrR x hx).2
  · rw [← (hB.2.2.1 R hR r hr hrR y hy).2, ← mul_assoc, (hB.2.1 r hr x hx).2.2.2.2.1 y hy hyx, zero_mul]

theorem E_mulVec_radius {g : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {act : H → MvPowerSeries (Fin g) Cp → MvPowerSeries (Fin g) Cp}
    {d : Derivation Cp (MvPowerSeries (Fin g) Cp) (MvPowerSeries (Fin g) Cp)}
    {B : polydiscConnectionBundle p Cp g act d} {X : Finset Cp}
    {E : Cp → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) Cp)} (hB : splittingConclusions B X E)
    {r R : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hR : R ∈ admissibleNormRadii Cp p) (hrR : r ≤ R) {x : Cp} (hx : x ∈ X)
    {u : Fin B.n → MvPowerSeries (Fin g) Cp} (hu : u ∈ idempotentBundleSections (B.e R) R) :
    (E x r).mulVec u = (E x R).mulVec u := by
  conv_lhs => rw [← hu.2]
  rw [Matrix.mulVec_mulVec, splittingIdempotent_mul_e_of_le hB hr hR hrR hx]

theorem eq_sum_cols {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    {w : Fin n → R} (hw : M.mulVec w = w) : w = ∑ l, w l • fun i => M i l := by
  conv_lhs => rw [← hw]
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
