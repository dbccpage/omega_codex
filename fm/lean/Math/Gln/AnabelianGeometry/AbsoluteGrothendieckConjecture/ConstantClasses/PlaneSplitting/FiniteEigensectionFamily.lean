import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses

namespace AbsoluteGrothendieck.ConstantClassPlane.Lg
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] {S : W4Base p K G}
  {L : LeafData S} {Y : leafFunctionData S L}

theorem zero_mem_leafClassLattice₂ : (0 : K) ∈ leafClassLattice S := ⟨0, zero_mem (S.lat 0), by simp [W4Base.be]⟩

theorem sub_mem_leafClassLattice₂ {a b : K} (ha : a ∈ leafClassLattice S) (hb : b ∈ leafClassLattice S) : a - b ∈ leafClassLattice S := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  exact ⟨u - v, sub_mem (S := AddSubgroup _) (H := S.lat 0) hu hv,
    by simp [W4Base.be, sub_mul, Finset.sum_sub_distrib]⟩

open Classical in
theorem exists_eigensection_class_decomposition (N : leafBundle S L Y) (XX : Finset K)
    (E : K → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) S.PS) (mx : K → ℕ) (hLC : leafClassDecomposition N XX E mx)
    (yy : K → K) (hyy : ∀ x ∈ XX, yy x - x ∈ leafClassLattice S) {r : ℝ} (hr : r ∈ admissibleNormRadii K p) :
    ∃ (N' : ℕ) (W : Fin N' → Fin N.B.n → S.PS) (cl : Fin N' → K),
      (∀ j, cl j ∈ XX ∧ W j ∈ idempotentBundleSections (N.B.e r) r ∧
        N.B.na (W j) = (MvPowerSeries.C (yy (cl j)) : S.PS) • W j) ∧
      ∀ v ∈ idempotentBundleSections (N.B.e r) r, ∃ f : Fin N' → S.PS, (∀ j, f j ∈ tateAlgebraEqualRadius K S.g r) ∧
        v = ∑ j, f j • W j ∧
        ∀ x ∈ XX, (E x r).mulVec v = ∑ j ∈ Finset.univ.filter (fun j => cl j = x), f j • W j := by
  obtain ⟨-, -, -, hE, -, hsum, h1, -⟩ := hLC
  choose k ws hws hgen using fun x : XX => h1 x x.2 (yy x) (hyy x x.2) r hr
  let e : Fin (Fintype.card (Σ x : XX, Fin (k x))) ≃ (Σ x : XX, Fin (k x)) := (Fintype.equivFin _).symm
  refine ⟨_, fun j => ws (e j).1 (e j).2, fun j => (e j).1, fun j => ⟨(e j).1.2, (hws _ _).1.1, (hws _ _).2⟩,
    fun v hv => ?_⟩
  have himg : ∀ x : XX, (E x r).mulVec v ∈ subbundleSections N (E x r) r := by
    intro x
    obtain ⟨a1, a2, a3, -⟩ := hE r hr x x.2
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · show (∑ j, E x r i j * v j) ∈ tateAlgebraEqualRadius K S.g r
      exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (a1 i j) (hv.1 j)
    · rw [Matrix.mulVec_mulVec, a3]
    · rw [Matrix.mulVec_mulVec, a2]
  choose f hf hfe using fun x : XX => hgen x _ (himg x)
  have hx : ∀ x ∈ XX, (E x r).mulVec v =
      ∑ j ∈ Finset.univ.filter (fun j => ((e j).1 : K) = x), f (e j).1 (e j).2 • ws (e j).1 (e j).2 := by
    intro x hx
    rw [Finset.sum_filter, Equiv.sum_comp e (fun a : Σ x : XX, Fin (k x) =>
      if (a.1 : K) = x then f a.1 a.2 • ws a.1 a.2 else 0), Fintype.sum_sigma, Finset.sum_eq_single ⟨x, hx⟩]
    · simpa using hfe ⟨x, hx⟩
    · intro b _ hb
      exact Finset.sum_eq_zero fun i _ => if_neg fun h => hb (Subtype.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun j => f (e j).1 (e j).2, fun j => hf _ _, ?_, hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := XX) (g := fun j => ((e j).1 : K))
    (fun j _ => (e j).1.2), ← Finset.sum_congr rfl hx, ← Matrix.sum_mulVec, hsum r hr, hv.2]

end
end AbsoluteGrothendieck.ConstantClassPlane.Lg
