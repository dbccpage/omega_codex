import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Generation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem mulVec_eq_sum_smul_col {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) Cp))
    (w : Fin n → MvPowerSeries (Fin g) Cp) : M.mulVec w = ∑ m, w m • (fun i => M i m) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem gen_of_K (N : leafBundle S L Y) (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S) {r R Rb : ℝ}
    (hrad : r ∈ admissibleNormRadii Cp p) (hRad : R ∈ admissibleNormRadii Cp p) (hRbad : Rb ∈ admissibleNormRadii Cp p)
    (hrR : r ≤ R) (hrRb : r ≤ Rb) {μ : ℝ} (XP : Finset Cp) (lam : Cp → Cp)
    (Fc : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (c y : Cp)
    (hyc : congrModDisc S μ y c)
    (pcR pcB : Cp → (Fin N.B.n → MvPowerSeries (Fin S.g) Cp) → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hKR : ∀ w ∈ idempotentBundleSections (N.B.e R) R,
      Fc.mulVec w = ∑ x ∈ XP.filter (fun x => congrModDisc S μ (lam x) c), pcR x w)
    (hKB : ∀ w ∈ idempotentBundleSections (N.B.e Rb) Rb,
      Fc.mulVec w = ∑ x ∈ XP.filter (fun x => congrModDisc S μ (lam x) c), pcB x w)
    (hu : ∀ m : Fin N.B.n, ∀ x ∈ XP, pcB x (fun i => N.B.e Rb i m) ∈ idempotentBundleSections (N.B.e R) R ∧
      sectionGrowthLe N r (lam x) μ (pcB x (fun i => N.B.e Rb i m)))
    (hpp : ∀ m : Fin N.B.n, ∀ x ∈ XP, ∀ x' ∈ XP,
      pcR x' (pcB x (fun i => N.B.e Rb i m)) = if x' = x then pcB x (fun i => N.B.e Rb i m) else 0) :
    imageGeneratedBy N Fc r (sectionGrowthLe N r y μ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hr0 : 0 < r := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pos_of_mem_admissibleNormRadii hp hrad
  set XPc := XP.filter (fun x => congrModDisc S μ (lam x) c) with hXPc
  refine gen_abstract N h0 hsub hrad XP lam Fc c y hyc
    (q := fun m => ∑ x ∈ XPc, pcB x (fun i => N.B.e Rb i m))
    (u := fun m x => pcB x (fun i => N.B.e Rb i m)) (fun m => rfl) ?_ ?_
  · intro m x hx
    have hxXP := (Finset.mem_filter.1 hx).1
    obtain ⟨hsecR, hslow⟩ := hu m x hxXP
    have hsecr := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sec_restr N.B hr0 hRad hrad hrR hsecR
    refine ⟨⟨hsecr, ?_⟩, hslow⟩
    rw [hKR _ hsecR, Finset.sum_eq_single_of_mem x hx]
    · rw [hpp m x hxXP x hxXP, if_pos rfl]
    · intro x' hx' hne
      rw [hpp m x hxXP x' (Finset.mem_filter.1 hx').1, if_neg hne]
  · intro w hw
    refine ⟨w, hw.1.1, ?_⟩
    have heb : N.B.e Rb * N.B.e r = N.B.e r := (N.B.idempotent_compat Rb hRbad r hrad hrRb).1
    have hw1 : (N.B.e Rb).mulVec w = w := by
      rw [← hw.1.2, Matrix.mulVec_mulVec, heb]
    have hcol : ∀ m, (fun i => N.B.e Rb i m) ∈ idempotentBundleSections (N.B.e Rb) Rb :=
      AbsoluteGrothendieck.PadicPeriodAnalysis.Split.matrixColumn_mem (N.B.e_mem Rb hRbad) (N.B.e_idem Rb hRbad)
    calc w = Fc.mulVec w := hw.2.symm
      _ = Fc.mulVec (∑ m, w m • (fun i => N.B.e Rb i m)) := by
          rw [← mulVec_eq_sum_smul_col, hw1]
      _ = ∑ m, w m • ∑ x ∈ XPc, pcB x (fun i => N.B.e Rb i m) := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.mulVec_smul, hKB _ (hcol m)]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
