import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.LatticeQuotientFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerEmbedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def componentOnQuotient (b : padicRationalSpace p S.h) (x : S.Ainf) : S.PS :=
  Quotient.liftOn' x (fun y => aedeca_psi S b y) fun y z h => by
    have h0 := aedeca_psi_ideal S b ((Submodule.quotientRel_def _).mp h)
    rwa [map_sub, sub_eq_zero] at h0

theorem componentOnQuotient_mk (b : padicRationalSpace p S.h) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    componentOnQuotient S b (Ideal.Quotient.mk _ y) = aedeca_psi S b y := rfl

theorem componentOnQuotient_add (b : padicRationalSpace p S.h) (x y : S.Ainf) :
    componentOnQuotient S b (x + y) = componentOnQuotient S b x + componentOnQuotient S b y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, componentOnQuotient_mk, componentOnQuotient_mk, componentOnQuotient_mk, map_add]

theorem componentOnQuotient_sub (b : padicRationalSpace p S.h) (x y : S.Ainf) :
    componentOnQuotient S b (x - y) = componentOnQuotient S b x - componentOnQuotient S b y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_sub, componentOnQuotient_mk, componentOnQuotient_mk, componentOnQuotient_mk, map_sub]

theorem gauss_psiF_le (b : padicRationalSpace p S.h) {x : S.Ainf} (hx : x ∈ tateRepresentableSubring S) :
    S.gauss (componentOnQuotient S b x) ≤ S.qnorm x := by
  have hne := tateRepresentableSubring_rep S hx
  obtain ⟨y0, hy0⟩ := hne
  haveI : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = x} := ⟨⟨y0, hy0⟩⟩
  unfold W4Base.qnorm
  refine le_ciInf fun y => ?_
  have e : componentOnQuotient S b x = aedeca_psi S b y.1 := by
    rw [← componentOnQuotient_mk]; exact congrArg _ y.2.2.symm
  rw [e]
  exact aedeca_psi_gauss_le S b y.2.1

abbrev relationSubgroupOfLattice (n : ℕ) : AddSubgroup ↥(S.lat n) := (AddSubgroup.closure S.T).addSubgroupOf (S.lat n)

open Classical in
def latticeQuotientReps (n : ℕ) : Finset (padicRationalSpace p S.h) :=
  haveI := finite_lat_quotient_closure_small S n
  haveI := Fintype.ofFinite (↥(S.lat n) ⧸ relationSubgroupOfLattice S n)
  Finset.univ.image fun q : ↥(S.lat n) ⧸ relationSubgroupOfLattice S n => ((q.out : ↥(S.lat n)) : padicRationalSpace p S.h)

theorem mem_latticeQuotientReps_iff {n : ℕ} {r : padicRationalSpace p S.h} :
    r ∈ latticeQuotientReps S n ↔ ∃ q : ↥(S.lat n) ⧸ relationSubgroupOfLattice S n, ((q.out : ↥(S.lat n)) : padicRationalSpace p S.h) = r := by
  unfold latticeQuotientReps
  simp

theorem representative_mem_latticeQuotientReps (n : ℕ) (a : ↥(S.lat n)) :
    ((cosetRepresentative S (relationSubgroupOfLattice S n) a : ↥(S.lat n)) : padicRationalSpace p S.h) ∈ latticeQuotientReps S n :=
  (mem_latticeQuotientReps_iff S).2 ⟨_, rfl⟩

theorem latticeQuotientReps_dist (n : ℕ) :
    ∀ a ∈ latticeQuotientReps S n, ∀ b ∈ latticeQuotientReps S n, a - b ∈ AddSubgroup.closure S.T → a = b := by
  intro a ha b hb hab
  obtain ⟨q, rfl⟩ := (mem_latticeQuotientReps_iff S).1 ha
  obtain ⟨q', rfl⟩ := (mem_latticeQuotientReps_iff S).1 hb
  have hq : q = q' := by
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q']
    apply QuotientAddGroup.eq.2
    rw [AddSubgroup.mem_addSubgroupOf]
    have : ((-q.out + q'.out : ↥(S.lat n)) : padicRationalSpace p S.h) = -(((q.out : ↥(S.lat n)) : padicRationalSpace p S.h) -
        ((q'.out : ↥(S.lat n)) : padicRationalSpace p S.h)) := by
      push_cast; abel
    rw [this]
    exact (AddSubgroup.closure S.T).neg_mem hab
  rw [hq]

theorem sub_rho (n : ℕ) (a : ↥(S.lat n)) :
    (a : padicRationalSpace p S.h) - ((cosetRepresentative S (relationSubgroupOfLattice S n) a : ↥(S.lat n)) : padicRationalSpace p S.h) ∈ S.T := by
  have h := sub_ρ_mem S (relationSubgroupOfLattice S n) a
  rw [relationSubgroupOfLattice, AddSubgroup.mem_addSubgroupOf] at h
  exact (mem_closure_T S).1 (by simpa using h)

theorem exists_eq_sum_mono_latticeQuotientReps {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    ∃ F : padicRationalSpace p S.h → S.PS, (∀ r, F r ∈ S.PolydiscTateAlgebra ⊤) ∧
      x = ∑ r ∈ latticeQuotientReps S n, S.mono r (F r) := by
  classical
  have hxr : x ∈ (groupRingToLimitAlgebra S ⊤ n).range := by rw [groupRingToLimitAlgebra_range]; exact hx
  obtain ⟨y, rfl⟩ := hxr
  induction y using AddMonoidAlgebra.induction_linear with
  | zero =>
    refine ⟨0, fun _ => zero_mem _, ?_⟩
    rw [map_zero]
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    simp [W4Base.mono]
  | add y z hy hz =>
    obtain ⟨F1, h1, e1⟩ := hy (by rw [← groupRingToLimitAlgebra_range]; exact ⟨y, rfl⟩)
    obtain ⟨F2, h2, e2⟩ := hz (by rw [← groupRingToLimitAlgebra_range]; exact ⟨z, rfl⟩)
    refine ⟨F1 + F2, fun r => add_mem (h1 r) (h2 r), ?_⟩
    rw [map_add, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [W4Base.mono, Pi.add_apply, AddMonoidAlgebra.single_add]
  | single a f =>
    set r0 : padicRationalSpace p S.h := ((cosetRepresentative S (relationSubgroupOfLattice S n) a : ↥(S.lat n)) : padicRationalSpace p S.h)
      with hr0
    have ht := sub_rho S n a
    have hsmall : ∀ j, S.rad j * ‖S.lin ((a : padicRationalSpace p S.h) - r0) j‖ < expConvergenceRadius p :=
      (aedeca_mem_small S).1 ((mem_smallSubgroup_iff_mem_small S).2 ht)
    have hE : S.expLin (S.lin ((a : padicRationalSpace p S.h) - r0)) ∈ S.PolydiscTateAlgebra ⊤ :=
      w_exp_mem (S := S) _ (fun _ => Subfield.mem_top _) hsmall
    refine ⟨fun r => if r = r0 then (f : S.PS) * S.expLin (S.lin ((a : padicRationalSpace p S.h) - r0)) else 0,
      fun r => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact mul_mem f.2 hE
      · exact zero_mem _
    · rw [groupRingToLimitAlgebra_single]
      have hsum : ∑ r ∈ latticeQuotientReps S n, S.mono r (if r = r0 then
          (f : S.PS) * S.expLin (S.lin ((a : padicRationalSpace p S.h) - r0)) else 0) =
          S.mono r0 ((f : S.PS) * S.expLin (S.lin ((a : padicRationalSpace p S.h) - r0))) := by
        rw [Finset.sum_eq_single r0]
        · rw [if_pos rfl]
        · intro b _ hb; rw [if_neg hb]; simp [W4Base.mono]
        · intro h; exact absurd (representative_mem_latticeQuotientReps S n a) h
      rw [hsum, ← mono_add_T S ht]
      congr 1
      abel

theorem componentOnQuotient_sum {n : ℕ} (F : padicRationalSpace p S.h → S.PS) {r0 : padicRationalSpace p S.h}
    (hr0 : r0 ∈ latticeQuotientReps S n) :
    componentOnQuotient S r0 (∑ r ∈ latticeQuotientReps S n, S.mono r (F r)) = F r0 := by
  have e : ∑ r ∈ latticeQuotientReps S n, S.mono r (F r) =
      Ideal.Quotient.mk _ (∑ r ∈ latticeQuotientReps S n, AddMonoidAlgebra.single r (F r)) := by
    rw [map_sum]; rfl
  rw [e, componentOnQuotient_mk]
  exact aedeca_psi_sum S (latticeQuotientReps_dist S n) hr0

theorem eq_sum_mono_component {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    (∀ r ∈ latticeQuotientReps S n, componentOnQuotient S r x ∈ S.PolydiscTateAlgebra ⊤) ∧
      x = ∑ r ∈ latticeQuotientReps S n, S.mono r (componentOnQuotient S r x) := by
  obtain ⟨F, hF, e⟩ := exists_eq_sum_mono_latticeQuotientReps S hx
  have hp : ∀ r ∈ latticeQuotientReps S n, componentOnQuotient S r x = F r := fun r hr => by
    rw [e]; exact componentOnQuotient_sum S F hr
  refine ⟨fun r hr => hp r hr ▸ hF r, ?_⟩
  conv_lhs => rw [e]
  exact Finset.sum_congr rfl fun r hr => by rw [hp r hr]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
