import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.GaussIsometry

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem mem_smallExponents_iff (S : W4Base p Cp G) {t : padicRationalSpace p S.h} : t ∈ S.T ↔ t ∈ aedeca_small S := by
  constructor
  · intro ht
    exact aedeca_closure_le S (AddSubgroup.subset_closure ht)
  · intro ht
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => S.rad i * ‖S.lin t i‖)
    show S.gnorm t < expConvergenceRadius p
    rw [W4Base.gnorm, ← hi]
    exact ht i

theorem pow_deg_tendsto {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Filter.Tendsto (fun I : Fin m →₀ ℕ => q ^ (∑ i, I i)) Filter.cofinite (nhds 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp ?_
  rw [Filter.tendsto_atTop]
  intro N
  refine Filter.eventually_cofinite.mpr ((Set.finite_Iic
    (Finsupp.equivFunOnFinite.symm (fun _ : Fin m => N))).subset ?_)
  intro I hI
  simp only [Set.mem_ofPred_eq, not_le] at hI
  simp only [Set.mem_Iic, Finsupp.le_def]
  intro i
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (I j)) (Finset.mem_univ i)).trans hI.le

theorem isRestricted_expLin_of_small (S : W4Base p Cp G) {t : padicRationalSpace p S.h}
    (ht : t ∈ aedeca_small S) : MvPowerSeries.IsRestricted S.rad (S.expLin (S.lin t)) := by
  rw [aedeca_mem_small] at ht
  have hom := componentDecomposition_lemma1 (p := p)
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite
    (f := fun i => S.rad i * ‖S.lin t i‖ / expConvergenceRadius p)
  set q := ⨆ i, S.rad i * ‖S.lin t i‖ / expConvergenceRadius p with hq
  have hqi : ∀ i, S.rad i * ‖S.lin t i‖ / expConvergenceRadius p ≤ q :=
    fun i => le_ciSup (f := fun i => S.rad i * ‖S.lin t i‖ / expConvergenceRadius p)
      (Set.finite_range _).bddAbove i
  have hq0 : 0 ≤ q := (div_nonneg (mul_nonneg (aedeca_rad_pos S i0).le (norm_nonneg _))
    hom.le).trans (hqi i0)
  have hq1 : q < 1 := by rw [← hi0, div_lt_one hom]; exact ht i0
  unfold MvPowerSeries.IsRestricted
  refine squeeze_zero (fun I => mul_nonneg (norm_nonneg _)
    (by rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
        exact prod_nonneg fun i _ => pow_nonneg (aedeca_rad_pos S i).le _)) (fun I => ?_)
    (pow_deg_tendsto hq0 hq1)
  rw [aedeca_coeff_expLin, Finsupp.prod_fintype _ _ (fun i => pow_zero _), norm_prod,
    ← prod_mul_distrib, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
    (pow_nonneg (aedeca_rad_pos S i).le _)) (fun i _ => ?_)
  have h1 := norm_pow_div_factorial_le_div_radius_pow S.norm_p (S.lin t i) (I i)
  calc ‖S.lin t i ^ I i / ((I i).factorial : Cp)‖ * S.rad i ^ I i
      ≤ (‖S.lin t i‖ / expConvergenceRadius p) ^ I i * S.rad i ^ I i :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (aedeca_rad_pos S i).le _)
    _ = (S.rad i * ‖S.lin t i‖ / expConvergenceRadius p) ^ I i := by rw [← mul_pow]; ring_nf
    _ ≤ q ^ I i := pow_le_pow_left₀ (div_nonneg (mul_nonneg (aedeca_rad_pos S i).le
        (norm_nonneg _)) hom.le) (hqi i) _

theorem groupRingMonomial_add (S : W4Base p Cp G) (b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono b (f + g) = S.mono b f + S.mono b g := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_add, map_add]

theorem groupRingMonomial_zero (S : W4Base p Cp G) (b : padicRationalSpace p S.h) : S.mono b 0 = 0 := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_zero, map_zero]

theorem groupRingMonomial_sum {ι : Type} (S : W4Base p Cp G) (b : padicRationalSpace p S.h) (u : Finset ι)
    (f : ι → S.PS) : S.mono b (∑ i ∈ u, f i) = ∑ i ∈ u, S.mono b (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [groupRingMonomial_zero]
  | insert i u hi ih => rw [sum_insert hi, sum_insert hi, groupRingMonomial_add, ih]

theorem groupRingMonomial_mul (S : W4Base p Cp G) (a b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a f * S.mono b g = S.mono (a + b) (f * g) := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]

theorem groupRingMonomial_add_eq_mul_expLin (S : W4Base p Cp G) {u : padicRationalSpace p S.h} (hu : u ∈ S.T)
    (β : padicRationalSpace p S.h) (f : S.PS) :
    S.mono (β + u) f = S.mono β (f * S.expLin (S.lin u)) := by
  have h1 : S.mono u 1 = S.mono 0 (S.expLin (S.lin u)) := by
    unfold W4Base.mono
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨u, hu, rfl⟩
  calc S.mono (β + u) f = S.mono β f * S.mono u 1 := by rw [groupRingMonomial_mul, mul_one]
    _ = S.mono β f * S.mono 0 (S.expLin (S.lin u)) := by rw [h1]
    _ = _ := by rw [groupRingMonomial_mul, add_zero]

def classRepresentative (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (b : padicRationalSpace p S.h) :
    padicRationalSpace p S.h :=
  Classical.epsilon fun b' => b' ∈ s ∧ b - b' ∈ aedeca_small S

theorem classRepresentative_spec (S : W4Base p Cp G) {s : Finset (padicRationalSpace p S.h)} {b : padicRationalSpace p S.h}
    (hb : b ∈ s) : classRepresentative S s b ∈ s ∧ b - classRepresentative S s b ∈ aedeca_small S :=
  Classical.epsilon_spec (p := fun b' => b' ∈ s ∧ b - b' ∈ aedeca_small S)
    ⟨b, hb, by rw [sub_self]; exact zero_mem _⟩

theorem classRepresentative_eq (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) {b b' : padicRationalSpace p S.h}
    (h : b - b' ∈ aedeca_small S) : classRepresentative S s b = classRepresentative S s b' := by
  unfold classRepresentative
  congr 1
  funext c
  apply propext
  constructor
  · rintro ⟨hc, hbc⟩
    refine ⟨hc, ?_⟩
    have : b' - c = (b - c) - (b - b') := by abel
    rw [this]; exact sub_mem hbc h
  · rintro ⟨hc, hbc⟩
    refine ⟨hc, ?_⟩
    have : b - c = (b - b') + (b' - c) := by abel
    rw [this]; exact add_mem h hbc

def expSumClassComponent (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h → Cp)
    (β : padicRationalSpace p S.h) : S.PS :=
  ∑ b ∈ s with classRepresentative S s b = β, MvPowerSeries.C (a b) * S.expLin (S.lin (b - β))

theorem sum_monomial_eq_sum_expSumClassComponent (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h → Cp) :
    ∑ b ∈ s, S.mono b (MvPowerSeries.C (a b)) =
      ∑ β ∈ s.image (classRepresentative S s), S.mono β (expSumClassComponent S s a β) := by
  classical
  unfold expSumClassComponent
  simp_rw [groupRingMonomial_sum]
  rw [← sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem (classRepresentative S s) hb)
    (fun b => S.mono b (MvPowerSeries.C (a b)))]
  refine sum_congr rfl fun β _ => sum_congr rfl fun b hb => ?_
  rw [mem_filter] at hb
  obtain ⟨hbs, hrep⟩ := hb
  have hu := (classRepresentative_spec S hbs).2
  rw [hrep] at hu
  rw [← groupRingMonomial_add_eq_mul_expLin S ((mem_smallExponents_iff S).2 hu) β, add_sub_cancel]

theorem expSumClassComponent_mem (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h → Cp)
    (β : padicRationalSpace p S.h) (_hβ : β ∈ s.image (classRepresentative S s)) : expSumClassComponent S s a β ∈ S.PolydiscTateAlgebra ⊤ := by
  refine sum_mem fun b hb => mul_mem ?_ ?_
  · refine Subring.mem_inf.2 ⟨?_, fun I => Subfield.mem_top _⟩
    exact MvPowerSeries.isRestricted_C _ _
  · rw [mem_filter] at hb
    have hu := (classRepresentative_spec S hb.1).2
    rw [hb.2] at hu
    exact Subring.mem_inf.2 ⟨isRestricted_expLin_of_small S hu, fun I => Subfield.mem_top _⟩

theorem classRepresentative_dist (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) :
    ∀ β ∈ s.image (classRepresentative S s), ∀ β' ∈ s.image (classRepresentative S s),
      β - β' ∈ AddSubgroup.closure S.T → β = β' := by
  intro β hβ β' hβ' h
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hβ
  obtain ⟨b', hb', rfl⟩ := mem_image.1 hβ'
  apply classRepresentative_eq
  have h1 := (classRepresentative_spec S hb).2
  have h2 := (classRepresentative_spec S hb').2
  have h3 := aedeca_closure_le S h
  have : b - b' = (b - classRepresentative S s b) + (classRepresentative S s b - classRepresentative S s b') -
      (b' - classRepresentative S s b') := by abel
  rw [this]
  exact sub_mem (add_mem h1 h3) h2

theorem expSumClassComponent_le (S : W4Base p Cp G) (hW : W4Norm S) (s : Finset (padicRationalSpace p S.h))
    (a : padicRationalSpace p S.h → Cp) {β : padicRationalSpace p S.h} (hβ : β ∈ s.image (classRepresentative S s)) :
    S.gauss (expSumClassComponent S s a β) ≤ S.qnorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (a b))) := by
  rw [sum_monomial_eq_sum_expSumClassComponent]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_partA'_thm S hW _ _ (classRepresentative_dist S s)
    (fun β' hβ' => expSumClassComponent_mem S s a β' hβ') β hβ

theorem quotientNorm_le_of_components_le (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h → Cp)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ β ∈ s.image (classRepresentative S s), S.gauss (expSumClassComponent S s a β) ≤ M) :
    S.qnorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (a b))) ≤ M := by
  classical
  set R := s.image (classRepresentative S s) with hR
  set y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
    ∑ β ∈ R, AddMonoidAlgebra.single β (expSumClassComponent S s a β) with hy
  have hcoeff : ∀ v, y.coeff v = if v ∈ R then expSumClassComponent S s a v else 0 := by
    intro v
    rw [hy, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [sum_ite_eq']
  have hval : ∀ v, y.coeff v ∈ S.PolydiscTateAlgebra ⊤ := by
    intro v
    rw [hcoeff]
    split_ifs with hv
    · exact expSumClassComponent_mem S s a v hv
    · exact zero_mem _
  have hmk : Ideal.Quotient.mk (Ideal.span S.rel) y =
      ∑ b ∈ s, S.mono b (MvPowerSeries.C (a b)) := by
    rw [sum_monomial_eq_sum_expSumClassComponent, hy, map_sum]
    rfl
  have hg0 : ∀ f, 0 ≤ S.gauss f :=
    fun f => MvPowerSeries.gaussNorm_nonneg _ _ f (fun a => norm_nonneg a)
  unfold W4Base.qnorm
  have hbdd : BddBelow (Set.range fun z : {z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, z.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ z =
        ∑ b ∈ s, S.mono b (MvPowerSeries.C (a b))} => S.repNorm z.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Real.iSup_nonneg fun v => hg0 _
  refine (ciInf_le hbdd ⟨y, hval, hmk⟩).trans ?_
  refine Real.iSup_le (fun v => ?_) hM
  rw [hcoeff]
  split_ifs with hv
  · exact h v hv
  · rw [W4Base.gauss, MvPowerSeries.gaussNorm_zero _ _ norm_zero]; exact hM

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation
