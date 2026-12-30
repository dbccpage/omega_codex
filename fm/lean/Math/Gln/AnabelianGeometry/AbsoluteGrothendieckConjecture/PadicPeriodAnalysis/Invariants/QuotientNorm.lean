import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def hasTateComponents (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) : Prop := ∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤

def tateRepresentatives (x : S.Ainf) : Set (AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :=
  {y | hasTateComponents S y ∧ Ideal.Quotient.mk _ y = x}

theorem repNorm_nonneg (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) : 0 ≤ S.repNorm y :=
  Real.iSup_nonneg fun _ => gauss_nonneg₂ S _

theorem gauss_le_repNorm (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h) :
    S.gauss (y.coeff a) ≤ S.repNorm y := by
  classical
  have hbdd : BddAbove (Set.range fun a => S.gauss (y.coeff a)) := by
    refine ⟨∑ a ∈ y.coeff.support, S.gauss (y.coeff a), ?_⟩
    rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ y.coeff.support
    · exact Finset.single_le_sum (fun c _ => gauss_nonneg₂ S _) ha
    · show S.gauss (y.coeff a) ≤ _
      rw [Finsupp.notMem_support_iff.1 ha, gauss_zero₂]
      exact Finset.sum_nonneg fun c _ => gauss_nonneg₂ S _
  exact le_ciSup hbdd a

theorem repNorm_le_of_forall_gauss_le {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a, S.gauss (y.coeff a) ≤ M) : S.repNorm y ≤ M :=
  Real.iSup_le h hM

theorem zero_le_qnorm (x : S.Ainf) : 0 ≤ S.qnorm x :=
  Real.iInf_nonneg fun y => repNorm_nonneg S y.1

theorem qnorm_bdd (x : S.Ainf) : BddBelow (Set.range fun z : {y : AddMonoidAlgebra S.PS
    (padicRationalSpace p S.h) // (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk (Ideal.span S.rel) y = x} =>
      S.repNorm z.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact repNorm_nonneg S z.1

theorem qnorm_le_rep {x : S.Ainf} {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : y ∈ tateRepresentatives S x) : S.qnorm x ≤ S.repNorm y := by
  have h := ciInf_le (qnorm_bdd S x) ⟨y, hy.1, hy.2⟩
  exact h

theorem qnorm_empty {x : S.Ainf} (h : tateRepresentatives S x = ∅) : S.qnorm x = 0 := by
  have : IsEmpty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = x} :=
    ⟨fun y => (Set.eq_empty_iff_forall_notMem.1 h) y.1 y.2⟩
  exact Real.iInf_of_isEmpty _

theorem exists_repNorm_lt_of_qnorm_lt {x : S.Ainf} (hx : (tateRepresentatives S x).Nonempty) {r : ℝ}
    (hr : S.qnorm x < r) : ∃ y ∈ tateRepresentatives S x, S.repNorm y < r := by
  obtain ⟨y, hy⟩ := hx
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = x} := ⟨⟨y, hy⟩⟩
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨z.1, z.2, hz⟩

theorem qnorm_transfer {x x' : S.Ainf} {c : ℝ} (hc : 0 ≤ c)
    (F : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) → AddMonoidAlgebra S.PS (padicRationalSpace p S.h))
    (hF : ∀ y ∈ tateRepresentatives S x, F y ∈ tateRepresentatives S x' ∧ S.repNorm (F y) ≤ c * S.repNorm y)
    (Gb : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) → AddMonoidAlgebra S.PS (padicRationalSpace p S.h))
    (hG : ∀ y ∈ tateRepresentatives S x', Gb y ∈ tateRepresentatives S x) :
    S.qnorm x' ≤ c * S.qnorm x := by
  rcases (tateRepresentatives S x).eq_empty_or_nonempty with h | ⟨y0, hy0⟩
  · have h' : tateRepresentatives S x' = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
      rw [h] at hG
      exact hG y hy
    rw [qnorm_empty S h']
    exact mul_nonneg hc (zero_le_qnorm S x)
  · by_contra hlt
    push Not at hlt
    rcases hc.lt_or_eq with hc' | hc'
    · have hlt' : S.qnorm x < S.qnorm x' / c := by rwa [lt_div_iff₀ hc', mul_comm]
      obtain ⟨y, hy, hyr⟩ := exists_repNorm_lt_of_qnorm_lt S ⟨y0, hy0⟩ hlt'
      have h1 := qnorm_le_rep S (hF y hy).1
      have h2 := (hF y hy).2
      rw [lt_div_iff₀ hc'] at hyr
      linarith
    · subst hc'
      have h1 := qnorm_le_rep S (hF y0 hy0).1
      have h2 := (hF y0 hy0).2
      simp only [zero_mul] at h2 hlt
      linarith

theorem mk_span_rel_add (y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    (Ideal.Quotient.mk (Ideal.span S.rel) (y + z)) =
      Ideal.Quotient.mk (Ideal.span S.rel) y + Ideal.Quotient.mk (Ideal.span S.rel) z := map_add _ _ _

theorem hasTateComponents_add {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : hasTateComponents S y)
    (hz : hasTateComponents S z) : hasTateComponents S (y + z) := fun a => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_mem (hy a) (hz a)

theorem repNorm_add_le_max {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : hasTateComponents S y)
    (hz : hasTateComponents S z) : S.repNorm (y + z) ≤ max (S.repNorm y) (S.repNorm z) := by
  refine repNorm_le_of_forall_gauss_le S (le_max_of_le_left (repNorm_nonneg S y)) fun a => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (gauss_add_le_max S (hy a) (hz a)).trans
    (max_le_max (gauss_le_repNorm S y a) (gauss_le_repNorm S z a))

theorem hasTateComponents_mul {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : hasTateComponents S y)
    (hz : hasTateComponents S z) :
    hasTateComponents S (y * z) ∧ S.repNorm (y * z) ≤ S.repNorm y * S.repNorm z := by
  classical
  have hM : 0 ≤ S.repNorm y * S.repNorm z :=
    mul_nonneg (repNorm_nonneg S y) (repNorm_nonneg S z)
  have key : ∀ m, (y * z).coeff m ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss ((y * z).coeff m) ≤
      S.repNorm y * S.repNorm z := by
    intro m
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem_restricted_and_gauss_le S _ _ hM fun a _ => ?_
    refine sum_mem_restricted_and_gauss_le S _ _ hM fun b _ => ?_
    dsimp only
    split_ifs
    · exact ⟨mul_mem (hy a) (hz b), (gauss_mul_le₂ S (hy a) (hz b)).trans
        (mul_le_mul (gauss_le_repNorm S y a) (gauss_le_repNorm S z b)
          (gauss_nonneg₂ S _) (repNorm_nonneg S y))⟩
    · exact ⟨zero_mem _, (gauss_zero₂ S).le.trans hM⟩
  exact ⟨fun m => (key m).1, repNorm_le_of_forall_gauss_le S hM fun m => (key m).2⟩

theorem hasTateComponents_neg {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : hasTateComponents S y) :
    hasTateComponents S (-y) := fun a => by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  exact neg_mem (hy a)

theorem repNorm_neg (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    S.repNorm (-y) = S.repNorm y := by
  simp only [W4Base.repNorm, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, gauss_neg]

theorem qnorm_add_le {x x' : S.Ainf} (hx : (tateRepresentatives S x).Nonempty)
    (hx' : (tateRepresentatives S x').Nonempty) : S.qnorm (x + x') ≤ max (S.qnorm x) (S.qnorm x') := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy, hyr⟩ := exists_repNorm_lt_of_qnorm_lt S hx (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨z, hz, hzr⟩ := exists_repNorm_lt_of_qnorm_lt S hx' (lt_of_le_of_lt (le_max_right _ _) hlt)
  have hyz : y + z ∈ tateRepresentatives S (x + x') :=
    ⟨hasTateComponents_add S hy.1 hz.1, by rw [mk_span_rel_add, hy.2, hz.2]⟩
  have h1 := qnorm_le_rep S hyz
  have h2 := repNorm_add_le_max S hy.1 hz.1
  have h3 : max (S.repNorm y) (S.repNorm z) < S.qnorm (x + x') := max_lt hyr hzr
  linarith

theorem qnorm_neg (x : S.Ainf) : S.qnorm (-x) = S.qnorm x := by
  have key : ∀ x : S.Ainf, S.qnorm (-x) ≤ S.qnorm x := by
    intro x
    have := qnorm_transfer S (x := x) (x' := -x) zero_le_one (fun y => -y)
      (fun y hy => ⟨⟨hasTateComponents_neg S hy.1, by rw [map_neg, hy.2]⟩,
        by rw [repNorm_neg, one_mul]⟩)
      (fun y => -y) (fun y hy => ⟨hasTateComponents_neg S hy.1, by rw [map_neg, hy.2, neg_neg]⟩)
    rwa [one_mul] at this
  refine le_antisymm (key x) ?_
  simpa using key (-x)

theorem qnorm_mul_le {x x' : S.Ainf} (hx : (tateRepresentatives S x).Nonempty)
    (hx' : (tateRepresentatives S x').Nonempty) : S.qnorm (x * x') ≤ S.qnorm x * S.qnorm x' := by
  by_contra hlt
  push Not at hlt
  set qx := S.qnorm x
  set qy := S.qnorm x'
  have hcont : Continuous (fun δ : ℝ => (qx + δ) * (qy + δ)) := by fun_prop
  have hc : Tendsto (fun δ : ℝ => (qx + δ) * (qy + δ)) (𝓝 0) (𝓝 (qx * qy)) := by
    simpa using hcont.tendsto 0
  have hev := (hc.eventually_lt_const hlt)
  have hev' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (qx + δ) * (qy + δ) < S.qnorm (x * x') ∧ 0 < δ :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨δ, hδ1, hδ2⟩ := hev'.exists
  obtain ⟨y, hy, hyr⟩ := exists_repNorm_lt_of_qnorm_lt S hx (lt_add_of_pos_right qx hδ2)
  obtain ⟨z, hz, hzr⟩ := exists_repNorm_lt_of_qnorm_lt S hx' (lt_add_of_pos_right qy hδ2)
  have hyz : y * z ∈ tateRepresentatives S (x * x') :=
    ⟨(hasTateComponents_mul S hy.1 hz.1).1, by rw [map_mul, hy.2, hz.2]⟩
  have h1 := qnorm_le_rep S hyz
  have h2 := (hasTateComponents_mul S hy.1 hz.1).2
  have h3 : S.repNorm y * S.repNorm z ≤ (qx + δ) * (qy + δ) :=
    mul_le_mul hyr.le hzr.le (repNorm_nonneg S z)
      (by linarith [zero_le_qnorm S x])
  linarith

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm
