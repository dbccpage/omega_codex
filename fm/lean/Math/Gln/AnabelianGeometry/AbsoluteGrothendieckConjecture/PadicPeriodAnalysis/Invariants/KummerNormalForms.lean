import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerEmbedding

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AddMonoidAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) {n : ℕ} (Tg : AddSubgroup ↥(S.lat n))
    {K : Type*} [CommRing K] (e : Multiplicative Tg →* Kˣ)

theorem mk_single_eq_mk_single_cosetRep (a : ↥(S.lat n)) (k : K) :
    Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single a k) =
      Ideal.Quotient.mk (kummerRelationIdeal S Tg e)
        (single (cosetRepresentative S Tg a) (k * ((e (Multiplicative.ofAdd (subCosetRepresentative S Tg a)) : Kˣ) : K))) := by
  have hgen : Ideal.Quotient.mk (kummerRelationIdeal S Tg e)
      (single ((subCosetRepresentative S Tg a : Tg) : ↥(S.lat n)) (1 : K)) =
      Ideal.Quotient.mk (kummerRelationIdeal S Tg e)
        (single 0 ((e (Multiplicative.ofAdd (subCosetRepresentative S Tg a)) : Kˣ) : K)) := by
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨subCosetRepresentative S Tg a, rfl⟩
  have h1 : (single a k : AddMonoidAlgebra K ↥(S.lat n)) =
      single (cosetRepresentative S Tg a) k * single ((subCosetRepresentative S Tg a : Tg) : ↥(S.lat n)) 1 := by
    rw [single_mul_single, mul_one, ← eq_cosetRep_add_remainder]
  rw [h1, map_mul, hgen, ← map_mul, single_mul_single, add_zero]

theorem mk_kummerRelationIdeal_eq_sum_single_out [Fintype (↥(S.lat n) ⧸ Tg)] (y : AddMonoidAlgebra K ↥(S.lat n)) :
    Ideal.Quotient.mk (kummerRelationIdeal S Tg e) y =
      ∑ c : ↥(S.lat n) ⧸ Tg, Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single c.out ((kummerCoordinates S Tg e y) c)) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_add, Finsupp.add_apply, single_add, map_add]
  | single a k =>
    rw [kummerCoordinates_single, mk_single_eq_mk_single_cosetRep S Tg e a k]
    have hterm : ∀ c : ↥(S.lat n) ⧸ Tg,
        Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single c.out
          ((Finsupp.single (QuotientAddGroup.mk a : ↥(S.lat n) ⧸ Tg)
            (k * ((e (Multiplicative.ofAdd (subCosetRepresentative S Tg a)) : Kˣ) : K))) c)) =
        if (QuotientAddGroup.mk a : ↥(S.lat n) ⧸ Tg) = c then
          Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single c.out
            (k * ((e (Multiplicative.ofAdd (subCosetRepresentative S Tg a)) : Kˣ) : K))) else 0 := by
      intro c
      rw [Finsupp.single_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rfl

theorem kummerCoordinates_congr {y y' : AddMonoidAlgebra K ↥(S.lat n)}
    (h : Ideal.Quotient.mk (kummerRelationIdeal S Tg e) y = Ideal.Quotient.mk (kummerRelationIdeal S Tg e) y') :
    kummerCoordinates S Tg e y = kummerCoordinates S Tg e y' := by
  rw [Ideal.Quotient.eq] at h
  have := kummerCoordinates_I S Tg e h
  rwa [map_sub, sub_eq_zero] at this

theorem kummerCoordinates_out (c : ↥(S.lat n) ⧸ Tg) (k : K) :
    kummerCoordinates S Tg e (single c.out k) = Finsupp.single c k := by
  have hρ : cosetRepresentative S Tg c.out = c.out := by
    show (QuotientAddGroup.mk c.out : ↥(S.lat n) ⧸ Tg).out = c.out
    rw [QuotientAddGroup.out_eq']
  rw [kummerCoordinates_single, subCosetRepresentative_of_ρ S Tg hρ, ofAdd_zero, map_one, Units.val_one, mul_one,
    QuotientAddGroup.out_eq']

theorem span_mk_single_out_eq_top [Fintype (↥(S.lat n) ⧸ Tg)] {K : Type*} [Field K] (e : Multiplicative Tg →* Kˣ) :
    Submodule.span K (Set.range fun c : ↥(S.lat n) ⧸ Tg =>
      Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single c.out (1 : K))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mk_kummerRelationIdeal_eq_sum_single_out S Tg e y]
  refine Submodule.sum_mem _ fun c _ => ?_
  have h : Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single c.out ((kummerCoordinates S Tg e y) c)) =
      (kummerCoordinates S Tg e y) c • Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single c.out (1 : K)) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem finiteDimensional_quotient_kummerRelationIdeal [Finite (↥(S.lat n) ⧸ Tg)] {K : Type*} [Field K]
    (e : Multiplicative Tg →* Kˣ) :
    FiniteDimensional K (AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e) := by
  have := Fintype.ofFinite (↥(S.lat n) ⧸ Tg)
  refine Module.Finite.of_fg_top ?_
  rw [← span_mk_single_out_eq_top S Tg e]
  exact Submodule.fg_span (Set.finite_range _)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
