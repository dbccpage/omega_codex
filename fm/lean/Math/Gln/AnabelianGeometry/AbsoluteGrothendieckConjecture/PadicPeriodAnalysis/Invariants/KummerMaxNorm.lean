import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerNormalForms

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AddMonoidAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) {n : ℕ} (Tg : AddSubgroup ↥(S.lat n)) [Fintype (↥(S.lat n) ⧸ Tg)]
    {K : Type*} [NormedField K] [IsUltrametricDist K]

def coordinateSup (v : ↥(S.lat n) ⧸ Tg →₀ K) : NNReal := Finset.univ.sup fun c => ‖v c‖₊

theorem coordinateSup_add (v w : ↥(S.lat n) ⧸ Tg →₀ K) :
    coordinateSup S Tg (v + w) ≤ max (coordinateSup S Tg v) (coordinateSup S Tg w) := by
  refine Finset.sup_le fun c _ => ?_
  rw [Finsupp.add_apply]
  exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans
    (max_le_max (Finset.le_sup (f := fun c => ‖v c‖₊) (Finset.mem_univ c))
      (Finset.le_sup (f := fun c => ‖w c‖₊) (Finset.mem_univ c)))

theorem coordinateSup_zero : coordinateSup S Tg (0 : ↥(S.lat n) ⧸ Tg →₀ K) = 0 := by
  simp [coordinateSup]

theorem coordinateSup_neg (v : ↥(S.lat n) ⧸ Tg →₀ K) : coordinateSup S Tg (-v) = coordinateSup S Tg v := by
  simp [coordinateSup]

theorem coordinateSup_smul (k : K) (v : ↥(S.lat n) ⧸ Tg →₀ K) :
    coordinateSup S Tg (k • v) = ‖k‖₊ * coordinateSup S Tg v := by
  simp [coordinateSup, NNReal.mul_finset_sup]

theorem coordinateSup_single (c : ↥(S.lat n) ⧸ Tg) (k : K) :
    coordinateSup S Tg (Finsupp.single c k) = ‖k‖₊ := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun d _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  · have := Finset.le_sup (f := fun d => ‖(Finsupp.single c k) d‖₊) (Finset.mem_univ c)
    unfold coordinateSup
    simpa using this

theorem coordinateSup_sum_le {ι : Type*} (s : Finset ι) (f : ι → (↥(S.lat n) ⧸ Tg →₀ K)) (M : NNReal)
    (h : ∀ i ∈ s, coordinateSup S Tg (f i) ≤ M) : coordinateSup S Tg (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun v => coordinateSup S Tg v ≤ M)
    (fun a b ha hb => (coordinateSup_add S Tg a b).trans (max_le ha hb))
    (by rw [coordinateSup_zero]; exact zero_le) h

variable (e : Multiplicative Tg →* Kˣ)

theorem kummerCoordinates_smul (k : K) (y : AddMonoidAlgebra K ↥(S.lat n)) :
    kummerCoordinates S Tg e (k • y) = k • kummerCoordinates S Tg e y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  | single a c =>
    rw [smul_single, kummerCoordinates_single, kummerCoordinates_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      mul_assoc]

def kummerQuotientRep (x : AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e) : AddMonoidAlgebra K ↥(S.lat n) :=
  (Ideal.Quotient.mk_surjective x).choose

theorem mk_kummerQuotientRep (x : AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e) :
    Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (kummerQuotientRep S Tg e x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

def kummerMaxNormFun (x : AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e) : ℝ :=
  coordinateSup S Tg (kummerCoordinates S Tg e (kummerQuotientRep S Tg e x))

theorem kummerMaxNormFun_mk (y : AddMonoidAlgebra K ↥(S.lat n)) :
    kummerMaxNormFun S Tg e (Ideal.Quotient.mk (kummerRelationIdeal S Tg e) y) = coordinateSup S Tg (kummerCoordinates S Tg e y) := by
  unfold kummerMaxNormFun
  rw [kummerCoordinates_congr S Tg e (mk_kummerQuotientRep S Tg e _)]

theorem coordinateSup_mul (he1 : ∀ t : Tg, ‖((e (Multiplicative.ofAdd t) : Kˣ) : K)‖ = 1)
    (y1 y2 : AddMonoidAlgebra K ↥(S.lat n)) :
    coordinateSup S Tg (kummerCoordinates S Tg e (y1 * y2)) ≤
      coordinateSup S Tg (kummerCoordinates S Tg e y1) * coordinateSup S Tg (kummerCoordinates S Tg e y2) := by
  classical
  have he1' : ∀ t : Tg, ‖((e (Multiplicative.ofAdd t) : Kˣ) : K)‖₊ = 1 := fun t =>
    NNReal.eq (by rw [coe_nnnorm, NNReal.coe_one]; exact he1 t)
  have hz : Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (y1 * y2) = Ideal.Quotient.mk (kummerRelationIdeal S Tg e)
      ((∑ c : ↥(S.lat n) ⧸ Tg, single c.out (kummerCoordinates S Tg e y1 c)) *
        (∑ d : ↥(S.lat n) ⧸ Tg, single d.out (kummerCoordinates S Tg e y2 d))) := by
    rw [map_mul, map_mul, mk_kummerRelationIdeal_eq_sum_single_out S Tg e y1, mk_kummerRelationIdeal_eq_sum_single_out S Tg e y2, map_sum, map_sum]
  rw [kummerCoordinates_congr S Tg e hz, Finset.sum_mul_sum, map_sum]
  refine coordinateSup_sum_le S Tg _ _ _ fun c _ => ?_
  rw [map_sum]
  refine coordinateSup_sum_le S Tg _ _ _ fun d _ => ?_
  rw [single_mul_single, kummerCoordinates_single, coordinateSup_single, nnnorm_mul, nnnorm_mul, he1', mul_one]
  exact mul_le_mul' (Finset.le_sup (f := fun c => ‖kummerCoordinates S Tg e y1 c‖₊) (Finset.mem_univ c))
    (Finset.le_sup (f := fun d => ‖kummerCoordinates S Tg e y2 d‖₊) (Finset.mem_univ d))

def kummerMaxNorm (he1 : ∀ t : Tg, ‖((e (Multiplicative.ofAdd t) : Kˣ) : K)‖ = 1) :
    RingSeminorm (AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e) where
  toFun := kummerMaxNormFun S Tg e
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (kummerRelationIdeal S Tg e)), kummerMaxNormFun_mk, map_zero, coordinateSup_zero]
    rfl
  add_le' x y := by
    obtain ⟨y1, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y2, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, kummerMaxNormFun_mk, kummerMaxNormFun_mk, kummerMaxNormFun_mk, map_add]
    have h := coordinateSup_add S Tg (kummerCoordinates S Tg e y1) (kummerCoordinates S Tg e y2)
    have h2 : max (coordinateSup S Tg (kummerCoordinates S Tg e y1)) (coordinateSup S Tg (kummerCoordinates S Tg e y2)) ≤
        coordinateSup S Tg (kummerCoordinates S Tg e y1) + coordinateSup S Tg (kummerCoordinates S Tg e y2) :=
      max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)
    exact_mod_cast h.trans h2
  neg' x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_neg, kummerMaxNormFun_mk, kummerMaxNormFun_mk, map_neg, coordinateSup_neg]
  mul_le' x y := by
    obtain ⟨y1, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y2, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, kummerMaxNormFun_mk, kummerMaxNormFun_mk, kummerMaxNormFun_mk]
    exact_mod_cast coordinateSup_mul S Tg e he1 y1 y2

variable (he1 : ∀ t : Tg, ‖((e (Multiplicative.ofAdd t) : Kˣ) : K)‖ = 1)

theorem kummerMaxNorm_mk (y : AddMonoidAlgebra K ↥(S.lat n)) :
    kummerMaxNorm S Tg e he1 (Ideal.Quotient.mk (kummerRelationIdeal S Tg e) y) =
      ((Finset.univ.sup fun c => ‖kummerCoordinates S Tg e y c‖₊ : NNReal) : ℝ) :=
  kummerMaxNormFun_mk S Tg e y

theorem kummerMaxNorm_one : kummerMaxNorm S Tg e he1 1 = 1 := by
  rw [← map_one (Ideal.Quotient.mk (kummerRelationIdeal S Tg e)), one_def]
  show kummerMaxNormFun S Tg e _ = 1
  rw [kummerMaxNormFun_mk, kummerCoordinates_single, coordinateSup_single, one_mul]
  have := he1 (subCosetRepresentative S Tg 0)
  rw [← coe_nnnorm] at this
  exact_mod_cast this

theorem isNonarchimedean_kummerMaxNorm : IsNonarchimedean (kummerMaxNorm S Tg e he1) := by
  intro x y
  obtain ⟨y1, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y2, rfl⟩ := Ideal.Quotient.mk_surjective y
  show kummerMaxNormFun S Tg e _ ≤ max (kummerMaxNormFun S Tg e _) (kummerMaxNormFun S Tg e _)
  rw [← map_add, kummerMaxNormFun_mk, kummerMaxNormFun_mk, kummerMaxNormFun_mk, map_add]
  have h := coordinateSup_add S Tg (kummerCoordinates S Tg e y1) (kummerCoordinates S Tg e y2)
  exact_mod_cast h

theorem kummerMaxNorm_smul (c : K) (x : AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e) :
    kummerMaxNorm S Tg e he1 (c • x) = ‖c‖ * kummerMaxNorm S Tg e he1 x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : c • Ideal.Quotient.mk (kummerRelationIdeal S Tg e) y = Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (c • y) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk K, map_smul]
  show kummerMaxNormFun S Tg e _ = ‖c‖ * kummerMaxNormFun S Tg e _
  rw [h, kummerMaxNormFun_mk, kummerMaxNormFun_mk, kummerCoordinates_smul, coordinateSup_smul]
  push_cast
  rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
