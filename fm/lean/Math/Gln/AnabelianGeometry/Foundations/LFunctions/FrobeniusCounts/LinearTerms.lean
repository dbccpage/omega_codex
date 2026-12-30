import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.SecondReduction
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.ConductorBound
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR CosetSums BrauerInductionTensorProduct FiniteQuotientRepresentations
variable {l : ℕ} [Fact l.Prime] {K : Type} [Field K] {H H' : Subgroup (GK K)}
def HasLinearPart₂ (P : (PadicAlgClosure₃ l)[X]) (a : PadicAlgClosure₃ l) : Prop := P.coeff 0 = 1 ∧ P.coeff 1 = -a
theorem hasLinearPart_mul {P Q : (PadicAlgClosure₃ l)[X]} {a b : PadicAlgClosure₃ l} (h : HasLinearPart₂ P a) (h' : HasLinearPart₂ Q b) : HasLinearPart₂ (P * Q) (a + b) :=
  ⟨by rw [mul_coeff_zero, h.1, h'.1, mul_one], by rw [mul_coeff_one, h.1, h.2, h'.1, h'.2]; ring⟩
theorem hasLinearPart_prod {ι : Type} (S : Finset ι) {P : ι → (PadicAlgClosure₃ l)[X]} {a : ι → PadicAlgClosure₃ l} (h : ∀ i, HasLinearPart₂ (P i) (a i)) :
    HasLinearPart₂ (∏ i ∈ S, P i) (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => simp [HasLinearPart₂, coeff_one]
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact hasLinearPart_mul (h i) ih
theorem hasLinearPart_ik_iy [H'.FiniteIndex] {κ : GK K → (PadicAlgClosure₃ l)[X]} {y : GK K → PadicAlgClosure₃ l} (h : ∀ g, HasLinearPart₂ (κ g) (y g)) (g : H) :
    HasLinearPart₂ (ik H' H κ g) (iy H y H' g) := by
  have := Fintype.ofFinite (H ⧸ H'.subgroupOf H)
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (H ⧸ H'.subgroupOf H))
  have key : ∀ a : H ⧸ H'.subgroupOf H, a.out.1⁻¹ * g * a.out.1 ∈ H' ↔ g • a = a := fun a => by
    conv_rhs => rw [← MulAction.Quotient.mk_smul_out, eq_comm]; lhs; rw [← a.out_eq']
    rw [QuotientGroup.eq, mul_assoc]; rfl
  rw [iy_eq_cs_zx_conj, cs, ik, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, ← Fintype.sum_of_injective
    (ι := MulAction.orbitRel.Quotient (Subgroup.zpowers g) (H ⧸ H'.subgroupOf H)) Quotient.out Quotient.out_injective _ _ ?_ fun _ => rfl]
  · refine hasLinearPart_prod _ fun o => ?_
    have h0 : 0 < Function.minimalPeriod (g • ·) o.out := NeZero.pos _
    refine ⟨by rw [coeff_expand h0]; simpa using (h _).1, ?_⟩
    rw [coeff_expand h0, zx, key]
    simp only [Nat.dvd_one]
    by_cases e : Function.minimalPeriod (g • ·) o.out = 1
    · rw [if_pos e, if_pos (c := g • o.out = o.out) (Function.minimalPeriod_eq_one_iff_isFixedPt.1 e), e]; simpa using (h _).2
    · rw [if_neg e, if_neg (c := g • o.out = o.out) (mt Function.minimalPeriod_eq_one_iff_isFixedPt.2 e), neg_zero]
  · intro c hc
    refine zx_of_not_mem fun e => hc ⟨Quotient.mk _ c, ?_⟩
    obtain ⟨⟨a, ha⟩, hk⟩ := MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel (Subgroup.zpowers g) _) c)
    exact hk.symm.trans ((Subgroup.zpowers_le (H := MulAction.stabilizer H c)).2 ((key c).1 e) ha)
theorem hasLinearPart_trace {d : ℕ} (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (g : GK K) : HasLinearPart₂ (k2 f (o1 1) g) (f g).trace :=
  ⟨by rw [coeff_zero_eq_eval_zero]; simp [k2], by simp [k2, o1, Matrix.trace_kronecker]⟩
theorem frobeniusCount_four_implication_holds : FrobeniusCountOfMonomiality := by
  intro hB hM l p _ ka K _ _ _ _ H N d f hN hf h1
  have := LocalFrobenius.fi (H := N.toSubgroup) N.isOpen
  obtain ⟨n, Hs, μ, A, a1, a2⟩ := br l hB N.toSubgroup H hN
  choose m U χ e M b1 b2 using fun i => mo hM (SecondReduction.rg l) (a1 i).1 (a1 i).2.2.1
    (rn_sc (a1 i).2.2.2.1 (isMultiplicativeOn_of_le hf (a1 i).2.1) fun g hg => ⟨(a1 i).2.2.2.2 g hg, h1 g hg⟩)
  have f1 := fun i => Subgroup.finiteIndex_of_le (a1 i).1
  have f2 := fun i j => Subgroup.finiteIndex_of_le (b1 i j).1
  have hm : ∀ i j, IsMultiplicativeOn₄ (U i j) (o1 (up (PadicAlgClosure₃ l) (χ i j))) := fun i j => by
    have m := isMultiplicativeOn_rankOne_iff.1 (b1 i j).2.2.2.1.1
    exact isMultiplicativeOn_rankOne_iff.2 ⟨by simp [up, m.1], fun x a y b => by simp [up, m.2 x a y b]⟩
  have c : ∀ i g, iy H (fun g => (sc (fun g => algebraMap _ (PadicAlgClosure₃ l) (μ i g)) f g).trace) (Hs i) g =
      ∑ q : Σ j, Fin (e i j), iy H (up (PadicAlgClosure₃ l) (χ i q.1)) (U i q.1) g := fun i g => by
    simp only [← iy_iy_eq_of_le (b1 i _).2.1 (a1 i).2.1 (character_conj_eq_of_isMultiplicativeOn (hm i _))]
    rw [← iy_finset_sum]
    refine iy_congr fun x hx => ?_
    have q := (hasLinearPart_trace (sc (fun g => algebraMap _ (PadicAlgClosure₃ l) (μ i g)) f) x).2
    rw [b2 i _ _ (hm_o1_one _) ⟨x, hx⟩, (hasLinearPart_prod _ fun j => hasLinearPart_ik_iy (hasLinearPart_trace _) _).2, neg_inj] at q
    rw [← q, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Eq.trans ?_ (iy_finset_sum (H' := U i j) _ fun _ : Fin (e i j) => up (PadicAlgClosure₃ l) (χ i j))
    exact iy_congr fun z hz => by simp [sc, up, ConductorBound₂.ba1 (b1 i j).2.2.2.1 z hz, mul_comm]
  let E := (Fintype.equivFin (Σ i, Σ j, Fin (e i j))).symm
  refine ⟨_, fun k => U (E k).1 (E k).2.1, fun k => up _ (χ (E k).1 (E k).2.1), Finset.univ.filter fun k => (E k).1 ∈ A,
    fun k => ⟨(b1 _ _).1, (b1 _ _).2.1.trans (a1 _).2.1, hm _ _, fun g hg => by simp [up, ((b1 _ _).2.2.2.2 g hg).1]⟩, fun g hg => ?_⟩
  have q := congrArg (coeff · 1) (a2 (PadicAlgClosure₃ l) _ _ f _ hf (hm_o1_one _) ⟨g, hg⟩)
  simp only [(hasLinearPart_prod _ fun j => hasLinearPart_ik_iy (hasLinearPart_trace _) _).2,
    (hasLinearPart_mul (hasLinearPart_prod _ fun j => hasLinearPart_ik_iy (hasLinearPart_trace _) _) (hasLinearPart_trace _ _)).2, neg_inj, c] at q
  have r : ∀ S : Finset (Fin n), ∑ k ∈ Finset.univ.filter fun k => (E k).1 ∈ S, iy H (up (PadicAlgClosure₃ l) (χ (E k).1 (E k).2.1)) (U (E k).1 (E k).2.1) g =
      ∑ i ∈ S, ∑ q : Σ j, Fin (e i j), iy H (up (PadicAlgClosure₃ l) (χ i q.1)) (U i q.1) g := fun S => by
    rw [Finset.sum_sigma']
    exact Finset.sum_equiv E (by simp) fun _ _ => rfl
  rw [Finset.compl_filter]
  simp only [← Finset.mem_compl]
  rw [r, r, q]; ring
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
