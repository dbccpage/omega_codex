import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part02
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TwistingFormula
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR CosetSums LocalFrobenius
variable {l p : ℕ} [Fact l.Prime] {K : Type} [Field K] {H N : Subgroup (GK K)} {Z : ValuationSubringSet K} {n : ℕ}
theorem psm_add_multiset (A B : Multiset (PadicAlgClosure₃ l)) : psm (A + B) n = psm A n + psm B n := by simp [psm]
theorem pp_add₂ (A B : Multiset (PadicAlgClosure₃ l)) : pp (A + B) = pp A * pp B := by simp [pp]
theorem psm_and_pp_map_sum {ι : Type} (S : Finset ι) (A : ι → Multiset (PadicAlgClosure₃ l)) (φ : PadicAlgClosure₃ l → PadicAlgClosure₃ l) :
    (∀ n, psm ((∑ i ∈ S, A i).map φ) n = ∑ i ∈ S, psm ((A i).map φ) n) ∧ pp ((∑ i ∈ S, A i).map φ) = ∏ i ∈ S, pp ((A i).map φ) := by
  induction S using Finset.induction_on with
  | empty => simp [psm, pp]
  | insert i S hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, psm_add_multiset, pp_add₂, ih]
theorem exists_addMonoidHom_eq_sa [N.FiniteIndex] (hf : {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out ∣ n}.Finite) :
    ∃ φ : (GK K → PadicAlgClosure₃ l) →+ PadicAlgClosure₃ l, ∀ y, φ y = sa p H N y n := by
  refine ⟨AddMonoidHom.mk' (fun y => sa p H N y n) fun a b => ?_, fun _ => rfl⟩
  refine Eq.trans ?_ (finsum_mem_add_distrib hf)
  refine finsum_congr fun o => finsum_congr fun _ => ?_
  simp only [mn, Pi.add_apply]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]; ring
theorem sa_trace_eq_sn_trace_add_psm (hE : E1) (h0 : F0) (h1 : C1) {ka : Type} [Field ka] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (N : OpenNormalSubgroup (GK K)) (hN : N.toSubgroup ≤ H)
    (hZ : Z.Finite) {d} {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} (hf : IsMultiplicativeOn₄ H f) (a1 : ∀ g ∈ N, f g = 1) (a2 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → f g = 1) {Y : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)}
    (hY : ∀ s ≠ ⊤, IsInertiaInvariantRoots p H f s (Y s)) : ∃ R : Multiset (PadicAlgClosure₃ l), (∀ b ∈ R, ‖b‖ = 1) ∧ pp R = lc p H Z Y ∧
      pp (R.map ((p : PadicAlgClosure₃ l) / ·)) = lc p H Z (fun s => (Y s).map ((p : PadicAlgClosure₃ l) ^ dg p H s / ·)) ∧
      ∀ n, 1 ≤ n → sa p H N.toSubgroup (fun g => (f g).trace) n = sn p H Z (fun g => (f g).trace) n + psm R n := by
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hN N.isOpen
  have := fi (H := N.toSubgroup) N.isOpen
  obtain ⟨e1, e2⟩ := hE l p ka K hB H hH
  have hS := fin_r (fun H h => (hE l p ka K hB H h).2) hH hZ
  have c := fun s hs => h1 l p ka K hB H N d f s _ hN hf a1 hs (hY s hs)
  have z : ∀ s ≠ ⊤, 0 ∉ Y s := fun s hs h => by simpa using (c s hs).1 0 h
  choose! R r1 r2 using fun s hs => (h0 l _ (e2 s hs).2.1.1).1 _ (z s hs)
  have r := fun s hs => (h0 l _ (e2 s hs).2.1.1).2.2 _ _ (z s hs) (r1 s hs) (r2 s hs)
  have q := psm_and_pp_map_sum hS.toFinset (fun o => R o.out) id
  simp only [Multiset.map_id] at q
  refine ⟨∑ o ∈ hS.toFinset, R o.out, fun b hb => ?_, ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨o, ho, hb⟩ := Multiset.mem_sum.1 hb
    have hs := (hS.mem_toFinset.1 ho).1
    have := (c _ hs).1 _ (((r _ hs).2.1 b).1 hb)
    rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt (e2 _ hs).2.1.1)] at this
  · exact q.2.trans ((Finset.prod_congr rfl fun o ho => r2 _ (hS.mem_toFinset.1 ho).1).trans (finprod_mem_eq_finite_toFinset_prod _ hS).symm)
  · exact (psm_and_pp_map_sum _ _ _).2.trans ((Finset.prod_congr rfl fun o ho => (r _ (hS.mem_toFinset.1 ho).1).2.2.2 _).trans
      (finprod_mem_eq_finite_toFinset_prod _ hS).symm)
  have hT := fin e1 hn
  rw [q.1, ← finsum_mem_eq_finite_toFinset_sum, sa, sn, ← finsum_add_distrib]
  · refine finsum_congr fun o => ?_
    simp only [finsum_eq_if, IsPlaceOff, Set.mem_ofPred_eq]
    by_cases hs : o.out = ⊤
    · simp [hs]
    by_cases hz : below o.out ∈ Z
    · simp [hs, hz, (r _ hs).2.2.1, (c _ hs).2]
    have m := H.pow_mem (H.inv_mem (e2 _ hs).1) (n / dg p H o.out)
    rw [inertiaMean_eq_of_invariant fun x hx => by rw [hf.2 _ m _ hx.1, a2 x hx.1 ⟨_, ⟨hs, hz⟩, ((e2 _ hs).2.2.2.1 x).1 hx.2⟩, mul_one]]
    simp [hs, hz]
  · exact hT.subset fun o ho => by_contra fun h => ho (finsum_eq_if.trans (if_neg fun a => h ⟨a.1.1, a.2⟩))
  · exact hS.subset fun o ho => by_contra fun h => ho (finsum_eq_if.trans (if_neg h))
theorem dualityOfFrobeniusCounts_holds : DualityOfFrobeniusCounts := by
  intro hE h0 h1 h2 h3 h4 l p _ ka K _ _ _ hB H Z d f Y Yv hH hZ hf hY
  obtain ⟨S, s1, s2, -, s3, -⟩ := TwistingFormula.ker hf
  have := fi s1
  let N : OpenNormalSubgroup (GK K) := ⟨⟨S.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (S.normalCore_isClosed (S.isClosed_of_isOpen s1))⟩, S.normalCore_normal⟩
  have hN : N.toSubgroup ≤ H := S.normalCore_le.trans s2
  have a1 : ∀ g ∈ N, f g = 1 := fun g hg => s3.2 g (S.normalCore_le hg)
  clear_value N
  have := fi (H := N.toSubgroup) N.isOpen
  obtain ⟨e1, e2⟩ := hE l p ka K hB H hH
  obtain ⟨R, r1, r2, -, r3⟩ := sa_trace_eq_sn_trace_add_psm hE h0 h1 hB N hN hZ hf.1 a1 hf.2.2 fun s hs => (hY s hs).1
  obtain ⟨V, v1, -, v2, v3⟩ := sa_trace_eq_sn_trace_add_psm hE h0 h1 hB N hN hZ (hm_du hf.1) (fun g hg => by simp [du, a1 _ (inv_mem hg)])
    (fun g hg ⟨s, hs, hi⟩ => by
      simp [du, hf.2.2 _ (inv_mem hg) ⟨s, hs, ((e2 s hs.1).2.2.2.1 _).1 (inv_mem (((e2 s hs.1).2.2.2.1 _).2 hi))⟩]) fun s hs => (hY s hs).2
  obtain ⟨m, U, χ, A, c1, c2⟩ := h4 l p ka K hB H N d f hN hf.1 a1
  choose B B' b1 b2 using fun i => h3 l p ka K hB (U i) N (χ i) (c1 i).1 (c1 i).2.2.1 (c1 i).2.2.2
  have hq : ‖(p : PadicAlgClosure₃ l)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgClosure₃ l)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out hB.1).2 hB.2.1
  have q0 : (p : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 hB.1.ne_zero
  have key : ∀ (y : GK K → PadicAlgClosure₃ l) (x : Fin m → GK K → PadicAlgClosure₃ l) (φ : PadicAlgClosure₃ l → PadicAlgClosure₃ l) n, 1 ≤ n → (∀ i, IsMultiplicativeOn₄ (U i) (o1 (x i)) ∧ ∀ g ∈ N, x i g = 1) →
      (∀ g ∈ H, y g = ∑ i ∈ A, iy H (x i) (U i) g - ∑ i ∈ Aᶜ, iy H (x i) (U i) g) →
      (∀ i, sa p (U i) N.toSubgroup (x i) n = psm ((B' i).map φ) n - psm ((B i).map φ) n) → sa p H N.toSubgroup y n =
      psm ((∑ i ∈ A, B' i + ∑ i ∈ Aᶜ, B i).map φ) n - psm ((∑ i ∈ A, B i + ∑ i ∈ Aᶜ, B' i).map φ) n := fun y x φ n hn x1 x2 x3 => by
    obtain ⟨L, hL⟩ := exists_addMonoidHom_eq_sa (l := l) (N := N.toSubgroup) (fin e1 hn)
    have x4 := fun i => h2 l p ka K hB H (U i) N (x i) n (c1 i).1 (c1 i).2.1 hn fun g hg h hh => ⟨character_conj_eq_of_isMultiplicativeOn (x1 i).1 g hg h hh, fun a => by
      rw [(BrauerInductionTensorProduct.isMultiplicativeOn_rankOne_iff.1 (x1 i).1).2 g hg h hh, (x1 i).2 h a, mul_one]⟩
    rw [sa_cg (y' := ∑ i ∈ A, iy H (x i) (U i) - ∑ i ∈ Aᶜ, iy H (x i) (U i)) (fun s hs => (e2 s hs).1) fun g hg => by simpa using x2 g hg, ← hL]
    simp only [map_sub, map_sum]
    simp only [hL, x4, x3, Multiset.map_add, psm_add_multiset, (psm_and_pp_map_sum _ _ _).1, Finset.sum_sub_distrib]
    ring
  have k1 := fun n hn => key _ χ id n hn (fun i => (c1 i).2.2) c2 fun i => by simpa using (b2 i n hn).1
  have k2 := fun n hn => key (fun g => (du f g).trace) (fun i g => χ i g⁻¹) ((p : PadicAlgClosure₃ l) / ·) n hn (fun i => by
      have m := BrauerInductionTensorProduct.isMultiplicativeOn_rankOne_iff.1 (c1 i).2.2.1
      exact ⟨BrauerInductionTensorProduct.isMultiplicativeOn_rankOne_iff.2 ⟨by simp [m.1], fun g hg h hh => by rw [mul_inv_rev, m.2 _ (inv_mem hh) _ (inv_mem hg), mul_comm]⟩,
        fun g hg => (c1 i).2.2.2 _ (inv_mem hg)⟩)
    (fun g hg => by simp only [du, Matrix.trace_transpose, c2 _ (inv_mem hg), iy_inv_eq_iy_comp_inv]) fun i => (b2 i n hn).2
  have n1 : ∀ b ∈ (∑ i ∈ A, B i + ∑ i ∈ Aᶜ, B' i) + (∑ i ∈ A, B' i + ∑ i ∈ Aᶜ, B i), ‖b‖ = 1 := fun b hb => by
    simp only [Multiset.mem_add, Multiset.mem_sum] at hb b1
    rcases hb with (⟨i, -, h⟩ | ⟨i, -, h⟩) | ⟨i, -, h⟩ | ⟨i, -, h⟩ <;> exact b1 i b (by simp [h])
  generalize ∑ i ∈ A, B i + ∑ i ∈ Aᶜ, B' i = P at *
  generalize ∑ i ∈ A, B' i + ∑ i ∈ Aᶜ, B i = Q at *
  have dd : ∀ X : Multiset (PadicAlgClosure₃ l), (X.map ((p : PadicAlgClosure₃ l) / ·)).map ((p : PadicAlgClosure₃ l) / ·) = X := fun X => by
    simp [Multiset.map_map, div_div_cancel₀ q0]
  simp only [Multiset.mem_add, Multiset.map_id] at n1 k1
  refine ⟨P + R, Q, P.map ((p : PadicAlgClosure₃ l) / ·) + V, Q.map ((p : PadicAlgClosure₃ l) / ·), ⟨fun b hb => ?_, fun n hn => ?_⟩, ⟨fun b hb => ?_, fun n hn => ?_⟩, ?_⟩
  · simp only [Multiset.mem_add] at hb
    rcases hb with (h | h) | h
    exacts [n1 b (.inl h), r1 b h, n1 b (.inr h)]
  · rw [psm_add_multiset]; linear_combination k1 n hn - r3 n hn
  · simp only [Multiset.mem_add, Multiset.mem_map] at hb
    rcases hb with (⟨a, h, rfl⟩ | h) | ⟨a, h, rfl⟩
    exacts [by simp [hq, n1 a (.inl h)], v1 b h, by simp [hq, n1 a (.inr h)]]
  · rw [psm_add_multiset]; linear_combination k2 n hn - v3 n hn
  · rw [Multiset.map_add, dd, dd, pp_add₂, pp_add₂, r2, v2]; ring
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
