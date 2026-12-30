import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.CharacterSumTrace
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.TeichmullerTrace
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Tori
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.UnitRoot
noncomputable section
open Classical Fintype MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open DworkRamifiedWittVectors TorusFixedPointSum DworkCharacterSumTrace DworkTeichmullerTrace HE HR DegreeCharacterDensity
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [hp : Fact C.p.Prime] {S : ValuationSubringSet K} {e : ℕ}
private theorem fn (h : IsAdmissibleCurveCoordinates C ka S) (he : 1 ≤ e) {c : Cl K} (hc : Fx C e c) (u : Fin 1 × Fin C.m →₀ ℕ) : ∃ a : RegularFixedFunctions C S e, ∀ n, ∀ z ∈ RationalChartPoints C S n, ∀ f, Val C S e z 0 f →
    f a = c * u.prod fun i k => z i.2 ^ k := by
  have hk : c ∈ kSet (K := K) C.p := ⟨_, Nat.mul_pos (chr h).2.2 he, hc⟩
  let t : Fin C.m → RegularFixedFunctions C S e := fun i => ⟨algebraMap K _ (C.t i), mem_regularFixedFunctions_iff.2 ⟨fun s hs => (h.2.2.2.2.2.1 _ hs).1 i, fun g _ => g.commutes _⟩⟩
  refine ⟨⟨c, mem_regularFixedFunctions_iff.2 ⟨fun s _ => (s.valuation_le_one_iff _).1 (TestFunctionExceptionalSet.k_le s hk), fun g hg => mem_gc.1 hg c hc⟩⟩ * u.prod fun i k => t i.2 ^ k, fun n z hz f hf => ?_⟩
  obtain ⟨s, hs, hS⟩ := hz.1
  obtain ⟨r, -, r2⟩ := exists_residue_ringHom_mem_constants h s hs.1
  have v := dworkApproximation_val h he hs hS r2 hf
  simp only [mul_zero, pow_zero, pow_one] at v
  rw [map_mul, map_finsuppProd, v, r2 _ c hk (by simp)]
  simp only [map_pow]
  simp only [v, fun i => r2 ⟨t i, (mem_regularFixedFunctions_iff.1 (t i).2).1 s hS⟩ _ (hs.2 i).1 (hs.2 i).2]
private def tv {σ : Type} (T : Term C e σ) (n : ℕ) (x : σ → Cl K) : HR.Qb := ∑ᶠ (z : Fin T.M → Cl K) (_ : ∀ i, Fx C n (z i) ∧ z i ≠ 0),
  (T.L.map fun y => y.1 (∑ i ∈ Finset.range (C.f * n), WittVector.teichmuller C.p ((eval (Sum.elim x z) y.2) ^ (C.p ^ i)))).prod
private theorem one (h : IsAdmissibleCurveCoordinates C ka S) (he : 1 ≤ e) (j : HR.Qb →+* PadicAlgCl C.p) (T : Term C e (Fin 1 × Fin C.m)) (hT : ∀ y ∈ T.L, ∃ u c, y.2 = monomial u c) :
    ∃ E em Φ, IsIntegralEisensteinEmbedding C e E em ∧ Dec (AdjoinRoot.root _) Φ ∧ IsTraceFunctionOf C S e E em Φ fun n z => j (tv T n fun u => z u.2) / ((C.p ^ (C.f * n) - 1 : ℕ) : PadicAlgCl C.p) ^ T.M := by
  have := charP_cl_of_ok h
  have hr := Nat.mul_pos (chr h).2.2 he
  have := finite_frobeniusFixedConstants hr
  obtain ⟨-, -, hb, -, hv⟩ := perfectRingExhaustion_holds ka K C S e h he
  choose d c hd using fun k : Fin T.L.length => hT T.L[k] (List.getElem_mem _)
  choose J hJ using fun k : Fin T.L.length => (T.hL T.L[k] (List.getElem_mem _)).1
  choose a ha using fun k => fn h he (c := c k) (by simpa only [hd k, coeff_monomial, if_true] using (T.hL T.L[k] (List.getElem_mem _)).2 (d k))
    (Finsupp.sumFinsuppEquivProdFinsupp (d k)).1
  have hJ' : ∀ (k : Fin T.L.length) w, (T.L[k]).1 (C.p ^ (∑ k, J k + 1) • w) = 1 := fun k w => by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum (f := J) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (Nat.le_add_right _ 1))
    rw [hi, pow_add, mul_smul, hJ]
  generalize ∑ k, J k = J at hJ'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot HR.Qb (C.p ^ (J + 1))
  choose m _ hm using fun k : Fin T.L.length => hζ.eq_pow_of_pow_eq_one (ξ := (T.L[k]).1 1) (by rw [← AddChar.map_nsmul_eq_pow, hJ'])
  obtain ⟨N, hN⟩ := Finite.exists_le fun k => 2 * (∑ a, d k (Sum.inr a)) * C.p ^ (C.f * e)
  obtain ⟨E, em, hE, e1, e2, e3⟩ := cyc (FrobeniusFixedConstants₂ C e) J N.succ_pos (hζ.map_of_injective j.injective)
  obtain ⟨Φ, hΦ, H⟩ := core (Ω := Cl K) (J := J + 1) hE (dg _ d1_holds hE _ (hb S)) hr a (fun k i => d k (Sum.inr i)) (fun k => (la C.p E _ ^ N.succ + 1) ^ m k)
    (fun k => by rw [pow_right_comm, e3, one_pow]) fun k => (pow_dvd_pow _ (Nat.succ_le_succ (hN k))).trans (by
      simpa using sub_dvd_pow_sub_pow (la C.p E (ZMod C.p) ^ N.succ + 1) 1 (m k))
  refine ⟨E, em, Φ, ⟨hE, e1⟩, hΦ, fun n hn hen z hz => ?_⟩
  obtain ⟨v1, v2⟩ := hv n hn hen z hz
  obtain ⟨f, hf, -⟩ := v1 0
  have hrn := Nat.mul_pos (chr h).2.2 hn
  have hq := Nat.one_lt_pow hrn.ne' hp.out.one_lt
  obtain ⟨t, ht⟩ := exists_nat_teichmuller_trace_congr (p := C.p) (Cl K) (C.f * n) (J + 1)
  have := (dg _ d1_holds hE (ZMod C.p) PerfectRing.bijective_frobenius).isAdicComplete₃
  obtain ⟨w, hw⟩ := ((isUnit_of_dvd_sub_of_isAdicComplete (la C.p E (ZMod C.p)) (y := (C.p ^ (C.f * n) - 1 : ℕ)) isUnit_one.neg (by
    rw [Nat.cast_sub hq.le]; simpa using (la_dvd_prime hE).pow hrn.ne')).pow T.M).exists_left_inv
  refine ⟨ct E _ (w * ∑ y ∈ piFinset (fun _ : Fin T.M => (ff C.p (Cl K) (C.f * n)).erase 0), ∏ k, ((la C.p E _ ^ N.succ + 1) ^ m k) ^ t (f (a k) * ∏ i, y i ^ d k (Sum.inr i))),
    ?_, fun N' => (H N').imp fun h₀ H h' hh F I hF hI => ?_⟩
  · have := congrArg (em.comp (ct E _)) hw
    rw [map_mul, map_pow, map_natCast, map_one] at this
    dsimp only
    rw [map_mul, map_mul, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left this, tv,
      finsum_forall_eq_sum_piFinset ((ff C.p (Cl K) (C.f * n)).erase 0) (fun x => Fx C n x ∧ x ≠ 0) fun x => by rw [Finset.mem_erase, mem_finiteSubfieldFinset_iff hrn, and_comm]; rfl]
    refine congrArg _ ?_
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Fin.prod_univ_fun_getElem, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨b, hb⟩ := ht (f (a k) * ∏ i, y i ^ d k (Sum.inr i)) (by
      rw [mul_pow, (v2 0 f f hf hf _).2, ← Finset.prod_pow]
      exact congrArg _ (Finset.prod_congr rfl fun a _ => by rw [pow_right_comm, (mem_finiteSubfieldFinset_iff hrn).1 (Finset.mem_of_mem_erase (mem_piFinset.1 hy a))]))
    change _ = j ((T.L[k]).1 (∑ i ∈ _, WittVector.teichmuller C.p (eval _ (T.L[k]).2 ^ _)))
    rw [hd, eval_monomial_sum_variables, ← ha k n z hz f hf, eq_add_of_sub_eq hb, AddChar.map_add_eq_mul, ← Nat.cast_pow, ← nsmul_eq_mul, hJ', one_mul, ← nsmul_one,
      AddChar.map_nsmul_eq_pow, ← hm]
    simp only [map_pow, map_add, map_one, ramifiedWittMap_root, e2]
  · choose g g1 g2 using hF
    have en : C.f * e * (n / e) = C.f * n := by rw [mul_assoc, Nat.mul_div_cancel' hen]
    have g0 : g 0 = f := RingHom.ext fun x => by simpa using (v2 _ f _ hf (g1 0) x).1
    have := @H h' hh (fun a b => Classical.propDecidable _) g (n / e) (Nat.div_pos (Nat.le_of_dvd hn hen) he) (fun i x => by rw [g0, mul_assoc]; exact (v2 _ f _ hf (g1 i) x).1)
      (fun x => by rw [g0, en]; exact (v2 0 f f hf hf x).2) t (by rwa [en])
    have hw' := congrArg (ct E (Cl K)) hw
    rw [map_mul, map_pow, map_natCast, map_one] at hw'
    obtain rfl : F = fun i => mp E (g i) := funext fun i => ext' E ((g2 i).1.trans (ramifiedWittMap_root E _).symm) fun w => ((g2 i).2 w).trans (mp_of ..).symm
    have := this.mul_left (ct E (Cl K) w)
    rw [en, g0, mul_sub, ← mul_assoc, hw', one_mul, ← map_mul] at this
    rw [ext' E (hI.1.trans (ramifiedWittMap_root E _).symm) fun w => (hI.2 w).trans (mp_of ..).symm, ramifiedWittMap_constant]
    exact this
theorem d2_holds : D2 := by
  intro ka K _ _ _ C hp S e h he j g ⟨L, hL⟩
  choose L' l1 l2 using tor_holds ka K C S e h he (Fin 1 × Fin C.m)
  set U := L.flatMap L' with hU
  have p0 : (C.p : HR.Qb) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let q := (equivFin ((i : Fin U.length) × Fin ((U[i]).M + 1))).symm
  let a : (i : Fin U.length) × Fin ((U[i]).M + 1) → HR.Qb := fun x => (U[x.1]).a * ((-1) ^ ((U[x.1]).M - x.2) * (U[x.1]).M.choose x.2)
  let ga : (i : Fin U.length) × Fin ((U[i]).M + 1) → HR.Qbˣ := fun x => (U[x.1]).ga * Units.mk0 _ p0 ^ (x.2 * (C.f * e))
  let G : Fin U.length → ℕ → ClosureCoordinateTuple C → PadicAlgCl C.p := fun i n z => j (tv U[i] n fun u => z u.2) / ((C.p ^ (C.f * n) - 1 : ℕ) : PadicAlgCl C.p) ^ (U[i]).M
  refine ⟨_, fun x => a (q x), fun x => ga (q x), fun x => G (q x).1, fun x => ⟨?_, one h he j _ fun y hy => ?_⟩, fun n hn hen z hz => ?_⟩
  · exact mul_mem (Term.ha _) (mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _))
  · obtain ⟨T, -, hT⟩ := List.mem_flatMap.1 (List.getElem_mem (q x).1.2)
    obtain ⟨u, c, e, -⟩ := l1 T _ hT y hy
    exact ⟨u, c, e⟩
  have hq := Nat.one_lt_pow (Nat.mul_pos (chr h).2.2 hn).ne' hp.out.one_lt
  have : g n (fun _ => z) = (U.map fun T => T.a * (T.ga : HR.Qb) ^ (n / e) * tv T n fun u => z u.2).sum := by
    rw [hL n hn hen _ fun _ => hz, hU, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    exact congrArg _ (List.map_congr_left fun T _ => l2 T n hn hen _ fun u => hz.2 u.2)
  rw [this, ← Fin.sum_univ_fun_getElem, map_sum, q.sum_comp fun x => j (a x * (ga x : HR.Qb) ^ (n / e)) * G x.1 n z, sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← map_sum, Finset.sum_congr rfl (g := fun k : Fin ((U[i]).M + 1) => (U[i]).a * ((U[i]).ga : HR.Qb) ^ (n / e) *
    (((C.p : HR.Qb) ^ (C.f * n)) ^ (k : ℕ) * (-1) ^ ((U[i]).M - k) * (U[i]).M.choose k)) fun k _ => by
      simp only [a, ga, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, mul_pow, ← pow_mul]
      rw [mul_assoc _ _ (n / e), mul_assoc _ _ (n / e), Nat.mul_div_cancel' hen]; ring, ← Finset.mul_sum,
    ← Finset.sum_range fun k => ((C.p : HR.Qb) ^ (C.f * n)) ^ k * (-1) ^ ((U[i]).M - k) * (U[i]).M.choose k, ← add_pow,
    show (C.p : HR.Qb) ^ (C.f * n) + -1 = (C.p ^ (C.f * n) - 1 : ℕ) by rw [Nat.cast_sub hq.le]; push_cast; ring, map_mul, map_mul j _ (_ ^ (U[i]).M), map_pow j _ (U[i]).M, map_natCast,
    mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))]
  rfl
end PadicSections.G.FunctionFieldLanglands.DworkTheory
