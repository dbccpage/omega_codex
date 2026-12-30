import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.RationalPointTerms
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.PartialFrobeniusOrbits
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.TraceExpansion
noncomputable section
open Classical MvPolynomial Filter
namespace PadicSections.G.FunctionFieldLanglands
open HE LocalSystemEquidistribution ArtinSchreierMonodromy LocalSystemNormalization FrobeniusElementExistence₄ RealPushforwardPurity ProductConstantExtension ProductIrreducibleLimit TwistedCharacters ClosedCurveOfChart ProductRationalTerms PartialFrobeniusOrbits TraceExpansion
section
variable {l : ℕ} [Fact l.Prime] {K : Type} [Field K] {C : CoordinateChart K} {S S' : ValuationSubringSet K}
private theorem restrict_ev_eq (R : Sys C l S) (h : S ⊆ S') : (rs R h).ev = R.ev := by
  ext1 n; ext1 z; unfold Sys.ev; rfl
private theorem tr_rs_eq (R : Sys C l S) (h : S ⊆ S') : (rs R h).tr = R.tr := by
  ext1 n; ext1 z; rw [Sys.tr, Sys.tr, restrict_ev_eq]
private theorem pure_rs_of_pure {R : Sys C l S} (h : S ⊆ S') (hR : R.Pure) : (rs R h).Pure := fun io n z hz => by
  rw [restrict_ev_eq]; exact hR io n z (mem_XQ_of_subset h hz)
end
theorem hProd_of : TeichmullerTraceCharacters → RPush → Pts → Cheb → Clf → Kep → Rig → EquidistributionPlaceCorrespondence → CutE → ConjugateInductionRestriction → HAv → MergeForAll → VirtualProductForAll := by
  intro hart hpu hp hc hf hk hr hd hce hx hav hmr l _ ka K _ _ _ C _ S j s b h ok hl hb1 ⟨L, hL⟩ hinv
  have := ok.2.2.1
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq ((C.p ^ C.f : ℕ) : PadicAlgCl l) two_pos
  have hA : ∀ S', S ⊆ S' → S'.Finite → PointsAndPlaces l ka C S' := fun S' a b => hav l ka K C S' j sq (admissibleChart_mono ok a b) hl hsq
  have hA0 := hA S le_rfl ok.2.2.2.2.1
  let kb := AlgebraicClosure ka
  have hb : Base ka kb l := ⟨this, inferInstance, fun e => by
    have := Fintype.ofFinite ka
    have h1 := (prime_dvd_char_iff_dvd_card (R := ka) l).1 (by rw [CharP.ringChar_of_prime_eq_zero Fact.out e])
    rw [← Nat.card_eq_fintype_card, ok.2.1] at h1
    exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out ok.1).1 ((Fact.out : l.Prime).dvd_of_dvd_pow h1))⟩
  let j₀ : kb →ₐ[ka] Cl K := IsAlgClosed.lift
  obtain ⟨Y, _, hY, P1, P2, P3⟩ := setup (j := j₀) hp hd hce ok hl hA hb
  have hs := hY.st
  have P2' : ∀ S₁ : ValuationSubringSet K, S₁.Finite → ∀ᶠ x : CartesianPowerSet Y s in gen _, ∀ n, 1 ≤ n → Rat n (pt ka x) → ∀ i, J j₀ x i ∈ RationalChartPoints C S₁ n := fun S₁ hS => by
    filter_upwards [eventually_all.2 fun i => (tendsto_proj_generic i).eventually (P2 S₁ hS)] with x hx n hn hr i using hx i n hn (rational_proj_of_rational hr i)
  have up : ∀ i m (x : CartesianPowerSet Y s), J j₀ (fr hs (Pi.single i m) x) = Function.update (J j₀ x) i (th C m (J j₀ x i)) := fun i m x => funext fun i' => by
    rw [J_fr j₀ ok]
    by_cases e : i' = i
    · subst e; simp
    · simp [e, th_zero]
  let Λ := (Subring.closure {x : HR.Qb | ∃ n, 1 ≤ n ∧ x ^ n = 1}).map j
  obtain ⟨a₁, -, ha₁, -⟩ := (hp ka kb l (V ka (CartesianPowerSet Y s)) hb inferInstance).1 1 one_ne_zero
  obtain ⟨a, ha⟩ := lsum ha₁ L _ fun T _ => PointSums.term (Λ := Λ) hart hpu hb ok j j₀ (fun a h => ⟨a, h, rfl⟩) T (vanishingIdeal ka (CartesianPowerSet Y s))
  obtain ⟨ι, _, R, co, ga, m1, m2, m3⟩ := merge hp hb ha
  have G1 : ∀ᶠ x : CartesianPowerSet Y s in gen _, ∀ n, 1 ≤ n → Rat n (pt ka x) → j (h n (J j₀ x)) = ∑ t, co t * ga t ^ n * (R t).tr n (pt ka x) := by
    filter_upwards [gen_ne ha.1.1, P2' S ok.2.2.2.2.1] with x x1 x2 n hn hr
    rw [← m3 n hn _ ⟨x1, hr⟩, hL n hn (one_dvd _) _ (x2 n hn hr), map_list_sum, List.map_map]
    simp only [pt_mk, aeval_X]
    rfl
  choose m hm hkp using fun i => exists_multiple_each_trace_of_twisted_sum (h := hs) (e := Pi.single i b) hp hc hk hb hY ha.1 R co ga (fun t => (m1 t).1) m2 (by
    filter_upwards [G1, (tend_fr hs hb (Pi.single i b)).eventually G1, P2' S ok.2.2.2.2.1] with x x1 x2 x3 n hn hr
    rw [← x1 n hn hr, ← x2 n hn (rat_fr _ _ hr), up, hinv n hn _ (x3 n hn hr)])
  choose c ze St W t1 t2 t3 t4 t5 t6 t7 using fun t => term j₀ hp hc hk hr hf ok hb hY hs P2 P3 ha.1 (m1 t).1.1 fun i =>
    ⟨m i * b, Nat.mul_pos (hm i) hb1, by rw [← smul_eq_mul, Pi.single_smul']; exact hkp i t⟩
  choose co' c1 c2 using fun t => Subring.mem_map.1 (m1 t).2.1
  have f1 : (S ∪ ⋃ t, St t).Finite := ok.2.2.2.2.1.union (Set.finite_iUnion t4)
  have f2 : ∀ t, St t ⊆ S ∪ ⋃ t, St t := fun t => (Set.subset_iUnion St t).trans Set.subset_union_right
  have f3 : S ⊆ S ∪ ⋃ t, St t := Set.subset_union_left
  generalize (S ∪ ⋃ t, St t) = S₁ at f1 f2 f3
  have hA1 := hA _ f3 f1
  obtain ⟨N, T, P, r1, r2, r3⟩ := asm hx (admissibleChart_mono ok f3 f1) hl hA1 (hmr l ka K C S₁ j sq (admissibleChart_mono ok f3 f1) hl hsq) j (by
      obtain ⟨_, ⟨y, hy, h0⟩, h1⟩ := P2 S₁ f1
      obtain ⟨n, hn, hr⟩ := ex_rat hb (pt ka (⟨y, hy⟩ : Y))
      exact ⟨n, hn, _, h1 ⟨y, hy⟩ h0 n hn hr⟩) co' ga ze c (fun t i => rs (W t i) (f2 t)) (fun t => ⟨c1 t, t1 t⟩) (fun t => ⟨(m1 t).1.2.2, (m1 t).2.2, t2 t, t3 t⟩)
    (fun t i => ⟨(t5 t i).1, (t5 t i).2.1, pure_rs_of_pure _ (t5 t i).2.2⟩) fun t L => by simp only [tr_rs_eq]; exact t7 t L S₁ f1
  simp only [tr_rs_eq] at r3
  let p : ℕ → (Fin s → ClosureCoordinateTuple C) → Prop := fun n x => j (h n x) = ∑ I : Fin s → Fin N, j (exponentialPolynomialValue (P I) (n / Finset.univ.lcm fun i => (T (I i)).c)) * ∏ i, (T (I i)).tr n (x i)
  have G2 : ∀ᶠ x : CartesianPowerSet Y s in gen _, ∀ n, 1 ≤ n → Rat n (pt ka x) → p n (J j₀ x) := by
    filter_upwards [G1, eventually_all.2 t6, P2' S₁ f1] with x x1 x2 x3 n hn hr
    refine ((x1 n hn hr).trans (Finset.sum_congr rfl fun t _ => ?_)).trans (r3 n hn _ (x3 n hn hr))
    rw [x2 t n hn hr, c2]
  obtain ⟨F, q, F1, F2, F3, F4⟩ : ∃ (F : MvPolynomial (Fin s × Fin C.m) kb) (q : Y → Prop), (∀ᶠ x : CartesianPowerSet Y s in gen _, aeval x.1 F ≠ 0) ∧ (s ≤ 2 → F = 1) ∧ (∀ᶠ y in gen Y, q y) ∧
      ∀ x : CartesianPowerSet Y s, (∀ i, q (pr i x)) → aeval x.1 F ≠ 0 → ∀ n, 1 ≤ n → Rat n (pt ka x) → (∀ i, J j₀ x i ∈ RationalChartPoints C S₁ n) → p n (J j₀ x) := by
    by_cases h2 : s ≤ 2
    swap
    · obtain ⟨F, F1, F2⟩ := G2
      exact ⟨F, fun _ => True, ⟨F, F1, fun _ h => h⟩, fun h => (h2 h).elim, Eventually.of_forall fun _ => trivial, fun x _ h n hn hr _ => F2 x h n hn hr⟩
    obtain ⟨q, q1, q2⟩ := two hb hs (Nat.mul_pos hb1 (Finset.one_le_prod' (s := Finset.univ) fun i _ => (T i).hc)) h2 G2
    refine ⟨1, q, Eventually.of_forall fun _ => by simp, fun _ => rfl, q1, fun x hq _ n hn hr hx => ?_⟩
    rcases q2 x hq with H | ⟨i, k, H⟩
    · exact H n hn hr
    have H := H n hn (rat_fr _ _ hr)
    rw [up] at H
    generalize J j₀ x = z at H hx
    have e : ∀ k, h n (Function.update z i (th C (b * k) (z i))) = h n z := fun k => by
      induction k with
      | zero => simp [th_zero]
      | succ k ih =>
        rw [← ih, ← hinv n hn (Function.update z i (th C (b * k) (z i))) (fun i' => mem_XQ_of_subset f3 (by
          by_cases e : i' = i
          · subst e; simpa using th_mem hA1 hn (hx i') _
          · simpa [e] using hx i')) i]
        simp [th_add, mul_add, add_comm]
    simp only [p] at H ⊢
    rw [← e, ← mul_assoc, H]
    refine Finset.sum_congr rfl fun I _ => congrArg _ (Finset.prod_congr rfl fun i' _ => ?_)
    by_cases e : i' = i
    · subst e
      rw [Function.update_self]
      exact tr_per hA1 _ hn (hx _) (((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).mul_left b).mul_right k)
    · rw [Function.update_of_ne e]
  obtain ⟨S', s1, s2, s3⟩ := P1 q F3 S₁ f1
  have s4 : S₁ ⊆ S' := Set.subset_union_right.trans s1
  have ev : ∀ x : CartesianPowerSet Y s, eval (fun u => J j₀ x u.1 u.2) (map j₀.toRingHom F) = j₀ (aeval x.1 F) := fun x =>
    (eval_map _ _ _).trans (eval₂_comp_left j₀.toRingHom (RingHom.id _) x.1 F).symm
  refine ⟨S', N, fun i => rs (T i) s4, P, map j₀.toRingHom F, f3.trans s4, s2, ⟨fun i => ⟨(r1.1 i).1, pure_rs_of_pure _ (r1.1 i).2⟩, r1.2⟩, r2,
    fun h => by rw [F2 h, map_one], ?_, fun n hn x hx hF => ?_⟩
  · obtain ⟨_, ⟨y, hy, h0⟩, h1⟩ := F1.and (P2' S' s2)
    obtain ⟨n, hn, hr⟩ := ex_rat hb (pt ka (⟨y, hy⟩ : CartesianPowerSet Y s))
    exact ⟨n, _, hn, (h1 ⟨y, hy⟩ h0).2 n hn hr, by rw [ev]; exact (map_ne_zero j₀).2 (h1 ⟨y, hy⟩ h0).1⟩
  choose y y1 y2 using fun i => s3 n hn _ (hx i)
  let w : CartesianPowerSet Y s := ⟨fun u => (y u.1).1 u.2, fun i => (y i).2⟩
  obtain rfl : J j₀ w = x := funext y1
  simp only [tr_rs_eq]
  refine F4 w y2 (fun e => hF (by rw [ev, e, map_zero])) n hn (rat_pt.2 fun u => j₀.injective ?_) fun i => mem_XQ_of_subset s4 (hx i)
  have := (hx u.1).2 u.2
  rw [Fx, pow_mul, ← ok.2.1] at this
  exact (map_pow j₀ _ _).trans this
end PadicSections.G.FunctionFieldLanglands
