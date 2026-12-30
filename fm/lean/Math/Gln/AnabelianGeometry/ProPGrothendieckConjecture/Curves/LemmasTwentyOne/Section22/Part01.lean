import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open V Polynomial
section
variable {K : Type} [Field K]
theorem ae_alg {E F : Subfield K} (h : E ≤ F) {x : K} (hx : IsAlgebraic E x) : IsAlgebraic F x := by
  obtain ⟨P, h0, hP⟩ := hx
  exact ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero h0, by rw [aeval_def, eval₂_map]; exact hP⟩
theorem ae_on {E : Subfield K} {f : Cubic K} {x y : K} (h : LiesOnCubicCurve f x y) (hb : f.b ∈ E) (hc : f.c ∈ E) (hd : f.d ∈ E) (hx : x ∈ E) : IsAlgebraic E y := by
  have : y ^ 2 ∈ E := by
    rw [h.2.2]
    simp only [Cubic.toPoly, h.1, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul]
    exact E.add_mem (E.add_mem (E.add_mem (E.pow_mem hx 3) (E.mul_mem hb (E.pow_mem hx 2))) (E.mul_mem hc hx)) hd
  exact IsAlgebraic.of_pow two_pos (isAlgebraic_algebraMap (⟨_, this⟩ : E))
theorem ae_mem {I J : Type} {E : Subfield K} {g : I → J → K} {d : ℝ} {a : J → K} (h : IsPolynomialOfDegreeLE₂ (⊥ : Subring K) g d a) (hg : ∀ i j, g i j ∈ E) (j : J) : a j ∈ E := by
  obtain ⟨s, c, rfl, hs⟩ := h.eq
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, smul_eq_mul]
  exact E.sum_mem fun m hm => E.mul_mem ((bot_le : ⊥ ≤ E.toSubring) (hs m hm).1) (E.prod_mem fun i _ => E.pow_mem (hg i j) _)
theorem ae_sh {I : Type} {E : Subring K} {z x : ℤ → K} {γ : I → ℤ → K} {d : ℝ} (h : IsPolynomialOfDegreeLE₂ E (sh z) d x) (t : ℤ) : IsPolynomialOfDegreeLE₂ E (fun t : Option I × ℤ => sh (t.1.elim z γ) t.2) d (sh x t) := by
  have : IsPolynomialOfDegreeLE₂ E (fun l => sh z (t + l)) d (sh x t) := h.imp fun G o => ⟨o.1, o.2.1, fun j => by simp only [sh, o.2.2, add_assoc]⟩
  simpa using this.comp zero_le_one fun l => isPolynomialOfDegreeLE_variable (g := fun t : Option I × ℤ => sh (t.1.elim z γ) t.2) (none, t + l)
end
variable {K : Type} [NontriviallyNormedField K] {p : ℕ}
theorem ae_bd {I : Type} [Finite I] {h : I → ℤ → K} {n : ℤ} (hn : 0 < n) (hp : ∀ l i, h l (i + n) = h l i) : ∃ C, ∀ (t : I × ℤ) j, ‖sh (h t.1) t.2 j‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((Set.finite_univ.prod (Set.finite_Ico 0 n)).image fun t : I × ℤ => ‖h t.1 t.2‖).bddAbove
  refine ⟨C, fun t j => hC ⟨(t.1, (j + t.2) % n), ⟨trivial, Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, ?_⟩⟩
  have : Function.Periodic (h t.1) n := hp t.1
  simp only [sh, Int.emod_def]
  rw [mul_comm]; exact congrArg _ (by simpa using this.sub_zsmul_eq ((j + t.2) / n))
theorem subfieldClosureCondition_hull (A : Set K) : SubfieldClosureCondition p (AuxiliarySubfieldHull p A) := by
  refine ⟨?_, fun a ha => Subfield.mem_sInf.2 fun E hE => hE.2.2 a (Subfield.mem_sInf.1 ha E hE)⟩
  rw [AuxiliarySubfieldHull, Subfield.coe_sInf]; exact isClosed_biInter fun E hE => hE.2.1
theorem ae_sub (A : Set K) : A ⊆ AuxiliarySubfieldHull p A := fun _ ha => Subfield.mem_sInf.2 fun _ hE => hE.1 ha
theorem ae_le {A : Set K} {E : Subfield K} (h : A ⊆ E) (hE : SubfieldClosureCondition p E) : AuxiliarySubfieldHull p A ≤ E := sInf_le ⟨h, hE⟩
theorem ae_th {E F : Subfield K} (h : E ≤ F) {x : K} (hx : IsThinOver E x) : IsThinOver F x := fun δ hδ => (hx δ hδ).imp fun _ o => ⟨o.1, o.2.1, fun m => h (o.2.2.1 m), o.2.2.2⟩
theorem isAlgebraic_of_mem_uniformizer_field {E : Subfield K} {π x : K} (hE : SubfieldClosureCondition p E) (hπ : π ∈ E) (hx : x ∈ AuxiliaryFieldSubset π) : IsAlgebraic E x :=
  ae_alg (Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 (by simpa)) hE.1) hx
theorem ae_st {I J : Type} {π : K} {g : I → J → K}
    (cs : ∀ E x (n d : ℕ) (S : Fin n → J → K) (r : Fin n → J → K), WeightZeroSubfieldCondition p π g E → IsThinOver E x → (∀ u, IsPolynomialOfDegreeLE₂ E g d (S u) ∧ IsPolynomialOfDegreeLE₂ E g d (x • S u) ∧ IsPolynomialOfDegreeLE₂ (Subfield.closure (insert x E)) g d (r u)) → ∑ u, r u * S u = 1 →
      ∀ μ ∈ E, ‖μ * x‖ < 1 → μ * x ∈ WeightZeroConstants p π g)
    (th : ∀ E x, WeightZeroSubfieldCondition p π g E → IsThinOver E x → (∀ μ ∈ E, ‖μ * x‖ < 1 → μ * x ∈ WeightZeroConstants p π g) → WeightZeroSubfieldCondition p π g (AuxiliarySubfieldHull p (insert x E)))
    (E : Subfield K) (a : K) (n : ℕ) (e : ℝ) (S q : Fin n → J → K) (hE : WeightZeroSubfieldCondition p π g E) (ht : IsThinOver E a)
    (hS : ∀ u, IsPolynomialOfDegreeLE₂ E g e (S u) ∧ IsPolynomialOfDegreeLE₂ E g e (a • S u) ∧ IsPolynomialOfDegreeLE₂ (Subfield.closure (insert a (E : Set K))) g e (q u)) (h : ∑ u, q u * S u = 1) : ∃ F : Subfield K, WeightZeroSubfieldCondition p π g F ∧ E ≤ F ∧ a ∈ F := by
  refine ⟨_, th E a hE ht (cs E a n ⌈e⌉₊ S q hE ht (fun u => ⟨(hS u).1.le (Nat.le_ceil e), (hS u).2.1.le (Nat.le_ceil e), (hS u).2.2.le (Nat.le_ceil e)⟩) h), fun b hb => ?_, ?_⟩
  · exact ae_sub (insert a (E : Set K)) (Set.mem_insert_of_mem _ hb)
  · exact ae_sub (insert a (E : Set K)) (Set.mem_insert _ _)
theorem ae_of : R0 → T0 → T1 → T2 → NormedConstantLemma → ThinnessLemma → FourTranslatesNotCollinear → SmallConstantsWeightZero := by
  rintro r0 - t1 t2 cs th cr p K _ _ _ _ _ π hp h2 h0 h1 r d x y z ⟨oL, -, ok⟩ ⟨cy, -⟩ hx
  have p1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
  have on1 := (((cy.2.2.2.2.2 0).2.2.2.2 1 _ one_pos p1 rfl)).1
  have Lζ : d.ζ 1 ∈ AuxiliaryFieldSubset π := oL (by simp)
  have Lc : d.f.c ∈ AuxiliaryFieldSubset π := oL (by simp)
  have Ld : d.f.d ∈ AuxiliaryFieldSubset π := oL (by simp)
  have Lξ : ∀ j, d.ξ j ∈ AuxiliaryFieldSubset π := fun j => oL (by simp)
  have ab : ∀ (E : Subfield K) l, d.f.b ∈ E → d.f.c ∈ E → d.f.d ∈ E → d.u l ∈ E → IsAlgebraic E (d.b l) := fun E l a b c e =>
    ae_alg (Subfield.closure_le.2 (by simp [Set.insert_subset_iff, a, b, c, e])) (ok l).2.2.1
  have tu : ∀ (E : Subfield K) l, SubfieldClosureCondition p E → π ∈ E → IsThinOver E (d.u l) := fun E l a b => ae_th (ae_le (by simpa) a) (ok l).2.1
  have fin : ∀ E : Subfield K, SubfieldClosureCondition p E → π ∈ E → d.η 1 ∈ E → d.ζ 1 ∈ E → d.f.b ∈ E → d.f.c ∈ E → d.f.d ∈ E → (∀ l, d.u l ∈ E ∧ d.w l ∈ E ∧ d.b l ∈ E) → d.E p π ≤ E := fun E a b1 b2 b3 b4 b5 b6 b =>
    ae_le (by simp [Set.insert_subset_iff, Set.range_subset_iff, b1, b2, b3, b4, b5, b6, b]) a
  constructor
  · obtain ⟨⟨E, hE, cE, tE⟩, -⟩ := t2 p K π hp h2 h0 h1
    have πE : π ∈ E := by
      rw [← SetLike.mem_coe, hE]; exact subset_closure (isAlgebraic_algebraMap (⟨π, Subfield.subset_closure rfl⟩ : Subfield.closure {π}))
    have aE : ∀ a, IsAlgebraic E a → a ∈ E := fun a h => tE a (t0_alg h)
    have lE : ∀ a ∈ AuxiliaryFieldSubset π, a ∈ E := fun a h => aE a (isAlgebraic_of_mem_uniformizer_field cE πE h)
    have bE : d.f.b ∈ E := by rw [cy.2.1]; exact E.neg_mem (lE _ (Lξ 1))
    rw [← hE]
    refine fin E cE πE (aE _ (ae_on on1 bE (lE _ Lc) (lE _ Ld) (lE _ (Lξ 1)))) (lE _ Lζ) bE (lE _ Lc) (lE _ Ld) fun l => ?_
    have uE := tE _ (tu E l cE πE)
    exact ⟨uE, aE _ (ae_on (ok l).1 bE (lE _ Lc) (lE _ Ld) uE), aE _ (ab E l bE (lE _ Lc) (lE _ Ld) uE)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = fun t : Option (Fin r) × ℤ => sh (t.1.elim z (d.ga x y)) t.2 := ⟨_, rfl⟩
  have bd : ∃ C, ∀ i j, ‖g i j‖ ≤ C := by
    rw [hg]
    refine ae_bd (h := fun o : Option (Fin r) => o.elim z (d.ga x y)) (n := p ^ 2) (by have := hp.pos; positivity) fun l i => ?_
    obtain ⟨a, b, c, -⟩ := cy.2.2.2.2.2 i
    cases l
    · exact c
    · simp only [Option.elim, CubicLevelConstants.ga, a, b]
  rw [← hg]
  have st := ae_st (cs p K π hp h2 h0 h1 _ _ g bd) (th p K π hp h2 h0 h1 _ _ g bd)
  have s1 : ∀ (E : Subfield K) (a : K) (e : ℝ), WeightZeroSubfieldCondition p π g E → IsAlgebraic E a → (IsPolynomialOfDegreeLE₂ E g e fun _ => a) → ∃ F : Subfield K, WeightZeroSubfieldCondition p π g F ∧ E ≤ F ∧ a ∈ F := fun E a e hE ht hS => by
    refine st E a 1 e (fun _ _ => 1) (fun _ _ => 1) hE (t0_alg ht) (fun _ => ⟨isPolynomialOfDegreeLE_const (A := E.toSubring) E.one_mem hS.nonneg, ?_, ?_⟩) (by ext; simp)
    · rwa [show (a • fun _ : ℤ => (1 : K)) = fun _ => a from funext fun _ => mul_one a]
    · generalize Subfield.closure (insert a (E : Set K)) = F
      exact isPolynomialOfDegreeLE_const (A := F.toSubring) F.one_mem hS.nonneg
  obtain ⟨rc, rx⟩ := r0 p K _ _ _ _ _ _ _ _ hp h2 cy
  have s0 : ∀ (E : Subfield K), ∀ a ∈ ({d.ξ 1, d.η 1, d.ζ 1, d.f.c, d.f.d} : Set K), WeightZeroSubfieldCondition p π g E → IsAlgebraic E a → ∃ F, WeightZeroSubfieldCondition p π g F ∧ E ≤ F ∧ a ∈ F := fun E a ha hE ht =>
    s1 E a 40 hE ht (by rw [hg]; exact (ae_sh (rc a ha) 0).mono (bot_le : ⊥ ≤ E.toSubring) le_rfl)
  obtain ⟨-, -, -, a0⟩ := t1 p K π hp h2 h0 h1 _ _ g bd
  obtain ⟨E1, a1, -, m1⟩ := s0 _ _ (by simp) a0 (isAlgebraic_of_mem_uniformizer_field a0.1 a0.2.1 (Lξ 1))
  obtain ⟨E2, a2, l2, m2⟩ := s0 _ _ (by simp) a1 (isAlgebraic_of_mem_uniformizer_field a1.1 a1.2.1 Lζ)
  obtain ⟨E3, a3, l3, m3⟩ := s0 _ _ (by simp) a2 (isAlgebraic_of_mem_uniformizer_field a2.1 a2.2.1 Lc)
  obtain ⟨E4, a4, l4, m4⟩ := s0 _ _ (by simp) a3 (isAlgebraic_of_mem_uniformizer_field a3.1 a3.2.1 Ld)
  have b4 : d.f.b ∈ E4 := by rw [cy.2.1]; exact E4.neg_mem (l4 (l3 (l2 m1)))
  obtain ⟨E5, a5, l5, m5⟩ := s0 _ _ (by simp) a4 (ae_on on1 b4 (l4 m3) m4 (l4 (l3 (l2 m1))))
  obtain ⟨px, py⟩ := rx _ rfl
  have sA : {a | IsPolynomialOfDegreeLE₂ (⊥ : Subring K) (fun l (_ : Unit) => ![d.ξ 1, d.η 1, d.ζ 1] l) 3 fun _ => a} ⊆ (E5.toSubring : Set K) := fun a ha =>
    ae_mem ha (fun i _ => by fin_cases i; exacts [l5 (l4 (l3 (l2 m1))), m5, l5 (l4 (l3 m2))]) ()
  have key : ∀ s : Finset (Fin r), ∃ F, WeightZeroSubfieldCondition p π g F ∧ E5 ≤ F ∧ ∀ l ∈ s, d.u l ∈ F ∧ d.w l ∈ F ∧ d.b l ∈ F := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨E5, a5, le_rfl, by simp⟩
    | insert l s _ ih =>
      obtain ⟨E, aE, lE, mE⟩ := ih
      have bE := lE (l5 b4)
      have cE := lE (l5 (l4 m3))
      have dE := lE (l5 m4)
      have le : E ≤ Subfield.closure (insert (d.u l) E) := fun b hb => Subfield.subset_closure (Or.inr hb)
      have ue : d.u l ∈ Subfield.closure (insert (d.u l) (E : Set K)) := Subfield.subset_closure (Or.inl rfl)
      obtain ⟨n, e, S, q, hS, hs, pw, pb⟩ := cr p K _ _ _ _ _ _ _ _ E (d.u l) (d.w l) (d.b l) _ hp h2 cy bE cE dE (fun j => isAlgebraic_of_mem_uniformizer_field aE.1 aE.2.1 (Lξ j)) (ok l).1 (hx l) (fun _ => rfl) _ le ue
        (ab _ l (le bE) (le cE) (le dE) ue)
      have cv : ∀ (F : Subfield K) a, E ≤ F → IsPolynomialOfDegreeLE₂ F (fun t : Fin 3 × ℤ => sh (![x, y, fun i => ph (x i) (y i) (d.u l) (d.w l) + d.b l] t.1) t.2) e a → IsPolynomialOfDegreeLE₂ F g (e * 3) a := fun F a hF h =>
        IsPolynomialOfDegreeLE₂.comp (A := F.toSubring) h (by norm_num) <| by
          rintro ⟨i, t⟩
          have sF := sA.trans (show (E5.toSubring : Set K) ⊆ F.toSubring from lE.trans hF)
          rw [hg]
          fin_cases i
          · exact ae_sh (px.mono sF (by norm_num)) t
          · exact ae_sh (py.mono sF le_rfl) t
          · exact (isPolynomialOfDegreeLE_variable (g := fun t : Option (Fin r) × ℤ => sh (t.1.elim z (d.ga x y)) t.2) (some l, t)).le (by norm_num)
      obtain ⟨F1, c1, k1, n1⟩ := st E _ n _ S q aE (tu E l aE.1 aE.2.1) (fun t => ⟨cv _ _ le_rfl (hS t).1, cv _ _ le_rfl (hS t).2.1, cv _ _ le (hS t).2.2⟩) hs
      have le1 : Subfield.closure (insert (d.u l) E) ≤ F1 := Subfield.closure_le.2 (Set.insert_subset n1 k1)
      obtain ⟨F2, c2, k2, n2⟩ := s1 F1 _ _ c1 (ae_on (ok l).1 (k1 bE) (k1 cE) (k1 dE) n1) ((cv _ _ le pw).mono le1 le_rfl)
      obtain ⟨F3, c3, k3, n3⟩ := s1 F2 _ _ c2 (ab _ l (k2 (k1 bE)) (k2 (k1 cE)) (k2 (k1 dE)) (k2 n1)) ((cv _ _ le pb).mono (le1.trans k2) le_rfl)
      have k := k1.trans (k2.trans k3)
      refine ⟨F3, c3, lE.trans k, fun l' hl => ?_⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact ⟨k3 (k2 n1), k3 n2, n3⟩
      · exact ⟨k (mE _ hl).1, k (mE _ hl).2.1, k (mE _ hl).2.2⟩
  obtain ⟨F, aF, lF, mF⟩ := key Finset.univ
  have := fin F aF.1 aF.2.1 (lF m5) (lF (l5 (l4 (l3 m2)))) (lF (l5 b4)) (lF (l5 (l4 m3))) (lF (l5 m4)) fun l => mF l (Finset.mem_univ l)
  exact ⟨subfieldClosureCondition_hull _, ae_sub _ (by simp), fun μ hμ => aF.2.2 μ (this hμ)⟩
end ProPGrothendieck.CurveTowers.U
