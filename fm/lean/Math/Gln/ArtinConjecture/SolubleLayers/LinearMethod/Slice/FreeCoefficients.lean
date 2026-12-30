import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Separation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
namespace ArtinSoluble.L.SliceTheory.SliceInductiveStep
open Function Charts MvPolynomial
open G
open G.TwistRankBound (Sp)
variable {K k Q Z β : Type} [Field K] [Field k] [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Finite β]

abbrev Two (Q : Type) : Type := {J : Finset Q // J.card = 2}

theorem pminor_pair (g : Matrix Q Q K) {a b} (n : a ≠ b) : pminor g {a, b} = g a a * g b b - g a b * g b a := by
  have inj : Injective ![a, b] := by simpa using n
  rw [show pminor g {a, b} = part ![a, b] (pminor g) .univ from congrArg _ (by simp [Finset.univ_fin2]), part_pminor_eq_pminor_submatrix inj]
  exact (Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) _).trans (Matrix.det_fin_two _)

variable (Q) in
theorem coords : ∃ A : Matrix Q Q (MvPolynomial (Two Q) ℤ), ∀ (K : Type) [Field K],
    (∀ x : Two Q → K, IsSkew id (A.map (aeval x)) ∧ ∀ e : Two Q, pminor (A.map (aeval x)) e = x e ^ 2) ∧
    ((2 : K) ≠ 0 → ∀ N : Matrix Q Q K, IsSkew id N → ∃ x : Two Q → K, A.map (aeval x) = N) := by
  choose u v ne eq using fun e : Two Q => Finset.card_eq_two.1 e.2
  let A : Matrix Q Q (MvPolynomial (Two Q) ℤ) := .of fun a b =>
    if h : Finset.card {a, b} = 2 then if u ⟨_, h⟩ = a then X ⟨_, h⟩ else -X ⟨_, h⟩ else 0
  have h0 : ∀ a, A a a = 0 := by simp [A]
  have h1 : ∀ e, A (u e) (v e) = X e := fun e => by simp [A, ← eq, e.2]
  have h2 : ∀ e, A (v e) (u e) = -X e := fun e => by simp [A, Finset.pair_comm (v e) (u e), ← eq, e.2, ne]
  have cs : ∀ a b, a = b ∨ ∃ e, a = u e ∧ b = v e ∨ a = v e ∧ b = u e := fun a b => (em _).imp_right fun n =>
    ⟨⟨_, Finset.card_pair n⟩, Set.pair_eq_pair_iff.1 (by rw [← Finset.coe_pair, ← Finset.coe_pair, ← eq])⟩
  clear_value A
  refine ⟨A, fun K _ => ⟨fun x => ⟨fun a b => ?_, fun e => ?_⟩, fun two N h => ⟨fun e => N (u e) (v e), Matrix.ext fun a b => ?_⟩⟩⟩
  · rcases cs a b with rfl | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [h0, h1, h2]
  · rw [eq, pminor_pair _ (ne e)]; simp [h0, h1, h2, sq]
  · have : N b a = -N a b := h a b
    rcases cs a b with rfl | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [Matrix.map_apply, h0, map_zero]; exact mul_left_cancel₀ two (by linear_combination -this)
    · simp [h1]
    · simp [h2, this]

theorem pm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix Q Q R) (J) : f (pminor A J) = pminor (A.map f) J := f.map_det _

theorem push {R S σ : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (j : R →+* S) {x : σ → R} {y : σ → S} (h : ∀ i, j (x i) = y i)
    (f : MvPolynomial σ ℤ) : j (aeval x f) = aeval y f := by induction f using MvPolynomial.induction_on <;> simp [*]

def anti (v : Z → K) : Q ⊕ Z ⊕ Z → K := Sum.elim 0 (Sum.elim v (-v))

theorem rel_anti_of_rel {S : Sp K k} {v : Z → K} {w : Z → k} (h : ∀ z, S.R (v z) (w z)) : ∀ i : Q ⊕ Z ⊕ Z, S.R (anti v i) (anti w i) :=
  Sum.rec (fun _ => .zero) (Sum.rec h fun z => by simpa [anti] using Sp.R.zero.sub (h z))

def Dense (a : Finset (Q ⊕ Z ⊕ Z) → K) : Prop := ∀ F : MvPolynomial (Two Q) K,
  (∀ v, G.ev a (anti v) ≠ 0 → F.eval (fun e => part Sum.inl (G.slope a (anti v)) e.1) = 0) → F = 0

theorem dense_univ [IsAlgClosed k] (two : (2 : k) ≠ 0) (big : 8 * Fintype.card Q ^ 2 ≤ Fintype.card Z) {U : G.Pair (Q ⊕ Z ⊕ Z) k}
    (h : IsUniv (Sum.map id Sum.swap) 0 U) (t) : Dense (pminor (U t)) := fun F z => MvPolynomial.funext fun x => by
  choose y hy using fun e => IsAlgClosed.exists_pow_nat_eq (x e) two_pos
  obtain ⟨A, hA⟩ := coords Q
  have := (dominant_univ two (c := id) (fun _ => rfl) Sum.swap_swap (by simp) .zero (by simp) (big.trans (by simp)) h.1 h fun _ => id).2
    (F.eval₂ MvPolynomial.C fun e : Two Q => pminor (.of fun a b => X (t, a, b)) e.1)
  have e : ∀ P : G.Pair Q k, (Matrix.of fun a b => X (t, a, b)).map (MvPolynomial.eval (ents P)) = P t := fun P => Matrix.ext fun _ _ => eval_X _
  simp only [← eval_assoc, comp_def, pm, e] at this
  simpa only [((hA k).1 y).2, hy, map_zero] using this (fun v a n => by
    have e : anti (v ∘ .inl) = Sum.elim (0 : Q → k) v := by ext (_ | _ | i); exacts [rfl, rfl, (a (.inl i)).symm]
    have := z _ (e ▸ n t)
    rwa [e, slope_pminor (n t).isUnit, part_pminor_eq_pminor_submatrix Sum.inl_injective] at this) (fun _ => A.map (aeval y)) ⟨fun _ => ((hA k).1 y).1, by simp [G.diff]⟩

theorem Dense.lift [Uncountable K] {a : Finset (Q ⊕ Z ⊕ Z) → K} {a' : _ → k} (h : Dense a') (s : G.Spec a a') : Dense a := fun F z => by
  let m {k : Type} [Field k] (a : Finset (Q ⊕ Z ⊕ Z) → k) (v : Z → k) (d : F.support) := ∏ e : Two Q, part Sum.inl (G.slope a (anti v)) e.1 ^ d.1 e
  have top : Submodule.span k (.range fun v : {v // G.ev a' (anti v) ≠ 0} => m a' v) = ⊤ := by
    refine Submodule.dualAnnihilator_eq_bot_iff.1 (eq_bot_iff.2 fun l hl => (Pi.basisFun k _).ext fun d => ?_)
    have := congrArg (coeff d.1) (h (∑ d : F.support, monomial d.1 (l (Pi.single d 1))) fun v n => by
      rw [← (Submodule.mem_dualAnnihilator _).1 hl (m a' v) (Submodule.subset_span ⟨⟨v, n⟩, rfl⟩), pi_eq_sum_univ' (m a' v), map_sum, map_sum]
      exact Fintype.sum_congr _ _ fun d => by rw [eval_monomial, Finsupp.prod_pow, map_smul, mul_comm]; rfl)
    simpa [coeff_sum, Subtype.val_inj] using this
  choose c hc using fun d : F.support => Finsupp.mem_span_range_iff_exists_finsupp.1 (top.ge (Submodule.mem_top (x := (1 : Matrix F.support F.support k) d)))
  obtain ⟨x, gen⟩ := exists_generic (σ' := (Σ d, (c d).support) × Option Z) a
  obtain ⟨S, hS⟩ := Sp.of_spec (gen k _ (fun i => i.2.elim (c i.1.1 i.1.2) i.1.2.1.1) s)
  have sa : ∀ J, S.R (a J) (a' J) := fun J => hS (.inl J)
  have sv := fun i => rel_anti_of_rel (Q := Q) (S := S) (v := fun z => x (i, some z)) (w := i.2.1.1) fun z => hS (.inr (i, some z))
  let N : Matrix F.support F.support K := fun d => ∑ j, x (⟨d, j⟩, none) • m a fun z => x (⟨d, j⟩, some z)
  have sN : S.M N 1 := fun d d' => by
    choose y y1 y2 using fun i => Sp.slope sa (sv i) i.2.1.2
    choose w w1 w2 using fun i => hS (.inr (i, none))
    refine ⟨∑ j, w ⟨d, j⟩ * ∏ e : Two Q, y ⟨d, j⟩ (e.1.image .inl) ^ d'.1 e, by simp [N, m, part, y1, w1], ?_⟩
    rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort (c d).support]; simp [m, part, y2, w2]
  have := N.eq_zero_of_mulVec_eq_zero (v := fun d => F.coeff d.1) (sN.det.ne_zero (by simp)) (_root_.funext fun d =>
    (sum_dotProduct ..).trans (Finset.sum_eq_zero fun j _ => by
      have := z _ ((Sp.ev sa (sv ⟨d, j⟩)).ne_zero j.1.2)
      rw [eval_eq', ← Finset.sum_coe_sort] at this
      rw [smul_dotProduct, dotProduct_comm]; exact smul_eq_zero_of_right _ this))
  ext d
  exact by_contra fun n => n (congrFun this ⟨d, MvPolynomial.mem_support_iff.2 n⟩)

def Free (a : Finset Q → K) (b : β → K) (b' : β → k) : Prop := ∀ N : Two Q → k, G.Spec (Sum.elim (fun e : Two Q => a e) b) (Sum.elim N b')

theorem Dense.free [Uncountable K] {a : Finset (Q ⊕ Z ⊕ Z) → K} (h : Dense a) (b : β → K) :
    ∃ v, G.ev a (anti v) ≠ 0 ∧ Free (part Sum.inl (G.slope a (anti v))) b b := by
  obtain ⟨v, gen⟩ := exists_generic (σ' := Z) (Sum.elim a b)
  choose S hS using fun w => Sp.of_spec (gen K _ w fun _ => id)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at hS
  refine ⟨v, fun z => one_ne_zero (h 1 fun w n => ((Sp.ev (hS w).1.1 (rel_anti_of_rel (hS w).2)).ne_zero n z).elim), fun N f z => ?_⟩
  have e := fun N : Two Q → K => push (MvPolynomial.eval N) (x := Sum.elim X (MvPolynomial.C ∘ b)) (y := Sum.elim N b) (by simp) f
  rw [← e, h (aeval _ f), map_zero]
  intro w n
  rw [e]
  refine (S w).spec (Sum.forall.2 ?_) f z
  exact ⟨fun _ => Sp.slope (hS w).1.1 (rel_anti_of_rel (hS w).2) n _, (hS w).1.2⟩

variable {a : Finset Q → K} {b c : β → K} [IsAlgClosed K] [CharZero K]

theorem Free.move [CharZero k] {b' : β → k} (h : Free a b b') : ∃ c : β → K, Free a b c := by
  obtain ⟨I, mx, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval (R := ℚ) b'))
  obtain ⟨c, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K mx
  refine ⟨c, fun N f z => ?_⟩
  let F : MvPolynomial (Two Q) (MvPolynomial β ℚ) := aeval (Sum.elim X fun i => .C (X i)) f
  have e {k : Type} [Field k] [CharZero k] (N) (c : β → k) : (F.map (aeval c).toRingHom).eval N = aeval (Sum.elim N c) f :=
    push ((MvPolynomial.eval N).comp (MvPolynomial.map (aeval (R := ℚ) c).toRingHom)) (by simp) f
  have : F.map (aeval b').toRingHom = 0 := MvPolynomial.funext fun N => by rw [e, h N f z, map_zero]
  suffices F.map (aeval c).toRingHom = 0 by rw [← e, this, map_zero]
  simp only [MvPolynomial.ext_iff, coeff_map, coeff_zero] at this ⊢
  exact fun d => le (this d) c rfl

theorem Free.val [Uncountable K] (h : Free a b c) : ∃ V : ValuationSubring K, (∀ n : ℕ, (n : K)⁻¹ ∈ V) ∧ (∀ s, b s ∈ V) ∧ ∀ J : Finset Q, J.card = 2 → a J ∉ V := by
  obtain ⟨x, S₀, x0, hx, h₀⟩ := Sp.exists_small c
  obtain ⟨S, hS⟩ := Sp.of_spec (h fun _ => x⁻¹)
  obtain ⟨T, hT⟩ := Can.sp_comp S S₀
  obtain ⟨V, hV⟩ := Can.exists_valuationSubring_of_minorSpecialisation T
  refine ⟨V, fun n => (eq_or_ne n 0).elim (by simp +contextual) fun k => by simpa using (hV ((Sp.R.int n).inv (by simpa))).1,
    fun s => (hV (hT (hS (.inr s)) (h₀ s))).1, fun J e => ?_⟩
  have r : S.R (a J) x⁻¹ := hS (.inl ⟨J, e⟩)
  rw [← V.valuation_le_one_iff, not_le, V.valuation.one_lt_val_iff (r.ne_zero (inv_ne_zero x0))]
  exact (hV (hT (r.inv (inv_ne_zero x0)) (by rwa [inv_inv]))).2.2 rfl

theorem Free.skew {g N : Matrix Q Q K} (h : Free (pminor g) b c) (hg : IsSkew id g) (hN : IsSkew id N) :
    G.Spec (Sum.elim (pminor g) b) (Sum.elim (pminor N) c) := fun f z => by
  obtain ⟨A, hA⟩ := coords Q
  obtain ⟨x, rfl⟩ := (hA K).2 two_ne_zero g hg
  obtain ⟨y, rfl⟩ := (hA K).2 two_ne_zero N hN
  let F (s : Two Q → ℤˣ) : MvPolynomial (Two Q) K := aeval (Sum.elim (pminor (A.map (aeval fun e => .C (s e : K) * X e))) (MvPolynomial.C ∘ c)) f
  have e : ∀ s y, (F s).eval y = aeval (Sum.elim (pminor (A.map (aeval fun e => (s e : K) * y e))) c) f := fun s y =>
    push _ (Sum.forall.2 ⟨fun J => (pm _ _ J).trans (congrArg (pminor · J) (Matrix.ext fun _ _ => push _ (by simp) _)), by simp⟩) f
  suffices ∏ s, F s = 0 by
    obtain ⟨s, -, k⟩ := Finset.prod_eq_zero_iff.1 this
    simpa [k] using (e s fun e => (s e : K)⁻¹ * y e).symm
  refine MvPolynomial.funext fun y => ?_
  obtain ⟨S, hS⟩ := Sp.of_spec (h (y ^ 2))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ((hA K).1 x).2, Pi.pow_apply] at hS
  obtain ⟨T, w, le, hw⟩ := Can.exists_specialisation_extension S x fun V m e => by
    have := m (hS.1 e)
    rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff two_ne_zero, V.valuation_le_one_iff] at this
  have : ∀ e, ∃ s : ℤˣ, (s : K) * y e = w e := fun e => by
    rcases mul_self_eq_mul_self_iff.1 ((((hw e).mul (hw e)).unique (le (hS.1 e)) (sq _).symm).trans (sq _)) with k | k
    exacts [⟨1, by simp [k]⟩, ⟨-1, by simp [k]⟩]
  choose s hs using this
  rw [map_prod, map_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  simp only [e, hs]
  choose u u1 u2 using hw
  refine T.spec (Sum.forall.2 ?_) f z
  exact ⟨Sp.M.pminor fun i j => ⟨aeval u (A i j), push _ u1 _, push _ u2 _⟩, fun s => le (hS.2 s)⟩

end ArtinSoluble.L.SliceTheory.SliceInductiveStep
