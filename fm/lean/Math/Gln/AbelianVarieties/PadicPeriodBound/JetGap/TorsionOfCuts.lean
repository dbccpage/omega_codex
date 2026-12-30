import Gln.AbelianVarieties.PadicPeriodBound.JetGap.IntervalCuts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
namespace Gq
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
theorem tauAt_nonneg (q) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.tauAt q t S := ENNReal.toReal_nonneg
theorem cutTorsion_nonneg_and_sum_le_height (q) (E : ℕ → ι → Prop) : ∀ k (S : A.M.Sub ι), 0 ≤ tc q E k S
  | 0, _ => le_rfl
  | k + 1, _ => add_nonneg (tauAt_nonneg _ _ _) (cutTorsion_nonneg_and_sum_le_height q E k _)
theorem height_cutTorsion_bound (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} (hQ : Q.PosDef) {E : ℕ → ι → Prop} (h : ∀ i x, Q (pv (E i) x) ≤ Q x)
    (P : Finset Nat.Primes) : ∀ k (S : A.M.Sub ι), A.Word S →
    HeightForForm dg (cuts E k S) Q + ∑ q ∈ P, Real.log q.1 * tc q E k S ≤ HeightForForm dg S Q + k * (2 * (C * mu (2 * card ι)))
  | 0, _, _ => by simp [cuts, tc]
  | k + 1, S, hS => by
    have i := height_cutTorsion_bound T H hQ h P k _ (cut_word (E := E k) hS)
    have g := H.gate (prj (E k)) S Q Q 0 hS hQ hQ fun x => by simpa [re_prj] using h k x
    have s := H.sup_inf _ _ Q (word_kerQ4 (prj (E k)) hS) (Word.map (prj (E k)) hS) hQ
    rw [cut_inf, H.bot _ hQ] at s
    have t : ∑ q ∈ P, Real.log q.1 * A.tauAt q (pz (E k)) S ≤ tauQ (prj (E k)) S :=
      ((Arith.summable_tau (dg.summable _ _ hS)).sum_le_tsum P fun q _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (tauAt_nonneg _ _ _)).trans (T.int _ S hS).1.ge
    have c := mul_le_mul_of_nonneg_left (mu_mono (show card ι ≤ 2 * card ι by omega)) (zero_le_one.trans H.one_le)
    rw [← two_mul] at g
    simp only [cuts, tc, mul_add, Finset.sum_add_distrib]
    change HeightForForm dg (cut (E k) S) Q + _ ≤ _ at s
    push_cast
    linarith

abbrev kk {R : Reg} {F : Fld} (a : Mu R F) (j : ℕ) : ℕ := Nat.log 2 (card (a.T.G j)) + 1
abbrev ee {R : Reg} {F : Fld} (a : Mu R F) (j : ℕ) := ev (fun x : a.T.G j => a.deg j x.2.2) (B (F.L j))
theorem deg_lt {R : Reg} {F : Fld} (a : Mu R F) (j x) : a.deg j x < 2 ^ kk a j :=
  ((a.deg_lt j _).trans_le (card_le_of_surjective (fun a : R.G j × R.σ j × a.μ j => a.2.2) fun q => ⟨(1, 1, q), rfl⟩)).trans
    (Nat.lt_pow_succ_log_self one_lt_two _)
theorem exists_rep_cutTorsion_le {R : Reg} {F : Fld} {a : Mu R F} {W : LatW dg a.T} {gr} (hg : IsGr W gr) {z} (hz : z ∈ W.K) :
    ∃ (x y : ∀ j, W.Tj j) (c : ℝ), 0 ≤ c ∧ W.U.cls x = z ∧ W.U.cls y = gr.f z ∧
      (∀ j, W.e j (y j) = cuts (ee a j) (kk a j) (W.e j (x j))) ∧ ∀ᶠ j in (R.U : Filter ℕ), A.Word (W.e j (x j)) ∧
      ∀ P : Finset Nat.Primes, ∑ q ∈ P, Real.log q.1 * tc q (ee a j) (kk a j) (W.e j (x j)) ≤
        c * (a.H j * card (a.T.G j × B (F.L j))) := by
  obtain ⟨-, -, K, h⟩ := HeightLimitLattices.head
  obtain ⟨Ta, ⟨C, H, Fl⟩, -⟩ := h A dg
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  obtain ⟨c, hc⟩ := a.small
  obtain ⟨x, b, rfl, hx⟩ := (W.mem_K z).1 hz
  choose y hy using fun j => (show ∃ y, W.e j y = cuts (ee a j) (kk a j) (W.e j (x j)) from
    (W.range_e j).ge (cuts_ind (stable_cut (Fl _)) _ _ ((W.range_e j).le ⟨x j, rfl⟩)))
  refine ⟨x, y, |b + C * (2 * c) + (8 * c + 6) * (C * (64 * c))|, abs_nonneg _, rfl, (hg x y hy).symm, hy, ?_⟩
  filter_upwards [hx, hc] with j ⟨w, l⟩ s
  have h1 := (R.H₀_ge j).trans (a.ge j)
  have bud : Wa.Bud (F.L j) (a.T.G j) c (a.H₁ j) := ⟨h1, s.1, s.2⟩
  refine ⟨w, fun P => le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _)
    (mul_nonneg (by linarith [a.le j]) (Nat.cast_nonneg _)))⟩
  have t := height_cutTorsion_bound Ta H (Q := EmbeddingNormSqForm (F.L j) (a.T.G j)) ((K _).pos _) (E := ee a j) numberFieldForm_coordProj_le P (kk a j) _ w
  have m := marg bud (a.sq j) C0 (Nat.le_mul_of_pos_left _ four_pos)
  have lo := bud.lower C0 (Fl _) _ (cuts_word (E := ee a j) (kk a j) w)
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left bud.cH (one_pos.trans_le h1)
  have hh : C * (2 * c * (a.H₁ j * card (a.T.G j × B (F.L j)))) ≤ C * (2 * c * (a.H j * card (a.T.G j × B (F.L j)))) := by
    gcongr; exact a.le j
  have p := mul_nonneg C0 (mu_nonneg (2 * card (a.T.G j × B (F.L j))))
  have p' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (kk a j)) p
  change (4 * (kk a j : ℝ) + 2) * _ ≤ _ at m
  change HeightForForm dg _ (EmbeddingNormSqForm (F.L j) (a.T.G j)) ≤ b * (a.H j * card (a.T.G j × B (F.L j))) at l
  linarith

theorem map_pi {R : Type} [CommRing R] {M : PP.{0} R} (E : ι → Prop) {p : Matrix (ι × ν) (ι × ν) R} {p₁ : Matrix ι ι R}
    (h : ∀ x, act M.W p x = pv (fun a => E a.1) x) (h₁ : ∀ x, act M.W p₁ x = pv E x) (S : M.Sub ι) :
    (Sub.pi fun _ : ν => S).map p = Sub.pi fun _ => S.map p₁ := Sub.ext fun x => by
  simp only [Sub.mem_map, Sub.mem_pi, h, h₁]
  refine ⟨?_, fun a => ?_⟩
  · rintro ⟨y, a, rfl⟩ i
    exact ⟨_, a i, rfl⟩
  · choose y a e using a
    exact ⟨fun b => y b.2 b.1, a, funext fun b => congrFun (e b.2) b.1⟩
theorem act_coordProjection {R : Type} [CommRing R] {M : PP.{0} R} (E : ι → Prop) {p : Matrix ι ι R}
    (h : ∀ a b, p a b = if a = b then (if E a then 1 else 0) else 0) (x : ι → M.W) : act M.W p x = pv E x := by
  funext a; simp [act_apply, h, pv, ite_smul]
variable (ε : ι × ν ≃ κ)
def cpE (S : A.M.Sub ι) : A.M.Sub κ := Arith.perm ε (Sub.pi fun _ : ν => S)
variable {ε}
theorem mem_copies_iff {S : A.M.Sub ι} {x} : x ∈ (cpE ε S).1 ↔ ∀ i, (fun a => x (ε (a, i))) ∈ S.1 := by
  have : bijectionMatrix ℚ ε = sel ℚ ε.symm := by
    ext k i
    by_cases h : ε i = k <;> simp [bijectionMatrix, sel, h, ε.eq_symm_apply]
  rw [cpE, Arith.perm, this, Sub.mem_map_selection_iff]
  refine ⟨?_, fun a => ⟨x ∘ ε, Sub.mem_pi.2 a, funext fun b => by simp⟩⟩
  rintro ⟨y, a, rfl⟩ i
  simpa using Sub.mem_pi.1 a i
theorem word_copies₂ {S : A.M.Sub ι} (h : A.Word S) : A.Word (cpE ε S) := Arith.word_map _ (Arith.word_pi fun _ => h)
theorem copies_map_projection_le (S : A.M.Sub ι) (i : ν) : (cpE ε S).map (prj fun a => (ε.symm a).2 = i) ≤ cpE ε S := by
  rintro _ ⟨x, a, rfl⟩
  refine mem_copies_iff.2 fun i' => ?_
  rw [act_prj]
  by_cases e : i' = i
  · simpa [pv, e] using mem_copies_iff.1 a i
  · simp only [pv, Equiv.symm_apply_apply, e, if_false]
    exact S.1.zero_mem
theorem cut_copies (E : ι → Prop) (S : A.M.Sub ι) : cut (fun a => E (ε.symm a).1) (cpE ε S) = cpE ε (cut E S) := by
  have e : ∀ (x : κ → A.M.W) i, (fun a => pv (fun a => E (ε.symm a).1) x (ε (a, i))) = pv E fun a => x (ε (a, i)) :=
    fun x i => funext fun a => by simp [pv]
  have s : cpE ε (cut E S) = cpE ε (kerQ (prj E) S) ⊔ cpE ε (S.map (prj E)) := by
    rw [cpE, PeriodBoundGradedLattices.Gr.cut, Sub.pi_sup (fun _ => kerQ (prj E) S) fun _ => S.map (prj E), Arith.perm, Sub.map_sup]; rfl
  rw [s, PeriodBoundGradedLattices.Gr.cut]
  congr 1
  · refine Sub.ext fun x => ⟨fun ⟨a, b⟩ => mem_copies_iff.2 fun i => ⟨mem_copies_iff.1 a i, ?_⟩, fun a => ⟨mem_copies_iff.2 fun i => (mem_copies_iff.1 a i).1, ?_⟩⟩
    · refine (act_prj _ _).trans ((e x i).symm.trans (funext fun c => ?_))
      exact congrFun ((act_prj _ _).symm.trans b) _
    · refine (act_prj _ _).trans (funext fun c => ?_)
      obtain ⟨⟨c, i⟩, rfl⟩ := ε.surjective c
      exact congrFun ((e x i).trans ((act_prj _ _).symm.trans (mem_copies_iff.1 a i).2)) c
  · refine Sub.ext fun x => ⟨?_, fun a => ?_⟩
    · rintro ⟨y, a, rfl⟩
      exact mem_copies_iff.2 fun i => ⟨_, mem_copies_iff.1 a i, by rw [act_prj, act_prj, e]⟩
    · choose y b f using mem_copies_iff.1 a
      refine ⟨fun c => y (ε.symm c).2 (ε.symm c).1, mem_copies_iff.2 fun i => by simpa using b i, (act_prj _ _).trans (funext fun c => ?_)⟩
      obtain ⟨⟨c, i⟩, rfl⟩ := ε.surjective c
      simpa [pv] using congrFun ((act_prj _ _).symm.trans (f i)) c
theorem tauAt_copies_eq_card_mul (q) (E : ι → Prop) (S : A.M.Sub ι) :
    A.tauAt q (pz fun a => E (ε.symm a).1) (cpE ε S) = card ν * A.tauAt q (pz E) S := by
  have e : (pz fun a => E (ε.symm a).1) = (pz fun a : ι × ν => E a.1).submatrix ε.symm ε.symm := by
    ext a b; simp [coordProjection_apply]
  rw [Arith.tauAt_eq, e, cpE, Arith.tauAtE_perm, Arith.tauAtE, ← prj_eq, map_pi E (act_prj _) (act_prj _), Arith.bar_pi,
    Arith.bar_pi, map_pi E (act_coordProjection _ (coordProjection_apply _)) (act_coordProjection _ (coordProjection_apply _)), PreLen.rel_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl
theorem cuts_copies (q) (E : ℕ → ι → Prop) : ∀ k (S : A.M.Sub ι), cuts (fun i a => E i (ε.symm a).1) k (cpE ε S) = cpE ε (cuts E k S) ∧
    tc q (fun i a => E i (ε.symm a).1) k (cpE ε S) = card ν * tc q E k S
  | 0, _ => ⟨rfl, by simp [tc]⟩
  | k + 1, S => by
    rw [cuts, cuts, tc, tc, cut_copies, tauAt_copies_eq_card_mul, mul_add, (cuts_copies q E k _).2]
    exact ⟨(cuts_copies q E k _).1, rfl⟩

theorem pick (U : Ultrafilter ℕ) (le : (U : Filter ℕ) ≤ atTop) {H Q dp} (h : Heavy U H Q dp) (f : ℕ → ℕ → Nat.Primes → ℝ)
    (c : ℕ → ℝ) (f0 : ∀ n j q, 0 ≤ f n j q) (hf : ∀ n, ∀ᶠ j in (U : Filter ℕ), ∑ q ∈ Q j, dp j q * Real.log q.1 * f n j q ≤ c n * H j) :
    ∃ q : ℕ → Nat.Primes, (∀ j, q j ∈ Q j) ∧ ∀ n, Tendsto (fun j => f n j (q j)) U (𝓝 0) := by
  obtain ⟨m, tm, hm⟩ := exists_diag U le (fun n j => ∑ q ∈ Q j, dp j q * Real.log q.1 * f n j q ≤ c n * H j ∧
    (∑ i ∈ Finset.range (n + 1), c i) * (H j / ∑ q ∈ Q j, dp j q * Real.log q.1) ≤ 1 / ((n : ℝ) + 1)) fun n =>
    (hf n).and ((h.2.const_mul (∑ i ∈ Finset.range (n + 1), c i)).eventually_le_const (by rw [mul_zero]; positivity))
  choose q hq mn using fun j => (Q j).exists_min_image (fun q => ∑ n ∈ Finset.range (m j + 1), f n j q) (h.1 j).1
  refine ⟨q, hq, fun n => squeeze_zero' (.of_forall fun j => f0 _ _ _) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp tm)⟩
  filter_upwards [hm, tm.eventually_ge_atTop n] with j a l
  have w0 : ∀ p ∈ Q j, 0 < dp j p * Real.log p.1 := fun p b =>
    mul_pos (by exact_mod_cast (h.1 j).2 p b) (Real.log_pos (by exact_mod_cast p.2.one_lt))
  refine (Finset.single_le_sum (f := fun n => f n j (q j)) (fun i _ => f0 _ _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le l))).trans (le_trans ?_ (a _ le_rfl).2)
  rw [← mul_div_assoc, le_div_iff₀ (Finset.sum_pos w0 (h.1 j).1), Finset.mul_sum, Finset.sum_mul _ c]
  refine le_trans ?_ (Finset.sum_le_sum fun i b => (a i (Nat.lt_succ_iff.1 (Finset.mem_range.1 b))).1)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p b => ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_left (mn j p b) (w0 p b).le

theorem eq_cl {N N' : Type} [RkLat N] [RkLat N'] (f g : LengthPreservingMonotoneMap N N') {s : Set N} (h : ∀ x ∈ s, f.f x = g.f x) {x}
    (hx : x ∈ ValLat.cl s) : f.f x = g.f x := by
  refine ValLat.eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (ValLat.d1_nonneg _ _))
  obtain ⟨b, hb, d⟩ := hx (ε / 2) (by positivity)
  have a := ValLat.d1_map_le f.f.monotone f.hv x b
  have a' := ValLat.d1_map_le g.f.monotone g.hv x b
  have t := ValLat.d1_triangle (f.f x) (f.f b) (g.f x)
  rw [ValLat.d1_comm (f.f b), h b hb] at t
  rw [h b hb] at a
  linarith
theorem ext_rat {N : Type} [RkLat N] {x y : Fil N} (h : ∀ r : ℚ, x.step r = y.step r) : x = y := by
  have k : ∀ {x y : Fil N}, (∀ r : ℚ, x.step r = y.step r) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left]
    refine le_iInf₂ fun b l => ?_
    obtain ⟨r, l₁, l₂⟩ := exists_rat_btwn (show b < a from l)
    exact (x.anti l₂.le).trans ((h r).le.trans (y.anti l₁.le))
  exact Fil.ext (funext fun a => le_antisymm (k h a) (k (fun r => (h r).symm) a))

theorem representsMatrix_triangular_and_diagonal {L G : Type} [Field L] [NumberField L] [Fintype G] [DecidableEq G] {n : ℕ} {r : Res L n} {f f₀ : En G r.O}
    {g : G → ℕ} (h : TriQ g f f₀) {t} (m : Mx r f t) : Mx r f (fun a c => if g a.1 < g c.1 then 0 else t a c) ∧
    Mx r f₀ fun a c => if g a.1 = g c.1 then t a c else 0 := by
  have k := fun c b a => h (g c) (Pi.single c (r.ρ (RingOfIntegers.basis L b)))
    (fun a n => Pi.single_eq_of_ne (fun e => n (congrArg g e)) _) a
  refine ⟨fun c b a => ?_, fun c b a => ?_⟩
  · by_cases e : g a < g c
    · simp [e, (k c b a).1 e]
    · simpa [e] using m c b a
  · rw [(k c b a).2]
    by_cases e : g a = g c
    · simpa [e] using m c b a
    · simp [e]

end Gq
end PeriodBoundJetGap
