import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.BranchingRule
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelDoubleInduction
variable {n : ℕ}

theorem up_mono (t : LevelTower₂ n) {m m' : ℕ} (h : m' ≤ m) (hU : t.Up m) : t.Up m' :=
  fun l hl => hU l (lt_of_lt_of_le hl h)

theorem top (t : LevelTower₂ n) (m : ℕ) (hK : StepLemmas) : ∀ᶠ M in D 0 m, t.P 0 m M := by
  have hP : ∀ M, t.P 0 m M := by
    intro M
    refine ⟨?_, ?_⟩
    · intro r hr
      simp at hr
    · exact hK.2.2.1 n (t.L m)
  unfold D
  rw [Filter.eventually_iSup]
  intro M0
  exact Filter.Eventually.of_forall hP

end LevelDoubleInduction

theorem ind (h1 : IndStep) (h2 : EdgeAtBaseLevel) (h3 : EdgeAtIntermediateLevel) (h4 : L6) (_h5 : DpL) : Ind := by
  intro n t m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hK hU hB
    have key : ∀ k l, l + k = m → ∀ᶠ M in D (m - l) l, t.P (m - l) l M := by
      intro k
      induction k with
      | zero =>
        intro l hl
        obtain rfl : l = m := by omega
        rw [Nat.sub_self]
        exact LevelDoubleInduction.top t l hK
      | succ k ihk =>
        intro l hl
        have hl0 : l < m := by omega
        have q := ihk (l + 1) (by omega)
        have e : t.Edge m l := by
          rcases Nat.eq_zero_or_pos l with rfl | h0
          · exact h2 n t m hK hU hl0 hB
          · exact h3 n t m l hK hU hB h0 hl0
              (ih l hl0 hK (LevelDoubleInduction.up_mono t hl0.le hU) hB) h4 q
        exact h1 n t m l hK hU hl0 q e
    intro l hl
    exact key (m - l) l (by omega)

end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace IndexSetStep
variable {n : ℕ} (t : LevelTower₂ n)

theorem I_step {m l : ℕ} (h : t.Up m) (hl : l < m) : (t.L (l + 1)).I = (t.L l).I.erase (t.x l) :=
  (h l hl).1.I'

theorem I_sub {m : ℕ} (h : t.Up m) (l : ℕ) : ∀ a, l + a ≤ m → (t.L (l + a)).I ⊆ (t.L l).I
  | 0, _ => Subset.refl _
  | a + 1, ha => by
    have h1 := I_sub h l a (by omega)
    show (t.L ((l + a) + 1)).I ⊆ _
    rw [I_step t h (by omega)]
    exact (erase_subset _ _).trans h1

theorem x_mem_le {m l r : ℕ} (h : t.Up m) (hlr : l ≤ r) (hr : r < m) : t.x r ∈ (t.L l).I := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hlr
  exact I_sub t h l a (by omega) ((h _ hr).1.xI)

theorem x_ne {m l r : ℕ} (h : t.Up m) (hlr : l < r) (hr : r < m) : t.x r ≠ t.x l := by
  have h1 := x_mem_le t h (l := l + 1) (by omega) hr
  rw [I_step t h (by omega)] at h1
  exact (mem_erase.1 h1).1

theorem x_inj {m q r : ℕ} (h : t.Up m) (hq : q < m) (hr : r < m) (e : t.x q = t.x r) : q = r := by
  rcases lt_trichotomy q r with c | c | c
  · exact absurd e.symm (x_ne t h c hr)
  · exact c
  · exact absurd e (x_ne t h c hq)

theorem wt_apply (k l : ℕ) (M : ℕ → ℤ) (v : Fin n) :
    t.wt k l M v = ∑ q ∈ Ico l (l + k), if t.x q = v then M q else 0 := by
  simp only [LevelTower₂.wt, Finset.sum_apply, Pi.smul_apply, er, smul_eq_mul, Pi.single_apply]
  refine sum_congr rfl fun q _ => ?_
  by_cases e : t.x q = v
  · simp [e]
  · simp [e, Ne.symm e]

theorem wt_x {m k l q : ℕ} (h : t.Up m) (hm : l + k ≤ m) (M : ℕ → ℤ) (hq : q ∈ Ico l (l + k)) :
    t.wt k l M (t.x q) = M q := by
  rw [wt_apply, sum_eq_single q]
  · simp
  · intro b hb hne
    have : t.x b ≠ t.x q := fun e =>
      hne (x_inj t h (by have := (mem_Ico.1 hb).2; omega) (by have := (mem_Ico.1 hq).2; omega) e)
    simp [this]
  · intro hn; exact absurd hq hn

theorem wt_out (k l : ℕ) (M : ℕ → ℤ) (v : Fin n) (hv : ∀ q ∈ Ico l (l + k), t.x q ≠ v) :
    t.wt k l M v = 0 := by
  rw [wt_apply]
  exact sum_eq_zero fun q hq => by simp [hv q hq]

theorem wt_succ (k l : ℕ) (M : ℕ → ℤ) :
    t.wt (k + 1) l M = M l • er (t.x l) + t.wt k (l + 1) M := by
  simp only [LevelTower₂.wt]
  rw [sum_eq_sum_Ico_succ_bot (by omega : l < l + (k + 1)),
    show l + (k + 1) = l + 1 + k by omega]

theorem kroneckerDelta_apply_self (r : ℕ) : dl r r = 1 := by simp [dl]
theorem kroneckerDelta_apply_of_ne {r q : ℕ} (h : q ≠ r) : dl r q = 0 := by simp [dl, h]

theorem wt_shift (k l r : ℕ) (M : ℕ → ℤ) (hr : r ∈ Ico l (l + k)) :
    t.wt k l (M + dl r) = t.wt k l M + er (t.x r) := by
  simp only [LevelTower₂.wt, Pi.add_apply, add_smul, sum_add_distrib]
  congr 1
  rw [sum_eq_single r]
  · simp [kroneckerDelta_apply_self]
  · intro b _ hne; simp [kroneckerDelta_apply_of_ne hne]
  · intro hn; exact absurd hr hn

theorem wt_congr {k l : ℕ} {M M' : ℕ → ℤ} (h : ∀ q ∈ Ico l (l + k), M q = M' q) :
    t.wt k l M = t.wt k l M' := by
  simp only [LevelTower₂.wt]
  exact sum_congr rfl fun q hq => by rw [h q hq]

theorem latticePoint_congr_on_Ico (c : ∀ l, (t.L l).B) : ∀ (k l : ℕ) {M M' : ℕ → ℤ},
    (∀ q ∈ Ico l (l + k), M q = M' q) → t.sg c k l M = t.sg c k l M'
  | 0, _, _, _, _ => rfl
  | k + 1, l, M, M', h => by
    simp only [LevelTower₂.sg]
    rw [latticePoint_congr_on_Ico c k (l + 1) (M := M) (M' := M') fun q hq => h q (by
      have := mem_Ico.1 hq; exact mem_Ico.2 (by omega)),
      h l (mem_Ico.2 (by omega))]

theorem coeff_one (w : W n) : (1 : IntLaurentPolynomialRing n).coeff w = if w = 0 then 1 else 0 := by
  rw [← laurentMonomial_zero₄, coeff_laurentMonomial]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem weightMult_one_apply (L : Lv0 n) (w : W n) : L.bt L.𝓑.o w = if w = 0 then 1 else 0 := by
  simp only [Lv0.bt, L.𝓑.bo, map_one, coeff_one]; split_ifs <;> rfl

theorem eventually_lift_one_level (hD : DpL) {k l : ℕ} {q : (ℕ → ℤ) → Prop} (h : ∀ᶠ M in D k (l + 1), q M)
    (hq : ∀ M j, q M → q (Function.update M l j)) : ∀ᶠ M in D (k + 1) l, q M :=
  (hD.2.2.2.2.1 k l q).2 (h.mono fun M hM => Eventually.of_forall fun j => hq M j hM)

theorem eventually_lift_levels (hD : DpL) {a kk l : ℕ} {q : (ℕ → ℤ) → Prop} (h : ∀ᶠ M in D kk (l + a), q M)
    (hq : ∀ M M', (∀ v, v ∉ Ico l (l + a) → M' v = M v) → q M → q M') :
    ∀ᶠ M in D (a + kk) l, q M :=
  (hD.2.2.2.1 a kk l q).2 (h.mono fun M hM =>
    (hD.2.2.2.2.2.1 a l M (fun _ => True) (Eventually.of_forall fun _ => trivial)).mono
      fun M' hM' => hq M M' hM' hM)

theorem ev_const (f : ℤ → ℕ) (h : ∀ᶠ i in atTop, f (i + 1) ≤ f i) :
    ∀ᶠ i in atTop, f (i + 1) = f i := by
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 h
  have mono : ∀ i ≥ i0, ∀ a : ℕ, f (i + a) ≤ f i := by
    intro i hi a
    induction a with
    | zero => simp
    | succ a ih =>
      have := hi0 (i + a) (by omega)
      have e : i + ((a + 1 : ℕ) : ℤ) = i + a + 1 := by push_cast; ring
      rw [e]; exact this.trans ih
  have ex : ∃ v, ∃ i ≥ i0, f i = v := ⟨_, i0, le_rfl, rfl⟩
  obtain ⟨i1, h1, e1⟩ := Nat.find_spec ex
  refine eventually_atTop.2 ⟨i1, fun i hi => ?_⟩
  have lo : ∀ i' ≥ i0, f i1 ≤ f i' := fun i' hi' => by
    rw [e1]; exact Nat.find_min' ex ⟨i', hi', rfl⟩
  have up : ∀ i' ≥ i1, f i' ≤ f i1 := fun i' hi' => by
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi')
    have e : i' = i1 + a := by omega
    rw [e]; exact mono i1 h1 a
  have a1 := up (i + 1) (by omega)
  have a2 := up i hi
  have a3 := lo (i + 1) (by omega)
  have a4 := lo i (by omega)
  omega

end IndexSetStep
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace IndexSetStep
variable {n : ℕ} (t : LevelTower₂ n)

def C3 (k l : ℕ) (M : ℕ → ℤ) (a : (t.L l).B) : Prop :=
  ∀ w, (t.L l).bt a w ≠ 0 → (∀ q ∈ Ico l (l + k), w (t.x q) = M q) ∨
    ∃ r ∈ Ico l (l + k), (∀ q ∈ Ico l r, w (t.x q) = M q) ∧ w (t.x r) < M r

variable {t} in
theorem weightMult_eq_zero_of_lex_lt {k l p : ℕ} {M : ℕ → ℤ} {a : (t.L l).B} {w : W n} (h : C3 t k l M a)
    (hp : p ∈ Ico l (l + k)) (h1 : ∀ q ∈ Ico l p, w (t.x q) = M q) (h2 : M p < w (t.x p)) :
    (t.L l).bt a w = 0 := by
  by_contra hne
  rcases h w hne with h3 | ⟨r, hr, h3, h4⟩
  · have := h3 p hp; omega
  · rcases lt_trichotomy r p with c | c | c
    · have := h1 r (mem_Ico.2 ⟨(mem_Ico.1 hr).1, c⟩); omega
    · subst c; omega
    · have := h3 p (mem_Ico.2 ⟨(mem_Ico.1 hp).1, c⟩); omega

theorem sum_weightMult_le_of_adjacent (L : Lev n) (a : L.B) (C : Finset L.B) (hC : ∀ c ∈ C, 1 ≤ L.T a c) (d : W n) :
    ∑ c ∈ C, L.bt c d ≤ L.eb a d := by
  have h1 : (∑ c ∈ C, (L.bt c d : ℝ≥0∞)) ≤ ∑ c ∈ C, L.Tb a c * L.bt c d := sum_le_sum fun c hc => by
    have h : (1 : ℝ≥0∞) ≤ L.Tb a c := le_trans (by exact_mod_cast hC c hc) (L.ha a c)
    calc (L.bt c d : ℝ≥0∞) = 1 * L.bt c d := (one_mul _).symm
      _ ≤ _ := by gcongr
  have h2 := ENNReal.sum_le_tsum (f := fun c => L.Tb a c * (L.bt c d : ℝ≥0∞)) C
  have h3 := L.hb a d
  have h4 : (∑ c ∈ C, (L.bt c d : ℝ≥0∞)) ≤ (L.eb a d : ℝ≥0∞) := (h1.trans h2).trans h3
  exact_mod_cast h4

theorem unitVector_of_ne {i v : Fin n} (h : v ≠ i) : (er i : W n) v = 0 := by simp [er, h]

structure Pt (j k : ℕ) (M : ℕ → ℤ) : Prop where
  up : t.Up (j + k + 1)
  c2 : ∀ d' : W n, (∀ q ∈ Ico j (j + k), d' (t.x q) = 0) →
    (t.L j).bt (t.s k j M) (t.wt k j M + d') = (t.L (j + k)).bt (t.L (j + k)).𝓑.o d'
  c3 : C3 t k j M (t.s k j M)
  y2 : ∀ d' : W n, (∀ q ∈ Ico j (j + k), d' (t.x q) = 0) →
    (t.L j).bt (t.sg (fun l => (t.S l).y) k j M) (t.wt k j M + d') = (t.L (j + k)).bt (t.S (j + k)).y d'
  y3 : C3 t k j M (t.sg (fun l => (t.S l).y) k j M)
  s2 : ∀ r ∈ Ico j (j + k), (t.L j).bt (t.s k j (M + dl r)) (t.wt k j (M + dl r)) ≠ 0
  s3 : ∀ r ∈ Ico j (j + k), C3 t k j (M + dl r) (t.s k j (M + dl r))
  hT : ∀ r ∈ Ico j (j + k), 1 ≤ (t.L j).T (t.s k j M) (t.s k j (M + dl r))
  hY : 1 ≤ (t.L j).T (t.s k j M) (t.sg (fun l => (t.S l).y) k j M)

variable {t} {j k : ℕ} {M : ℕ → ℤ}

theorem s_ne (P : Pt t j k M) {r r' : ℕ} (hr : r ∈ Ico j (j + k)) (hr' : r' ∈ Ico j (j + k))
    (c : r < r') : t.s k j (M + dl r) ≠ t.s k j (M + dl r') := by
  intro e
  have h := P.s2 r hr
  rw [e] at h
  refine h (weightMult_eq_zero_of_lex_lt (P.s3 r' hr') hr (fun q hq => ?_) ?_)
  · have hq' := mem_Ico.1 hq
    have hr1 := mem_Ico.1 hr
    rw [wt_x t P.up (by omega) _ (mem_Ico.2 (by omega))]
    simp [kroneckerDelta_apply_of_ne (show q ≠ r by omega), kroneckerDelta_apply_of_ne (show q ≠ r' by omega)]
  · rw [wt_x t P.up (by omega) _ hr]
    simp [kroneckerDelta_apply_self, kroneckerDelta_apply_of_ne c.ne]

theorem y_ne (P : Pt t j k M) {r : ℕ} (hr : r ∈ Ico j (j + k)) :
    t.sg (fun l => (t.S l).y) k j M ≠ t.s k j (M + dl r) := by
  intro e
  have h := P.s2 r hr
  rw [← e] at h
  refine h (weightMult_eq_zero_of_lex_lt P.y3 hr (fun q hq => ?_) ?_)
  · have hq' := mem_Ico.1 hq
    have hr1 := mem_Ico.1 hr
    rw [wt_x t P.up (by omega) _ (mem_Ico.2 (by omega))]
    simp [kroneckerDelta_apply_of_ne (show q ≠ r by omega)]
  · rw [wt_x t P.up (by omega) _ hr]
    simp [kroneckerDelta_apply_self]

theorem upper (P : Pt t j k M) {p : ℕ} {d : W n} (hjp : j ≤ p) (hp : p ≤ j + k)
    (hd0 : ∀ q < p, d (t.x q) = 0) (hd : 0 < d (t.x p)) :
    (t.L j).eb (t.s k j M) (t.wt k j M + d) ≤
      (∑ r ∈ Ico j (min (p + 1) (j + k)), (t.L j).bt (t.s k j M) (t.wt k j M + d - er (t.x r))) +
        (if p = j + k ∧ d = er (t.x (j + k)) then 1 else 0) := by
  have hP : ∀ r ∈ Ico j (min (p + 1) (j + k)), j ≤ r ∧ r < j + k ∧ r ≤ p := fun r hr => by
    have := mem_Ico.1 hr; omega
  have hsub : (Ico j (min (p + 1) (j + k))).image t.x ⊆ (t.L j).I :=
    image_subset_iff.2 fun r hr => x_mem_le t P.up (hP r hr).1 (by have := (hP r hr).2.1; omega)
  have hinj : Set.InjOn t.x (↑(Ico j (min (p + 1) (j + k))) : Set ℕ) := fun a ha b hb e =>
    x_inj t P.up (by have := (hP a (by simpa using ha)).2.1; omega)
      (by have := (hP b (by simpa using hb)).2.1; omega) e
  have e1 : (t.L j).eb (t.s k j M) (t.wt k j M + d) =
      (∑ i ∈ (t.L j).I \ (Ico j (min (p + 1) (j + k))).image t.x,
        (t.L j).bt (t.s k j M) (t.wt k j M + d - er i)) +
      ∑ r ∈ Ico j (min (p + 1) (j + k)), (t.L j).bt (t.s k j M) (t.wt k j M + d - er (t.x r)) := by
    unfold Lv0.eb
    rw [← sum_sdiff hsub, sum_image hinj]
  rw [e1, add_comm]
  refine Nat.add_le_add_left ?_ _
  have hi : ∀ i ∈ (t.L j).I \ (Ico j (min (p + 1) (j + k))).image t.x,
      ∀ q ∈ Ico j (min (p + 1) (j + k)), t.x q ≠ i := fun i hi q hq e =>
    (mem_sdiff.1 hi).2 (mem_image.2 ⟨q, hq, e⟩)
  have wv : ∀ (i : Fin n) (q : ℕ), q ∈ Ico j (j + k) → t.x q ≠ i →
      (t.wt k j M + d - er i) (t.x q) = M q + d (t.x q) := fun i q hq h => by
    simp only [Pi.sub_apply, Pi.add_apply, unitVector_of_ne h, wt_x t P.up (by omega) M hq, sub_zero]
  by_cases hpk : p < j + k
  · rw [sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hii
      have hmin : min (p + 1) (j + k) = p + 1 := by omega
      rw [hmin] at hi
      refine weightMult_eq_zero_of_lex_lt P.c3 (p := p) (mem_Ico.2 ⟨hjp, hpk⟩) (fun q hq => ?_) ?_
      · have hq' := mem_Ico.1 hq
        rw [wv i q (mem_Ico.2 (by omega)) (hi i (by rwa [hmin] at hii) q (mem_Ico.2 (by omega))),
          hd0 q hq'.2, add_zero]
      · rw [wv i p (mem_Ico.2 ⟨hjp, hpk⟩) (hi i (by rwa [hmin] at hii) p (mem_Ico.2 (by omega)))]
        omega
  · have hpe : p = j + k := by omega
    subst hpe
    have hmin : min (j + k + 1) (j + k) = j + k := by omega
    rw [hmin] at hi ⊢
    set E : ℕ := if j + k = j + k ∧ d = er (t.x (j + k)) then 1 else 0 with hE
    have hb : ∀ i ∈ (t.L j).I \ (Ico j (j + k)).image t.x,
        (t.L j).bt (t.s k j M) (t.wt k j M + d - er i) ≤ if i = t.x (j + k) then E else 0 := by
      intro i hii
      have hv : ∀ q ∈ Ico j (j + k), (d - er i) (t.x q) = 0 := fun q hq => by
        simp only [Pi.sub_apply, hd0 q (mem_Ico.1 hq).2, unitVector_of_ne (hi i hii q hq), sub_zero]
      rw [add_sub_assoc, P.c2 _ hv, weightMult_one_apply]
      by_cases hz : d - er i = 0
      · have hde : d = er i := sub_eq_zero.1 hz
        have hix : i = t.x (j + k) := by
          by_contra hne
          have h1 := unitVector_of_ne (v := t.x (j + k)) (i := i) (Ne.symm hne)
          rw [← hde] at h1; omega
        rw [if_pos hz, if_pos hix, hE, if_pos ⟨rfl, hix ▸ hde⟩]
      · rw [if_neg hz]; exact Nat.zero_le _
    calc _ ≤ ∑ i ∈ (t.L j).I \ (Ico j (j + k)).image t.x, (if i = t.x (j + k) then E else 0) :=
          sum_le_sum hb
      _ ≤ E := by
          rw [sum_ite_eq']; split_ifs
          · exact le_rfl
          · exact Nat.zero_le _

theorem lower (P : Pt t j k M) {p : ℕ} {d : W n} (hp : p ≤ j + k)
    (hd0 : ∀ q < p, d (t.x q) = 0) :
    (∑ r ∈ Ico j (min (p + 1) (j + k)), (t.L j).bt (t.s k j (M + dl r)) (t.wt k j M + d)) +
        (if p = j + k ∧ d = er (t.x (j + k)) then 1 else 0) ≤
      (t.L j).eb (t.s k j M) (t.wt k j M + d) := by
  have hs : ∀ r ∈ Ico j (min (p + 1) (j + k)), r ∈ Ico j (j + k) := fun r hr => by
    have := mem_Ico.1 hr; exact mem_Ico.2 (by omega)
  have hinj : Set.InjOn (fun r => t.s k j (M + dl r)) (↑(Ico j (min (p + 1) (j + k))) : Set ℕ) := by
    intro a ha b hb e
    have ha' := hs a (by simpa using ha)
    have hb' := hs b (by simpa using hb)
    rcases lt_trichotomy a b with c | c | c
    · exact absurd e (s_ne P ha' hb' c)
    · exact c
    · exact absurd e.symm (s_ne P hb' ha' c)
  have hC : ∀ c ∈ (Ico j (min (p + 1) (j + k))).image (fun r => t.s k j (M + dl r)),
      1 ≤ (t.L j).T (t.s k j M) c := fun c hc => by
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hc
    exact P.hT r (hs r hr)
  by_cases hE : p = j + k ∧ d = er (t.x (j + k))
  · rw [if_pos hE]
    have hnot : t.sg (fun l => (t.S l).y) k j M ∉
        (Ico j (min (p + 1) (j + k))).image (fun r => t.s k j (M + dl r)) := fun hm => by
      obtain ⟨r, hr, e⟩ := mem_image.1 hm
      exact y_ne P (hs r hr) e.symm
    have h := sum_weightMult_le_of_adjacent (t.L j) (t.s k j M) (C := insert (t.sg (fun l => (t.S l).y) k j M)
      ((Ico j (min (p + 1) (j + k))).image (fun r => t.s k j (M + dl r)))) (fun c hc => by
        rcases mem_insert.1 hc with rfl | hc
        · exact P.hY
        · exact hC c hc) (t.wt k j M + d)
    rw [sum_insert hnot, sum_image hinj] at h
    have hy : 1 ≤ (t.L j).bt (t.sg (fun l => (t.S l).y) k j M) (t.wt k j M + d) := by
      rw [P.y2 d fun q hq => hd0 q (by have := mem_Ico.1 hq; omega), hE.2]
      have yx := (P.up (j + k) (by omega)).1.yx
      have nn := ((t.L (j + k)).βn (t.S (j + k)).y).1 (er (t.S (j + k)).x)
      show 1 ≤ (((t.L (j + k)).β ((t.L (j + k)).𝓑.b (t.S (j + k)).y)).coeff (er (t.S (j + k)).x)).toNat
      omega
    omega
  · rw [if_neg hE, add_zero]
    have h := sum_weightMult_le_of_adjacent (t.L j) (t.s k j M) _ hC (t.wt k j M + d)
    rwa [sum_image hinj] at h

theorem core (P : Pt t j k M) {p : ℕ} {d : W n} (hjp : j ≤ p) (hp : p ≤ j + k)
    (hd0 : ∀ q < p, d (t.x q) = 0) (hd : 0 < d (t.x p)) :
    (∑ r ∈ Ico j (min (p + 1) (j + k)), (t.L j).bt (t.s k j (M + dl r)) (t.wt k j M + d)) ≤
      ∑ r ∈ Ico j (min (p + 1) (j + k)), (t.L j).bt (t.s k j M) (t.wt k j M + d - er (t.x r)) :=
  Nat.le_of_add_le_add_right ((lower P hp hd0).trans (upper P hjp hp hd0 hd))

variable (t) in
theorem step (hD : DpL) (hLat : Lat) (hYL : GrownLatticeAdjacent) (hK : StepLemmas) {m0 j p : ℕ} {d : W n}
    (hup : t.Up (m0 + 1)) (hH : t.H m0) (hj : j < m0) (hjp : j ≤ p) (hp : p ≤ m0)
    (hd0 : ∀ q < p, d (t.x q) = 0) (hd : 0 < d (t.x p)) :
    ∀ᶠ M in D (m0 - j) j,
      (∑ r ∈ Ico j (min (p + 1) m0), (t.L j).bt (t.s (m0 - j) j (M + dl r)) (t.wt (m0 - j) j M + d)) ≤
      ∑ r ∈ Ico j (min (p + 1) m0), (t.L j).bt (t.s (m0 - j) j M) (t.wt (m0 - j) j M + d - er (t.x r)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.le
  simp only [Nat.add_sub_cancel_left]
  have up' : t.Up (j + k) := fun l hl => hup l (by omega)
  have L1 := hLat n t (j + k) hK up' (fun l => (t.L l).𝓑.o) k j le_rfl
  have L2 := hLat n t (j + k) hK up' (fun l => (t.S l).y) k j le_rfl
  have L1s := (eventually_all_finset (Ico j (j + k))).2 fun r hr => hD.2.1 k j _ L1 r hr
  have H1 := hH j (by omega)
  have Y1 := hYL n t (j + k) hK hup j (by omega)
  simp only [Nat.add_sub_cancel_left] at H1 Y1
  filter_upwards [L1, L2, L1s, H1, Y1] with M a1 a2 a3 a4 a5
  have P : Pt t j k M :=
    { up := hup, c2 := a1.2.1, c3 := a1.2.2, y2 := a2.2.1, y3 := a2.2.2
      s2 := fun r hr => by
        have h1 : (t.L j).bt (t.s k j (M + dl r)) (t.wt k j (M + dl r) + 0) =
            (t.L (j + k)).bt (t.L (j + k)).𝓑.o 0 := (a3 r hr).2.1 0 (fun _ _ => rfl)
        rw [add_zero, weightMult_one_apply, if_pos rfl] at h1
        rw [h1]; exact one_ne_zero
      s3 := fun r hr => (a3 r hr).2.2
      hT := a4.1
      hY := a5 }
  exact core P hjp hp hd0 hd

end IndexSetStep
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace IndexSetStep
variable {n : ℕ} (t : LevelTower₂ n)

theorem weightMult_latticePoint_succ {m : ℕ} (h : t.Up m) (c : ∀ l, (t.L l).B) (k l : ℕ) (hl : l + k + 1 ≤ m) (M : ℕ → ℤ)
    (h1 : (t.L l).h (t.x l) (t.sg c (k + 1) l M) = M l ∧
      (t.S l).cl (t.sg c (k + 1) l M) = (t.L (l + 1)).𝓑.b (t.sg c k (l + 1) M))
    (d' : W n) (hd : d' (t.x l) = 0) :
    (t.L l).bt (t.sg c (k + 1) l M) (t.wt (k + 1) l M + d') =
      (t.L (l + 1)).bt (t.sg c k (l + 1) M) (t.wt k (l + 1) M + d') := by
  have e : (t.wt k (l + 1) M + d') (t.S l).x = 0 := by
    show t.wt k (l + 1) M (t.x l) + d' (t.x l) = 0
    rw [hd, add_zero]
    refine wt_out t k (l + 1) M _ fun q hq => ?_
    have := mem_Ico.1 hq
    exact x_ne t h (by omega) (by omega)
  have h2 := (h l (by omega)).1.top (t.sg c (k + 1) l M) _ e
  have h1a : (t.L l).toLv0.h (t.S l).x (t.sg c (k + 1) l M) = M l := h1.1
  rw [h1a, h1.2] at h2
  have e2 : t.wt (k + 1) l M + d' = t.wt k (l + 1) M + d' + M l • er (t.S l).x := by
    rw [wt_succ]; show M l • er (t.x l) + _ + d' = _ + d' + M l • er (t.x l); abel
  unfold Lv0.bt
  rw [e2, ← h2]

theorem chain {m : ℕ} (hD : DpL) (hLat : Lat) (hK : StepLemmas) (h : t.Up m) (c : ∀ l, (t.L l).B) :
    ∀ (a l r kk K : ℕ), K = a + kk → r = l + a → r + kk ≤ m →
      ∀ᶠ M in D K l, ∀ d' : W n, (∀ q ∈ Ico l r, d' (t.x q) = 0) →
        (t.L l).bt (t.sg c K l M) (t.wt K l M + d') = (t.L r).bt (t.sg c kk r M) (t.wt kk r M + d') := by
  intro a
  induction a with
  | zero =>
    intro l r kk K hK' hr _
    obtain rfl : K = kk := by omega
    obtain rfl : r = l := by omega
    exact Eventually.of_forall fun _ _ _ => rfl
  | succ a ih =>
    intro l r kk K hK' hr hm
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨a + kk, by omega⟩
    have i1 := ih (l + 1) r kk K' (by omega) (by omega) hm
    have i2 := eventually_lift_one_level hD i1 (fun M j hM d' hd => by
      have s1 : t.sg c K' (l + 1) (Function.update M l j) = t.sg c K' (l + 1) M :=
        latticePoint_congr_on_Ico t c _ _ fun q hq => Function.update_of_ne (by have := mem_Ico.1 hq; omega) _ _
      have s2 : t.sg c kk r (Function.update M l j) = t.sg c kk r M :=
        latticePoint_congr_on_Ico t c _ _ fun q hq => Function.update_of_ne (by have := mem_Ico.1 hq; omega) _ _
      have w1 : t.wt K' (l + 1) (Function.update M l j) = t.wt K' (l + 1) M :=
        wt_congr t fun q hq => Function.update_of_ne (by have := mem_Ico.1 hq; omega) _ _
      have w2 : t.wt kk r (Function.update M l j) = t.wt kk r M :=
        wt_congr t fun q hq => Function.update_of_ne (by have := mem_Ico.1 hq; omega) _ _
      rw [s1, s2, w1, w2]; exact hM d' hd)
    have i3 := hLat n t m hK h c (K' + 1) l (by omega)
    filter_upwards [i2, i3] with M h2 h3 d' hd
    rw [weightMult_latticePoint_succ t h c K' l (by omega) M (h3.1 (by omega)) d' (hd l (mem_Ico.2 (by omega))),
      h2 d' fun q hq => hd q (by have := mem_Ico.1 hq; exact mem_Ico.2 (by omega))]

def LevelFunction (m0 : ℕ) (d : W n) (r : ℕ) (M : ℕ → ℤ) : ℕ :=
  (t.L r).bt (t.s (m0 - r) r M) (t.wt (m0 - r) r M + d - er (t.x r))

theorem update_add (M : ℕ → ℤ) (j : ℕ) (i : ℤ) :
    Function.update M j i + dl j = Function.update M j (i + 1) := by
  funext q
  by_cases e : q = j
  · subst e; simp [kroneckerDelta_apply_self]
  · simp [e, kroneckerDelta_apply_of_ne e]

theorem far (hD : DpL) (hLat : Lat) (hK : StepLemmas) {m0 j r : ℕ} {d : W n} (hup : t.Up (m0 + 1))
    (hjr : j < r) (hr : r < m0) (hd0 : ∀ q < r, d (t.x q) = 0)
    (ih : ∀ᶠ M in D (m0 - r) r, LevelFunction t m0 d r (M + dl r) = LevelFunction t m0 d r M) :
    ∀ᶠ M in D (m0 - j) j, (t.L j).bt (t.s (m0 - j) j (M + dl r)) (t.wt (m0 - j) j M + d) =
      (t.L j).bt (t.s (m0 - j) j M) (t.wt (m0 - j) j M + d - er (t.x r)) := by
  have up' : t.Up m0 := fun l hl => hup l (by omega)
  have T := chain t hD hLat hK up' (fun l => (t.L l).𝓑.o) (r - j) j r (m0 - r) (m0 - j)
    (by omega) (by omega) (by omega)
  have hrI : r ∈ Ico j (j + (m0 - j)) := mem_Ico.2 (by omega)
  have Ts := hD.2.1 _ _ _ T r hrI
  obtain ⟨a, rfl⟩ : ∃ a, r = j + a := ⟨r - j, by omega⟩
  have L := eventually_lift_levels (a := a) (kk := m0 - (j + a)) (l := j) hD ih (fun M M' hM h => by
    have ag : ∀ (w : ℕ → ℤ), ∀ q ∈ Ico (j + a) (j + a + (m0 - (j + a))), (M' + w) q = (M + w) q :=
      fun w q hq => by
        have := mem_Ico.1 hq
        simp only [Pi.add_apply, hM q (fun h' => by have := mem_Ico.1 h'; omega)]
    have ag0 : ∀ q ∈ Ico (j + a) (j + a + (m0 - (j + a))), M' q = M q := fun q hq => by
      have := mem_Ico.1 hq
      exact hM q (fun h' => by have := mem_Ico.1 h'; omega)
    unfold LevelFunction at h ⊢
    rw [show t.s (m0 - (j + a)) (j + a) (M' + dl (j + a)) = t.s (m0 - (j + a)) (j + a) (M + dl (j + a)) from
        latticePoint_congr_on_Ico t _ _ _ (ag _),
      show t.s (m0 - (j + a)) (j + a) M' = t.s (m0 - (j + a)) (j + a) M from latticePoint_congr_on_Ico t _ _ _ ag0,
      wt_congr t (ag (dl (j + a))), wt_congr t ag0]
    exact h)
  rw [show a + (m0 - (j + a)) = m0 - j by omega] at L
  filter_upwards [T, Ts, L] with M h1 h2 h3
  have hv : ∀ q ∈ Ico j (j + a), (d - er (t.x (j + a))) (t.x q) = 0 := fun q hq => by
    have hq' := mem_Ico.1 hq
    simp only [Pi.sub_apply, hd0 q hq'.2,
      unitVector_of_ne (show t.x q ≠ t.x (j + a) from (x_ne t up' (by omega) (by omega)).symm), sub_self]
  have b1 := h1 _ hv
  have b2 := h2 _ hv
  rw [wt_shift t _ _ _ M hrI, add_assoc, add_sub_cancel] at b2
  unfold LevelFunction at h3
  rw [add_sub_assoc]
  refine (b2.trans ?_).trans b1.symm
  rw [← add_sub_assoc, ← add_sub_assoc]
  exact h3

theorem main (hD : DpL) (hLat : Lat) (hYL : GrownLatticeAdjacent) (hK : StepLemmas) {m0 p : ℕ} {d : W n}
    (hup : t.Up (m0 + 1)) (hH : t.H m0) (hp : p ≤ m0)
    (hd0 : ∀ q < p, d (t.x q) = 0) (hd : 0 < d (t.x p)) :
    ∀ u j, m0 - j = u → j ≤ p → j < m0 → ∀ᶠ M in D (m0 - j) j, LevelFunction t m0 d j (M + dl j) = LevelFunction t m0 d j M := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro j hu hjp hj
    have S := step t hD hLat hYL hK hup hH hj hjp hp hd0 hd
    have F : ∀ᶠ M in D (m0 - j) j, ∀ r ∈ Ico (j + 1) (min (p + 1) m0),
        (t.L j).bt (t.s (m0 - j) j (M + dl r)) (t.wt (m0 - j) j M + d) =
          (t.L j).bt (t.s (m0 - j) j M) (t.wt (m0 - j) j M + d - er (t.x r)) :=
        (eventually_all_finset _).2 fun r hr => by
      have hr' := mem_Ico.1 hr
      exact far t hD hLat hK (d := d) (j := j) (r := r) hup (by omega) (by omega)
        (fun q hq => hd0 q (by omega)) (ih (m0 - r) (by omega) r rfl (by omega) (by omega))
    have hjI : j ∈ Ico j (j + (m0 - j)) := mem_Ico.2 (by omega)
    have ineq : ∀ᶠ M in D (m0 - j) j, LevelFunction t m0 d j (M + dl j) ≤ LevelFunction t m0 d j M := by
      filter_upwards [S, F] with M h1 h2
      rw [sum_eq_sum_Ico_succ_bot (by omega : j < min (p + 1) m0),
        sum_eq_sum_Ico_succ_bot (by omega : j < min (p + 1) m0),
        sum_congr rfl h2] at h1
      have h3 := Nat.le_of_add_le_add_right h1
      have e : t.wt (m0 - j) j (M + dl j) + d - er (t.x j) = t.wt (m0 - j) j M + d := by
        rw [wt_shift t _ _ _ M hjI]; abel
      unfold LevelFunction
      rw [e]; exact h3
    obtain ⟨K', hK'⟩ : ∃ K', m0 - j = K' + 1 := ⟨m0 - j - 1, by omega⟩
    rw [hK'] at ineq ⊢
    refine (hD.2.2.2.2.1 K' j _).2 ?_
    refine ((hD.2.2.2.2.1 K' j _).1 ineq).mono fun M hM => ?_
    have c := ev_const (fun i => LevelFunction t m0 d j (Function.update M j i)) (hM.mono fun i hi => by
      simpa only [update_add] using hi)
    exact c.mono fun i hi => by simpa only [update_add] using hi

end IndexSetStep

theorem l6a (h : DpL) (h' : Lat) (h'' : GrownLatticeAdjacent) : L6a := by
  intro n t m0 hK hup hH d p hp hd0 hd j hjp hj
  exact IndexSetStep.main t h h' h'' hK hup hH hp hd0 hd _ j rfl hjp hj

end SchurFunctorLifts.LL

end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantProduct
variable {n : ℕ} {blk : Fin n → ℕ}

def Y (blk : Fin n → ℕ) (s : Perm (Fin n)) : Prop := ∀ i, blk (s i) = blk i

theorem Y.mul {s t : Perm (Fin n)} (hs : Y blk s) (ht : Y blk t) : Y blk (s * t) := fun i => by
  rw [Perm.mul_apply, hs, ht]

theorem Y.inv {s : Perm (Fin n)} (hs : Y blk s) : Y blk s⁻¹ := fun i => by
  have := hs (s⁻¹ i)
  simpa using this.symm

theorem alt_eq (μ : W n) : alt blk μ = ∑ s with Y blk s, (s.sign : ℤ) • laurentMonomial₃ (pw s μ) := by
  simp only [alt]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

theorem coeff_sum' {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (w : W n) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

theorem coeff_smul' (c : ℤ) (f : IntLaurentPolynomialRing n) (w : W n) : (c • f).coeff w = c * f.coeff w := by
  rw [AddMonoidAlgebra.coeff_smul]; simp

theorem act_alt {s : Perm (Fin n)} (hs : Y blk s) (μ : W n) :
    act s (alt blk μ) = (s.sign : ℤ) • alt blk μ := by
  rw [alt_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft s) ?_ ?_
  · intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
    exact ⟨fun h => hs.mul h, fun h => by simpa using hs.inv.mul h⟩
  · intro t _
    rw [map_zsmul, act_laurentMonomial, Equiv.coe_mulLeft, permWeight_mul, smul_smul, Perm.sign_mul]
    congr 1
    rcases Int.units_eq_one_or s.sign with h | h <;> simp [h]

theorem coeff_alt_of_no {μ w : W n} (h : ∀ s, Y blk s → pw s μ ≠ w) : (alt blk μ).coeff w = 0 := by
  rw [alt_eq, coeff_sum']
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [coeff_smul', coeff_laurentMonomial, if_neg (h s (Finset.mem_filter.1 hs).2)]
  simp

def StrictAntiOnBlocks (blk : Fin n → ℕ) (μ : W n) : Prop := ∀ i j, i < j → blk i = blk j → μ j < μ i

theorem perm_one {μ ν : W n} (hμ : StrictAntiOnBlocks blk μ) (hν : StrictAntiOnBlocks blk ν) {s : Perm (Fin n)} (hs : Y blk s)
    (h : pw s μ = ν) : s = 1 := by
  have hv : ∀ j, ν j = μ (s⁻¹ j) := fun j => by rw [← h]; rfl
  have mono : ∀ i j, i < j → blk i = blk j → s⁻¹ i < s⁻¹ j := by
    intro i j hij hb
    by_contra hc
    have h1 := hν i j hij hb
    rw [hv, hv] at h1
    rcases (not_lt.1 hc).eq_or_lt with h2 | h2
    · rw [h2] at h1; exact lt_irrefl _ h1
    · have h3 := hμ _ _ h2 (by rw [hs.inv, hs.inv, hb])
      exact lt_asymm h1 h3
  have fix : ∀ i, s⁻¹ i = i := by
    intro i
    refine WellFoundedLT.induction (motive := fun i => s⁻¹ i = i) i fun i ih => ?_
    by_contra hne
    have h1 : i < s⁻¹ i := by
      rcases lt_trichotomy i (s⁻¹ i) with h | h | h
      · exact h
      · exact absurd h.symm hne
      · exact absurd ((s⁻¹).injective (ih _ h)) hne
    have h2 : s⁻¹ (s i) = i := by simp
    have hne' : s i ≠ i := fun h => hne (by rw [Perm.inv_eq_iff_eq]; exact h.symm)
    rcases lt_or_gt_of_ne hne' with h3 | h3
    · have := ih _ h3
      rw [h2] at this
      exact hne' this.symm
    · have := mono i (s i) h3 (hs i).symm
      rw [h2] at this
      exact lt_asymm this h1
  ext i
  have := fix i
  rw [Perm.inv_eq_iff_eq] at this
  simp [← this]

theorem coeff_alt_self {μ : W n} (hμ : StrictAntiOnBlocks blk μ) : (alt blk μ).coeff μ = 1 := by
  rw [alt_eq, coeff_sum', Finset.sum_eq_single 1]
  · simp
  · intro s hs h1
    rw [coeff_smul', coeff_laurentMonomial, if_neg (fun h => h1 (perm_one hμ hμ (Finset.mem_filter.1 hs).2 h))]
    simp
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => rfl⟩) h

theorem coeff_alt_ne {μ ν : W n} (hμ : StrictAntiOnBlocks blk μ) (hν : StrictAntiOnBlocks blk ν) (hne : μ ≠ ν) :
    (alt blk μ).coeff ν = 0 :=
  coeff_alt_of_no fun s hs h => hne (by
    have := perm_one hμ hν hs h
    subst this
    simpa using h)

theorem strictAntiOnBlocks_del : StrictAntiOnBlocks blk (del blk) := by
  intro i j hij hb
  have hss : (Finset.univ.filter fun t => j < t ∧ blk t = blk j) ⊂
      (Finset.univ.filter fun t => i < t ∧ blk t = blk i) := by
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨hij.trans ht.1, by rw [ht.2, hb]⟩
    · simp [hij, hb]
    · simp
  have := Finset.card_lt_card hss
  simp only [del]
  exact_mod_cast this

theorem alt_del_ne : alt blk (del blk) ≠ 0 := fun h => by
  have := coeff_alt_self (strictAntiOnBlocks_del (blk := blk))
  rw [h] at this
  simp at this

theorem BS_add_del_of_dom {l : W n} (hl : Dom blk l) : StrictAntiOnBlocks blk (l + del blk) := by
  intro i j hij hb
  have h1 := hl i j hij.le hb
  have h2 := strictAntiOnBlocks_del i j hij hb
  simp only [Pi.add_apply]
  omega

theorem act_of_mul {f : IntLaurentPolynomialRing n} {μ : W n} (h : f * alt blk (del blk) = alt blk μ)
    {s : Perm (Fin n)} (hs : Y blk s) : act s f = f := by
  apply mul_right_cancel₀ (alt_del_ne (blk := blk))
  have h2 := congrArg (act s) h
  rw [map_mul, act_alt hs, act_alt hs, ← h, mul_smul_comm] at h2
  rcases Int.units_eq_one_or s.sign with h3 | h3 <;> simpa [h3] using h2

def E (I : Finset (Fin n)) : IntLaurentPolynomialRing n := ∑ j ∈ I, laurentMonomial₃ (er j)

theorem coeff_E (I : Finset (Fin n)) (t : Fin n) : (E I).coeff (er t) = if t ∈ I then 1 else 0 := by
  rw [E, coeff_sum']
  simp [coeff_laurentMonomial, basisWeight_injective.eq_iff]

theorem stable {I : Finset (Fin n)} {s : Perm (Fin n)} (h : act s (E I) = E I) (j : Fin n) :
    s j ∈ I ↔ j ∈ I := by
  have h1 := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff (er (s j))) h
  have h0 : pw s⁻¹ (er (s j)) = er j := by rw [permWeight_unitVector]; simp
  simp only [coeff_act, h0, coeff_E] at h1
  split_ifs at h1 with h2 h3 h3 <;> simp_all

def First (blk : Fin n → ℕ) (j : Fin n) : Prop := ∀ t, blk t = blk j → j ≤ t

theorem coeff_E_mul {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) (hf : First blk j) :
    (E I * alt blk (del blk)).coeff (del blk + er j) = 1 := by
  rw [E, Finset.sum_mul, coeff_sum', Finset.sum_eq_single j]
  · rw [coeff_laurentMonomial_mul, add_sub_cancel_right]
    exact coeff_alt_self strictAntiOnBlocks_del
  · intro j' _ hne
    rw [coeff_laurentMonomial_mul]
    refine coeff_alt_of_no fun s hs h => ?_
    have h1 := congrFun h j
    have h2 : del blk (s⁻¹ j) ≤ del blk j := by
      have hb : blk (s⁻¹ j) = blk j := hs.inv j
      rcases (hf _ hb).eq_or_lt with h3 | h3
      · rw [← h3]
      · exact (strictAntiOnBlocks_del _ _ h3 hb.symm).le
    simp [er, hne.symm] at h1
    have h2' : del blk (s.symm j) ≤ del blk j := h2
    omega
  · intro h; exact absurd hj h

theorem BS_del_add_basisWeight {j : Fin n} (hf : First blk j) : StrictAntiOnBlocks blk (del blk + er j) := by
  intro a b hab hb
  have h1 := strictAntiOnBlocks_del a b hab hb
  have hbj : b ≠ j := fun h => by
    subst h
    exact absurd (hf a hb) (not_le.2 hab)
  simp only [Pi.add_apply, er, Pi.single_apply, if_neg hbj]
  split_ifs <;> omega

theorem blocks {R B : Type} [CommRing R] {D : Dat R B} {k : R →+* IntLaurentPolynomialRing n}
    {lam : B ≃ {l : W n // Dom blk l}} (hs : IsSch D k blk lam) {r : ℕ} (bk' : Fin n → Fin r)
    (π : Fin r → B) (hπ : ∀ i, k (D.b (π i)) = ∑ j with bk' j = i, laurentMonomial₃ (er j)) (j1 j2 : Fin n) :
    blk j1 = blk j2 ↔ bk' j1 = bk' j2 := by
  have h1 : ∀ i, E (Finset.univ.filter fun j => bk' j = i) * alt blk (del blk) =
      alt blk ((lam (π i)).1 + del blk) := fun i => by
    rw [E, ← hπ]; exact hs.2.2.2 _
  have stab : ∀ i s, Y blk s → ∀ j, s j ∈ (Finset.univ.filter fun j => bk' j = i) ↔
      j ∈ (Finset.univ.filter fun j => bk' j = i) :=
    fun i s hy j => stable (act_of_mul (h1 i) hy) j
  have fwd : ∀ a b, blk a = blk b → bk' a = bk' b := by
    intro a b hab
    have hy : Y blk (swap a b) := by
      intro t
      rw [swap_apply_def]
      split_ifs with h2 h3
      · rw [h2, hab]
      · rw [h3, hab]
      · rfl
    have := (stab (bk' a) _ hy a).2 (by simp)
    simp only [swap_apply_left, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.symm
  have ex : ∀ j, ∃ f, blk f = blk j ∧ First blk f := by
    intro j
    obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun t => blk t = blk j) id
      ⟨j, by simp⟩
    have hfj := (Finset.mem_filter.1 hf).2
    exact ⟨f, hfj, fun t ht => hmin t (by simp [ht, hfj])⟩
  have one : ∀ i f, bk' f = i → First blk f → (lam (π i)).1 = er f := by
    intro i f hf hfirst
    have c1 := coeff_E_mul (I := Finset.univ.filter fun j => bk' j = i) (by simp [hf]) hfirst
    rw [h1 i] at c1
    have hl : (lam (π i)).1 + del blk = del blk + er f := by
      by_contra hne
      rw [coeff_alt_ne (BS_add_del_of_dom (lam (π i)).2) (BS_del_add_basisWeight hfirst) hne] at c1
      simp at c1
    rw [add_comm (del blk)] at hl
    exact add_right_cancel hl
  refine ⟨fwd _ _, fun h => ?_⟩
  obtain ⟨f1, b1, F1⟩ := ex j1
  obtain ⟨f2, b2, F2⟩ := ex j2
  have e1 := one (bk' j1) f1 (fwd _ _ b1) F1
  have e2 := one (bk' j1) f2 (by rw [fwd _ _ b2, h]) F2
  have : f1 = f2 := basisWeight_injective (e1.symm.trans e2)
  rw [← b1, ← b2, this]

end BlockAlternantProduct
end SchurFunctorLifts
end
end
section
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.SatakeUnitModulus
variable {n : ℕ}

theorem dirac_sum {ι : Type} (t : ι → T n) (w : ι → ℝ) (hw : ∀ v, 0 ≤ w v) (hs : HasSum w 1) :
    ∃ ν : ProbabilityMeasure (T n), ∀ f : T n → ℂ, Continuous f →
      HasSum (fun v => (w v : ℂ) * f (t v)) (∫ x, f x ∂(ν : Measure (T n))) := by
  let μ : Measure (T n) := Measure.sum fun v => ENNReal.ofReal (w v) • Measure.dirac (t v)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hs.summable, hs.tsum_eq, ENNReal.ofReal_one]⟩
  refine ⟨⟨μ, hμ⟩, fun f hf => ?_⟩
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have := hasSum_integral_measure hi
  have e : (fun v => ∫ x, f x ∂(ENNReal.ofReal (w v) • Measure.dirac (t v))) =
      fun v => (w v : ℂ) * f (t v) := by
    funext v
    rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable, ENNReal.toReal_ofReal (hw v)]
    simp [Complex.real_smul]
  rw [e] at this
  exact this

theorem cluster {B : Type} (f : B → T n → ℂ) (hf : ∀ ρ, Continuous (f ρ)) (m : B → ℂ)
    (h : ∀ (F : Finset B) (ε : ℝ), 0 < ε → ∃ ν : ProbabilityMeasure (T n), ∀ ρ ∈ F,
      ‖∫ x, f ρ x ∂(ν : Measure (T n)) - m ρ‖ ≤ ε) :
    ∃ μ : ProbabilityMeasure (T n), ∀ ρ, ∫ x, f ρ x ∂(μ : Measure (T n)) = m ρ := by
  choose ν hν using fun j : Finset B × ℕ => h j.1 (1 / ((j.2 : ℝ) + 1)) (by positivity)
  let U : Ultrafilter (Finset B × ℕ) := Ultrafilter.of atTop
  let V : Ultrafilter (ProbabilityMeasure (T n)) := U.map ν
  refine ⟨V.lim, fun ρ => ?_⟩
  have hV : Tendsto ν U (𝓝 V.lim) := V.le_nhds_lim
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hV
  have h1 := hV (BoundedContinuousFunction.mkOfCompact ⟨f ρ, hf ρ⟩)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at h1
  refine tendsto_nhds_unique h1 ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Ultrafilter.of_le (atTop : Filter (Finset B × ℕ)) ?_
  filter_upwards [eventually_ge_atTop (({ρ} : Finset B), N)] with j hj
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (hν j ρ (Finset.singleton_subset_iff.1 hj.1)) (lt_of_le_of_lt ?_ hN)
  have : (N : ℝ) ≤ j.2 := by exact_mod_cast hj.2
  gcongr

def sh (u : UnitAddCircle) (t : T n) : T n := fun i => u + t i

theorem continuous_sh : Continuous fun p : T n × UnitAddCircle => sh p.2 p.1 :=
  continuous_pi fun i => continuous_snd.add ((continuous_apply i).comp continuous_fst)

theorem avg_circle (μ0 : ProbabilityMeasure (T n)) : ∃ μ : Measure (T n), IsProbabilityMeasure μ ∧
    ∀ f : T n → ℂ, Continuous f →
      ∫ x, f x ∂μ = ∫ t, ∫ u, f (sh u t) ∂AddCircle.haarAddCircle ∂(μ0 : Measure (T n)) := by
  refine ⟨((μ0 : Measure (T n)).prod AddCircle.haarAddCircle).map (fun p => sh p.2 p.1), ?_, fun f hf => ?_⟩
  · exact Measure.isProbabilityMeasure_map continuous_sh.measurable.aemeasurable
  · rw [integral_map continuous_sh.measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_prod _ ((hf.comp continuous_sh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem four_prod' (s : Finset (Fin n)) (e : Fin n → ℤ) (x : UnitAddCircle) :
    ∏ i ∈ s, fourier (e i) x = fourier (∑ i ∈ s, e i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, fourier_add, ih]

theorem mFourier_scalarShift (w : W n) (u : UnitAddCircle) (t : T n) :
    UnitAddTorus.mFourier w (sh u t) = fourier (∑ i, w i) u * UnitAddTorus.mFourier w t := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← four_prod', ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sh, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem ev_sum (t : T n) (f : IntLaurentPolynomialRing n) :
    ev t f = ∑ w ∈ f.coeff.support, (f.coeff w : ℂ) * UnitAddTorus.mFourier w t := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : (AddMonoidAlgebra.single w (f.coeff w) : IntLaurentPolynomialRing n) = (f.coeff w) • laurentMonomial₃ w := by
    simp [laurentMonomial₃]
  rw [this, map_zsmul, evalTorus_monomial]; simp

theorem ev_sh (f : IntLaurentPolynomialRing n) (d : ℤ) (hd : ∀ w, f.coeff w ≠ 0 → ∑ i, w i = d) (u : UnitAddCircle) (t : T n) :
    ev (sh u t) f = fourier d u * ev t f := by
  rw [ev_sum, ev_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mFourier_scalarShift, hd w (Finsupp.mem_support_iff.1 hw)]; ring

theorem integral_fourier (d : ℤ) :
    ∫ u, fourier d u ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = if d = 0 then 1 else 0 := by
  split_ifs with hd
  · subst hd; simp
  · exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hd one_pos)

end SchurFunctorLifts.SatakeUnitModulus
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantProduct
variable {r : ℕ} {n : Fin r → ℕ}

theorem sig_apply (p : ∀ i, Perm (Fin (n i))) (a : Fin r) (b : Fin (n a)) :
    Perm.sigmaCongrRight p ⟨a, b⟩ = ⟨a, p a b⟩ := rfl

theorem sigma_swap (i : Fin r) (a b : Fin (n i)) :
    Perm.sigmaCongrRight (Pi.mulSingle i (swap a b) : ∀ i, Perm (Fin (n i))) =
      swap (⟨i, a⟩ : Σ i, Fin (n i)) ⟨i, b⟩ := by
  ext1 ⟨c, d⟩
  rw [sig_apply]
  by_cases h : c = i
  · subst h
    rw [Pi.mulSingle_eq_same]
    by_cases h1 : d = a
    · subst h1; simp
    by_cases h2 : d = b
    · subst h2; simp
    rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2)]
  · rw [swap_apply_of_ne_of_ne (by simp [h]) (by simp [h]), Pi.mulSingle_eq_of_ne h]
    rfl

theorem sign_single (i : Fin r) (t : Perm (Fin (n i))) :
    Perm.sign (Perm.sigmaCongrRight (Pi.mulSingle i t : ∀ i, Perm (Fin (n i)))) = Perm.sign t := by
  refine Perm.swap_induction_on t ?_ ?_
  · simp
  · intro f x y hne ih
    rw [Pi.mulSingle_mul, ← Perm.sigmaCongrRight_mul, Perm.sign_mul, ih, sigma_swap, Perm.sign_mul,
      Perm.sign_swap hne, Perm.sign_swap (by simpa using hne)]

theorem sign_sigma (p : ∀ i, Perm (Fin (n i))) :
    Perm.sign (Perm.sigmaCongrRight p) = ∏ i, Perm.sign (p i) := by
  have key : ∀ s : Finset (Fin r), Perm.sign (Perm.sigmaCongrRight fun i => if i ∈ s then p i else 1) =
      ∏ i ∈ s, Perm.sign (p i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun i => if i ∈ (∅ : Finset (Fin r)) then p i else 1) = (1 : ∀ i, Perm (Fin (n i))) := by
        funext i; simp
      rw [this, Perm.sigmaCongrRight_one]
      simp
    | insert a s ha ih =>
      have : (fun i => if i ∈ insert a s then p i else 1) =
          (Pi.mulSingle a (p a) : ∀ i, Perm (Fin (n i))) * fun i => if i ∈ s then p i else 1 := by
        funext i
        by_cases h : i = a
        · subst h; simp [ha]
        · simp [h]
      rw [this, ← Perm.sigmaCongrRight_mul, Perm.sign_mul, sign_single, ih, Finset.prod_insert ha]
  simpa using key Finset.univ

variable {N : ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N) {blk : Fin N → ℕ}

def ex (i : Fin r) : W (n i) →+ W N where
  toFun w := ∑ j, w j • er (e ⟨i, j⟩)
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

theorem ex_apply (i : Fin r) (w : W (n i)) : ex e i w = ∑ j, w j • er (e ⟨i, j⟩) := rfl

def ι (i : Fin r) : IntLaurentPolynomialRing (n i) →+* IntLaurentPolynomialRing N := AddMonoidAlgebra.mapDomainRingHom ℤ (ex e i)

theorem blockEmbedding_monomial (i : Fin r) (w : W (n i)) : ι e i (laurentMonomial₃ w) = laurentMonomial₃ (ex e i w) := by simp [ι, laurentMonomial₃]

theorem ex_sum (w : ∀ i, W (n i)) (t : Fin N) :
    (∑ i, ex e i (w i)) t = w (e.symm t).1 (e.symm t).2 := by
  simp only [Finset.sum_apply, ex_apply, Pi.smul_apply, er, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [← Fintype.sum_sigma (fun c : Σ i, Fin (n i) => if t = e c then w c.1 c.2 else 0),
    Fintype.sum_eq_single (e.symm t)]
  · simp
  · intro c hc
    rw [if_neg]
    intro h
    exact hc (by simp [h])

def S (p : ∀ i, Perm (Fin (n i))) : Perm (Fin N) := e.permCongr (Perm.sigmaCongrRight p)

theorem S_apply (p : ∀ i, Perm (Fin (n i))) (a : Fin r) (b : Fin (n a)) :
    S e p (e ⟨a, b⟩) = e ⟨a, p a b⟩ := by
  rw [S, permCongr_apply, symm_apply_apply]
  rfl

theorem S_inv_apply (p : ∀ i, Perm (Fin (n i))) (a : Fin r) (b : Fin (n a)) :
    (S e p)⁻¹ (e ⟨a, b⟩) = e ⟨a, (p a)⁻¹ b⟩ := by
  rw [Perm.inv_eq_iff_eq, S_apply]
  simp

theorem sign_S (p : ∀ i, Perm (Fin (n i))) : ((S e p).sign : ℤ) = ∏ i, ((p i).sign : ℤ) := by
  rw [S, Perm.sign_permCongr, sign_sigma]
  simp

theorem permWeight_S_eq_sum_blocks (p : ∀ i, Perm (Fin (n i))) (ν : W N) :
    pw (S e p) ν = ∑ i, ex e i (pw (p i) fun j => ν (e ⟨i, j⟩)) := by
  funext t
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
  rw [ex_sum, Equiv.symm_apply_apply]
  show ν ((S e p)⁻¹ (e ⟨a, b⟩)) = ν (e ⟨a, (p a)⁻¹ b⟩)
  rw [S_inv_apply]

variable (hb : ∀ c d, blk (e c) = blk (e d) ↔ c.1 = d.1)
include hb

theorem S_Y (p : ∀ i, Perm (Fin (n i))) : Y blk (S e p) := by
  intro t
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
  rw [S_apply]
  exact (hb _ _).2 rfl

omit hb in
theorem S_inj : Function.Injective (S (n := n) e) := by
  intro p q h
  funext i
  ext1 j
  have h2 : (⟨i, p i j⟩ : Σ i, Fin (n i)) = ⟨i, q i j⟩ :=
    e.injective (by rw [← S_apply, ← S_apply, h])
  simpa using h2

theorem S_surj {s : Perm (Fin N)} (hs : Y blk s) : ∃ p, S e p = s := by
  have h : ∀ i j, ∃ j', s (e ⟨i, j⟩) = e ⟨i, j'⟩ := by
    intro i j
    obtain ⟨⟨a, b⟩, hc⟩ := e.surjective (s (e ⟨i, j⟩))
    have : a = i := (hb ⟨a, b⟩ ⟨i, j⟩).1 (by rw [hc]; exact hs _)
    subst this
    exact ⟨b, hc.symm⟩
  choose f hf using h
  have inj : ∀ i, Function.Injective (f i) := fun i a b hab => by
    have h1 : s (e ⟨i, a⟩) = s (e ⟨i, b⟩) := by rw [hf, hf, hab]
    have h2 := e.injective (s.injective h1)
    simpa using h2
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.1 (inj i)), ?_⟩
  ext1 t
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
  rw [S_apply, hf]
  rfl

theorem alt_prod (ν : W N) :
    alt blk ν = ∏ i, ι e i (alt (fun _ => 0) fun j => ν (e ⟨i, j⟩)) := by
  have h1 : ∀ i (μ : W (n i)), ι e i (alt (fun _ => 0) μ) =
      ∑ s : Perm (Fin (n i)), (s.sign : ℤ) • laurentMonomial₃ (ex e i (pw s μ)) := by
    intro i μ
    simp [alt, map_sum, blockEmbedding_monomial]
  simp_rw [h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, alt_eq]
  symm
  refine Finset.sum_nbij (S e) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, S_Y e hb p⟩
  · exact (S_inj e).injOn
  · intro s hs
    obtain ⟨p, hp⟩ := S_surj e hb (Finset.mem_filter.1 hs).2
    exact ⟨p, by simp, hp⟩
  · intro p _
    rw [Finset.prod_smul, ← LaurentMonomialExponents.laurent_monomial_sum, ← permWeight_S_eq_sum_blocks, sign_S]

variable (hm : ∀ i, StrictMono fun j => e ⟨i, j⟩)
include hm

theorem del_e (i : Fin r) (j : Fin (n i)) : del blk (e ⟨i, j⟩) = del (fun _ : Fin (n i) => 0) j := by
  simp only [del]
  congr 1
  have : (Finset.univ.filter fun t => e ⟨i, j⟩ < t ∧ blk t = blk (e ⟨i, j⟩)) =
      (Finset.univ.filter fun t : Fin (n i) => j < t ∧ True).image (fun j => e ⟨i, j⟩) := by
    ext t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have : a = i := (hb _ _).1 h2
      subst this
      exact ⟨b, ⟨(hm a).lt_iff_lt.1 h1, trivial⟩, rfl⟩
    · rintro ⟨b', ⟨h1, _⟩, h2⟩
      have h3 := e.injective h2
      cases h3
      exact ⟨(hm i).lt_iff_lt.2 h1, (hb _ _).2 rfl⟩
  rw [this, Finset.card_image_of_injective _ (hm i).injective]

omit hb hm in
def μ (l : ∀ i, Dominant (n i)) : W N := fun t => (l (e.symm t).1).1 (e.symm t).2

omit hb hm in
theorem μ_e (l : ∀ i, Dominant (n i)) (i : Fin r) (j : Fin (n i)) : μ e l (e ⟨i, j⟩) = (l i).1 j := by
  show (l (e.symm (e ⟨i, j⟩)).1).1 (e.symm (e ⟨i, j⟩)).2 = _
  rw [Equiv.symm_apply_apply]

theorem μ_dom (l : ∀ i, Dominant (n i)) : Dom blk (μ e l) := by
  intro a b hab hbk
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective b
  have : i = i' := (hb _ _).1 hbk
  subst this
  rw [μ_e, μ_e]
  exact (l i).2 ((hm i).le_iff_le.1 hab)

theorem core (hGT : GelfandTsetlinWeylFormula) {R B : Type} [CommRing R] {D : Dat R B} {k : R →+* IntLaurentPolynomialRing N}
    {lam : B ≃ {l : W N // Dom blk l}} (hs : IsSch D k blk lam) (l : ∀ i, Dominant (n i)) :
    ∃ ρ, k (D.b ρ) = ∏ i, ι e i (ch (l i).1) := by
  refine ⟨lam.symm ⟨μ e l, μ_dom e hb hm l⟩, ?_⟩
  apply mul_right_cancel₀ (alt_del_ne (blk := blk))
  rw [hs.2.2.2, Equiv.apply_symm_apply, alt_prod e hb, alt_prod e hb (del blk),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (fun j => del blk (e ⟨i, j⟩)) = del fun _ : Fin (n i) => 0 :=
    funext (del_e e hb hm i)
  have h2 : (fun j => (μ e l + del blk) (e ⟨i, j⟩)) = (l i).1 + del fun _ : Fin (n i) => 0 := by
    funext j
    simp only [Pi.add_apply, μ_e, del_e e hb hm]
  rw [h1, h2, ← map_mul, hGT]

end BlockAlternantProduct
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantProduct
variable {r : ℕ} {n : Fin r → ℕ}

def ProductMultiset₂ (s : Finset (Fin r)) (A : Fin r → Multiset ℂ) : Multiset ℂ :=
  (Multiset.pi s.val A).map fun c => ∏ i ∈ s, if h : i ∈ s.val then c i h else 1

theorem eigs_eq_productMultiset_univ (l : ∀ i, Dominant (n i)) (x : ∀ i, Fin (n i) → ℂ) :
    exteriorTensorEigenvalues l x = ProductMultiset₂ Finset.univ fun i => eig (l i) (x i) := by
  unfold exteriorTensorEigenvalues ProductMultiset₂
  refine Multiset.map_congr rfl fun c _ => Finset.prod_congr rfl fun i _ => ?_
  rw [dif_pos (show i ∈ Finset.univ.val from Finset.mem_univ i)]

theorem productMultiset_empty (A : Fin r → Multiset ℂ) : ProductMultiset₂ ∅ A = {1} := by
  simp [ProductMultiset₂]

theorem bind_map' {α β γ : Type*} (m : Multiset α) (f : α → β) (g : β → Multiset γ) :
    (m.map f).bind g = m.bind fun a => g (f a) := by
  simp only [Multiset.bind, Multiset.map_map]
  rfl

theorem productMultiset_insert {a : Fin r} {s : Finset (Fin r)} (ha : a ∉ s) (A : Fin r → Multiset ℂ) :
    ProductMultiset₂ (insert a s) A = (A a).bind fun b => (ProductMultiset₂ s A).map (b * ·) := by
  unfold ProductMultiset₂
  rw [Finset.insert_val_of_notMem ha, Multiset.pi_cons, Multiset.map_bind]
  congr 1
  funext b
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp]
  rw [Finset.prod_insert ha, dif_pos (Multiset.mem_cons_self a _), Multiset.Pi.cons_same]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ a := fun h => ha (h ▸ hi)
  have h1 : i ∈ s.val := hi
  rw [dif_pos (Multiset.mem_cons_of_mem h1), dif_pos h1, Multiset.Pi.cons_ne _ hne]

theorem sum_productMultiset (s : Finset (Fin r)) (A : Fin r → Multiset ℂ) : (ProductMultiset₂ s A).sum = ∏ i ∈ s, (A i).sum := by
  induction s using Finset.induction_on with
  | empty => simp [productMultiset_empty]
  | insert a s ha ih =>
    rw [productMultiset_insert ha, Finset.prod_insert ha, Multiset.sum_bind, ← ih]
    have : ∀ b : ℂ, ((ProductMultiset₂ s A).map (b * ·)).sum = b * (ProductMultiset₂ s A).sum := fun b => by
      simpa using Multiset.sum_map_mul_left (s := ProductMultiset₂ s A) (a := b) (f := id)
    simp only [this]
    simpa using Multiset.sum_map_mul_right (s := A a) (a := (ProductMultiset₂ s A).sum) (f := id)

theorem card_productMultiset (s : Finset (Fin r)) (A : Fin r → Multiset ℂ) :
    (ProductMultiset₂ s A).card = ∏ i ∈ s, (A i).card := by
  rw [ProductMultiset₂, Multiset.card_map, Multiset.card_pi]
  rfl

section
variable {N : ℕ}

theorem map_weights_prod_eq_productMultiset (g : W N → ℂ) (g0 : g 0 = 1) (gadd : ∀ a b, g (a + b) = g a * g b)
    (A : Fin r → Multiset (W N)) (s : Finset (Fin r)) :
    (weightMultiset₂ (∏ i ∈ s, ms (A i))).map g = ProductMultiset₂ s fun i => (A i).map g := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (1 : IntLaurentPolynomialRing N) = laurentMonomial₃ 0 := rfl
    rw [Finset.prod_empty, h, weights_monomial, productMultiset_empty, Multiset.map_singleton, g0]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, weightMultiset_mul (HasNonnegCoeffs.ms _) (HasNonnegCoeffs.prod _ _ fun i _ => HasNonnegCoeffs.ms _), weights_monomialSum,
      Multiset.map_bind, productMultiset_insert ha, bind_map', ← ih]
    congr 1
    funext b
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => gadd _ _

theorem complexEval_monomial_smul_unitVector (x : Fin N → ℂˣ) (m : ℤ) (c : Fin N) : evC x (laurentMonomial₃ (m • er c)) = (x c : ℂ) ^ m := by
  have h : (∏ i, x i ^ (m • er c : W N) i) = x c ^ m := by
    rw [Finset.prod_eq_single c]
    · simp [er]
    · intro b _ hb
      simp [er, hb]
    · intro h
      exact absurd (Finset.mem_univ c) h
  rw [evalUnits_monomial, h]
  simp

theorem complexEval_monomial_blockExtend (e : (Σ i, Fin (n i)) ≃ Fin N) (x : Fin N → ℂˣ) (i : Fin r) (w : W (n i)) :
    evC x (laurentMonomial₃ (ex e i w)) = mon (fun j => (x (e ⟨i, j⟩) : ℂ)) w := by
  rw [ex_apply, LaurentMonomialExponents.laurent_monomial_sum, map_prod]
  exact Finset.prod_congr rfl fun j _ => complexEval_monomial_smul_unitVector x _ _

theorem complexEval_monomial_add (x : Fin N → ℂˣ) (a b : W N) : evC x (laurentMonomial₃ (a + b)) = evC x (laurentMonomial₃ a) * evC x (laurentMonomial₃ b) := by
  rw [laurentMonomial_add, map_mul]

theorem core2 (e : (Σ i, Fin (n i)) ≃ Fin N) (l : ∀ i, Dominant (n i)) (x : Fin N → ℂˣ) :
    ((weightMultiset₂ (∏ i, ι e i (ch (l i).1))).map fun w => evC x (laurentMonomial₃ w)) =
      exteriorTensorEigenvalues l fun i j => (x (e ⟨i, j⟩) : ℂ) := by
  have h : ∀ i, ι e i (ch (l i).1) = ms ((gelfandTsetlinWeights (n i) (l i).1).map (ex e i)) := fun i => by
    simp [ch, ms, map_multiset_sum, Multiset.map_map, blockEmbedding_monomial]
  simp_rw [h]
  rw [map_weights_prod_eq_productMultiset _ (by simp) (complexEval_monomial_add x), eigs_eq_productMultiset_univ]
  congr 1
  funext i
  rw [Multiset.map_map, eig]
  exact Multiset.map_congr rfl fun w _ => complexEval_monomial_blockExtend e x i w

theorem exists_mono (bk' : Fin N → Fin r) (e : (Σ i, Fin (n i)) ≃ Fin N)
    (hbe : ∀ i j, bk' (e ⟨i, j⟩) = i) :
    ∃ (e' : (Σ i, Fin (n i)) ≃ Fin N) (s : ∀ i, Perm (Fin (n i))),
      (∀ i, StrictMono fun j => e' ⟨i, j⟩) ∧ (∀ i j, bk' (e' ⟨i, j⟩) = i) ∧
      ∀ i j, e ⟨i, j⟩ = e' ⟨i, s i j⟩ := by
  have hc : ∀ i, (Finset.univ.filter fun t => bk' t = i).card = n i := by
    intro i
    have h1 : (Finset.univ.filter fun t => bk' t = i) = Finset.univ.image fun j => e ⟨i, j⟩ := by
      ext t
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hbe]
      constructor
      · rintro rfl
        exact ⟨b, rfl⟩
      · rintro ⟨b', h⟩
        have := e.injective h
        cases this
        rfl
    rw [h1, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    have := e.injective hab
    simpa using this
  let o : ∀ i, Fin (n i) ↪o Fin N := fun i => Finset.orderEmbOfFin _ (hc i)
  have hbo : ∀ i j, bk' (o i j) = i := fun i j => by
    exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ (hc i) j)).2
  have hin : ∀ i t, bk' t = i → ∃ j, o i j = t := fun i t h => by
    have : t ∈ Set.range (o i) := by
      rw [Finset.range_orderEmbOfFin]
      simp [h]
    exact this
  have bij : Function.Bijective fun c : Σ i, Fin (n i) => o c.1 c.2 := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h1 : a = a' := by
        have := congrArg bk' h
        simpa [hbo] using this
      subst h1
      have : b = b' := (o a).injective h
      rw [this]
    · intro t
      obtain ⟨j, hj⟩ := hin _ t rfl
      exact ⟨⟨_, j⟩, hj⟩
  have hf : ∀ i j, ∃ j', e ⟨i, j⟩ = o i j' := fun i j => by
    obtain ⟨j', h⟩ := hin i _ (hbe i j)
    exact ⟨j', h.symm⟩
  choose f hf using hf
  have inj : ∀ i, Function.Injective (f i) := fun i a b hab => by
    have h1 : e ⟨i, a⟩ = e ⟨i, b⟩ := by rw [hf, hf, hab]
    have h2 := e.injective h1
    simpa using h2
  refine ⟨Equiv.ofBijective _ bij,
    fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.1 (inj i)), ?_, ?_, ?_⟩
  · exact fun i => (o i).strictMono
  · exact hbo
  · exact hf
end

theorem act_character_eq_self {m : ℕ} (hGT : GelfandTsetlinWeylFormula) (l : Dominant m) (s : Perm (Fin m)) : act s (ch l.1) = ch l.1 :=
  act_of_mul (blk := fun _ => 0) (hGT m l) fun _ => rfl

theorem gt_map {m : ℕ} (hGT : GelfandTsetlinWeylFormula) (l : Dominant m) (s : Perm (Fin m)) :
    (gelfandTsetlinWeights m l.1).map (pw s) = gelfandTsetlinWeights m l.1 := by
  have h : act s (ms (gelfandTsetlinWeights m l.1)) = ms ((gelfandTsetlinWeights m l.1).map (pw s)) := by
    simp [ms, map_multiset_sum, Multiset.map_map]
  rw [← weights_monomialSum ((gelfandTsetlinWeights m l.1).map (pw s)), ← h]
  show weightMultiset₂ (act s (ch l.1)) = _
  rw [act_character_eq_self hGT]
  exact weights_monomialSum _

theorem eig_perm {m : ℕ} (hGT : GelfandTsetlinWeylFormula) (l : Dominant m) (x : Fin m → ℂ) (s : Perm (Fin m)) :
    eig l (x ∘ s) = eig l x := by
  unfold eig
  conv_rhs => rw [← gt_map hGT l s]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ => ?_
  simp only [mon, Function.comp]
  exact Fintype.prod_equiv s _ _ fun i => by simp

end BlockAlternantProduct

open BlockAlternantProduct

theorem eigenvalue_perm_invariance (hGT : GelfandTsetlinWeylFormula) : EigenvaluePermInvariance := by
  refine ⟨fun m l x s => eig_perm hGT l x s, fun r n l x => ⟨?_, ?_, fun s => ?_⟩⟩
  · rw [eigs_eq_productMultiset_univ, card_productMultiset]
    simp [eig]
  · rw [eigs_eq_productMultiset_univ, sum_productMultiset]
  · rw [eigs_eq_productMultiset_univ, eigs_eq_productMultiset_univ]
    congr 1
    funext i
    exact eig_perm hGT _ _ _

theorem blocks_and_character_products : BlocksAndCharacterProducts := by
  intro hGT _
  refine ⟨eigenvalue_perm_invariance hGT, ?_⟩
  intro N R B _ D k blk lam hs r n bk' π e hbe hπ l
  obtain ⟨e', s, hm, hbe', hes⟩ := exists_mono bk' e hbe
  have hb : ∀ c d, blk (e' c) = blk (e' d) ↔ c.1 = d.1 := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    rw [blocks hs bk' π hπ, hbe', hbe']
  obtain ⟨ρ, hρ⟩ := core e' hb hm hGT hs l
  refine ⟨ρ, fun x => ?_⟩
  rw [hρ, core2]
  have h : (fun i j => (x (e ⟨i, j⟩) : ℂ)) = fun i => (fun j => (x (e' ⟨i, j⟩) : ℂ)) ∘ s i := by
    funext i j
    simp [hes]
  rw [h, (eigenvalue_perm_invariance hGT).2 r n l _ |>.2.2 s]

end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace EigenvalueNormDensity

theorem expo_dvd_expo_of_le {a b : ℕ} (h : a ≤ b) : expo a ∣ expo b := by
  unfold expo
  refine mul_dvd_mul (mul_dvd_mul_left 2 ?_) (Nat.factorial_dvd_factorial ?_)
  · unfold primorial
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · exact (Nat.choose_le_choose _ h).trans (Nat.choose_le_middle _ _)

theorem upperDens_mono₂ {F : Type} [Field F] [NumberField F] {A B : Set (Pl F)} (h : A ⊆ B) :
    upperDens A ≤ upperDens B := by
  unfold upperDens
  refine limsup_le_limsup (Eventually.of_forall fun s => ?_)
  beta_reduce
  exact ENNReal.div_le_div_right (ENNReal.tsum_mono_subtype (fun v => ENNReal.ofReal (q v ^ (-s))) h) _

theorem mon_zero {n : ℕ} (x : Fin n → ℂ) : mon x 0 = 1 := by simp [mon]

section gen
variable {F : Type} [Field F] [NumberField F] {r : ℕ} {n : Fin r → ℕ}

theorem satakeRelationsDensityZero_of_joint (S : Finset (Pl F)) (t : Pl F → ∀ i, Fin (n i) → ℂ) (h : JointSatakeRelationsDensityZero S t) (i : Fin r) :
    SatakeRelationsDensityZero S (fun v => t v i) := by
  intro β h0 hs
  let β' : ∀ j, Fin (n j) → ℤ := Pi.single i β
  have h1 : β' ≠ 0 := fun e => h0 (by simpa [β'] using congrFun e i)
  have h2 : ∀ j, ∑ k, β' j k = 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [β'] using hs
    · simp [β', Pi.single_eq_of_ne hj]
  have h3 := h β' h1 h2
  refine le_antisymm (h3 ▸ upperDens_mono₂ ?_) zero_le
  rintro v ⟨hv, s, hsv⟩
  refine ⟨hv, Pi.mulSingle i s, ?_⟩
  rw [Finset.prod_eq_single i]
  · simpa [β'] using hsv
  · intro j _ hj
    simp only [β', Pi.single_eq_of_ne hj]
    exact mon_zero _
  · simp

end gen

theorem unit_of_closed {C : Type} (b : C → Multiset ℂ) (Q : ℝ)
    (hb : ∀ c, ∀ z ∈ b c, z ≠ 0 ∧ ‖z‖ ^ 2 < Q ∧ ‖z⁻¹‖ ^ 2 < Q)
    (hm : ∀ c d, ∃ N : Multiset C, ((b c).bind fun y => (b d).map (y * ·)) = N.bind b)
    {c : C} {z : ℂ} (hz : z ∈ b c) : ‖z‖ = 1 := by
  have hp : ∀ k : ℕ, ∃ m, z ^ (k + 1) ∈ b m := by
    intro k
    induction k with
    | zero => exact ⟨c, by simpa using hz⟩
    | succ k ih =>
      obtain ⟨m, hmem⟩ := ih
      obtain ⟨N, hN⟩ := hm m c
      have : z ^ (k + 1 + 1) ∈ N.bind b := by
        rw [← hN, Multiset.mem_bind]
        exact ⟨_, hmem, Multiset.mem_map.2 ⟨z, hz, (pow_succ _ _).symm⟩⟩
      obtain ⟨d, -, hd⟩ := Multiset.mem_bind.1 this
      exact ⟨d, hd⟩
  have hz0 : z ≠ 0 := (hb c z hz).1
  have key : ∀ y : ℝ, (∀ k : ℕ, y ^ (2 * (k + 1)) < Q) → y ≤ 1 ∨ y < 0 := by
    intro y hy
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt Q hcon.1
    have h1 := hy k
    have h2 : y ^ k ≤ y ^ (2 * (k + 1)) := pow_le_pow_right₀ hcon.1.le (by omega)
    linarith
  have h1 : ‖z‖ ≤ 1 := by
    refine (key _ fun k => ?_).resolve_right (not_lt.2 (norm_nonneg _))
    obtain ⟨m, hm'⟩ := hp k
    have := (hb m _ hm').2.1
    rw [norm_pow, ← pow_mul, mul_comm] at this
    exact this
  have h2 : ‖z⁻¹‖ ≤ 1 := by
    refine (key _ fun k => ?_).resolve_right (not_lt.2 (norm_nonneg _))
    obtain ⟨m, hm'⟩ := hp k
    have := (hb m _ hm').2.2
    rw [← inv_pow, norm_pow, ← pow_mul, mul_comm] at this
    exact this
  rw [norm_inv] at h2
  have h3 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  exact le_antisymm h1 ((inv_le_one₀ h3).1 h2)

theorem norm_sum_le_card (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) : ‖s.sum‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have h2 := h a (Multiset.mem_cons_self a s)
    push_cast
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ _ := by rw [h2]; linarith

section mean
variable {ι : Type} {q : ι → ℝ}

theorem mean_null (hP : CyclicBaseChange.A.IsSummableNormSystem q) {E : Set ι} (hE : DirichletDensityZero q E) (g : ι → ℂ) (K : ℝ) (hK : ∀ v, ‖g v‖ ≤ K)
    (h0 : ∀ v, v ∉ E → g v = 0) : CyclicBaseChange.A.Mean q g 0 := by
  unfold CyclicBaseChange.A.Mean
  unfold DirichletDensityZero CyclicBaseChange.A.Mean at hE
  have hK0 : 0 ≤ K ∨ IsEmpty ι := by
    by_cases h : Nonempty ι
    · obtain ⟨v⟩ := h; exact Or.inl ((norm_nonneg _).trans (hK v))
    · exact Or.inr (not_nonempty_iff.1 h)
  set K' := max K 0 with hK'
  have hKp : ∀ v, ‖g v‖ ≤ K' := fun v => (hK v).trans (le_max_left _ _)
  have hlim := (hE.norm.const_mul K')
  simp only [norm_zero, mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  have hlog : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < Real.log (s - 1)⁻¹ := by
    have : ∀ᶠ s : ℝ in 𝓝[>] 1, s < 2 := by
      filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs using hs.2
    filter_upwards [this, self_mem_nhdsWithin] with s h2 h1
    have h1' : (1 : ℝ) < s := h1
    exact Real.log_pos ((one_lt_inv₀ (by linarith)).2 (by linarith))
  filter_upwards [hlog, self_mem_nhdsWithin] with s hl h1
  have h1' : (1 : ℝ) < s := h1
  have hqs := hP.2 s h1'
  have hq0 : ∀ v, 0 ≤ q v ^ (-s) := fun v =>
    Real.rpow_nonneg (by linarith [hP.1 v]) _
  let w : ι → ℝ := fun v => (if v ∈ E then 1 else 0) * q v ^ (-s)
  have hw0 : ∀ v, 0 ≤ w v := fun v => mul_nonneg (by split_ifs <;> norm_num) (hq0 v)
  have hwS : Summable w := by
    refine Summable.of_nonneg_of_le hw0 (fun v => ?_) hqs
    simp only [w]; split_ifs <;> simp [hq0 v]
  have hcw : (∑' v, (if v ∈ E then (1 : ℂ) else 0) * ((q v ^ (-s) : ℝ) : ℂ)) = ((∑' v, w v : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun v => ?_
    simp only [w]; split_ifs <;> simp
  rw [hcw, norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hw0),
    Real.norm_of_nonneg hl.le, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hl.le
  have hb : ∀ v, ‖g v * ((q v ^ (-s) : ℝ) : ℂ)‖ ≤ K' * w v := by
    intro v
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 v)]
    by_cases hv : v ∈ E
    · simp only [w, hv, if_true, one_mul]
      exact mul_le_mul_of_nonneg_right (hKp v) (hq0 v)
    · simp [h0 v hv, w, hv]
  have hS2 : Summable fun v => K' * w v := hwS.mul_left _
  calc ‖∑' v, g v * ((q v ^ (-s) : ℝ) : ℂ)‖ ≤ ∑' v, K' * w v := tsum_of_norm_bounded hS2.hasSum hb
    _ = K' * ∑' v, w v := tsum_mul_left

theorem sum_ite_count {C : Type} (N : Multiset C) (c : C) :
    (N.map fun B => if c = B then (1 : ℂ) else 0).sum = (N.count c : ℂ) := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : c = a
    · subst h; simp; ring
    · simp [h]

theorem orth_one (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hP : CyclicBaseChange.A.IsSummableNormSystem q) (X : ExactSatakeClassSystem ι q) (N : Multiset X.C) (A : X.C) {E : Set ι}
    (hE : DirichletDensityZero q E) (h : ∀ v, v ∉ E → (N.bind (X.sa · v)).sum = (X.sa A v).sum) : N = {A} := by
  obtain ⟨-, hadd, -, -, huniq, -, hms, -⟩ := hB ι q hP
  have hbd : ∀ (B : X.C) v, ‖(X.sa B v).sum‖ ≤ X.rk B := fun B v => by
    have := norm_sum_le_card _ (X.card B v).2
    rwa [(X.card B v).1] at this
  have hbN : ∀ v, ‖(N.bind (X.sa · v)).sum‖ ≤ (N.map X.rk).sum := by
    intro v
    have := norm_sum_le_card (N.bind (X.sa · v)) (fun z hz => by
      obtain ⟨B, -, hB'⟩ := Multiset.mem_bind.1 hz
      exact (X.card B v).2 z hB')
    rw [Multiset.card_bind] at this
    have e : (N.map (Multiset.card ∘ fun x => X.sa x v)) = N.map X.rk :=
      Multiset.map_congr rfl fun a _ => (X.card a v).1
    rwa [e] at this
  have hcount : ∀ c : X.C, (N.count c : ℂ) = if c = A then 1 else 0 := by
    intro c
    let T : X.C → ι → ℂ := fun B v => (X.sa B v).sum
    have hTB : ∀ B B' : X.C, ∀ v, ‖T B v * conj (T B' v)‖ ≤ (X.rk B * X.rk B' : ℝ) := by
      intro B B' v
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hbd B v) (hbd B' v) (norm_nonneg _) (by positivity)
    have h1 : CyclicBaseChange.A.Mean q (fun v => (N.map fun B => T c v * conj (T B v)).sum)
        (N.map fun B => if c = B then (1 : ℂ) else 0).sum :=
      hms X.C N (fun B v => T c v * conj (T B v)) (fun B => if c = B then 1 else 0)
        (fun B _ => ⟨⟨_, Eventually.of_forall (hTB c B)⟩, X.orth c B⟩)
    rw [sum_ite_count] at h1
    have hexp : ∀ v, (N.map fun B => T c v * conj (T B v)).sum = T c v * conj (N.bind (X.sa · v)).sum := by
      intro v
      rw [Multiset.sum_bind, map_multiset_sum, Multiset.map_map, Multiset.sum_map_mul_left]
      rfl
    simp only [hexp] at h1
    let g : ι → ℂ := fun v => T c v * conj ((N.bind (X.sa · v)).sum - T A v)
    have hg : CyclicBaseChange.A.Mean q g 0 := by
      refine mean_null hP hE g ((X.rk c : ℝ) * ((N.map X.rk).sum + X.rk A)) (fun v => ?_) (fun v hv => ?_)
      · simp only [g]
        rw [norm_mul, RCLike.norm_conj]
        refine mul_le_mul (hbd c v) ?_ (norm_nonneg _) (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add (hbN v) (hbd A v))
      · simp only [g, T]
        rw [h v hv]; simp
    have h2 := hadd _ _ _ _ ⟨_, Eventually.of_forall (hTB c A)⟩ ⟨_, Eventually.of_forall (fun v => by
      show ‖g v‖ ≤ (X.rk c : ℝ) * ((N.map X.rk).sum + X.rk A)
      simp only [g]
      rw [norm_mul, RCLike.norm_conj]
      refine mul_le_mul (hbd c v) ?_ (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add (hbN v) (hbd A v)))⟩ (X.orth c A) hg
    have e : (fun v => T c v * conj (T A v) + g v) = fun v => T c v * conj (N.bind (X.sa · v)).sum := by
      funext v
      simp only [g, map_sub]
      ring
    rw [e, add_zero] at h2
    exact huniq _ _ _ h1 h2
  ext c
  have := hcount c
  by_cases hc : c = A
  · subst hc
    simp only [if_true] at this
    simp only [Multiset.count_singleton_self]
    exact_mod_cast this
  · simp only [hc, if_false] at this
    rw [Multiset.count_singleton, if_neg hc]
    exact_mod_cast this

theorem exists_classes_of_satake_product (X : ExactSatakeClassSystem ι q) {r : ℕ} (A : Fin r → X.C) (s : Finset (Fin r)) :
    ∃ N : Multiset X.C, ∀ v, N.bind (X.sa · v) = BlockAlternantProduct.ProductMultiset₂ s fun i => X.sa (A i) v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{X.one}, fun v => ?_⟩
    rw [BlockAlternantProduct.productMultiset_empty, Multiset.singleton_bind, X.one_sa]
  | insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N.bind fun B => X.ten (A a) B, fun v => ?_⟩
    rw [BlockAlternantProduct.productMultiset_insert ha, ← hN, Multiset.bind_assoc]
    simp only [X.tensor_satake, tn, Multiset.map_bind]
    rw [Multiset.bind_bind]

end mean
end EigenvalueNormDensity
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace EigenvalueNormDensity

theorem mon_rel {n : ℕ} (x : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) (M : ℕ) :
    mon x (fun k => if k = i then (M : ℤ) else if k = j then -(M : ℤ) else 0) = (x i / x j) ^ M := by
  unfold mon
  rw [Finset.prod_eq_mul i j hij]
  · simp [hij.symm, div_eq_mul_inv]
    rw [mul_pow, inv_pow]
  · intro k _ hk
    simp [hk.1, hk.2]
  · simp
  · simp

section
variable {F : Type} [Field F] [NumberField F]

theorem eventually_ratio_pow_ne_one (S : Finset (Pl F)) (𝓕 : Filter (Out F S)) (h𝓕 : ∀ A, A ∈ 𝓕 ↔ DirichletDensityZero (qo S) Aᶜ)
    (hud : ∀ A : Set (Pl F), upperDens A = 0 ↔ DirichletDensityZero (qo S) {v | v.1 ∈ A}) {n : ℕ} (x : Pl F → Fin n → ℂ)
    (hg : SatakeRelationsDensityZero S x) {M : ℕ} (hM : 0 < M) : ∀ᶠ v in 𝓕, ∀ i j, i ≠ j → (x v.1 i / x v.1 j) ^ M ≠ 1 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun v hij => absurd h hij
  let β : Fin n → ℤ := fun k => if k = i then (M : ℤ) else if k = j then -(M : ℤ) else 0
  have h0 : β ≠ 0 := fun e => by
    have := congrFun e i
    simp only [β, if_true, Pi.zero_apply] at this
    omega
  have hs : ∑ k, β k = 0 := by
    have e : β = fun k => (if k = i then (M : ℤ) else 0) + (if k = j then -(M : ℤ) else 0) := by
      funext k
      by_cases h1 : k = i
      · subst h1; simp [β, h]
      · simp [β, h1]
    rw [e, Finset.sum_add_distrib]
    simp
  have h1 := (hud _).1 (hg β h0 hs)
  have h2 : {v : Out F S | v.1 ∈ Rel S x β}ᶜ ∈ 𝓕 := (h𝓕 _).2 (by rwa [compl_compl])
  filter_upwards [h2] with v hv _ he
  apply hv
  refine ⟨v.2, 1, ?_⟩
  show mon (x v.1 ∘ (1 : Perm (Fin n))) β = 1
  have : x v.1 ∘ (1 : Perm (Fin n)) = x v.1 := rfl
  rw [this, mon_rel _ h, he]

theorem lift (hFI : AnalyticInputsForForms F) (hC2 : C2 F) (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hX : ExistsSatakeSystem F) (hUD : UpperDensityComparison F) (hMu : DensityFilterExists) {r : ℕ}
    (f : Fin r → Form F) (S : Finset (Pl F)) (t : Pl F → ∀ i, Fin (f i).n → ℂ) (v0 : Out F S)
    (hgi : ∀ i, SatakeRelationsDensityZero S fun v => t v i) (hST : ∀ i, ST S fun v => t v i) (l : ∀ i, Dominant (f i).n)
    (h3 : ∃ (g : Form F) (c : Out F S → Multiset ℂ), Fam S g c ∧ IsUnitModulusFamily c ∧ DirichletDensityZero (qo S) {v | c v ≠ exteriorTensorEigenvalues l (t v.1)}) :
    ∃ (g : Form F) (c : Out F S → Multiset ℂ), g.n = ∏ i, (gelfandTsetlinWeights (f i).n (l i).1).card ∧ Fam S g c ∧ IsUnitModulusFamily c ∧
      ∀ v : Out F S, (∀ i, v.1 ∉ ExceptionalPlaces S fun v => t v i) → c v = exteriorTensorEigenvalues l (t v.1) := by
  obtain ⟨hPlc, hM1, -⟩ := hFI.2.2.2 S
  obtain ⟨X, hXf, hXa⟩ := hX hFI hC2 S
  obtain ⟨𝓕, hbot, h𝓕, -⟩ := hMu hB _ _ hPlc hM1
  have hud := (hUD hB S hPlc hM1).1
  have hST' : ∀ i, ∃ (P : Dominant (f i).n → Form F) (a : Dominant (f i).n → Pl F → Multiset ℂ),
      (∀ m, ∀ v ∉ S, Sat v (P m).φ (a m v)) ∧ (∀ m, (P m).n = (gelfandTsetlinWeights (f i).n m.1).card) ∧
      (∀ c d, ∃ N : Multiset (Dominant (f i).n), ∀ v ∉ S,
        ((a c v).bind fun y => (a d v).map (y * ·)) = N.bind (a · v)) ∧
      ∀ v ∉ S, v ∉ (ExceptionalPlaces S fun v => t v i) → ∀ m, a m v = eig m (t v i) := fun i => by
    obtain ⟨-, P, a, hP, -, hLR, -, hE, -, -⟩ := hST i
    refine ⟨P, a, fun m v hv => (hP m).2 v hv, fun m => (hP m).1, fun c d => ?_, hE⟩
    obtain ⟨N, -, hN⟩ := hLR c d
    exact ⟨N, hN⟩
  choose P a hSat hn hLR hE using hST'
  have hunit : ∀ i m (v : Out F S), ∀ z ∈ a i m v.1, ‖z‖ = 1 := by
    intro i m v z hz
    refine unit_of_closed (fun m => a i m v.1) (q v.1) (fun c z hz => ?_) (fun c d => ?_) hz
    · exact (hFI.1 (P i c) v.1 _ (hSat i c v.1 v.2)).1 z hz
    · obtain ⟨N, hN⟩ := hLR i c d
      exact ⟨N, hN v.1 v.2⟩
  have hA : ∀ i, ∃ A, X.sa A = fun v : Out F S => a i (l i) v.1 := fun i =>
    hXa (P i (l i)) _ (fun v => hSat i _ v.1 v.2) (fun v z hz => hunit i _ v z hz)
  choose A hA using hA
  obtain ⟨N, hN⟩ := exists_classes_of_satake_product X A Finset.univ
  obtain ⟨g, c, hF, hU, hD⟩ := h3
  obtain ⟨Ac, hAc⟩ := hXa g c hF hU
  have hev : {v : Out F S | c v ≠ exteriorTensorEigenvalues l (t v.1)}ᶜ ∈ 𝓕 := (h𝓕 _).2 (by rwa [compl_compl])
  have hexc : ∀ i, ∀ᶠ v in 𝓕, ∀ j k, j ≠ k → (t v.1 i j / t v.1 i k) ^ expo (f i).n ≠ 1 := fun i =>
    eventually_ratio_pow_ne_one S 𝓕 h𝓕 hud (fun v => t v i) (hgi i)
      (by unfold expo; exact Nat.mul_pos (Nat.mul_pos two_pos (primorial_pos _)) (Nat.factorial_pos _))
  have hgood : ∀ v : Out F S, (∀ i, v.1 ∉ ExceptionalPlaces S fun v => t v i) →
      BlockAlternantProduct.ProductMultiset₂ Finset.univ (fun i => X.sa (A i) v) = exteriorTensorEigenvalues l (t v.1) := by
    intro v hv
    rw [BlockAlternantProduct.eigs_eq_productMultiset_univ l (t v.1)]
    congr 1
    funext i
    rw [hA i]
    exact hE i v.1 v.2 (hv i) _
  let G : Set (Out F S) := {v | (∀ i, v.1 ∉ ExceptionalPlaces S fun v => t v i) ∧ c v = exteriorTensorEigenvalues l (t v.1)}
  have hG : G ∈ 𝓕 := by
    filter_upwards [hev, eventually_all.2 hexc] with v h1 h2
    refine ⟨fun i hi => ?_, not_not.1 h1⟩
    obtain ⟨-, j, k, hjk, h⟩ := hi
    exact h2 i j k hjk h
  have hone : N = {Ac} := orth_one hB hPlc X N Ac ((h𝓕 _).1 hG) (fun v hv => by
    have hvG : v ∈ G := not_not.1 hv
    rw [hN, hgood v hvG.1, hAc, hvG.2])
  have hall : ∀ v, c v = BlockAlternantProduct.ProductMultiset₂ Finset.univ fun i => X.sa (A i) v := fun v => by
    have := hN v
    rwa [hone, Multiset.singleton_bind, hAc] at this
  refine ⟨g, c, ?_, hF, hU, fun v hv => by rw [hall, hgood v hv]⟩
  rw [← (hF v0).1, hall, BlockAlternantProduct.card_productMultiset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hA i, ← hn i (l i)]
  exact (hSat i _ v0.1 v0.2).1

theorem of_equid (hPlN : PlN) (S : Finset (Pl F)) {n : ℕ} (t : Pl F → Fin n → ℂ) (x : Pl F → Fin n → Circle)
    (hx : ∀ v ∉ S, ∀ i, t v i = x v i) (hE : HaarEquidistributed S t) : IsWeylEquidistributed (PlacesOfNormLe F) x := by
  intro Φ hΦ
  have h1 := (hE x hx Φ hΦ).comp tendsto_natCast_atTop_atTop
  unfold Mean
  refine h1.congr fun X => ?_
  have hset : {v : Pl F | q v ≤ (X : ℝ)} = ↑(PlacesOfNormLe F X) := by
    ext v
    rw [Finset.mem_coe, ((hPlN F).2.1 X v)]
    show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ X ↔ _
    exact Nat.cast_le
  simp only [Function.comp]
  rw [hset, finsum_mem_coe_finset, Set.ncard_coe_finset]

end

section
variable {ι : Type} (T : ℕ → Finset ι)

theorem null_mono {P Q : ι → Prop} (h : DensityZeroAlong T Q) (hPQ : ∀ v, P v → Q v) : DensityZeroAlong T P := by
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) h
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hPQ v hv.2⟩)

theorem null_or {P Q : ι → Prop} (h : DensityZeroAlong T P) (h' : DensityZeroAlong T Q) : DensityZeroAlong T fun v => P v ∨ Q v := by
  have h2 := h.add h'
  rw [add_zero] at h2
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) h2
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add]
  refine Nat.cast_le.2 ?_
  refine (Finset.card_le_card (t := (T X).filter P ∪ (T X).filter Q) fun v hv => ?_).trans
    (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
  tauto

theorem null_ex {κ : Type} [Fintype κ] (P : κ → ι → Prop) (h : ∀ k, DensityZeroAlong T (P k)) : DensityZeroAlong T fun v => ∃ k, P k v := by
  have : ∀ s : Finset κ, DensityZeroAlong T fun v => ∃ k ∈ s, P k v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [DensityZeroAlong]
    | insert a s ha ih =>
      refine null_mono T (null_or T (h a) ih) fun v hv => ?_
      obtain ⟨k, hk, hp⟩ := hv
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Or.inl hp
      · exact Or.inr ⟨k, hk, hp⟩
  exact null_mono T (this Finset.univ) fun v ⟨k, hk⟩ => ⟨k, Finset.mem_univ k, hk⟩

theorem mean_perturb {u u' : ι → ℂ} {c : ℂ} {K : ℝ} (hM : Mean T u c) (hu : ∀ v, ‖u v‖ ≤ K) (hu' : ∀ v, ‖u' v‖ ≤ K)
    (hN : DensityZeroAlong T fun v => u v ≠ u' v) : Mean T u' c := by
  unfold Mean at hM ⊢
  have hd : Tendsto (fun X => (∑ v ∈ T X, (u' v - u v)) / ((T X).card : ℂ)) atTop (𝓝 0) := by
    have h2 := hN.const_mul (2 * K)
    rw [mul_zero] at h2
    refine squeeze_zero_norm (fun X => ?_) h2
    rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hc : ‖∑ v ∈ T X, (u' v - u v)‖ ≤ 2 * K * (((T X).filter fun v => u v ≠ u' v).card : ℝ) := calc
      ‖∑ v ∈ T X, (u' v - u v)‖ ≤ ∑ v ∈ T X, ‖u' v - u v‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ T X, if u v ≠ u' v then 2 * K else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases h : u v = u' v
        · simp [h]
        · rw [if_pos h]
          have := norm_sub_le (u' v) (u v)
          linarith [hu v, hu' v]
      _ = 2 * K * (((T X).filter fun v => u v ≠ u' v).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine hc.trans (le_of_eq ?_)
    congr!
  have := hM.add hd
  rw [add_zero] at this
  refine this.congr fun X => ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

end

theorem norm_eig {n : ℕ} (l : Dominant n) (x : Fin n → ℂ) (h : ∀ i, ‖x i‖ = 1) :
    ‖(eig l x).sum‖ ≤ (gelfandTsetlinWeights n l.1).card := by
  have := norm_sum_le_card (eig l x) (fun z hz => by
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hz
    simp [mon, h])
  simpa [eig] using this

end EigenvalueNormDensity
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace EigenvalueNormDensity

theorem cof {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) : ∀ᶠ v in cofinite, v ∉ S := by
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  simpa using hv

theorem norm_eigs {r : ℕ} {n : Fin r → ℕ} (hES : EigenvaluePermInvariance) (l : ∀ i, Dominant (n i)) (x : ∀ i, Fin (n i) → ℂ)
    (h : ∀ i j, ‖x i j‖ = 1) : ‖(exteriorTensorEigenvalues l x).sum‖ ≤ ((∏ i, (gelfandTsetlinWeights (n i) (l i).1).card : ℕ) : ℝ) := by
  rw [(hES.2 r n l x).2.1, norm_prod]
  push_cast
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_eig (l i) (x i) (h i)

theorem two_le {r : ℕ} {n : Fin r → ℕ} (hGT : GelfandTsetlinWeylFormula) (hGT2 : GT2) (l : ∀ i, Dominant (n i))
    (h0 : ∀ i, ∑ j, (l i).1 j = 0) (h1 : ∃ i, (l i).1 ≠ 0) : 2 ≤ ∏ i, (gelfandTsetlinWeights (n i) (l i).1).card := by
  obtain ⟨-, -, hC, -⟩ := hGT2 hGT
  obtain ⟨i, hi⟩ := h1
  have hpos : 0 < ∏ i, (gelfandTsetlinWeights (n i) (l i).1).card := Finset.prod_pos fun j _ =>
    Multiset.card_pos_iff_exists_mem.2 ⟨_, (hC (n j) (l j)).2.2.1⟩
  exact ((hC (n i) (l i)).2.2.2.1 (h0 i) hi).trans
    (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun i => (gelfandTsetlinWeights (n i) (l i).1).card) (Finset.mem_univ i)))

end EigenvalueNormDensity

open EigenvalueNormDensity in
theorem endM3 : EndM3 := by
  intro hC hFI hB hX hUD hMu hPNT hPlN hDT hGT hGT2 hSW hWD hWE hES hWEM h1 h3 F _ _ _ r f S t hsat hgen
  have hFIF := hFI F
  have hC2 : C2 F := (hC F).1
  have hgi := satakeRelationsDensityZero_of_joint S t hgen
  have hall := fun i => h1 F (f i) S (fun v => t v i) (fun v hv => hsat v hv i) (hgi i)
  have hST := fun i => (hall i).2
  have hun : ∀ v ∉ S, ∀ i j, ‖t v i j‖ = 1 := fun v hv i j => (hST i).1 v hv j
  have hT := (hPNT F).2.1
  obtain ⟨v0, hv0⟩ : ∃ v : Pl F, v ∉ S := by
    obtain ⟨X, hX'⟩ := (hT.eventually_gt_atTop S.card).exists
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hX'
    exact ⟨v, hv⟩
  have hlift := fun l => lift hFIF hC2 hB (hX.1 F) (hUD F) hMu f S t ⟨v0, hv0⟩ hgi hST l
    (h3 F r f S t hsat hgen hun l)
  choose P c hPn hPF hPU hPE using hlift
  have hdv : ∀ i, expo (f i).n ∣ expo (∑ i, (f i).n) := fun i =>
    expo_dvd_expo_of_le (Finset.single_le_sum (f := fun i => (f i).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hExc : ∀ v : Out F S, v.1 ∉ ExceptionalPlacesProduct S t → ∀ i, v.1 ∉ ExceptionalPlaces S fun v => t v i := by
    intro v hv i hi
    obtain ⟨hvS, j, k, hjk, h⟩ := hi
    obtain ⟨m, hm⟩ := hdv i
    exact hv ⟨hvS, i, j, k, hjk, by rw [hm, pow_mul, h, one_pow]⟩
  have hxe : ∃ x : Pl F → ∀ i, Fin (f i).n → Circle, ∀ v ∉ S, ∀ i j, t v i j = x v i j := by
    choose xs hxs using fun i => SatoTateDichotomy.glue S (fun (v : Out F S) j => t v.1 i j) (fun v j => hun v.1 v.2 i j)
    exact ⟨fun v i => xs i v, fun v hv i j => (hxs i ⟨v, hv⟩ j).symm⟩
  have hnat : DensityZeroAlong (PlacesOfNormLe F) (· ∈ ExceptionalPlacesProduct S t) := by
    obtain ⟨x, hx⟩ := hxe
    have hb : ∀ i, DensityZeroAlong (PlacesOfNormLe F) fun v => ∃ j k, j ≠ k ∧ (x v i j / x v i k) ^ expo (∑ i, (f i).n) = 1 := by
      intro i
      obtain ⟨-, -, -, -, -, -, -, -, -, hq⟩ := hST i
      exact (hWE hGT hSW hWD _ _ (PlacesOfNormLe F) (fun v => x v i) hT).2.1
        (of_equid hPlN S _ _ (fun v hv j => hx v hv i j) hq) _
        (by unfold expo; exact Nat.mul_pos (Nat.mul_pos two_pos (primorial_pos _)) (Nat.factorial_pos _))
    refine null_mono _ (null_ex _ _ hb) fun v hv => ?_
    obtain ⟨hvS, i, j, k, hjk, h⟩ := hv
    refine ⟨i, j, k, hjk, Circle.ext ?_⟩
    simp only [Circle.coe_pow, Circle.coe_div, Circle.coe_one, ← hx v hvS]
    exact h
  have hnn : NatNull (ExceptionalPlacesProduct S t) := by
    have h3' := (hDT hPlN F).1 _ 0 hnat
    have e' : ∀ X : ℝ, {v ∈ ExceptionalPlacesProduct S t | q v ≤ X} = {v | q v ≤ X ∧ v ∈ ExceptionalPlacesProduct S t} := fun X => by
      ext; simp [and_comm]
    simp only [NatNull, e']
    exact h3'
  refine ⟨fun i => (hall i).1, hun, ⟨P, fun l v => if h : v ∉ S then c l ⟨v, h⟩ else 0,
    fun l => ⟨hPn l, fun v hv => ?_⟩, fun v hv he l => ?_⟩, hnn, ?_⟩
  · simp only [hv, not_false_eq_true, dite_true]
    exact hPF l ⟨v, hv⟩
  · simp only [hv, not_false_eq_true, dite_true]
    exact hPE l ⟨v, hv⟩ (hExc ⟨v, hv⟩ he)
  intro x hx Φ hΦ
  refine (hDT hPlN F).2.1 (fun v => Φ (x v)) (productWeylIntegral Φ) ?_
  refine hWEM hGT hGT2 hSW hWD hES r _ (Pl F) (PlacesOfNormLe F) x hT (fun l hl0 hl => ?_) Φ hΦ
  let c' : Pl F → Multiset ℂ := fun v => if h : v ∉ S then c l ⟨v, h⟩ else exteriorTensorEigenvalues l fun i j => (x v i j : ℂ)
  have hc1 : ∀ (v : Pl F) (hv : v ∉ S), c' v = c l ⟨v, hv⟩ := fun v hv => by
    simp only [c', hv, not_false_eq_true, dite_true]
  have hc2 : ∀ v, v ∉ ExceptionalPlacesProduct S t → c' v = exteriorTensorEigenvalues l fun i j => (x v i j : ℂ) := by
    intro v hv
    by_cases h : v ∉ S
    · rw [hc1 v h, hPE l ⟨v, h⟩ (hExc ⟨v, h⟩ hv)]
      congr 1
      funext i j
      exact hx v h i j
    · simp only [c', h, dite_false]
  have h2 : 2 ≤ (P l).n := by
    rw [hPn l]
    exact two_le hGT hGT2 l hl0 hl
  have hN : Nice (PlaceNorm₃ F) c' 0 := (hFIF.2.2.2 S).2.2.2.2 (P l) _ (hPF l) (hPU l) h2 c' (fun v => hc1 v.1 v.2)
  have hBd : BdC c' := ⟨(P l).n, by
    filter_upwards [cof S] with v hv
    rw [hc1 v hv]
    exact ⟨(hPF l ⟨v, hv⟩).1.le, fun a ha => (hPU l ⟨v, hv⟩ a ha).le⟩⟩
  have hm := (hPNT F).2.2 c' 0 hBd hN
  rw [Nat.cast_zero] at hm
  have hbe : ∀ v, ‖(exteriorTensorEigenvalues l fun i j => (x v i j : ℂ)).sum‖ ≤ ((P l).n : ℝ) := fun v => by
    rw [hPn l]
    exact norm_eigs hES l _ fun i j => Circle.norm_coe _
  refine mean_perturb (PlacesOfNormLe F) (K := ((P l).n : ℝ)) hm (fun v => ?_) hbe ?_
  · by_cases h : v ∉ S
    · rw [hc1 v h]
      have := norm_sum_le_card _ (hPU l ⟨v, h⟩)
      rwa [(hPF l ⟨v, h⟩).1] at this
    · simp only [c', h, dite_false]
      exact hbe v
  · refine null_mono _ hnat fun v hne => ?_
    by_contra hv
    exact hne (by rw [hc2 v hv])

end SchurFunctorLifts

end
end
