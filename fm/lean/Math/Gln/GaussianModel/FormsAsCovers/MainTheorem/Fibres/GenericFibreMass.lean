import Gln.GaussianModel.FormsAsCovers.Period.Divisors.AlmostFlatDivisor

namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space FormsAsCovers.Period Filter

variable {P : Type} {Y : Space P} {T : Sheaves P} {S J U V E X : P → ℝ} {A M C : T.Ob} {a b c ρ k : ℝ} {t : T.Ob → ℝ}

theorem le_of_multiples (h : ∀ n : ℕ, n * a ≤ c * n + b) : a ≤ c := by
  by_contra! lt
  obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 lt) b
  rw [nsmul_eq_mul] at l
  linarith [h n]

theorem mass_first (e : T.Ext A M C) : T.mass A ≤ T.mass M + T.mass C := let ⟨_, e, m, _⟩ := T.rotate e; m ▸ mass_third e

variable (T J c M) in
def Light : Prop := ∃ b, ∀ n : ℕ, T.mass (T.cone (n • J) M) ≤ c * n + b

theorem Light.mono (h : Light T J M a) (l : a ≤ b) : Light T J M b := h.imp fun _ h n => by grw [h, l]

theorem Light.of_le (h : Light T J A a) (k : Light T J C c)
    (l : ∀ n : ℕ, T.mass (T.cone (n • J) M) ≤ T.mass (T.cone (n • J) A) + T.mass (T.cone (n • J) C)) : Light T J M (a + c) :=
  let ⟨x, h⟩ := h; let ⟨y, k⟩ := k; ⟨x + y, fun n => by linarith [l n, h n, k n]⟩

theorem Light.of_mul (h : Light T J A a) (p : 0 ≤ c) (l : ∀ n : ℕ, T.mass (T.cone (n • J) M) ≤ c * T.mass (T.cone (n • J) A)) : Light T J M (c * a) :=
  let ⟨x, h⟩ := h; ⟨c * x, fun n => by grw [l, h]; linarith⟩

theorem isTest_zero (Q) : T.IsTest Q 0 0 := ⟨fun _ => by simp, le_rfl, by simp⟩

section
variable (j : FlatAt T S J)
include j

theorem light_zero (on : T.LiesOn S M) : Light T J M 0 := ⟨_, fun n => by rw [zero_mul, zero_add]; exact (j.nsmul n).mass_cone on⟩

theorem light_self (on : T.LiesOn S (T.cone J M)) : Light T J M (T.cost 1 * T.mass (T.cone J M)) :=
  ⟨0, fun n => by linarith [(j.multiples (isTest_zero _) on n).2.2]⟩

theorem Light.abs_le (h : Light T J M c) (on : T.LiesOn S (T.cone J M)) (test : T.IsTest (T.LiesOn S) a t) : |t (T.cone J M)| ≤ a * c :=
  h.elim fun b h => le_of_multiples (b := a * b) fun n => by
    obtain ⟨o, e, -⟩ := j.multiples test on n
    have := test.2
    nth_rw 1 [← Nat.abs_cast n]
    grw [← abs_mul, ← e, test.le o, h]; linarith

theorem Light.twist (h : Light T J M a) (on : T.LiesOn S (T.cone J M)) (d : U ∈ T.Div) (p : 0 ≤ c) (l : ∀ M, T.LiesOn S M → T.mass (T.twist (-U) M) ≤ c * T.mass M) :
    Light T J (T.twist (-U) M) (c * a) :=
  h.of_mul p fun n => T.cone_twist (j.nsmul n).1 (neg_mem d) M ▸ l _ (j.multiples (isTest_zero _) on n).1

end

variable (s : S ∈ Y.Div) (pos : 0 ≤ S) (j : IsFlat Y S J)
include s pos j

theorem light_cone (x : X ∈ Y.Div) (nonneg : 0 ≤ X) (hk : 0 ≤ k) (le : ∀ p, 0 < J p → 4 * (X p - k * S p) ≤ E p) : ∀ᶠ T in Y.rich, ∀ ⦃ρ M a b⦄, HasSummands T ρ → T.Eff E →
    Light T J (T.cone E M) a → Light T J (T.cone E (T.twist (-X) M)) b → Light T J (T.cone X M) (ρ * (b + a)) := by
  obtain ⟨U, hU⟩ : ∃ U, U = X ⊓ k • S := ⟨_, rfl⟩
  have ud : U ∈ Y.Div := hU ▸ inf_div x (Submodule.smul_mem _ _ s)
  have dd := sub_mem x ud
  filter_upwards [j.eventually s, eventually_div ud, eventually_div dd,
    eventually_countable_forall.2 fun n : ℕ => eventually_div (inf_div (Submodule.smul_mem _ (2 : ℝ) dd) (Submodule.smul_mem _ (2 : ℝ) (nsmul_mem j.1 n)))]
    with T j ud dd inf ρ M a b sum e first second
  have u : T.Eff U := ⟨ud, hU ▸ le_inf nonneg (smul_nonneg hk pos)⟩
  have d : T.Eff (X - U) := ⟨dd, by simp [hU]⟩
  have on (M) : T.LiesOn S (T.cone U M) := (liesOn_cone u M).of_le k fun p _ => hU ▸ min_le_right ..
  rw [show -X = -U + -(X - U) by abel, T.twist_add (neg_mem ud) (neg_mem dd)] at second
  replace second := second.of_le (light_zero j ((thick_liesOn S).cone e (on _))) fun n => T.mass_ext (T.cone_ext (j.nsmul n).1 (T.cone_ext e (T.ext_cone u _)))
  have := (second.of_le first fun n => mass_third (T.cone_ext (j.nsmul n).1 (T.cone_ext e (T.ext_cone d M)))).of_mul (M := T.cone (X - U) M) sum.1 fun n => by
    have f := (j.nsmul n).1
    rw [T.cone_comm f e]
    refine sum.le e (T.kills_mono (T.kills_inf (eff_smul d zero_le_two) (eff_smul f zero_le_two) (inf n) (T.cone_comm d f M ▸ T.kills_cone d _) (T.kills_cone f _)) fun p q => ?_)
    change 0 < 2 * min (2 * (X p - U p)) (2 * n • J p) at q
    change 2 * min (2 * (X p - U p)) (2 * n • J p) ≤ _
    rw [nsmul_eq_mul] at q ⊢
    have := le p (pos_of_mul_pos_right (by linarith [min_le_right (2 * (X p - U p)) (2 * (n * J p))]) n.cast_nonneg)
    have : 0 ≤ E p := e.2 p
    have : U p = min (X p) (k * S p) := congrFun hU p
    grw [min_le_left]
    rcases min_choice (X p) (k * S p) with o | o <;> linarith
  simpa using (light_zero j ((thick_liesOn S).twist _ (on M))).of_le this fun n => T.mass_ext (T.cone_ext (j.nsmul n).1 (T.cone_add u d M))

theorem box_close (v : IsFlat Y S V) (e : IsFlat Y S E) (u : U ∈ Y.Div) (nonneg : 0 ≤ U) (onV : Below (J ⊓ (U ⊔ V)) S) (onE : Below (J ⊓ E) S) (hk : 0 ≤ k)
    (near : ∀ p, 0 < J p → U p ≤ V p + k * S p ∧ 4 * (V p - U p - k * S p) ≤ E p) :
    ∀ᶠ T in Y.rich, ∀ ⦃ρ a t R⦄, HasSummands T ρ → T.IsTest (T.LiesOn S) a t → 1 ≤ R → T.Dom R U → ∀ M,
      |t (T.cone V (T.cone J M)) - t (T.cone U (T.cone J M))| ≤ a * ρ * (T.cost 1 + T.cost R) * T.cost 1 * T.mass (T.cone E (T.cone J M)) := by
  have w := sup_div u v.1
  have ks (p) : 0 ≤ k * S p := mul_nonneg hk (pos p)
  filter_upwards [j.eventually s, v.eventually s, e.eventually s, eventually_div w, eventually_inf j.1 w, eventually_inf j.1 e.1,
    light_cone (E := 0) s pos j (sub_mem w v.1) (by simp) hk fun p q => by have := near p q; have := ks p; simp only [Pi.sub_apply, Pi.sup_apply, Pi.zero_apply]; grind,
    light_cone (E := E) s pos j (sub_mem w u) (by simp) hk fun p q => by
      have := near p q; have := ks p; have : 0 ≤ E p := e.2 p; simp only [Pi.sub_apply, Pi.sup_apply]; grind] with T j v e w infW infE upper lower ρ a t R sum test one dom M
  have u : T.Eff U := ⟨dom.div, nonneg⟩
  have on {G} (o : T.Eff G) (l : G ≤ U ⊔ V) (M) : T.LiesOn S (T.cone J (T.cone G M)) :=
    (infW _ (liesOn_cone j.1 _) ((thick_liesOn _).cone j.1 ((liesOn_cone o _).mono fun p _ => l p))).of_isBelow onV
  have step {G c} (o : T.Eff G) (l : G ≤ U ⊔ V) (h : Light T J (T.cone (U ⊔ V - G) (T.twist (-G) M)) c) : |t (T.cone J (T.cone (U ⊔ V) M)) - t (T.cone G (T.cone J M))| ≤ a * c := by
    have x : T.Eff (U ⊔ V - G) := ⟨sub_mem w o.1, sub_nonneg.2 l⟩
    have tri := T.cone_ext j.1 (T.cone_add x o M)
    rw [sub_add_cancel, ← T.cone_twist x (neg_mem o.1)] at tri
    rw [test.1 tri (on x (sub_le_self _ o.2) _) (on ⟨w, o.2.trans l⟩ le_rfl M) (on o l M), T.cone_comm o j.1, add_sub_cancel_right]
    exact h.abs_le j (on x (sub_le_self _ o.2) _) test
  have zero (M) : Light T J (T.cone (U ⊔ V - V) M) 0 := by
    have o : T.Eff 0 := ⟨zero_mem _, le_rfl⟩
    have z (M) := light_zero j ((liesOn_cone o M).mono fun p _ => pos p)
    simpa using upper sum o (z M) (z _)
  have onE := (infE _ (liesOn_cone j.1 _) ((thick_liesOn _).cone j.1 (liesOn_cone e.1 M))).of_isBelow onE
  have first := (light_self j onE).twist j onE u.1 (T.cost_cut_constant_pos one).le fun M _ => dom.neg.mass_le one M
  have second := ((light_self j onE).twist j onE v.1.1 (T.cost_cut_constant_pos le_rfl).le fun _ => v.mass_twist).of_le (zero _) fun n =>
    mass_first (T.cone_ext (j.nsmul n).1 (T.ext_cone ⟨sub_mem w v.1.1, by simp⟩ _))
  rw [← T.cone_twist e.1 (neg_mem u.1)] at first
  rw [← T.twist_add (neg_mem (sub_mem w v.1.1)) (neg_mem v.1.1), show -(U ⊔ V - V) + -V = -(U ⊔ V - U) + -U by abel,
    ← T.cone_twist e.1 (add_mem (neg_mem (sub_mem w u.1)) (neg_mem u.1)), T.twist_add (neg_mem (sub_mem w u.1)) (neg_mem u.1)] at second
  grw [abs_sub_le _ (t (T.cone J (T.cone (U ⊔ V) M))), abs_sub_comm, step v.1 le_sup_right (zero _), step u le_sup_left (lower sum e.1 first second), T.cone_comm j.1 e.1]
  linarith

omit pos in
theorem box_le (v : IsFlat Y S V) (e : E ∈ Y.Div) (nonneg : 0 ≤ E) (onV : Below (J ⊓ V) S) (flat : Y.FlatOn {p | 0 < (J ⊓ E) p} V) (le : ∀ p, 0 < J p → 4 * V p ≤ E p) :
    ∀ᶠ T in Y.rich, ∀ ⦃ρ a t M b c⦄, HasSummands T ρ → T.IsTest (T.LiesOn S) a t → (∀ n : ℕ, T.mass (T.twist (-(n • E)) (T.cone J M)) ≤ c * n + b) →
      |t (T.cone V (T.cone J M))| ≤ a * ρ * (T.cost 1 + 1) * c := by
  filter_upwards [j.eventually s, v.eventually s, eventually_div e, eventually_flatAt (inf_div j.1 e) v.1 v.2 flat, eventually_inf j.1 v.1, eventually_inf j.1 e,
    eventually_countable_forall.2 fun n : ℕ => eventually_div (inf_div (Submodule.smul_mem _ (2 : ℝ) j.1) (Submodule.smul_mem _ (2 : ℝ) (nsmul_mem v.1 n)))]
    with T j v e flat infV infE inf ρ a t M b c sum test grow
  have := T.cost_cut_constant_pos le_rfl; have := sum.1; have := test.2
  refine le_of_multiples (b := a * ρ * (T.cost 1 + 1) * (b + T.mass (T.cone J M))) fun n => ?_
  obtain ⟨on, eq, -⟩ := v.multiples test ((infV _ ((thick_liesOn _).cone v.1 (liesOn_cone j.1 M)) (liesOn_cone v.1 _)).of_isBelow onV) n
  have x : T.Eff (n • E) := ⟨nsmul_mem e n, nsmul_nonneg nonneg n⟩
  have f := (v.nsmul n).1
  have kills : T.Kills (n • E) (T.cone (n • V) (T.cone J M)) :=
    T.kills_mono (T.kills_inf (eff_smul j.1 zero_le_two) (eff_smul f zero_le_two) (inf n) (T.cone_comm j.1 f M ▸ T.kills_cone j.1 _) (T.kills_cone f _)) fun p q => by
      change 0 < 2 * min (2 * J p) (2 * n • V p) at q
      change 2 * min (2 * J p) (2 * n • V p) ≤ n • E p
      simp only [nsmul_eq_mul] at q ⊢
      grw [min_le_right, ← le p (by linarith [min_le_left (2 * J p) (2 * (n * V p))])]; linarith
  nth_rw 1 [← Nat.abs_cast n]
  grw [← abs_mul, ← eq, test.le on, sum.le x kills, T.cone_comm x f,
    (flat.nsmul n).mass_cone (infE _ ((thick_liesOn _).cone x (liesOn_cone j.1 M)) ((liesOn_cone x _).of_le n (by simp))), mass_third (T.ext_cone x _), grow]
  linarith

end FormsAsCovers.Summit.Fibres
