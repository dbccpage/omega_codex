import Gln.GaussianModel.Arakelov.Digits.ReesPolynomialCount
import Gln.GaussianModel.Arakelov.Digits.LineBundleJets

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {d D E N : ℕ} {L : ℝ}

def Lead (d D N : ℕ) (L : ℝ) (f : ℕ → ℝ) : Prop := ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧ P.eval 0 = L ∧ ∀ t ∈ Icc 1 N, f t = t ^ d * P.eval (t : ℝ)

theorem exists_quotient {x : ℕ → ℝ} (lim : Tendsto x atTop (𝓝 0)) (ne : ∀ q, x q ≠ 0) {P : Polynomial ℝ} (h : Tendsto (fun q => P.eval (x q) / x q ^ d) atTop (𝓝 L)) :
    ∃ Q : Polynomial ℝ, P = .X ^ d * Q ∧ Q.eval 0 = L := by
  induction d generalizing L with
  | zero => exact ⟨P, by simp, tendsto_nhds_unique ((P.continuous.tendsto 0).comp lim) (by simpa using! h)⟩
  | succ d ih =>
    obtain ⟨Q, rfl, z⟩ := ih ((h.mul lim).congr fun q => by have := ne q; field_simp; ring)
    obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 (Q.coeff_zero_eq_eval_zero.trans (z.trans (mul_zero _)))
    exact ⟨Q, by ring, tendsto_nhds_unique ((Q.continuous.tendsto 0).comp lim) (h.congr fun q => by have := ne q; simp; field_simp; ring)⟩

theorem Lead.slope {F : ℕ → ℤ → ℝ} {L : ℕ → ℝ} (s : ℤ) (h : ∀ j ∈ range (E + 1), Lead d D N (L j) (F · j))
    (poly : ∀ t ∈ Icc 1 N, IsPoly E ((s * t).natAbs + E) fun j => F t (min 0 (s * t) + j)) : Lead d (D + E) N (L 0) fun t => F t (s * t) := by
  choose! P deg zero eq using h
  have inj := (Nat.cast_injective (R := ℝ)).injOn (s := range (E + 1))
  refine ⟨∑ j ∈ range (E + 1), P j * (Lagrange.basis (range (E + 1)) (↑) j).comp (.C (s : ℝ) * .X), Polynomial.natDegree_sum_le_of_forall_le _ _ fun j m =>
    Polynomial.natDegree_mul_le_of_le (deg j m) (Polynomial.natDegree_comp_le.trans ?_), ?_, fun t m => ?_⟩
  · simpa [Lagrange.natDegree_basis inj m] using Nat.mul_le_mul_left E (show (.C (s : ℝ) * .X : Polynomial ℝ).natDegree ≤ 1 by compute_degree)
  · simpa +contextual [Polynomial.eval_finsetSum, zero, -mem_range] using Lagrange.eval_interpolate_at_node L inj (i := 0) (by simp)
  obtain ⟨Q, lt, val⟩ := poly t m
  obtain ⟨Q, lt, val⟩ : ∃ Q : Polynomial ℝ, Q.degree < (E + 1 : ℕ) ∧ ∀ j : ℤ, j = s * t ∨ 0 ≤ j ∧ j ≤ E → F t j = Q.eval (j : ℝ) :=
    ⟨Q.taylor (-(min 0 (s * t) : ℤ) : ℝ), (Q.degree_taylor _).trans_lt (lt.trans (Nat.cast_lt.2 E.lt_succ_self)), fun j c => by
      obtain ⟨i, rfl⟩ := Int.le.dest (show min 0 (s * t) ≤ j by omega)
      simpa [Polynomial.taylor_eval] using val i (by omega)⟩
  refine (val _ (.inl rfl)).trans ?_
  rw [eval_eq_sum lt, Polynomial.eval_finsetSum, mul_sum]
  exact sum_congr rfl fun j z => by
    rw [← Int.cast_natCast j, ← val j (.inr (by simpa using z)), show F t j = _ from eq j z t m]; simp [mul_assoc]

theorem exists_weights (d D) : ∃ κ : ℕ → ℚ, ∀ L f, Lead d D (D + 1) L f → ∑ t ∈ Icc 1 (D + 1), κ t * f t = L := by
  refine ⟨fun t => (Lagrange.basis (Icc 1 (D + 1)) (↑) t).eval 0 / t ^ d, fun L f ⟨P, deg, zero, eq⟩ => ?_⟩
  rw [← zero, Lagrange.eq_interpolate (f := P) (s := Icc 1 (D + 1)) Nat.cast_injective.injOn ((P.degree_le_of_natDegree_le deg).trans_lt (mod_cast by simp)),
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun t m => ?_
  have := (mem_Icc.1 m).1
  simp [eq t m, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor]; field_simp

namespace Setup
variable {k I : Type} [CommRing k] {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b c g : X.G} {n : I → ℕ+}

theorem nonneg (S : Setup d X) (m : ℕ) : 0 ≤ e.degree (m • S.x.deg) := map_nsmul e.degree .. ▸ nsmul_nonneg (S.pos · |>.le) m

omit base in
theorem Above.nonneg {m t} (h : Above m t g) : 0 ≤ e.degree g := fun j => le_trans (b := (m * (t + 1) : ℤ)) (by dsimp; positivity) (h j)

omit base in
theorem Twist.of_le (le : e.degree b ≤ e.degree c) : Twist n b fun i => (n i : ℕ) • c := ⟨.smul .refl c, fun _ => by simpa only [map_nsmul] using nsmul_le_nsmul_right le _⟩

theorem jets_eq {t : I → ℕ} {a c : I → X.G} (ht : Short (n ·) t) (ha : ShortDeg (n ·) a) (big : ∀ i, S.Big (t i) (a i)) (hc : Twist n b c) : ∀ᶠ ν in S.counts b, ∀ p, Path ν.l n p →
    ν.jets (t <| p ·) (a <| p ·) (c <| p ·) = ν.at d p (S.full 0 <| a ·) c - ν.at d p (fun i => S.full (t i) (a i)) c := by
  have := S.F.cardHasFewDigits_of_shortDeg ha
  have zero (a) : S.full 0 a = S.𝒜.const (S.lin a ⊤) := inf_eq_left.2 fun _ _ _ => by simp [mem_near_bot, mem_row]
  refine (Rule.add (onto_full ht ha big) Maps.one.cast (by simpa only [zero] using bundle_full (.const 0) ha fun i => (big i).mono le_rfl (by simp) (by simp))
    (bundle_near ht ha big .bot) (bundle_near ht ha big .top) hc hc).holds.mono fun ν h p path => ?_
  have := path.small (S := S) ha
  refine (h d p path inferInstance inferInstance).symm.trans ?_
  simp only [zero]; congr; ext; simp [omega]

def Count.thick (ν : S.Count) (t : ℕ) (a c : X.G) : ℝ := ν.jets (t * ·) (fun n => (n : ℕ) • a) fun n => (n : ℕ) • c

theorem _root_.Arakelov.Digit.IsPoly.sub {f g h : ℕ → ℝ} {D'} : IsPoly D N f → IsPoly E N g → (∀ t ≤ N, h t = f t - g t) → D ≤ D' → E ≤ D' → IsPoly D' N h
  | ⟨P, a, p⟩, ⟨Q, b, q⟩, e, l, l' => ⟨P - Q, (P.degree_sub_le Q).trans_lt (max_lt (a.trans_le (mod_cast l)) (b.trans_le (mod_cast l'))), by simp +contextual [e, p, q]⟩

theorem poly_outer {t} (big : S.Big t a) (le : e.degree b ≤ e.degree c) (pos : 0 ≤ e.degree g) (N) :
    ∀ᶠ ν in S.counts b, IsPoly (card S.𝒜.ι) N fun j => ν.thick t a (c + j • g) := by
  have key {K : ∀ _ : ℕ+, S.𝒜.Sub Unit} (h : IsBundle (fun n => n) K) := (range (N + 1)).eventually_all.2 fun j _ =>
    count_twist (bundle_near (.times t) (.smul .refl a) big.smul h) ((Twist.of_le le).add (.times j) pos) (.smul .refl g) fun _ => map_nsmul e.degree .. ▸ nsmul_nonneg pos _
  filter_upwards [key .top, key .bot] with ν x y
  have path : Path ν.l (fun n => n) id := .of_forall fun _ => rfl
  have := path.small (S := S) (.smul .refl a)
  exact isPoly fun j l => by
    simpa [Count.thick, Count.jets, Count.at, mul_sub, smul_smul, add_smul, add_assoc, mul_comm] using congr($(x j (by simp; omega) d id path) - $(y j (by simp; omega) d id path))

omit base in
theorem Above.le {m m' t t' : ℕ} (h : Above m t a) (l : m' ≤ m := by omega) (l' : t' ≤ t := by simp) : Above m' t' a := h.mono l l' (by simp)

omit base in
theorem Above.up {m t : ℕ} (h : Above m t a) (p : 0 ≤ e.degree b) : Above m t (a + b) := h.mono le_rfl le_rfl (by rwa [add_sub_cancel_left])

theorem poly_inner (pos : 0 ≤ e.degree g) : ∃ m, ∀ {t a b c}, Above m t a → e.degree b ≤ e.degree c → ∀ N,
    ∀ᶠ ν in S.counts b, IsPoly (card S.𝒜.ι) N fun j => ν.thick t (a + j • g) c := by
  choose y deg unit using fun α => S.𝒜.unit α g pos
  obtain ⟨N, dvd⟩ := (eventually_all.2 fun α => (S.𝒜.chart α).exists_cofactor (deg α) (unit α)).exists
  have rad := (S.𝒜.irr_le N).trans (Ideal.radical_mono (J := .span (.range y)) (Ideal.span_le.2 (Set.range_subset_iff.2 fun α =>
    have ⟨_, _, e⟩ := dvd α; Ideal.mem_of_dvd _ (Dvd.intro _ e) (Ideal.subset_span ⟨α, rfl⟩))))
  obtain ⟨m, H⟩ := exists_koszul_power (diagonal X) (s := fun α => ⟨_, _, left_deg (deg α)⟩) ((X.fst X).irr_le.trans (Ideal.radical_le_radical_iff.2
    ((Ideal.map_mono rad).trans ((Ideal.map_radical_le _).trans_eq (by rw [Ideal.map_span, ← Set.range_comp]; rfl))))) fun _ => Sum.rec pos fun a => (congrFun (map_zero e.degree) a).ge
  refine ⟨S.m + m, fun {t a b c} big le N => ?_⟩
  have up (j : ℕ) : 0 ≤ e.degree (j • g) := map_nsmul e.degree .. ▸ nsmul_nonneg pos j
  have key {t} (big : Above (S.m + m) t a) := (range (N + 1)).eventually_all.2 fun j _ =>
    count_power (S := S) (n := fun n => n) (b := b) (c := fun n => (n : ℕ) • c) (v := fun n => (n : ℕ) • g) (δ := 0) (w := 0) (y := fun j n => left (y j) ^ (n : ℕ)) (.times t)
      (.smul .refl (a + j • g)) (fun j => ⟨.power _ .refl, fun n => by simpa using left_deg (X.pow_mem (deg j) n)⟩) (.const 0) (.smul .refl g) (.const 0) (.smul .refl a)
      (fun _ => by simpa using Twist.of_le le)
      (fun q n => by simpa [mul_smul, -smul_add] using And.intro ((((big.up (up j)).smul n).up (up (q * n))).le (m' := S.m) (l' := le_rfl)) ((big.smul n).le (m' := S.m) (l' := le_rfl)))
      fun φ s f hs pos => by
        have (a s : X.G) (n : ℕ) (T : Finset S.𝒜.ι) : (a + #T • n • g, s) = (a, s) + ∑ _j ∈ T, n • (g, 0) := by simp
        simpa only [this, Pi.zero_apply, smul_zero, add_zero] using! H _ (φ ·) _ _ _ f ((ShortDeg.smul .refl (a + j • g)).prod ((ShortDeg.smul .refl a).add hs)) (.times t)
          (fun i => Sum.rec (((big.up (up j)).smul _).le (m' := m) (l' := le_rfl)) (((big.smul _).up (pos i)).le (m' := m) (l' := le_rfl))) fun _ => .refl
  filter_upwards [key big, key (t := 0) big.le,
    (range (N + 1)).eventually_all.2 fun j _ => jets_eq (S := S) (n := fun n => n) (.times t) (.smul .refl _) (fun n => ((big.up (up j)).smul n).le) (.of_le le)] with ν x y z
  have path : Path ν.l (fun n => n) id := .of_forall fun _ => rfl
  have same (t j q : ℕ) : ν.at d id (fun n : ℕ+ => S.full (t * n + q * 0) ((n : ℕ) • (a + j • g) + q • (n : ℕ) • g)) (fun n => (n : ℕ) • c) =
      ν.at d id (fun n : ℕ+ => S.full (t * n) ((n : ℕ) • (a + (j + q) • g))) fun n => (n : ℕ) • c :=
    congrArg _ (funext fun n => congrArg (fun a => Obj.mk (S.full _ a) _) (by module))
  let f (t j : ℕ) := ν.at d id (fun n : ℕ+ => S.full (t * n) ((n : ℕ) • (a + j • g))) fun n => (n : ℕ) • c
  exact .sub (f := f 0) (g := f t) (isPoly fun j l => by simpa only [f, ← same, Pi.zero_apply, smul_zero, add_zero] using! y j (by simp; omega) id path)
    (isPoly fun j l => by simpa only [f, ← same, Pi.zero_apply, smul_zero, add_zero] using! x j (by simp; omega) id path)
    (fun j l => by simpa only [f, zero_mul] using! z j (by simpa) id path) le_rfl le_rfl

set_option maxHeartbeats 600000 in
theorem exists_ray : ∃ D m : ℕ, S.m ≤ m ∧ ∀ g b c N, Above m 0 g → e.degree b ≤ e.degree c → ∀ᶠ ν in S.counts b, ∀ Q : ℕ+, IsPoly D (N * Q) fun j =>
    letI t (n : ℕ+) := (j + 1) * (n / Q : ℕ)
    ν.jets t (fun n => (n : ℕ) • g + t n • m • S.x.deg) fun n => (n : ℕ) • c + t n • m • S.x.deg := by
  let := LinearOrder.lift' _ (Fintype.equivFin (S.σ × S.σ)).injective
  have := base.principal
  have le (m : ℕ) (j) : m ≤ e.degree (m • S.x.deg) j := by simp; nlinarith [S.pos j]
  obtain ⟨m₀, free⟩ := exists_koszul (s := (box S.x S.x).form) (box S.x S.x).irr_le fun _ => Sum.rec (S.pos · |>.le) (S.pos · |>.le)
  obtain ⟨m, l, H⟩ := ((eventually_ge_atTop (S.m + m₀)).and (eventually_blowUp (diagonal X))).exists
  obtain ⟨r, t₀, y, mem, blow⟩ := H (m • S.x.deg, m • S.x.deg) (Sum.rec (le m) (le m))
  refine ⟨card (S.σ × S.σ) + r, m, by omega, fun g b c N hg hc => ?_⟩
  let w := m • S.x.deg
  let I := {i : ℕ+ × ℕ × ℕ // t₀ ≤ i.2.1 ∧ i.2.1 ≤ (N + 1) * i.1 ∧ i.2.2 ≤ i.1}
  let n (i : I) := i.1.1
  have st : Short (n ·) (·.1.2.1) := (Short.times _).mono (·.2.2.1)
  have se : Short (n ·) (·.1.2.2) := Short.refl.mono (·.2.2.2)
  have sa := (ShortDeg.smul .refl g).add (.smul st w)
  have above (n : ℕ+) (t : ℕ) : Above m t ((n : ℕ) • g + t • w) := fun j => by
    have a := hg j; have b := le m j; have : (1 : ℤ) ≤ (n : ℕ) := mod_cast n.pos
    simp [w] at a b ⊢; nlinarith
  have above' (q : ℕ) (i : I) : Above m (i.1.2.1 + q * i.1.2.2) ((n i : ℕ) • g + i.1.2.1 • w + q • i.1.2.2 • w) := by convert above (n i) _ using 1; module
  have tw (q : ℕ) : Twist n b fun i => (n i : ℕ) • c + i.1.2.1 • w + q • i.1.2.2 • w := by
    simpa only [mul_smul] using ((Twist.of_le hc).add st (S.nonneg m)).add (se.mul q) (S.nonneg m)
  have one := count_power (S := S) (v := fun i : I => i.1.2.2 • w) (w := fun i => i.1.2.2 • w) (y := fun j i => y j ^ i.1.2.2) st sa (fun j => ⟨.power _ se, fun _ => ⟨(X.prod X).pow_mem (mem j).1 _, Ideal.pow_mem_pow (mem j).2 _⟩⟩)
    se (.smul se w) (.smul se w) sa tw (fun q i => and_self_iff.2 (above' q i).le) fun φ s f hs pos => by
      have key := blow _ _ _ _ _ f ((ShortDeg.smul .refl g).prod ((ShortDeg.smul .refl g).add hs)) (st.comp φ) (se.comp φ)
        fun i => ⟨(φ i).2.1, Sum.rec (hg.smul _).nonneg ((hg.smul _).up (pos i)).nonneg⟩
      have (a s : X.G) (t δ q : ℕ) : (a + t • w + q • δ • w, a + t • w + q • δ • w + s) = (a, a + s) + (t + q * δ) • (w, w) := by ext <;> dsimp <;> module
      simpa only [this] using! key
  have two := count_power (S := S) (t := 0) (δ := 0) (y := fun j i => (box S.x S.x).val j ^ (m * i.1.2.2)) (.const 0) sa
    (fun j => ⟨.power _ (se.mul m), fun i => ⟨by simpa only [mul_comm m, mul_smul] using! (X.prod X).pow_mem ((box S.x S.x).mem j) (m * i.1.2.2), by simp⟩⟩)
    (.const 0) (.smul se w) (.smul se w) sa tw (fun q i => and_self_iff.2 (above' q i).le) fun φ s f hs pos => by
      have key := free _ _ (fun i => ((n (φ i) : ℕ) • g + (φ i).1.2.1 • w, (n (φ i) : ℕ) • g + (φ i).1.2.1 • w + s i)) _ f
        (fun i => Sum.rec (fun j => le_trans (by simp) (Above.le (m' := m₀) (t' := 0) (above (n (φ i)) (φ i).1.2.1) (by omega) (by simp) j))
          fun j => le_trans (by simp) (Above.le (m' := m₀) (t' := 0) ((above (n (φ i)) (φ i).1.2.1).up (pos i)) (by omega) (by simp) j))
        fun _ => (se.mul m).comp φ
      have (a s : X.G) (δ : ℕ) (T : Finset (S.σ × S.σ)) : (a + #T • δ • w, a + #T • δ • w + s) = (a, a + s) + ∑ _j ∈ T, (m * δ) • (S.x.deg, S.x.deg) := by
        rw [sum_const]; ext <;> dsimp [w] <;> module
      simpa only [this, InPower, Pi.zero_apply, mul_zero, add_zero, pow_zero, Ideal.one_eq_top, Submodule.mem_top, and_true] using! key
  filter_upwards [one, two, jets_eq (S := S) st sa (fun i => (above _ _).le) ((Twist.of_le hc).add st (S.nonneg m))] with ν x y z Q
  have ex (j) (l : j ≤ N * Q) : ∃ p : ℕ+ → I, ∀ᶠ u in ν.l, (p u).1 = (u, (j + 1) * (u / Q : ℕ), (u / Q : ℕ)) :=
    Eventually.choice (r := fun u (p : I) => p.1 = _) ((ν.dvd (t₀.succPNat * Q)).mono fun u h => ⟨⟨_, by
      have := (Nat.le_div_iff_mul_le Q.pos).2 (Nat.le_of_dvd u.pos h); have := Nat.div_le_self u Q; have := Nat.mul_le_mul_left N (Nat.mul_div_le u Q)
      exact ⟨t₀.le_succ.trans (le_trans ‹_› (Nat.le_mul_of_pos_left _ j.succ_pos)), by dsimp only; nlinarith [Nat.mul_le_mul_right (u / Q : ℕ) l], ‹_›⟩⟩, rfl⟩)
  let O (u : ℕ+) (t s : ℕ) : S.Obj := ⟨S.full t ((u : ℕ) • g + s • w), (u : ℕ) • c + s • w⟩
  have same {t t' a a' c c'} (p : t = t') (q : a = a') (r : c = c') : Obj.mk (S.full t a) c = ⟨S.full t' a', c'⟩ := by rw [p, q, r]
  refine .sub (f := fun j => ν.val d fun u => O u 0 ((j + 1) * (u / Q : ℕ))) (g := fun j => ν.val d fun u => O u ((j + 1) * (u / Q : ℕ)) ((j + 1) * (u / Q : ℕ)))
    (isPoly (σ := S.σ × S.σ) fun j l => ?_) (isPoly (σ := Fin r) fun j l => ?_) (fun j l => ?_) (by simp) (by simp) <;> obtain ⟨p, eq⟩ := ex j (by omega) <;>
    have path : Path ν.l n p := eq.mono fun _ e => congr($e.1)
  · exact .trans (sum_congr rfl fun T _ => congrArg _ (ν.congr (eq.mono fun u e => by apply same rfl <;> simp only [n, e] <;> module))) (y p path)
  · exact .trans (sum_congr rfl fun T _ => congrArg _ (ν.congr (eq.mono fun u e => by apply same <;> simp only [n, e] <;> first | ring1 | module))) (x p path)
  · refine .trans (ν.jets_congr (eq.mono fun u e => by simp only [n, e, w, and_self])) ((z p path).trans (congrArg₂ HSub.hSub ?_ ?_)) <;> exact ν.congr (eq.mono fun u e => by apply same <;> simp only [n, e, w])

variable (S) in
def Slopes (D : ℕ) (v w : X.G) : Prop := ∀ N g, ∀ᶠ m : ℕ in atTop, ∀ b c, (∀ t ≤ N, e.degree b ≤ e.degree (c + t • w)) →
  ∀ᶠ ν in S.counts b, Lead d D N (ν.line (c + (g + m • S.x.deg)) / d.factorial) fun t => ν.thick t (g + m • S.x.deg + t • v) (c + t • w)

theorem exists_slope : ∃ D m : ℕ, S.Slopes D (m • S.x.deg) (m • S.x.deg) := by
  obtain ⟨D, m, l, ray⟩ := S.exists_ray
  refine ⟨D, m, fun N g => (eventually_le S.pos g (m * ((0 : ℕ) + 1))).mono fun a hg b c le => ?_⟩
  replace le : e.degree b ≤ e.degree c := by simpa using le 0
  generalize g + a • S.x.deg = g at hg
  obtain ⟨Q, top, narrow⟩ := S.narrow_jets (w := m • S.x.deg) (Above.le (a := g) (t := 0) hg) (fun j => by simp; nlinarith [S.pos j]) le
  filter_upwards [narrow, ray g b c (N + D) hg le] with ν lim poly
  let J (t : ℕ+ → ℕ) := ν.jets t (fun n => (n : ℕ) • g + t n • m • S.x.deg) fun n => (n : ℕ) • c + t n • m • S.x.deg
  have this (Q : ℕ+) : ∃ P : Polynomial ℝ, P.degree < D ∧ J (· / Q) = P.eval (1 / Q : ℝ) ∧ ∀ t ∈ Icc 1 (N + D), J (t * ·) = P.eval (t : ℝ) := by
    obtain ⟨P, deg, eq⟩ := poly Q
    have one : (.C (Q : ℝ) * .X + .C (-1) : Polynomial ℝ).degree = 1 := Polynomial.degree_linear (by simp)
    refine ⟨P.comp (.C (Q : ℝ) * .X + .C (-1)), by rwa [Polynomial.degree_comp (one ▸ zero_lt_one), one, mul_one], by simpa using eq 0, fun t z => ?_⟩
    obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos (mem_Icc.1 z).1 Q.pos)
    refine .trans (ν.jets_congr ((ν.dvd Q).mono fun n h => ?_)) ((eq j (by nlinarith [(mem_Icc.1 z).2])).trans (by simp [← Nat.cast_mul, mul_comm _ t, e]))
    simp only [← e, mul_assoc, Nat.mul_div_cancel' h, and_self]
  choose P deg small eq using this
  have same (Q) : P Q = P 1 := Polynomial.eq_of_degrees_lt_of_eval_index_eq (Icc 1 D) Nat.cast_injective.injOn (by simpa using deg Q) (by simpa using deg 1)
    fun t z => have z := Icc_subset_Icc_right (D.le_add_left N) z; (eq Q t z).symm.trans (eq 1 t z)
  obtain ⟨R, mul, zero⟩ := exists_quotient (P := P 1) (d := d) (tendsto_one_div_atTop_nhds_zero_nat.comp top) (by simp)
    (lim.congr fun q => (congrArg (· * _) (small (Q q))).trans (by simp [same (Q q)]))
  refine ⟨R, ?_, zero, fun t z => ?_⟩
  · obtain rfl | ne := eq_or_ne R 0
    exacts [by simp, (Polynomial.natDegree_le_of_dvd (Dvd.intro_left _ mul.symm) (by simpa [mul])).trans (Polynomial.natDegree_le_of_degree_le (deg 1).le)]
  · simpa [J, Count.thick, mul, smul_smul, mul_assoc, mul_left_comm t] using eq 1 t (Icc_subset_Icc_right (by simp) z)

theorem Slopes.inner {v w z} (h : S.Slopes D v w) (pos : 0 ≤ e.degree z) (s : ℤ) : S.Slopes (D + card S.𝒜.ι) (v + s • z) w := fun N g => by
  obtain ⟨M, poly⟩ := S.poly_inner pos
  filter_upwards [(range (card S.𝒜.ι + 1)).eventually_all.2 fun j _ => h N (g + j • z),
    (Icc 1 N).eventually_all.2 fun t _ => eventually_le S.pos (g + t • v + min 0 (s * t) • z) (M * (t + 1))] with m x big b c le
  filter_upwards [(Finset.eventually_all _).2 fun j z => x j z b c le, (Icc 1 N).eventually_all.2 fun t z => poly (big t z) (le t (mem_Icc.1 z).2) _] with ν x y
  convert Lead.slope (F := fun t j => ν.thick t (g + m • S.x.deg + t • v + j • z) (c + t • w)) (L := fun j => ν.line (c + (g + j • z + m • S.x.deg)) / d.factorial) s
    (fun j z => by convert x j z using 3; module) fun t z => by convert y t z using 3; module using 3 <;> module

theorem Slopes.outer {v w z} (h : S.Slopes D v w) (hw : 0 ≤ e.degree w) (pos : 0 ≤ e.degree z) (s : ℤ) : S.Slopes (D + card S.𝒜.ι) v (w + s • z) := fun N g => by
  filter_upwards [h N g, (Icc 1 N).eventually_all.2 fun t _ => S.eventually_big t (g + t • v)] with m x big b c le
  have up (j t : ℕ) : e.degree b ≤ e.degree (c + j • z + t • w) := by
    simp only [map_add, map_nsmul]; exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by simpa using le 0) (nsmul_nonneg pos _)) (nsmul_nonneg hw _)
  filter_upwards [(range (card S.𝒜.ι + 1)).eventually_all.2 fun j _ => x b _ fun t _ => up j t, (Icc 1 N).eventually_all.2 fun t k =>
    poly_outer (b := b) (c := c + t • w + min 0 (s * t) • z) (big t k) (by
      obtain e | e := min_choice 0 (s * t) <;> rw [e]; exacts [by simpa using up 0 t, by convert le t (mem_Icc.1 k).2 using 2; module]) pos _] with ν x y
  convert Lead.slope (F := fun t j => ν.thick t (g + m • S.x.deg + t • v) (c + t • w + j • z)) (L := fun j => ν.line (c + j • z + (g + m • S.x.deg)) / d.factorial) s
    (fun j z => by convert x j z using 3; module) fun t z => by convert y t z using 3 <;> module using 3 <;> module

variable (S) in
theorem exists_slopes : ∃ D, ∀ v w, S.Slopes D v w := by
  obtain ⟨D, m, h⟩ := S.exists_slope
  refine ⟨D + card S.𝒜.ι + card S.𝒜.ι + card S.𝒜.ι + card S.𝒜.ι, fun v w => ?_⟩
  obtain ⟨j, p, q⟩ := ((eventually_le S.pos (m • S.x.deg - v) 0).and (eventually_le S.pos (m • S.x.deg - w) 0)).exists
  convert (((h.inner (S.nonneg j) 1).inner p (-1)).outer (S.nonneg m) (S.nonneg j) 1).outer (by simpa only [one_smul, add_smul] using S.nonneg (m + j)) q (-1) using 1 <;> module

def Count.comp (ν : S.Count) (t : ℕ) (c : X.G) : S.Count :=
  ⟨ν.l, ν.dvd, fun r O => ν.val (r + d) (fun n => ⟨S.near (t * n) (O n).a (O n).K, (n : ℕ) • c⟩) - ν.val (r + d) fun n => ⟨S.near (V := (O n).V) (t * n) (O n).a ⊥, (n : ℕ) • c⟩,
    fun h => congrArg₂ _ (ν.congr (h.mono fun _ e => by rw [e])) (ν.congr (h.mono fun _ e => by rw [e]))⟩

theorem Count.comp_at {V : I → Type} [∀ i, Fintype (V i)] (ν : S.Count) {t r p} (h : Path ν.l n p) (K : ∀ i, S.𝒜.Sub (V i)) (a) : (ν.comp t c).at r p K a =
    ν.at (r + d) p (fun i => S.near (t * n i) (a i) (K i)) (fun i => (n i : ℕ) • c) - ν.at (r + d) p (fun i => S.near (V := V i) (t * n i) (a i) ⊥) fun i => (n i : ℕ) • c :=
  congrArg₂ HSub.hSub (ν.congr (h.mono fun _ e => by simp only [e])) (ν.congr (h.mono fun _ e => by simp only [e]))

theorem near_inf {V : Type} {t} (K L : S.𝒜.Sub V) : S.near t a (K ⊓ L) = S.near t a K ⊓ S.near t a L := funext fun _ => Submodule.ext fun _ => forall_and

theorem near_copies {V W : Type} {t α} {K : S.𝒜.Sub V} {v : (V × W) × _ → _} :
    (fun p : _ × W => v ((p.1.1, p.2), p.1.2)) ∈ copies (S.near t a K) W α ↔ v ∈ S.near t a (copies K W) α := by
  simp only [mem_copies, near, Submodule.mem_comap, Shift.mem_jets]; exact forall_comm

theorem tendsto_comp {t} (big : S.Big t a) (le : e.degree b ≤ e.degree c) : Tendsto (·.comp t c) (S.counts b) (S.counts a) := le_generate_iff.2 fun P h => mem_map.2 <| by
  have high {I : Type} {n : I → ℕ+} {g} (h : Twist n a g) (i) : S.Big (t * n i) (g i) := (big.smul _).mono le_rfl le_rfl (by simpa only [map_sub, sub_nonneg] using h.2 i)
  have near {I : Type} {n : I → ℕ+} {g} (h : Twist n a g) {V : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K} := bundle_near (V := V) (K := K) (.times t) h.1 (high h)
  obtain ⟨o, m, hK, hN, hL, ha, hc⟩ | _ | @⟨_, n, V, W, _, _, _, _, _, g, hK, ha⟩ | @⟨_, _, V, _, _, _, _, hK, ha⟩ := h
  · have := S.F.cardHasFewDigits_of_shortDeg ha.1; have := S.F.cardHasFewDigits_of_shortDeg hc.1
    filter_upwards [(Rule.add (onto_near (.times t) ha.1 (high ha) hc.1 m.2 o) (maps_spread ha.1 hc.1 m.1).cast (near ha hK) (near hc hN) (near hc hL) (.of_le le) (.of_le le)).holds]
      with ν h r p path x y
    simp only [ν.comp_at path, near_inf, near_comap (m.2 _), sub_sub_sub_cancel_right]
    exact h (r + d) p path (x.prod (path.small ha.1)) (y.prod (path.small hc.1))
  · exact univ_mem' fun ν _ _ path _ => (ν.comp_at path ..).trans (sub_self _)
  · have := S.F.cardHasFewDigits_of_shortDeg ha.1
    have key {K : ∀ i, S.𝒜.Sub (V i)} (hK : IsBundle n K) := (Rule.times W (near ha hK) (.of_le le)).holds.and (count_equiv (fun i => ⟨fun p : (V i × S.F.V (g i)) × W i => ((p.1.1, p.2), p.1.2),
      fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩) (near ha (bundle_copies (W := W) hK)) (bundle_copies (W := W) (near ha hK)) (.of_le le) fun _ _ _ => near_copies)
    filter_upwards [key hK, key .bot] with ν h h' r s p x path small lim
    have sm := small.prod (path.small (S := S) ha.1); have := (small.prod (.of_tendsto lim)).prod (path.small (S := S) ha.1)
    have bot (V W : Type) : copies (⊥ : S.𝒜.Sub V) W = ⊥ := eq_bot_iff.2 fun _ _ m => funext fun p => congrFun (mem_copies.1 m p.2) p.1
    simp only [bot] at h'
    rw [ν.comp_at path, ν.comp_at path, @h.2 _ p path this, @h'.2 _ p path this, add_right_comm r s, h.1 _ s p x path sm lim, h'.1 _ s p x path sm lim, mul_sub]
  · have := S.F.cardHasFewDigits_of_shortDeg ha.1
    obtain ⟨B, size⟩ := S.F.card_le ha.1
    filter_upwards [(Rule.bounded (near ha hK) (.of_le le)).holds, (Rule.bounded (near ha (V := V) .bot) (.of_le le)).holds] with ν ⟨C, x⟩ ⟨C', y⟩
    refine ⟨(C + C') * (B * 2 ^ d), fun r p s path h => ?_⟩
    rw [ν.comp_at path]
    refine (abs_sub ..).trans ((add_le_add (x _ p (s * (B * 2 ^ d)) path ?h) (y _ p _ path ?h)).trans_eq (by ring))
    filter_upwards [h, path] with m h e
    rw [Fintype.card_prod, Nat.cast_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul h (mod_cast (size _).trans (c := B * 2 ^ d * (m : ℕ) ^ d) (by rw [mul_assoc, ← mul_pow, e]; gcongr; linarith [m.pos])) (by simp) (le_trans (by simp) h)

end Setup
end Arakelov.Digit
