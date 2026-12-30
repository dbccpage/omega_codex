import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Lengths

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Pairing

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {c : (P → ℝ) → ℝ → B.cone} {S : Pairing X} {C : S.Contacts} {s : C.State} {I : Type*} {l : Filter I}
  {𝓢 : I → S.Scene c} {r : I → ℝ≥0∞}

theorem gauge_cross {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {U U' V V' : Submodule R N} {a b} (u : G U U' ≤ a) (v : G V V' ≤ b) :
    G (U ⊔ V) (V' ⊔ U') ≤ a + b :=
  (G.triangle _ (U' ⊔ V) _).trans (add_le_add (((G.mono_left (sup_le_sup_left le_sup_right _)).trans_eq (G.sup_self ..)).trans ((G.anti_right le_sup_left).trans u))
    (((G.mono_left (sup_le_sup_right le_sup_right _)).trans_eq (G.self_sup ..)).trans ((G.anti_right le_sup_left).trans v)))

namespace Contacts
variable {D w : P → ℝ} {Z Z' : ∀ i, Submodule (𝓢 i).R (𝓢 i).N}

variable (s l r) in
def State.Gets (V : ∀ i, Submodule (𝓢 i).R (𝓢 i).T.A) : Prop := ∀ ε > 0, s.Forces fun W => ∀ᶠ i in l, (𝓢 i).G (V i) ((𝓢 i).T.whole W) ≤ r i + ε

theorem State.Gets.mono {U V} (h : s.Gets (𝓢 := 𝓢) l r V) (k : U ≤ V) : s.Gets l r U := fun ε p _ a => (h ε p a).imp fun _ h =>
  ⟨h.1, fun W b => (h.2 W b).mono fun i => (Gauge.mono_left _ (k i)).trans⟩

theorem State.Gets.step {D'} {Y Y' : ∀ i, Submodule (𝓢 i).R (𝓢 i).N} (h : s.Gets l r fun i => (𝓢 i).row (w + w + D') (Y' i) ⊔ (𝓢 i).row (w + w) (Z' i)) (free : S.IsFree)
    (t : C.TransfersDegree D w) (cv : IsConvex w) (cv' : IsConvex D') (z : IsDeep l Z ∧ IsDeep l Z' ∧ Takes l (D + w) Z Z') (y : IsDeep l Y ∧ IsDeep l Y' ∧ Takes l w Y Y') :
    s.Gets l r fun i => (𝓢 i).row D (Z i) ⊔ (𝓢 i).row D' (Y i) := fun ε pos _ le => by
  have half := ENNReal.half_pos pos.ne'
  obtain ⟨u, le, h⟩ := h _ half le
  obtain ⟨k, t⟩ := t _ (half_pos u.pos)
  obtain ⟨η, near, second, p⟩ := ((z.2.2.terms free z.1 z.2.1 cv k w (ε := ε / 2 / 2 / k) (by simpa using pos.ne')).and
    ((y.2.2.terms free y.1 y.2.1 cv' 1 (w + w) (ENNReal.half_pos half.ne')).and eventually_mem_nhdsWithin)).exists
  obtain ⟨q, ⟨e, _⟩, b, ⟨-, a, narrow, τ, slow, den⟩, m, t, slight, -⟩ := t η p
  obtain ⟨⟨U, cU, o⟩, V, cV, lies⟩ := And.intro q.exists_on (exists_lies e)
  obtain ⟨γ, -, sub⟩ := Near.Diagonal.exists_into (S := .range odd \ u.T) Set.countable_empty (cU.union cV) (Set.empty_subset _) (by simpa using Rule.infinite_odd u.countable)
  replace o := ((o.mono Set.subset_union_left).copy γ).mono sub
  have copy {k D D' f} : f ∈ S.terms k η D D' → γ • f ∈ S.terms k η D D' := fun ⟨_, _, m, e⟩ =>
    ⟨_, _, fun l => ⟨smul_mem_sections₃ γ (m l).1, (m l).2.copy γ⟩, by simp only [← e, Finset.smul_sum, smul_mul', map_smul]⟩
  obtain ⟨v, next, eq, -⟩ := u.exists_mul free o (C.copy γ slight) (half_pos u.pos) (add_halves _).le
  refine ⟨v, le.le.trans next, fun W ker => ?_⟩
  have on : u.p.RuleLiesOnSites (.range odd \ u.T)ᶜ := u.on.mono (by grind)
  filter_upwards [h _ le_rfl, eventually_all.2 fun j => near _ (copy (m j)), second (γ • (S.x a * S.y τ)) (copy ⟨fun _ => a, fun _ => τ, fun _ => ⟨narrow, slow⟩, by simp⟩)]
    with i h near second
  have sum := gauge_cross (𝓢 i).G (iSup_le_of_div near) second
  refine (Gauge.anti_right _ ((𝓢 i).T.prod_mono (SetLike.coe_mono (eq ▸ ker)) le_rfl)).trans (((𝓢 i).length_le free o on ?_).trans
    ((Gauge.anti_right _ ?_).trans ((Gauge.map_le _ ((𝓢 i).T.act (S.y (γ • e))) ..).trans ((Gauge.triangle ..).trans ((add_le_add sum h).trans ?_)))))
  · refine (Submodule.map_sup ..).trans_le (sup_le ((t.copy γ).map_le cv _ (Set.forall_mem_image.2 (Set.forall_mem_range.2 fun j => ?_)) _) (le_sup_of_le_left ?_)) <;>
      rintro _ ⟨v, x, rfl⟩
    · exact ⟨_, Submodule.mem_sup_left (Submodule.mem_iSup_of_mem j ⟨v, x, rfl⟩), (mul_smul ..).symm.trans (by rw [map_smul S.y, ← smul_mul']; rfl)⟩
    · exact ⟨_, Submodule.mem_sup_right ⟨v, x, rfl⟩, (mul_smul ..).symm.trans (by rw [map_smul S.y, ← smul_mul', Rule.den_copy, den]; rfl)⟩
  · exact ((𝓢 i).T.map_whole ..).trans_le ((𝓢 i).T.prod_mono (map_ideal (free.y_ring _) fun f m =>
      commute_of_lies (S.y.lies_iff.2 (((lies.mono Set.subset_union_right).image γ).mono sub)) (on.rel f m)) le_rfl)
  · rw [ENNReal.add_halves, add_left_comm, ENNReal.add_halves]

end Contacts

variable {H D : P → ℝ} {T τ m ε j w κ b : ℝ} {ω : ℝ → ℝ} {E : I → B.cone} {Y Z : ℝ × ℝ → ∀ i, Submodule (𝓢 i).R (𝓢 i).N}

variable (H T τ l) in
def Leads (Y : ℝ × ℝ → ∀ i, Submodule (𝓢 i).R (𝓢 i).N) (D : P → ℝ) (Z : ℝ × ℝ → ∀ i, Submodule (𝓢 i).R (𝓢 i).N) (j : ℝ) : Prop :=
  ∀ ⦃a e b f⦄, 0 ≤ a → 0 ≤ e → j + a + e ≤ b → b < τ → f ∈ Icc 0 τ → Takes l (T • (D + e • H)) (Y (a, f)) (Z (b, f))

theorem IsFamily.leads (h : IsFamily H T τ m ω l E Z) (nonneg : 0 ≤ T • H) (pos : 0 ≤ j) : Leads l H T τ Z (j • H) Z j := fun a e b _ x _ le top mem =>
  h.takes mem x (by linarith) top ((le_of_eq (by module)).trans (smul_le_smul_of_nonneg_right (show j + e ≤ b - a by linarith) nonneg))

theorem Leads.gets (leads : Leads l H T τ Y D Z j) (h : IsFamily H T τ m ω l E Z) (h' : IsFamily H T τ m ω l E Y) (free : S.IsFree) (z : Tendsto ω (𝓝 0) (𝓝 0))
    (ladder : s.Reaches ((4 * (w * T)) • X.first) l (Z (b, j + w)) r) (cv : IsConvex H) (cD : IsConvex D) (nonneg : 0 ≤ H) (pT : 0 < T) (pw : 0 < w) (k : 0 < κ)
    (big : X.first ≤ κ • H) (zj : 0 ≤ j) (mem : b ∈ Ico (j + w + 4 * (κ * w)) τ) (far : C.TransfersDegree (T • (j + w) • H) ((w * T) • X.first))
    (more : C.TransfersDegree (T • (D + w • H + (2 * w) • X.first)) ((w * T) • X.first)) :
    s.Gets l r fun i => (𝓢 i).row (T • (j + w) • H) (Z (0, j + w) i) ⊔ (𝓢 i).row (T • (D + w • H)) (Y (0, j + w) i) := by
  obtain ⟨⟨low, top⟩, pos⟩ := And.intro mem (mul_pos k pw)
  have cw : IsConvex ((w * T) • X.first) := convex_first X (by positivity)
  have y : j + w ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
  have deep {Z a} (h : IsFamily (𝓢 := 𝓢) H T τ m ω l E Z) (p : 0 ≤ a) (q : a ≤ b) : IsDeep l (Z (a, j + w)) := h.isDeep z ⟨p, q.trans top.le⟩ ⟨y.1, by linarith⟩
  have next {Z a e D} (h : IsFamily (𝓢 := 𝓢) H T τ m ω l E Z) (p : 0 ≤ a) (q : a ≤ e) (o : e ≤ b) (le : D ≤ (e - a) • T • H) :=
    And.intro (deep h p (q.trans o)) (And.intro (deep h (p.trans q) o) (h.takes y p q (o.trans_lt top) le))
  refine Contacts.State.Gets.step ?_ free far cw (Divisors.smul_mem pT.le (Divisors.add_mem cD (Divisors.smul_mem pw.le cv)))
    (next (e := j + w + κ * w) h le_rfl (by linarith) (by linarith) (by grw [big]; exact le_of_eq (by module)))
    (next (e := κ * w) h' le_rfl pos.le (by linarith) (by grw [big]; exact le_of_eq (by module)))
  rw [show (w * T) • X.first + (w * T) • X.first + T • (D + w • H) = T • (D + w • H + (2 * w) • X.first) by module]
  refine Contacts.State.Gets.step (Contacts.State.Gets.mono ladder fun i => sup_le ?_ ?_) free more cw (Divisors.add_mem cw cw)
    ⟨deep h' pos.le (by linarith), deep (a := b) h (by linarith) le_rfl, fun ε p =>
      (leads (e := w + 3 * (κ * w)) pos.le (by positivity) (by linarith) top y ε p).mono fun _ t a m => t a (m.mono (by grw [big]; exact le_of_eq (by module)))⟩
    (next h (by linarith) (by linarith) le_rfl (by grw [big, ← show κ * w ≤ b - (j + w + κ * w) by linarith]; exact le_of_eq (by module)))
  all_goals exact (𝓢 i).T.prod_mono (lat_mono (by simp only [← add_smul]; exact first_mono X (by linarith [mul_pos pw pT]))) le_rfl

variable {J : Finset ℝ} (large : IsLarge H) (window : ∀ j ∈ J, 0 ≤ j ∧ j + 1 ≤ τ) (zm : 0 ≤ m) (pos : 0 < ε) (z : Tendsto ω (𝓝 0) (𝓝 0))
include large window zm pos z

theorem exists_ladder.{u} (k : 0 < κ) (big : X.first ≤ κ • H) : ∃ w ∈ Ioo (0 : ℝ) 1, ∀ ⦃S : Pairing X⦄ ⦃C : S.Contacts⦄, S.IsFree → C.Freezes → C.EventuallyExchanges X.first 4⁻¹ →
    C.EventuallyExchanges majorant 1 → ∃ t₀, C.Halves t₀ ∧ ∃ μ₀ > 0, ∀ ζ > 0, ∃ μ ≥ μ₀, ∃ ν > 0, ∀ᶠ T in atTop, ∀ ⦃c⦄ ⦃I : Type u⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene (B := B) c⦄ ⦃E⦄ (A : Finset _),
      (∀ Z ∈ A, IsFamily (𝓢 := 𝓢) H T τ m ω l E Z) → ∃ s : C.State, s.Spends ζ ∧ s.Keeps (t₀ • X.first) (.ofReal μ) ν ∧ ∀ Z ∈ A, ∀ j ∈ J, ∃ b ∈ Ico (j + w + 4 * (κ * w)) τ,
        s.Reaches ((4 * (w * T)) • X.first) l (Z (b, j + w)) fun i => .ofReal μ * ((𝓢 i).G (Z (j, j) i) ⊥ + .ofReal ε) := by
  obtain ⟨θ, q, small, one⟩ := (((z.abs.add (tendsto_id.mul_const (m + 2))).eventually_le_const (u := ε) (by simpa)).and (eventually_lt_nhds one_pos)).exists_gt
  obtain ⟨w, pw, narrow⟩ := exists_pos_mul_lt q (2 + 16 * κ)
  have := mul_pos k pw
  refine ⟨w, ⟨pw, by linarith⟩, fun S C free freeze crude all => ?_⟩
  obtain ⟨t₀, halves, μ₀, pμ, h⟩ := Contacts.Freezes.exists_bottom.{u} (B := B) freeze free crude all
  refine ⟨t₀, halves, μ₀, pμ, fun ζ pζ => ?_⟩
  obtain ⟨μ, least, ν, pν, D, convex, K, fin, bottom⟩ := h θ q ζ pζ
  replace pμ : 0 < μ := lt_of_lt_of_le pμ least
  obtain ⟨η, pη, tiny, thin⟩ := (((ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal z) (.inr fin)).eventually_le_const (u := .ofReal (μ * θ))
    (by simpa using mul_pos pμ q)).and (eventually_le_nhds pw)).exists_gt
  refine ⟨μ, least, ν, pν, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop pη).eventually (large.eventually_le convex)] with T pT low c I l 𝓢 E A family
  have rows {Z j a} (h : Z ∈ A) (mem : j ∈ J) (x : 0 ≤ a) (y : a ≤ j + θ) : IsDeep l (Z (a, j + w)) :=
    have := window j mem; (family Z h).isDeep z ⟨x, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨s, spends, keeps, bottom⟩ := bottom (A ×ˢ J) (fun a => a.1 (a.2 + w + 16 * (κ * w), a.2 + w)) (fun a => a.1 (a.2 + w + 16 * (κ * w) + η, a.2 + w)) (fun a mem =>
    have ⟨x, y⟩ := Finset.mem_product.1 mem; have := window _ y
    ⟨rows x y (by linarith) (by linarith), rows x y (by linarith) (by linarith),
      (family _ x).takes ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by simpa [smul_smul] using low)⟩) _ (ENNReal.ofReal_pos.2 (mul_pos pμ q))
  refine ⟨s, spends, keeps, fun Z x j y => ?_⟩
  obtain ⟨h, zj, top⟩ := And.intro (family Z x) (window j y)
  obtain ⟨b, le, ge, reach⟩ := halves.reaches (Z := fun b => Z (b, j + w)) (b := j + w + 16 * (κ * w)) free (by positivity)
    (show X.first ≤ (κ / T) • T • H by rwa [smul_smul, div_mul_cancel₀ _ pT.ne']) (fun _ p _ => rows x y p (by linarith))
    (fun _ _ _ p q _ => h.takes ⟨by linarith, by linarith⟩ p q (by linarith)) (bottom (Z, j) (Finset.mk_mem_product x y)) (t := 4 * (w * T)) (by positivity)
  rw [show 3 * (κ / T) * (4 * (w * T)) = 12 * (κ * w) by field_simp; ring] at ge
  refine ⟨b, ⟨by linarith, by linarith⟩, fun e p _ later => (reach (by linarith) e p later).imp fun _ => .imp_right fun all W sub => ?_⟩
  have last : (j + w + 16 * (κ * w) + η, j + w) ≤ (τ, τ) := Prod.mk_le_mk.2 ⟨by linarith, by linarith⟩
  filter_upwards [all W sub, h.bounded ⟨Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩, last⟩,
    h.gap (a := (j, j)) ⟨zj, zj⟩ (Prod.mk_le_mk.2 ⟨by linarith, by linarith⟩) last (Prod.mk_le_mk.2 ⟨by dsimp; linarith, by dsimp; linarith⟩) q,
    h.gap (a := (j + w + 16 * (κ * w), j + w)) (Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩) (by simp [pη.le]) last (by simp [pη.le]) pη] with i all size gap step
  refine all.trans (add_le_add ?_ le_rfl)
  grw [step, tiny, mul_comm _ μ, ← small]
  simp (disch := positivity) only [ENNReal.ofReal_mul (p := μ), ENNReal.ofReal_add (p := 1), ENNReal.ofReal_one, mul_assoc (ENNReal.ofReal μ), ← mul_add]
  gcongr _ * ?_
  rw [one_add_mul]; nth_grw 1 [Gauge.triangle _ _ (Z (j, j) i)]; grw [gap, size]; nth_grw 1 [le_abs_self (ω θ)]
  simp (disch := positivity) only [id, ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_ofNat]; exact le_of_eq (by ring)

omit large window zm pos z in
variable (c H T τ m ε ω) in
def Contacts.Sums.{u} (C : S.Contacts) (O : P → ℝ) (J : Finset ℝ) (𝓧 : Finset (P → ℝ)) (μ w : ℝ) (Q : C.State → Prop) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene c⦄ ⦃E⦄ (A : Finset _), Tendsto E l B.deep → (∀ Z ∈ A, IsFamily (𝓢 := 𝓢) H T τ m ω l E Z) → ∀ G : I → Finset B.cone,
    ∃ s : I → C.State, (∀ i, Q (s i)) ∧ ∀ Z ∈ A, ∀ j ∈ J, ∀ Y ∈ A, ∀ D ∈ 𝓧, Leads l H T τ Y D Z j → ∀ᶠ i in l, ∀ F ∈ G i, ∀ U, S.IsFull U → U ≤ ⨆ Z ∈ A, Z 0 i →
      S.times (B.secs (F + (T * (w / 2)) • (E i).1)) U ≤ Y (0, j + w) i →
        (𝓢 i).G ((𝓢 i).row (O + (T * j) • (H + (E i).1)) (Z 0 i) ⊔ (𝓢 i).row (O + T • D + F) U) ((𝓢 i).T.whole (s i).p.ker) ≤ .ofReal μ * ((𝓢 i).G (Z (j, j) i) ⊥ + .ofReal ε)

set_option maxHeartbeats 400000 in
theorem exists_sums.{u} {𝓧 : Finset (P → ℝ)} (cv : IsConvex H) (shapes : ∀ D ∈ 𝓧, IsConvex D) : ∃ w ∈ Ioo (0 : ℝ) 1, ∀ ⦃S : Pairing X⦄ ⦃C : S.Contacts⦄, S.IsFree → C.Freezes →
    C.ExchangesWithinBase B → C.EventuallyExchanges X.first 4⁻¹ → C.EventuallyExchanges majorant 1 → (∀ j ∈ J, C.EventuallyExchanges ((j + w) • H) w) → (∀ D ∈ 𝓧, C.EventuallyExchanges (D + w • H + (2 * w) • X.first) w) →
      ∃ t₀, C.Halves t₀ ∧ ∃ μ₀ > 0, ∀ ζ > 0, ∃ μ ≥ μ₀, ∃ ν > 0, ∀ (c : _ → _ → B.cone) (e : ℝ), ∀ᶠ T in atTop,
        Contacts.Sums.{u} c H T τ m ε ω C (e • H) J 𝓧 μ w fun s => s.Keeps (t₀ • X.first) (.ofReal μ) ν ∧ C.Slight ζ s.p.B := by
  have nonneg := large.nonneg
  obtain ⟨κ, k, big⟩ := ((eventually_gt_atTop 0).and (large.eventually_le X.isConvex_first)).exists
  refine (exists_ladder.{u} (B := B) large window zm (half_pos pos) z k big).imp fun w ⟨thin, h⟩ => ⟨thin, fun S C free freeze base crude all far more => ?_⟩
  obtain ⟨t₀, halves, μ₀, pμ, h⟩ := h free freeze crude all
  refine ⟨t₀, halves, μ₀, pμ, fun ζ pζ => ?_⟩
  obtain ⟨μ, least, ν, pν, h⟩ := h ζ pζ
  refine ⟨μ, least, ν, pν, fun c e => ?_⟩
  obtain ⟨E₀, base⟩ := Contacts.ExchangesWithinBase.forces_each.{0} (c := c) base free
  filter_upwards [h, eventually_gt_atTop 0, (tendsto_id.atTop_mul_const thin.1).eventually_ge_atTop (|e| + κ), J.eventually_all.2 far, 𝓧.eventually_all.2 more]
    with T h pT seed far more I l 𝓢 E A deep family G
  obtain ⟨s₀, spends, keeps, ladder⟩ := h A family
  choose! b range ladder using ladder
  let K := {a : (A × J) × A × 𝓧 // Leads l H T τ a.2.1.1 a.2.2 a.1.1.1 a.1.2}
  have each (a : K) := letI x := a.1.1.1.2; letI y := a.1.1.2.2
    a.2.gets (family _ x) (family _ a.1.2.1.2) free z (ladder _ x _ y) cv (shapes _ a.1.2.2.2) nonneg pT thin.1 k big (window _ y).1 (range _ x _ y) (far _ y) (more _ a.1.2.2.2)
      (.ofReal μ * .ofReal (ε / 2)) (by simpa [pos] using lt_of_lt_of_le pμ least)
  have := Fintype.ofFinite K
  obtain ⟨s₁, later, short⟩ := Contacts.forces_all (A := .univ) (fun a _ => each a) le_rfl
  let top (j : J) (i) : B.cone := ⟨_, B.cone.smul_mem (mul_nonneg pT.le (window j j.2).1) (E i).2⟩
  have wide (j : J) (D : 𝓧) (k) : IsConvex (|e| • H + T • cond k (j.1 • H) D.1) :=
    Divisors.add_mem (Divisors.smul_mem (abs_nonneg e) cv) (Divisors.smul_mem pT.le (k.rec (shapes D D.2) (Divisors.smul_mem (window j j.2).1 cv)))
  choose s last bound using fun i => Contacts.forces_all (A := (.univ : Finset (J × 𝓧 × G i)))
    (fun a _ => base (s := s₁) .univ (cond · (top a.1 i) a.2.2.1) (wide a.1 a.2.1) 1 one_pos) le_rfl
  refine ⟨s, fun i => ⟨(last i).2.2 (later.2.2 keeps), C.mono (sub_le_self _ (s i).pos.le) le_rfl ((last i).1.2 ζ (later.1.2 ζ spends))⟩, fun Z inA j inJ Y mem D shape leads => ?_⟩
  obtain ⟨⟨zj, room⟩, pw, small⟩ := And.intro (window j inJ) thin
  have pτ : 0 < τ := by linarith
  filter_upwards [short _ le_rfl ⟨((⟨Z, inA⟩, ⟨j, inJ⟩), ⟨Y, mem⟩, ⟨D, shape⟩), leads⟩ (Finset.mem_univ _), deep.eventually (B.eventually_le E₀ (mul_pos pT (half_pos pw))),
    deep.eventually (B.eventually_le E₀ (mul_pos pT pw)), eventually_all.2 fun k => A.eventually_all.2 fun Z m => ((family Z m).isDeep z ⟨le_rfl, pτ.le⟩ ⟨le_rfl, pτ⟩).finite free
      (Divisors.add_mem (wide ⟨j, inJ⟩ ⟨D, shape⟩ k) (convex_first X zero_le_one))] with i short half near fin F inG U whole sub feeds
  rw [← mul_add, add_assoc, ← ENNReal.ofReal_add (half_pos pos).le (half_pos pos).le, add_halves] at short
  have margin (D) : |e| • H + T • D + (1 : ℝ) • X.first ≤ T • (D + w • H) := by
    grw [one_smul, big, smul_add, smul_smul, ← show |e| + κ ≤ T * w from seed]; exact le_of_eq (by module)
  have y : ((0, j + w) : ℝ × ℝ) ∈ Icc 0 (τ, τ) := ⟨⟨le_rfl, add_nonneg zj pw.le⟩, pτ.le, show j + w ≤ τ by linarith⟩
  have liftingCondition : S.times (B.secs (top ⟨j, inJ⟩ i + E₀)) (Z 0 i) ≤ Z (0, j + w) i := le_trans (biSup_mono (B.sections_subset_of_le (by rw [mul_add, add_smul]; exact add_le_add le_rfl near)))
    (((family Z inA).base (e := j + w) i ⟨le_rfl, pτ.le⟩ le_rfl y.1.2 (by linarith)).trans_eq (by rw [zero_add]))
  replace bound := bound i _ le_rfl (⟨j, inJ⟩, ⟨D, shape⟩, ⟨F, inG⟩) (Finset.mem_univ _) (𝓢 i) (Z := (cond · (Z 0 i) U)) (Z' := (cond · Z Y (0, j + w) i)) <| Bool.forall_bool.2
    ⟨fun _ => ⟨(family Y mem).full i y, whole, le_trans (biSup_mono (B.sections_subset_of_le (add_le_add le_rfl half))) feeds, (𝓢 i).finite_sup (A := A) (Z := fun Z => Z 0 i) (fin false) sub⟩,
      fun _ => ⟨(family Z inA).full i y, (family Z inA).full i ⟨le_rfl, pτ.le, pτ.le⟩, liftingCondition, fin true Z inA⟩⟩
  simp only [Finset.mem_univ, iSup_pos, iSup_bool_eq, cond] at bound
  have le := smul_le_smul_of_nonneg_right (le_abs_self e) nonneg
  refine (Gauge.mono_left _ (le_sup_of_le_right ?_)).trans (bound.trans ((Gauge.mono_left _ ?_).trans short)) <;>
    refine sup_le_sup ((𝓢 i).T.prod_mono (lat_mono ?_) le_rfl) ((𝓢 i).T.prod_mono (lat_mono ?_) le_rfl)
  exacts [(add_le_add le le_rfl).trans_eq (by simp only [top]; module), by gcongr ?_ + _ + _, (margin _).trans_eq (by module), margin D]

end FormsAsCovers.Summit.Diagonal.Pairing
