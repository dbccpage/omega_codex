import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeScales

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding Native Model.Over
open LatticeTranslates (spanned_mono spanned_keeps)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {H U E : P → ℝ} {l : Filter I} {𝔅 : (P → ℝ) → Set X.self.Fn} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {τ e : ℝ} {m : ℝ≥0}

theorem IsBased.mem {s} (h : IsBased 𝔅 E e s) (exact : ∀ D, 𝔅 D ⊆ X.self.secs D) (cv : IsConvex E) (pos : 0 ≤ e) : wild X s ∈ X.self.wideSec (e • E) := by
  obtain ⟨σ, β, mem, ⟨u, unit⟩, eq⟩ := h
  have near {z : ℕ × ℕ × ℕ → X.self.Fn} {e : ℝ} (p : 0 ≤ e) (k : ∀ θ > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, z q ∈ 𝔅 ((e + θ) • E)) : Tendsto z tripleUltrafilter (X.self.nearby (e • E)) := fun V v => by
    obtain ⟨θ, v, pθ⟩ := ((eventually_mem_nearby (Divisors.smul_mem p cv) cv v).and eventually_mem_nhdsWithin).exists
    rw [mem_map]
    filter_upwards [k θ pθ] with q o
    obtain ⟨x, m, e⟩ := exact _ o
    exact Set.mem_of_eq_of_mem (s := V) e.symm (nearby_sec (l := pure x) (s := id) m (by rwa [add_smul]))
  obtain ⟨x, inv⟩ := mk₃_surjective u⁻¹.1
  rw [← u.mul_inv_cancel_right (wild X s), unit, eq, ← add_zero (e • E)]
  exact mul_mem_wideSec ((mem_wideSec (Divisors.smul_mem pos cv)).2 ⟨β, rfl, near pos fun θ p => (mem θ p).mono fun _ => And.right⟩) ((mem_wideSec convex_zero).2 ⟨x, inv,
    nearby_inv (zero_smul ℝ E ▸ near (z := σ) le_rfl fun θ p => (zero_add θ).symm ▸ (mem θ p).mono fun _ => And.left)
      ((mk₃_eq_iff (a := σ * x) (b := 1)).1 (by rw [RingHom.map_mul, RingHom.map_one, ← unit, inv, u.mul_inv]))⟩)

variable [NeZero d]

theorem Base.Spans.rows (spans : B.Spans 𝔅 wide) (S : Scales κ B H l) (large : IsLarge H) {A : I → Native X} {L : ∀ i, (A i).Limit} {W : ∀ i, ℝ × ℝ → (L i).host.Sub}
    (k : ∀ i, (L i).Wide H (S.E i) (W i)) (bound : ∀ᶠ i in l, 𝔤 (W i (τ + 1, τ + 1)) ⊥ ≤ .ofReal m)
    (gap : ∀ a ∈ Set.Icc 0 (τ, τ), ∀ θ > (0 : ℝ), 2 * d * θ ≤ 1 → ∀ᶠ i in l, 𝔤 (W i (a + (θ, θ))) (W i a) ≤ .ofReal (2 * d * m * θ)) :
    (S.limit L).Rows wide τ m (2 * d * m * ·) fun a i => W i a := by
  have mono (i) := (k i).mono large.nonneg (S.up i)
  have size {a} (o : a ≤ (τ, τ)) := bound.mono fun i => (Gauge.mono_left 𝔤 (mono i (o.trans (by simp)))).trans
  refine ⟨fun i _ => (k i).full _, fun o => size o.2, fun {a b θ} x y z w p => ?_, fun i _ _ _ _ s o => ?_, fun {a b e} n _ _ p _ => ?_, fun {a b e} y x z lt ε p => ?_⟩
  · obtain small | big := le_total (2 * d * θ) 1
    · exact (gap a ⟨x, y.trans z⟩ θ p small).mono fun i => (Gauge.mono_left _ (mono i w)).trans
    exact (size z).mono fun _ o => ((Gauge.anti_right _ bot_le).trans o).trans (ENNReal.ofReal_le_ofReal (by nlinarith only [big, m.coe_nonneg]))
  · rw [(L i).y_raise]; exact k i (by simpa using mem_sections_iff_termwise.1 (B.le _ o))
  · filter_upwards [S.deep.eventually (spans.wide n e p)] with i h s o using k i (by simpa using (h s o).mem (fun _ => spans.exact) (B.convex (S.E i).2) p.le)
  have half := ENNReal.half_pos p.ne'
  obtain ⟨θ, q, tiny, small, one⟩ := ((((ENNReal.continuous_ofReal.comp (continuous_const_mul (2 * d * m : ℝ))).tendsto' 0 0 (by simp)).eventually_le_const half).and
    ((((continuous_const_mul (2 * d : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const one_pos).and (eventually_le_nhds one_pos))).exists_gt
  obtain ⟨η, takes, pos⟩ := (((spans.loose large S.eq S.deep S.up k bound).takes (a := (a, b)) ⟨x, y.1⟩ (sub_nonneg.2 z) q ⟨by dsimp; linarith, by dsimp; linarith [y.2]⟩ _ half).and
    eventually_mem_nhdsWithin).exists
  refine ⟨η, pos, fun s slow => ((takes s slow).and (gap (e, b) ⟨⟨x.trans z, y.1⟩, lt.le, y.2⟩ θ q small)).mono fun i ⟨u, v⟩ => ?_⟩
  rw [Prod.mk_add_mk, ← add_assoc, add_sub_cancel] at u
  exact (Gauge.triangle ..).trans ((add_le_add u (v.trans tiny)).trans (ENNReal.add_halves ε).le)

variable (X) in
theorem exists_hull_le (t : ℝ) : ∃ C : ℝ≥0, ∀ {A : Native X} (L : A.Limit) (V) {D D'}, IsConvex D → 0 ≤ D → D' ≤ t • D → 𝔤 (L.hull V D') ⊥ ≤ C * 𝔤 (L.hull V D) ⊥ := by
  have pos : (0 : ℝ) < 2 * d := by have := NeZero.pos d; positivity
  obtain ⟨n, lt⟩ := pow_unbounded_of_one_lt t (lt_add_of_pos_right 1 (inv_pos.2 pos))
  refine ⟨2 ^ n, fun L V D D' cv up le => (Gauge.mono_left _ (spanned_mono (le.trans (smul_le_smul_of_nonneg_right lt.le up)))).trans ?_⟩
  clear lt
  induction n with
  | zero => simp
  | succ n i =>
    have k := L.hull_growth (U := V) (h := ⟨_, Divisors.smul_mem (c := (1 + (2 * d : ℝ)⁻¹) ^ n) (by positivity) cv⟩) (a := (convex P).polar _) (inv_pos.2 pos) mul_inv_le_one
      (by rw [sub_self]; exact convex_zero)
    rw [mul_inv_cancel₀ pos.ne', one_add_one_eq_two, ENNReal.ofReal_ofNat] at k
    rw [pow_succ', mul_smul, add_smul, one_smul]
    exact k.trans ((mul_le_mul_right i _).trans_eq (by push_cast; ring))

def Native.Limit.lattice {A : Native X} (L : A.Limit) (g : κ → P → ℝ) (O : P → ℝ) (Γ Z : A.Sub) (D : P → ℝ) : L.host.Sub :=
  ⨆ j : Option κ, L.hull (j.elim Z fun _ => Γ) (D - j.elim 0 g + O)

theorem Native.Limit.lattice_keeps {A : Native X} (L : A.Limit) {g : κ → _} {O Γ Z D D' s} (mem : s ∈ X.self.wideSec (D' - D)) :
    L.lattice g O Γ Z D ≤ (L.lattice g O Γ Z D').comap (L.w s) :=
  iSup_le fun j v o => Submodule.mem_iSup_of_mem j (spanned_keeps (by rwa [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]) o)

variable (X κ τ m) in
theorem exists_rows_lattice [Fintype κ] (cv : IsConvex H) (large : IsLarge H) (R : ℝ) : ∃ M : ℝ≥0, ∀ {I : Type} {B : Base X} {l : Filter I} {𝔅 wide U} (S : Scales κ B H l) {N}, B.Spans 𝔅 wide →
    S.IsSmall N → IsConvex U → U ∈ Set.Icc ((2 * d : ℝ) • H) (R • H) → ∀ {A : I → Native X} (L : ∀ i, (A i).Limit) {Γ Z : ∀ i, (A i).Sub} {F : I → P → ℝ},
      (∀ᶠ i in l, IsConvex (F i) ∧ F i ∈ Set.Icc 0 (R • (S.E i).1) ∧ ∀ V ∈ [Γ i, Z i], 𝔤 ((L i).hull V (S.h i)) ⊥ ≤ m) → (S.limit L).Rows wide τ M (2 * d * M * ·)
        fun a i => (L i).lattice (S.g i · |>.1) (U + (2 * d : ℝ) • (S.E i).1) (Γ i) (Z i) (F i + (a.1 • H + a.2 • (S.E i).1)) := by
  obtain ⟨C, grows⟩ := exists_hull_le X (τ + 1 + R + 2 * d)
  refine ⟨Fintype.card (Option κ) * (C * m), fun {I B l 𝔅 wide U} S N spans little convex mem A L Γ Z F good => ?_⟩
  have one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  let D (i) (j : Option κ) (a : ℝ × ℝ) := F i + (a.1 • H + a.2 • (S.E i).1) - j.elim 0 (S.g i · |>.1) + (U + (2 * d : ℝ) • (S.E i).1)
  have key : ∀ᶠ i in l, ∀ j a, (0 ≤ a → IsConvex (D i j a) ∧ (S.h i).1 ≤ D i j a) ∧ (a ≤ (τ + 1, τ + 1) → 𝔤 ((L i).hull (j.elim (Z i) fun _ => Γ i) (D i j a)) ⊥ ≤ ↑(C * m)) := by
    filter_upwards [little, good] with i little ⟨nef, ⟨low, high⟩, size⟩ j a
    obtain ⟨x, y, z⟩ : IsConvex ((S.E i).1 - j.elim 0 (S.g i · |>.1)) ∧ 0 ≤ j.elim 0 (S.g i · |>.1) ∧ j.elim 0 (S.g i · |>.1) ≤ (S.E i).1 :=
      j.rec ⟨(sub_zero (S.E i).1).symm ▸ by simpa using B.convex (S.E i).2, le_rfl, S.up i⟩ fun j => ⟨B.convex (little j).2.2.1, (little j).1, (little j).2.1⟩
    refine ⟨fun o => ⟨?_, fun p => ?_⟩, fun o => (grows (L i) _ (S.h i).2 (S.eq i ▸ add_nonneg large.nonneg (S.up i)) fun p => ?_).trans
      (mul_le_mul_right (size _ (by cases j <;> simp)) _)⟩
    · exact (congrArg IsConvex (by dsimp only [D]; module)).mp (Divisors.add_mem (Divisors.add_mem (Divisors.add_mem nef convex) x) (Divisors.add_mem (Divisors.smul_mem o.1 cv)
        (Divisors.smul_mem (c := a.2 + (2 * d - 1)) (add_nonneg o.2 (by linarith)) (B.convex (S.E i).2))))
    all_goals
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, o₁, o₂⟩ := And.intro (low p) <| And.intro (high p) <| And.intro (y p) <| And.intro (z p) <| And.intro (mem.1 p) <|
        And.intro (mem.2 p) <| And.intro (large.nonneg p) <| And.intro (S.up i p) (Prod.le_def.1 o)
      simp only [D, congrFun (S.eq i) p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ o₁ o₂ ⊢
      linarith only [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, mul_le_mul_of_nonneg_right o₁ a₇, mul_le_mul_of_nonneg_right o₂ a₈, mul_le_mul_of_nonneg_right one a₇, mul_le_mul_of_nonneg_right one a₈]
  refine spans.rows S large (W := fun i a => (L i).lattice (S.g i · |>.1) (U + (2 * d : ℝ) • (S.E i).1) (Γ i) (Z i) (F i + (a.1 • H + a.2 • (S.E i).1)))
    (fun i a b s o => (L i).lattice_keeps (wideSec_mono (le_of_eq (by module)) o)) (key.mono fun i k => ?_) fun a o θ p small => key.mono fun i k => ?_
  · rw [ENNReal.ofReal_coe_nnreal]; exact (Gauge.iSup_le_sum ..).trans ((Finset.sum_le_sum fun j _ => (k j _).2 le_rfl).trans (by simp))
  refine (Gauge.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal (2 * d * θ * ↑(C * m))) fun j _ => (Gauge.anti_right _ (le_iSup _ j)).trans ?_).trans
    (by rw [← ENNReal.ofReal_nsmul]; exact le_of_eq (congrArg _ (by rw [Finset.card_univ]; push_cast; ring))))
  obtain ⟨nef, above⟩ := (k j a).1 o.1
  have eq : D i j (a + (θ, θ)) = D i j a + θ • (S.h i).1 := by rw [congrArg (θ • ·) (S.eq i)]; dsimp [D]; module
  exact (L i).hull_gap (h := ⟨_, nef⟩) (a := (Summit.convex P).polar _) (D := D i j (a + (θ, θ))) p small (by rw [sub_self]; exact convex_zero)
    (eq ▸ le_add_of_nonneg_right (smul_nonneg p.le (S.eq i ▸ add_nonneg large.nonneg (S.up i)))) ((k j a).2 (o.2.trans (by simp)))
    (Gauge.mono_left _ (spanned_mono (eq.trans_le (add_le_add le_rfl (smul_le_smul_of_nonneg_left above p.le)))))

end FormsAsCovers.Summit.Diagonal
