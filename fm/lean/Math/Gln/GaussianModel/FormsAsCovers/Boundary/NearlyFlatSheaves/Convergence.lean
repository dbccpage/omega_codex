import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.FarTestNaturality

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit Filter Topology Real
open scoped NNReal
section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}

section
variable {R : Type} [Ring R] [BigLength R] {E : 𝔸.Mod R} {s : Scale r} {σ : Stability (𝔸.Mod R)} {w : ℕ}

def Banded (w : ℕ) (E : 𝔸.Mod R) : Prop := ∀ c, Lines.BoxCohomologyVanishesAbove c w ((𝔸.U R).obj E.obj) ∧ Lines.BoxCohomologyVanishesBelow c (-w) ((𝔸.U R).obj E.obj)

theorem banded (st : Standard s σ) (b : σ.Between (-(w * π)) (w * π) E) : Banded (w + r) E := fun c => by
  have u := st.turns_U.between b
  have := s.le; have := two_le_pi
  have arg z : r * -π ≤ r * Complex.arg z := by gcongr; exact (Complex.neg_pi_lt_arg z).le
  exact ⟨Lines.boxCohomologyVanishesAbove_of_below u.below (by grw [← arg]; push_cast; linarith), Lines.boxCohomologyVanishesBelow_of_above u.above (by grw [Complex.arg_le_pi]; push_cast; linarith)⟩

theorem Banded.between (h : Banded w E) (st : Standard s σ) : σ.Between (-((w + 1) * π)) ((w + 1) * π) E := by
  have := s.le; have := two_le_pi
  have u := st.upper_of_U (s.upper_of_box (h s.far).2 le_rfl)
  exact ⟨(σ.above_iff.2 fun A b => FinPart.perp_iff.2 (u A b)).mono (by push_cast; linarith),
    (st.below_of_U (s.below_of_box (E := (FinPart.map (𝔸.U R)).obj E) (h s.b₀).1 le_rfl)).mono (by push_cast; linarith)⟩

end

variable (𝔸) in
theorem exists_degrees (w : ℕ) (a : G) : ∃ n : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {E : 𝔸.Mod R}, Banded w E → ∀ j : ℤ, n < |j| → E.obj.hl a j = 0 := by
  obtain ⟨C, h⟩ := 𝔸.exists_cohomologyLength_le_sum a
  refine ⟨C + w, fun {R _ _ E} b j l => nonpos_iff_eq_zero.1 ((h R _ j).trans (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ =>
    Finset.sum_eq_zero fun k m => nonpos_iff_eq_zero.1 ?_)).le)⟩
  refine le_trans (by simp) ((cohomologyLength_le_up ((𝔸.toSpace.push R).obj E.obj) n (j + k)).trans (le_of_eq ?_))
  obtain c | c : w < j + k ∨ j + k < -w := by grind
  exacts [(b n).1 _ (by simp [Lines.box]) _ c, (b n).2 _ (by simp [Lines.box]) _ c]

variable (t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ) (Y : Form 𝒜)

def Converges : Prop := ∀ {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}
  {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S} {b : ℝ} {w m : ℕ}, Tends (fun i => (E i).obj) N → (∀ i, c i * ‖E i‖ ≤ b) → (∀ i, Banded w (E i)) →
  (∀ i, Kills (Y ^ m) (𝟙 (E i).obj)) → ∀ᶠ L in big R U c, Nil Y (N L) ∧ ∃ f, Tendsto (fun i => c i * t _ (E i)) U (𝓝 (t _ ⟨N L, f⟩))

variable {t Y} in
theorem converges [Module ℝ G] (A : Ample 𝔸) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) (h : IsPiecewise t Y) : Converges t Y := by
  classical
  intro I R _ _ _ U c E N b w m tends le band kill
  have add := h.1
  obtain ⟨k, y, dvd, deg⟩ : ∃ (k : ℕ) (y : ℕ → Form 𝒜), Y ^ m ∣ ∏ i ∈ .range k, y i ∧ ∀ i, IsDegree t Y (y i) := have ⟨k, y, dvd, deg⟩ := h.2
    ⟨k, (y · ^ m), Finset.prod_pow _ m y ▸ pow_dvd_pow_of_dvd dvd m, fun j => (deg j).imp fun _ e R _ _ _ E n => e R E (nil_of_pow n)⟩
  have := fineAxes A reg
  let d i := ∑ j ∈ .range i, (y j).g
  obtain ⟨v, ex⟩ := eventually_standard 𝔸 (insert (Y ^ m).g (.image₂ (fun i j => d j - d i) (.Iic k) (.Iic k)))
  obtain ⟨s, ε, large⟩ : ∃ s : Scale r, s.ε = 1 / 10 ∧ v ≤ s.v := ⟨⟨1 / 10, by simp, le_rfl, 0, v⟩, rfl, le_rfl⟩
  choose σ st turn using fun i => ex s large (R i)
  have := two_le_pi; have := s.one_le_C
  have sl i a (p : a ≤ k) b (q : b ≤ k) : Slight (σ i) 1 (d b - d a) := fun _ _ _ u =>
    ((turn i _ (Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem (Finset.mem_Iic.2 p) (Finset.mem_Iic.2 q)))).above u).mono
  have resp i : Respects (σ i) 1 ∅ := ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, nofun⟩
  let Q (θ φ : ℝ) := ∀ {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S}, Tends (fun i => (E i).obj) N → (∀ i, c i * (σ i).mass (E i) ≤ s.C * b) →
    (∀ i, (σ i).Between θ φ (E i)) → (∀ i, Kills (Y ^ m) (𝟙 (E i).obj)) → ∀ᶠ L in big R U c, Nil Y (N L) ∧ ∃ f, Tendsto (fun i => c i * t _ (E i)) U (𝓝 (t _ ⟨N L, f⟩))
  have thin (θ) : Q θ (θ + π / 8) := fun {E N} tends le x kill => by
    refine (Tends.test (E := E) add (b := s.C * (2 * (s.C * b))) (.of_forall fun i X q => ?_) (fun a => ?_) deg tends fun i =>
      filtered (σ := σ i) (θ := θ - π / 8) (d := d) (k := k) (by simp [d, Finset.sum_range_succ]) (sl i) ⟨(x i).1.mono, (x i).2.mono⟩
        (fun j l => sl i 0 k.zero_le j l (avoids_one _) (x i).1) ((kill i).of_dvd dvd) (((σ i).proj_le _ _).trans ((σ i).norm_Z_le _))).mono fun _ => And.right
    · grw [(st i).norm_le X, q.2, ← le i]; exact le_of_eq (by ring)
    · obtain ⟨w, l⟩ := exists_nat_ge ((|θ| + π) / π)
      rw [div_le_iff₀ pi_pos] at l
      have := le_abs_self θ; have := neg_abs_le θ
      exact (exists_degrees 𝔸 (w + r) a).imp fun n h i X q => h (banded (st i) ⟨q.1.above.mono, q.1.below.mono⟩)
  have wide (j : ℕ) : ∀ θ, Q θ (θ + π / 8 + j * (π / 8)) := by
    induction j with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using thin
    | succ j ih =>
      intro θ E N tends le x kill
      have cut i := (σ i).cuts (θ + π / 8) (E i)
      have k i := (resp i).kills (cut i) (fun _ _ _ u => ((turn i _ (Finset.mem_insert_self ..)).above u).mono) (avoids_one _) (kill i)
      obtain ⟨_, _, u, v, e⟩ := tends.ext fun i => FinPart.isExt_iff.1 (cut i).1
      filter_upwards [e, thin θ u (fun i => by grw [← le i, (σ i).mass_cuts (cut i)]; gcongr; simp) (fun i => ⟨(x i).1.lo _, (cut i).2⟩) (k · |>.1),
        ih (θ + π / 8) v (fun i => by grw [← le i, (σ i).mass_cuts (cut i)]; gcongr; simp)
          (fun i => ⟨(cut i).3, ((x i).2.hi _).mono (by push_cast; linarith)⟩) (k · |>.2)] with L e ⟨a, f, x⟩ ⟨b, g, y⟩
      refine ⟨.ext e a b, e.fin₂ f g, ?_⟩
      rw [@add _ _ _ _ ⟨_, f⟩ ⟨_, e.fin₂ f g⟩ ⟨_, g⟩ (FinPart.isExt_iff.2 e) a b]
      exact (x.add y).congr fun i => by rw [add _ (cut i).1 (nil_of_pow (nil_of_kills (k i).1)) (nil_of_pow (nil_of_kills (k i).2)), mul_add]
  exact wide (16 * (w + 1)) _ tends (fun i => by grw [(st i).mass_le, ← le i, mul_left_comm])
    (fun i => ⟨((band i).between (st i)).1, ((band i).between (st i)).2.mono (by push_cast; linarith)⟩) kill

end

open Cox Space Sheaves
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {D H : P → ℝ} {c : ℝ}

variable (Y D) in
def IsSteady (τ : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) : Prop := ∃ s ∈ Y.rich, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B]
  [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [NeZero r] [Module ℝ G] (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀),
    (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], K.sheaves reg R ∈ s) → ∀ g, K.ord g = D → Converges (K.toTest reg D τ).t (K.form g)

theorem isSteady_patch (p : Patch Y k Λ) {w} (h : p.Admits w D c) : IsSteady Y D fun T => p.test T w D := by
  obtain ⟨n, l⟩ := exists_nat_ge c
  let F x := (2 * n + 2 : ℝ) • ((D ⊓ p.part D n x) ⊔ 0)
  have pos x : 0 ≤ F x := smul_nonneg (by positivity) le_sup_right
  have div x : F x ∈ Y.Div := Y.Div.smul_mem _ (sup_div (inf_div h.div (p.part_div h.div n x)) (zero_mem _))
  refine ⟨_, (p.isFar h).and ((eventually_all.2 fun x => eventually_div (div x)).and (p.vanishes (w := w) h.div (p.part_div h.div n none) h.pos.le fun v _ q z => by
    have := h.le v q z; change D v - n * p.e v ≤ _; nlinarith)), @fun G _ _ _ _ _ _ _ _ _ r 𝔸 _ _ K n₀ reg rich g eg => ?_⟩
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := exists_values
  choose d ed using fun x => K.mem_div.1 ((rich R₀).2.1 x)
  subst eg
  have test (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (Q : _) := K.isTest_chi reg (R := R) Q
  have far (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] := (rich R).1 _ _ (test R _)
  obtain ⟨u, onto⟩ := exists_surjective_nat (Option (Fin k × Fin k))
  choose v uv using onto
  obtain ⟨m, lm⟩ := Finite.exists_le v
  suffices IsPiecewise (K.toTest reg (K.ord g) fun T => p.test T w (K.ord g)).t (K.form g) by
    intro I R _ _ _; exact converges K.toAmple reg this
  refine ⟨fun R _ _ _ _ _ _ t a b => ?_, m + 1, fun i => K.form (d (u i)), ?_, fun i => ?_⟩
  · have e {M} := (K.liesOn_ord (R := R) (C := 0) (M := M) h.nonneg).2
    exact (far R).1 (ext_ob_iff_isExt.2 t) (e a) (e (.ext (FinPart.isExt_iff.1 t) a b)) (e b)
  · have o j : 0 ≤ K.ord (∑ i ∈ .range j, d (u i)) := by simpa only [map_sum, ed] using Finset.sum_nonneg fun i _ => pos (u i)
    have e j : ∏ i ∈ .range j, K.form (d (u i)) = K.form (∑ i ∈ .range j, d (u i)) := by
      induction j with
      | zero => exact K.form_zero.symm
      | succ j ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, K.form_add (o j) (ed _ ▸ pos _), ih]
    refine ⟨_, (e _).trans (K.form_sub h.nonneg fun q => ?_).symm⟩
    obtain z | z := le_or_gt (K.ord g q) 0
    · exact z.trans (o _ q)
    obtain ⟨x, a⟩ := p.exists_part _ n q z
    simp only [map_sum, ed]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => pos (u i)) (Finset.mem_range_succ_iff.2 (lm x)) q)
    rw [uv]; change _ ≤ (2 * n + 2) * max (min (K.ord g q) _) 0
    grw [← le_max_left, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (by nlinarith [n.cast_nonneg (α := ℝ)]) a
  dsimp only
  generalize u i = x
  have on (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {E : 𝔸.Mod R} (z : Nil (K.form (d x)) E.obj) :
      (K.sheaves reg R).LiesOn (K.ord g) (ob E) ∧ (K.sheaves reg R).LiesOn (p.part (K.ord g) n x) (ob E) := by
    have : (K.sheaves reg R).LiesOn (F x) (ob E) := ed x ▸ (K.liesOn_ord (ed x ▸ pos x)).2 z
    replace := Objects.LiesOn.of_smul this
    rw [liesOn_sup_zero] at this
    exact ⟨this.mono (by simp), this.mono (by simp)⟩
  obtain _ | x := x
  · exact ⟨0, fun R _ _ _ E z => ⟨(K.liesOn_ord h.nonneg).1 (on R z).1, (rich R).2.2 _ _ _ (test R _) (far R) _ (on R z).1 (on R z).2⟩⟩
  · exact (K.exists_degree reg (p.form w x.1 x.2)).imp fun f e R _ _ _ E z =>
      ⟨(K.liesOn_ord h.nonneg).1 (on R z).1, ((far R).cycle (on R z).1 (on R z).2).trans (e R E)⟩

theorem IsSteady.tsum {τ : ℕ → ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ} (h : ∀ l, IsSteady Y D (τ l)) (pos : 0 ≤ D) (cv : H ∈ Y.Convex) {a : ℕ → ℝ → ℕ → ℝ}
    (sum : ∀ C x, Summable (a C x)) (le : ∀ᶠ T in Y.rich, ∀ (x : ℝ) χ l, 1 ≤ x → x • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn D) 1 χ →
      T.IsTest (T.LiesOn D) (a T.C x l) (τ l T χ)) : IsSteady Y D fun T χ M => ∑' l, τ l T χ M := by
  choose s mem h using h
  refine ⟨_, le.and ((eventually_absorbs cv).and (eventually_countable_forall.2 mem)), @fun G _ _ _ _ _ _ _ _ _ r 𝔸 _ _ K n₀ reg rich g eg => ?_⟩
  intro I R _ _ _ U c E N b w _ tends size band kill
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := exists_values
  obtain ⟨x, o, nef⟩ := (rich R₀).2.1
  choose κ lim using fun j => eventually_atTop.1 (eventually_comap.1 (h j K reg (fun R _ _ _ => (rich R).2.2 j) g eg tends size band kill))
  obtain ⟨m, up⟩ := Cardinal.bddAbove_of_small (s := .range κ)
  filter_upwards [(eventually_ge_atTop m).comap Lim.κ] with L l
  replace lim (j) := lim j _ ((up ⟨j, rfl⟩).trans l) L rfl
  refine ⟨(lim 0).1, (lim 0).2.fst, (tendsto_tsum_of_dominated_convergence ((sum (const r n₀) x).mul_right b) (fun j => (lim j).2.snd)
    (.of_forall fun i j => ?_)).congr fun _ => tsum_mul_left⟩
  have t := (rich (R i)).1 x _ j o nef (K.isTest_chi reg _)
  subst eg
  have k : |(K.toTest reg (K.ord g) (τ j)).t _ (E i)| ≤ a (const r n₀) x j * (ob (E i)).mass := t.le ((K.liesOn_ord pos).2 (nil_of_pow (nil_of_kills (kill i))))
  grw [norm_mul, NNReal.norm_eq, norm_eq_abs, k, mul_left_comm, mass_isoClass]
  exact mul_le_mul_of_nonneg_left (size i) t.2

theorem isSteady_net {A : Atlas Y k Λ ι L} (N : A.Net) {m S f} (h : N.Bounded H m) (b : A.Admits S D c) (cv : Y.ConvexOn {p | 0 < D p} (-D))
    (r : N.Rapid S f) : IsSteady Y D fun T => N.test T f D := by
  choose n price using price_exists_degreeNormBound_eq_pow
  choose K pos dec using fun C => r.decays (m * (n C * k) + 2)
  have sum : Summable fun l : ℕ => ((l + 1 : ℝ) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine .tsum (fun l => isSteady_patch (A.patch (N.chart l)) (b.patch (N.part_smooth l r.1) (N.part_core l f) fun _ h => r.2 (right_ne_zero_of_mul h)))
    b.nonneg h.convex (fun C x => sum.mul_right (k * (2 * x) ^ (n C * k) * K C)) ?_
  let s C (l : ℕ) := K C / (l + 1) ^ (m * (n C * k) + 2)
  have p C l : 0 < s C l := div_pos (pos C) (by positivity)
  filter_upwards [N.isFar b r.1 r.2, eventually_countable_forall.2 fun C => eventually_countable_forall.2 fun l : ℕ =>
    (A.patch (N.chart l)).isTest (h l) b.div b.nonneg cv (w := s C l • ((s C l)⁻¹ • A.weight (N.chart l) (N.part l * f)).clip) (p C l)
      fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (p C l)]] with T far le x χ l o nef t
  refine (le T.C l ((l + 1) ^ m * x) 1 χ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) o)
    (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef) (t.mono fun _ m => m.mono (by simp))
    ((far l 1 χ t).congr fun v q => (Weight.mul_clip_inv_smul_of_abs_le (p ..) ?_).symm)).of_le ?_
  · rw [Atlas.weight_eq (N.part_smooth l r.1) q, Pi.mul_apply]
    by_cases z : N.part l (A.point (N.chart l) v) = 0
    · rw [z, zero_mul, abs_zero]; exact (p ..).le
    · grw [abs_mul, N.abs_part, one_mul]; exact dec _ l _ fun j h e => z (N.part_eq_zero h e)
  · rw [price _ T rfl]
    apply le_of_eq
    simp only [s, pow_add (l + 1 : ℝ) (_ * _) 2, mul_pow, ← pow_mul, mul_assoc]
    field_simp

end FormsAsCovers.Boundary.Flat
