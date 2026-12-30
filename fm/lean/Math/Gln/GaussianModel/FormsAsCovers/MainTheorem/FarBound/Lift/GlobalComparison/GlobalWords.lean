import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.RectangularBoxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.SubquotientBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Cone
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open Boxes (Surface Cross Sheet onSheets)
open scoped ENNReal NNReal Pointwise

variable {K F P I E T Arr : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Algebra ℚ F] {S : Surface K F P} {D₀ D₁ : S.Excess} {f : P → ℝ} {r M : ℕ} {X : Cross S f}
  {Λ : Degrees K F} {A A' 𝔠 : Subring F} {ε δ : ℝ} {Q : Set Site} (b : Blocks Q) (part : Fin 3 → Option T) (J : Type)

variable (Λ A A' 𝔠) in
def Extends (v : ℕ) : Prop := ∃ (B : Subring F) (Λ' : Degrees K F) (S : _), Λ'.IsRing S B ∧ (∀ a : K, ev (emb K F a) ∈ B) ∧ B ≤ A' ∧
  A' ≤ B ⊔ .closure (𝔠 ∩ Submonoid.center F) ∧ (B : Set F) ⊆ AddSubgroup.closure ((A : Set F) * (Λ.sec v ∩ Submonoid.center F))

theorem extends_ring {V 𝔽 : Type} [Fintype V] [OpField 𝔽] {Λ' : Degrees K F} {sec : V → V → AddSubgroup 𝔽} {G : Λ'.Frame sec} {ht k v} {W : Wide.Widths F}
    (lies : ∀ v, Lies G.S (G.act v v 1)) (bounded : W.Bounded Λ') (top : ∀ v, ht v ≤ k) (narrow : W.of k ⊆ Λ.sec v) (le : Wide.ring G ht W ≤ A')
    (ge : A' ≤ Wide.ring G ht W ⊔ .closure (𝔠 ∩ Submonoid.center F)) : Extends Λ G.ring A' 𝔠 v :=
  ⟨_, _, _, Wide.isRing lies bounded, Wide.const_mem lies, le, ge,
    (Wide.ring_subset top).trans (AddSubgroup.closure_mono (Set.mul_subset_mul_left fun _ m => ⟨narrow m, W.central m⟩))⟩

theorem Extends.isWide {v c n w} {s : Finset ℕ} (h : Extends Λ A A' 𝔠 v) (t : ∀ s : Finset ℕ, Λ.IsTame (Wide.rings b A' s)) (n0 : 0 < n) (spans : Lat.Spans Λ (Wide.rings b A s) (n : ℕ)⁻¹ c)
    (lt : c + s.card * v < w) : IsWide Λ (Wide.rings b A' s) 𝔠 w n := by
  obtain ⟨B, _, _, ring, const, le, ge, sub⟩ := h
  have mono {i j} (l : i ≤ j) : Λ.sec i ⊆ Λ.sec j := fun x m => by simpa [l] using Λ.mul m (Λ.const (j - i) 1)
  refine ⟨Wide.rings b B s, fun V N _ _ φ Z => ⟨fun k => Wide.word_eq (Wide.rings_mono b le _) (Wide.rings_le_sup b ge Set.inter_subset_right _)
    fun x m => ⟨Submonoid.mem_center_iff.1 m.2, fun _ i => k (mem_times m.1 i)⟩, fun full fin => ?_⟩⟩
  obtain ⟨_, apart, each⟩ := Wide.exists_sites b ring const
  have pow (i) : (Λ.sec v ∩ Submonoid.center F) ^ i ⊆ Λ.sec (i * v) := by
    induction i with
    | zero => exact Set.singleton_subset_iff.2 (by simpa using Λ.const _ 1)
    | succ i ih => rw [pow_succ, Nat.succ_mul]; exact Set.mul_subset_iff.2 fun _ a _ b => Λ.mul (ih a) b.1
  have key := Wide.word_rings_le (G := length V) (φ := φ) (A := Wide.copies b A) (Ξ := Λ.sec v ∩ Submonoid.center F) each apart (fun i => ?_)
    (fun _ m => Submonoid.mem_center_iff.1 m.2) full (fun u => ?_) s
  · refine ((length V).mono_left ((Gauge.le_closure ..).trans key)).trans ?_
    rw [word, Gauge.closure_left]
    exact (spans (length V) φ _).trans (mul_le_mul' (by simp [n0.ne']) (Gauge.mono_left _ (times_times fun _ x _ y => mono lt.le (Λ.mul x (pow _ y)))))
  · rintro _ ⟨x, m, rfl⟩
    exact (AddSubgroup.closure_le (.comap (moveHom (Letters.onOdd b i)).toAddMonoidHom (.closure ((Wide.copies b A i : Set F) * (Λ.sec v ∩ Submonoid.center F))))).2
      (Set.mul_subset_iff.2 fun x a y c => AddSubgroup.subset_closure ⟨_, ⟨x, a, rfl⟩, y, c,
        ((map_mul (moveHom _) x y).trans (congrArg _ (Wide.move_central c.2 _))).symm⟩) (sub m)
  obtain ⟨i, l⟩ := t u 2 ENNReal.one_lt_two
  rw [word, Gauge.closure_left]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (fin i)) ((Gauge.mono_left _ (times_mono (Wide.rings_mono b le (some u)) le_rfl)).trans
    ((l (length V) φ Z).trans (mul_le_mul' le_rfl (Gauge.mono_left _ (times_mono (mono (Nat.le_mul_of_pos_right _ (by omega))) le_rfl)))))

theorem eventually_upper {q C} (gauge : ∀ B : Sheet S r D₀, Boxes.IsGauge X.degrees A B.φ C (q B)) (up : X.Upper δ q) (pos : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n ≥ 2 * k, ∀ B, q B (X.top B 0) (X.bot B k n 0) ≤ (δ + ε) * (k * (n * B.rows.u)) := by
  obtain ⟨s, s0, up⟩ := up
  filter_upwards [((tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop s0.ne')).eventually up, eventually_ge_atTop s,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop pos).eventually_ge_atTop (|δ| * s)] with k up le large n kn B
  obtain ⟨t, e, l⟩ : ∃ t, (k / s + 1) * s = k + t ∧ t ≤ s := ⟨s - k % s, by have := k.div_add_mod' s; have := k.mod_lt s0; rw [Nat.succ_mul]; omega⟩
  rw [Function.comp_apply, e] at up
  have x := X.whole (B := B) (b := k) (m := n) (zero_mem _); have y := X.whole (B := B) (b := k + t) (m := n) (zero_mem _)
  have anti : X.bot B (k + t) n 0 ≤ X.bot B k n 0 := sup_le_sup_right (X.hi_mono B.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg le_self_add) _)) _
  have h := @up n (by omega) B 0 (fun | 0 => X.bot B (k + t) n 0 | 1 => X.bot B k n 0 | _ => X.top B 0)
    (fun | 0 => ⟨x.1, le_rfl, anti, x.le, x.5.2, y.5.2⟩ | 1 => { x with lo := anti } | _ + 2 => ⟨x.1, y.le, le_rfl, le_rfl, x.5.1, x.5.1⟩) rfl rfl
  refine ((Finset.single_le_sum (fun _ _ => ((gauge B).mem ..).1) (show 1 ∈ Finset.range 4 by simp)).trans h).trans ?_
  have := B.rows.pos
  rw [← mul_assoc, ← mul_assoc (δ + ε)]; gcongr ?_ * _
  grw [← l, ← le_abs_self] at large; push_cast; linarith only [large]

theorem boxOf_sheet (L : Letters Arr I E X.degrees Q) (R : Rule Arr T) (B : Sheet S r D₀) (i j U y k n) :
    boxOf B b part J L R i j U y k n = onSheets (L.setup J b part) R i j U y B (X.top B 0) (X.bot B k n 0) := by
  have fin := pair_ne ((rectangle X B k n).pair ((L.setup J b part).rings (.Ico i (i + j))).tame)
  rw [boxOf_eq, ← hi_rectangle (k := k) (n := n)]
  exact (Boxes.gaugeOf_eq _ _ _ _ _ (((Gauge.closure_left ..).trans (Gauge.closure_right ..)).symm.trans_ne fin)).symm

theorem exists_ratio {u v x x' y y' a t l α β m e : ℝ} (u0 : 0 < u) (v0 : 0 ≤ v) (zero : 0 ≤ x') (upper : x ≤ a * u) {D : ℝ} (top : x ≤ D * (t * u)) (lower : l * v ≤ y)
    (one : -(α * u) ≤ x - x') (two : y - y' ≤ β * v) (le : D * t + α ≤ m) (small : a + α + β ≤ l + e) : ∃ δ ∈ Set.Icc 0 m, x' ≤ δ * u ∧ (δ - e) * v ≤ y' := by
  have : x' / u ≤ a + α := (div_le_iff₀ u0).2 (by linarith)
  exact ⟨x' / u, ⟨by positivity, le_trans ((div_le_iff₀ u0).2 (by linarith)) le⟩, (div_mul_cancel₀ _ u0.ne').ge, by linear_combination v * (this + small) + lower + two⟩

open _root_.FormsAsCovers.Summit.Far.Line Lift.Worlds
open Grand.Limit (Divisors)

variable {P₁ P₂ ι κ : Type} [Divisors P₁] [Divisors P₂] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype κ] {d d' N L : ℕ} [NeZero d'] {Y : Summit.Model P₁ d} {Y' : Summit.Model P₂ d'}
  {g : Line.Product ι Y Y'} {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} (fits : g.lines.Fits H H') (a : ℕ → ℝ) {C : ℝ} {c : ℝ≥0}

theorem areLetters_setup (L : Letters Arr I E Λ Q) (h : ∀ a, L.arrow a ∈ L.ring ∨ L.arrow a ∈ 𝔠 ∧ L.arrow a ∈ Submonoid.center F) (const : ∀ a, emb K F a ∈ 𝔠) (s U) :
    AreLetters (s.sup (L.rings b)) 𝔠 ((L.setup J b part).restrictedSymbolValue s U) := by
  rintro (g | _ | _ | _) <;> dsimp only [Setup.restrictedSymbolValue] <;> try exact .inl (zero_mem _)
  split_ifs with m
  swap; exact .inl (zero_mem _)
  have letter {j y} (i : y ∈ L.ring) (ne : (layout part).tag j g ≠ 1) : QuaternionForms.move (b.copy j) y ∈ s.sup (L.rings b) :=
    s.le_sup (f := L.rings b) (not_not.1 (mt (m.2 j) ne)) (L.copy_mem b i)
  have acts := (L.setup J b part).mem m.2
  obtain ⟨j, a⟩ | (a | _ | ⟨j, _, i⟩) | ⟨j, _, e⟩ | ⟨t, x⟩ := g
  · obtain i | ⟨i, c⟩ := h a
    · exact .inl (letter (L.move_mem i) (by simp [layout]))
    exact acts.imp_right (.imp_left fun _ => show QuaternionForms.move _ (QuaternionForms.move _ _) ∈ 𝔠 by rwa [Wide.move_central c, Wide.move_central c])
  · exact acts.imp_right (.imp_left fun _ => Set.mem_of_eq_of_mem (s := 𝔠) (map_move _ (emb K F) (by simp) a).symm (const _))
  · exact .inl (zero_mem _)
  iterate 2 exact .inl (letter (L.letter _).2 (by simp [layout]))
  classical exact .inl (ite_mem.2 ⟨fun i => Finset.sup_mono (f := L.rings b) (fun j i => not_not.1 (mt (m.2 j) (by simp [layout, i]))) i.1, fun _ => zero_mem _⟩)

set_option maxHeartbeats 1600000 in
variable (κ r D₀ D₁) in
theorem exists_suits (p : HasRounds ι d d' L N C) (pos : 0 ≤ C) (far : (Lift.numbers d').N < L ∧ L ≤ N) (c0 : 0 < (c : ℝ)) (i j : ℕ) (y) : ∃ A : ℝ≥0,
    ∀ ⦃ρ : Boxes.Reference S r D₀⦄ ⦃M q : ℕ⦄ ⦃ε δ η D e : ℝ⦄ ⦃U⦄ (low : Letters _ I E ρ.cross.degrees Q) (near : κ → Lift.Worlds.Part (Y'.self.all.rich H')) (t : κ → T → ℤ),
      4 * (r + 1) ^ 2 ≤ M ∧ S.dot ρ.cross.A ρ.cross.A ≤ M ∧ ρ.cross.width ≤ 2 * M → 2 ≤ q → ε ∈ Set.Ioc 0 1 → 0 ≤ η → (Fintype.card κ * Lift.huge d') ^ j ≤ D → e ≤ 1 →
      2 * η + A * (ε * M ^ 3 * q ^ 3) ≤ D * e → (layout part).arrows (.range' i j) ⊆ U →
      ρ.cross.Lower (r := r) (D₀ := D₁) (δ - η) (onSheets (low.setup J b part) (ruleOf near t) i j U y) →
      ρ.cross.Upper (r := r) (D₀ := D₀) (δ + η) (onSheets (low.setup J b part) (ruleOf near t) i j U y) →
      ∀ᶠ w : ℕ in atTop, ∀ (B : Sheet S r D₁) (π : Line.Pairing κ I E N L fits ρ.cross.degrees Q a c ε) ⦃𝔠 v⦄, π.low = low → π.near = near →
        Extends ρ.cross.degrees low.ring π.top.ring 𝔠 v → 2 * (j * v) ≤ w → (∀ a, emb K F a ∈ 𝔠) → (∀ x, (π.ξ' x).1 ∈ 𝔠) →
        (∀ x ∈ π.𝓓, ρ.cross.top ρ.sheet 0 ≤ (ρ.cross.bot ρ.sheet (q * (w + 1)) (q * (q * (q * (q * (w + 1))))) 0).comap (ρ.sheet.φ x) ∧
          ρ.cross.top B 0 ≤ (ρ.cross.bot B (q ^ 6 * (w + 1)) (q ^ 6 * (w + 1)) 0).comap (B.φ x)) →
        Word.Suits ((Finset.Ico i (i + j)).sup (π.top.rings b)) 𝔠 w q M ((π.top.setup J b part).restrictedSymbolValue (.Ico i (i + j)) U) ρ B
          ⟨ruleOf π.far t, (layout part).levels, .range' i j, y⟩ D e := by
  obtain ⟨⟨A, one⟩, A', two⟩ := And.intro (exists_box_le D₀ r b part J κ fits a p pos far c0 i j y) (exists_box_le D₁ r b part J κ fits a p pos far c0 i j y)
  refine ⟨A + A' + 1, fun ρ M q ε δ η D e U low near t ⟨big, dot, narrow⟩ q2 mem η0 cost e1 small sub lower upper => ?_⟩
  obtain ⟨c, spans⟩ := tame_rings low b (some (.Ico i (i + j))) (1 + ((q ^ 6 : ℕ)⁻¹ : ℝ≥0)) (ENNReal.lt_add_right ENNReal.one_ne_top (by positivity))
  have long {n : ℕ} (p : 0 < n) := (tendsto_add_atTop_nat 1).const_mul_atTop' p
  filter_upwards [eventually_ge_atTop (2 * c), (long (n := q) (by omega)).eventually ((one low big dot mem).and
    ((eventually_upper (Boxes.isGauge_sheets _ _ _ _ _ _) upper mem.1).and ((Cross.eventually_fills r D₀ (tame_rings low b (some (.Ico i (i + j)))) one_pos).and
    (ρ.cross.eventually_box (r := r) (D₀ := D₀) one_pos)))), (long (n := q ^ 6) (by positivity)).eventually ((two low big dot mem).and lower)]
  rintro w wide ⟨one, upper, fills, box⟩ ⟨two, lower⟩ B π 𝔠 v rfl rfl ext le const scalars dead
  have price (P : κ → Lift.Worlds.Part (Y'.self.all.rich H')) : ((ruleOf P t).C : ℝ) ^ (List.range' i j).length ≤ D := by rwa [ruleOf_C, List.length_range']
  refine ⟨ext.isWide b (fun _ => tame_rings π.top b _) (by positivity) spans (by simp; omega), areLetters_setup b part J π.top (fun s => ?_) const _ U, tame_rings π.top b (some _),
    Boxes.commute_arr_of_tag_ne_zero _ _ U, price _, ?_⟩
  · have := (Lift.numbers d').wide; have := π.below.far
    rw [π.top_eq.1, π.top_eq.2]
    exact (π.ρ'.arrow_cases (by omega) s).imp (fun ⟨_, _, _, m, e⟩ => e ▸ π.F'.mem m) fun ⟨x, e⟩ => e ▸ ⟨scalars x, (π.ξ' x).2⟩
  obtain ⟨l₁, side⟩ : 2 * (q * (w + 1)) ≤ q * (q * (q * (q * (w + 1)))) ∧ (q * (q * (q * (q * (w + 1)))) : ℕ) = (q : ℝ) ^ 3 * (q * (w + 1) : ℕ) :=
    ⟨Nat.mul_le_mul q2 ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))), by push_cast; ring⟩
  have k0 : 0 < q * (w + 1) := by positivity
  generalize q * (w + 1) = k, q ^ 6 * (w + 1) = s at *; generalize q * (q * (q * k)) = n at *
  have n0 : 0 < n := by omega
  replace one := neg_le_of_abs_le (one n (by omega) ρ.sheet π t rfl sub fun x m => (dead x m).1)
  replace two := le_of_abs_le (two s le_rfl B π t rfl sub fun x m => (dead x m).2)
  replace upper := upper n l₁ ρ.sheet; replace lower := lower s le_rfl B 0 (zero_mem _)
  have u0 := ρ.rows.pos; have v0 := B.rows.pos; have ε0 := mem.1; have w0 := ρ.wide; have D0 := le_trans (by positivity) (price π.near)
  have top := ((Boxes.isGauge_sheets (π.low.setup J b part) (ruleOf π.near t) i j U y ρ.sheet).mem (ρ.cross.top _ 0) (ρ.cross.bot _ k n 0)).2.trans <|
    mul_le_mul (price π.near) (ENNReal.toReal_le_of_le_ofReal (b := 1 * (k * (n * ρ.rows.u)) + (ρ.cross.width + 1) * (k * (n * ρ.rows.u))) (by positivity) (by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (Gauge.triangle ..).trans (add_le_add (fills (by omega) (Cross.whole (zero_mem _)))
        ((Gauge.sup_self ..).trans_le ((Gauge.anti_right _ (le_times (Subring.one_mem _))).trans
          (box n (by omega) ρ.sheet.rows.bundle 0 (zero_mem _))))))) ENNReal.toReal_nonneg D0
  have zero := ((Boxes.isGauge_sheets (π.top.setup J b part) (ruleOf π.far t) i j U y ρ.sheet).mem (ρ.cross.top _ 0) (ρ.cross.bot _ k n 0)).1
  rw [← boxOf_sheet] at upper lower top zero
  have M4 : (4 : ℝ) ≤ M := mod_cast (Nat.le_mul_of_pos_right _ (by positivity)).trans big
  have q1 : (1 : ℝ) ≤ q ^ 3 := one_le_pow₀ (by norm_cast; omega)
  have more : ε ≤ ε * M ^ 3 * q ^ 3 := by grw [← q1, ← M4]; linarith only [ε0]
  have : 0 ≤ A' * (ε * M ^ 3 * q ^ 3) := by positivity
  refine exists_ratio (α := A * (ε * M ^ 3 * q ^ 3)) (β := A' * (ε * M ^ 3 * q ^ 3)) (by positivity) (by positivity) zero upper (top.trans_eq (congrArg _ (add_mul ..).symm)) lower
    (le_of_eq_of_le (by rw [sq, side]; change _ = -(_ * (_ * (_ * ρ.rows.u))); ring) one) (two.trans (by grw [← q1]; exact le_of_eq (by ring))) ?_ ?_ <;>
    push_cast at small <;> linarith only [small, more, this, η0, ε0, mul_le_of_le_one_right D0 e1, mul_le_mul_of_nonneg_left narrow D0, mul_le_mul_of_nonneg_left M4 D0, D0]

end FormsAsCovers.Summit.Far.Cone
