import Gln.GaussianModel.Arakelov.Lattices.CoherentApproximation
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function Submodule MeasureTheory Topology
open RankTwoForms.Planes (Frame Adm)
open scoped ENNReal NNReal
variable [Ground] {ι κ J J' : Type} [Fintype ι] [Fintype κ] {U U' X : Submodule Tame (J →₀ Tame)} {V V' : Submodule Tame (J' →₀ Tame)}
  {f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame} {D : L.Div} {x : Tame} {w w' : ℝ} {A : L.Sub ι} {e : ι ↪ J}

theorem exists_within {Q} (𝔉 : Frame matrices Q) {a} (h : RankTwoForms.Planes.Entries Adm a) : ∃ D ≥ 0, ∃ x : Tame, Tame.val x = rows 𝔉 a ∧ x.Within D :=
  have ⟨D, _, s⟩ := matrices.exists_size h.transpose
  ⟨_ ⊔ 0, le_sup_right, .mk (rows 𝔉 a) (by simpa using (𝔉.mor_act s).bundle_graph₃), rfl, .mono (D := matrices.rat.divisor D) (by simpa [Tame.Within] using 𝔉.mor_act s) le_sup_left⟩

def tens (U : Submodule Tame (J →₀ Tame)) (V : Submodule Tame (J' →₀ Tame)) : Submodule Tame (J × J' →₀ Tame) :=
  (⨅ j', U.comap (Finsupp.lcomapDomain (·, j') (Prod.mk_left_injective j'))) ⊓ ⨅ j, V.comap (Finsupp.lcomapDomain (j, ·) (Prod.mk_right_injective j))

@[gcongr] theorem tens_le_tens (u : U' ≤ U) (v : V' ≤ V) : tens U' V' ≤ tens U V := by unfold tens; gcongr

theorem exists_le_tens {Z} (h : Submodule.FG Z) (l : Z ≤ tens U V) : ∃ X ≤ U, ∃ Y ≤ V, X.FG ∧ Y.FG ∧ Z ≤ tens X Y := by
  induction Z, h using fg_induction with
  | singleton z =>
    have fin {I K : Type} (c : I → K → J × J') (p : J × J' → I) (i : ∀ a, Injective (c a)) (e : ∀ a b, p (c a b) = a) :
        (Set.range fun a => Finsupp.lcomapDomain (R := Tame) (c a) (i a) z).Finite :=
      (((z.support.finite_toSet.image p).image fun a => Finsupp.lcomapDomain (R := Tame) (c a) (i a) z).insert 0).subset <| Set.range_subset_iff.2 fun a =>
        or_iff_not_imp_left.2 fun n => have ⟨b, n⟩ := Finsupp.ne_iff.1 n; ⟨a, ⟨c a b, Finsupp.mem_support_iff.2 n, e a b⟩, rfl⟩
    obtain ⟨a, b⟩ := l (mem_span_singleton_self z)
    exact ⟨_, span_le.2 (Set.range_subset_iff.2 ((mem_iInf _).1 a :)), _, span_le.2 (Set.range_subset_iff.2 ((mem_iInf _).1 b :)),
      fg_span (fin (fun j i => (i, j)) Prod.snd Prod.mk_left_injective fun _ _ => rfl), fg_span (fin Prod.mk Prod.fst Prod.mk_right_injective fun _ _ => rfl),
      (span_singleton_le_iff_mem ..).2 ⟨(mem_iInf _).2 fun j => subset_span ⟨j, rfl⟩, (mem_iInf _).2 fun j => subset_span ⟨j, rfl⟩⟩⟩
  | sup _ _ _ _ p q =>
    obtain ⟨X, a, Z, b, c, d, e⟩ := p (le_sup_left.trans l)
    obtain ⟨X', a', Z', b', c', d', e'⟩ := q (le_sup_right.trans l)
    exact ⟨_, sup_le a a', _, sup_le b b', c.sup c', d.sup d', sup_le (e.trans (tens_le_tens le_sup_left le_sup_left)) (e'.trans (tens_le_tens le_sup_right le_sup_right))⟩

theorem tens_block (e' : κ ↪ J') (B) : tens (block e A) (block e' B) = block (e.prodMap e') (A.tens B) := by
  ext z
  simp only [tens, mem_inf, mem_iInf, mem_comap, mem_block, mem_vectors, Lin.Sub.mem_tens, forall_and, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
  refine ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨fun j n => ?_, fun w _ => b _ w, fun w _ => d _ w⟩, fun ⟨a, b, c⟩ =>
    ⟨⟨fun _ _ n => a _ (by simp [n]), fun j w => ?_⟩, fun _ _ n => a _ (by simp [n]), fun j w => ?_⟩⟩
  · by_cases! h : ∃ i, e i = j.1
    exacts [c _ _ fun k t => n (_, k) (Prod.ext h.choose_spec t), a _ _ h]
  · by_cases! h : ∃ i, e' i = j
    · exact h.choose_spec ▸ b w _
    · convert zero_mem A; ext; rw [ev_apply, a _ (by simp [h])]; rfl
  · by_cases! h : ∃ i, e i = j
    · exact h.choose_spec ▸ c w _
    · convert zero_mem B; ext; rw [ev_apply, a _ (by simp [h])]; rfl

theorem mass_eq_lintegral {B} (h : IsSubbundlePair A B) : mass (block e A) (block e B) = ∫⁻ x, ‖x‖ₑ ∂slopes A B :=
  (mass_block h).trans (ofReal_integral_norm_eq_lintegral_enorm (integrable_slopes h))

theorem rank_eq_slopes {B} (h : IsSubbundlePair A B) : rank (block e B) (block e A) = slopes A B .univ := by
  rw [rank_block h.2 h.1, exc, sup_eq_left.2 h.3, ← slopes_univ h, ofReal_measureReal]

theorem mass_tens {S : Set Site} (u : U' ≤ U) (v : V' ≤ V) (a' : LiesOn S U') (a : LiesOn S U) (b' : LiesOn Sᶜ V') (b : LiesOn Sᶜ V)
    (fu : rank U U' + mass U' U ≠ ∞) (fv : rank V V' + mass V' V ≠ ∞) :
    mass (tens U' V ⊔ tens U V') (tens U V) ≤ rank V V' * mass U' U + rank U U' * mass V' V := by
  rw [ENNReal.add_ne_top] at fu fv
  have t (r : ℝ≥0∞) : Filter.Tendsto (fun ε : ℝ≥0 => r + ε) (𝓝[>] 0) (𝓝 r) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((ENNReal.Tendsto.mul (t _) (.inr fu.2) (t _) (.inr fv.1)).add (ENNReal.Tendsto.mul (t _) (.inr fv.2) (t _) (.inr fu.1)))
    (eventually_nhdsWithin_of_forall fun ε p => mass_le_of_cofinal (sup_le (by gcongr) (by gcongr)) fun Z' l' Z l z' z => ?_)
  obtain ⟨P, lp, Q, lq, hp, hq, e⟩ := exists_fg_of_le_map (f := .id) z' (by rwa [Submodule.map_id (tens U' V)])
  obtain ⟨X₁, a₁, Y₁, b₁, x₁, y₁, e₁⟩ := exists_le_tens hp lp
  obtain ⟨X₂, a₂, Y₂, b₂, x₂, y₂, e₂⟩ := exists_le_tens hq lq
  obtain ⟨X₃, a₃, Y₃, b₃, x₃, y₃, e₃⟩ := exists_le_tens z l
  obtain ⟨s, A', A, qa, oa', oa, ia', ia, ma, ra⟩ := a'.isOld.exists_near a.isOld u fu.2 x₁ (x₂.sup x₃) a₁ (sup_le a₂ a₃) p
  obtain ⟨t, B', B, qb, ob', ob, ib', ib, mb, rb⟩ := b'.isOld.exists_near b.isOld v fv.2 y₂ (y₁.sup y₃) b₂ (sup_le b₁ b₃) p
  refine ⟨_, _, e.trans (sup_le_sup (((map_id P).trans_le e₁).trans (tens_le_tens ia'.1 (le_sup_left.trans ib.1))) (e₂.trans (tens_le_tens (le_sup_left.trans ia.1) ib'.1))),
    sup_le_sup (tens_le_tens ia'.2 ib.2) (tens_le_tens ia.2 ib'.2), e₃.trans (tens_le_tens (le_sup_right.trans ia.1) (le_sup_right.trans ib.1)), tens_le_tens ia.2 ib.2,
    sup_le (by gcongr; exact qa.3) (by gcongr; exact qb.3), ?_⟩
  have c := adds_tens qa qb ⟨S, (On S).prod oa' oa, (On Sᶜ).prod ob' ob⟩
  simp only [tens_block]
  grw [← ma, ← mb, ← ra, ← rb, block_sup (Bdl.tens qa.1 qb.2) (Bdl.tens qa.2 qb.1), mass_eq_lintegral c.isSubbundlePair_tensor, c.slopes_eq, Measure.lintegral_conv (by fun_prop),
    lintegral_mono fun x => lintegral_mono (enorm_add_le x), mass_eq_lintegral qa, mass_eq_lintegral qb, rank_eq_slopes qa, rank_eq_slopes qb]
  simp [lintegral_add_left, lintegral_add_right, lintegral_mul_const' _ _ (measure_ne_top (slopes B' B) .univ), mul_comm (slopes _ _ _)]

def stepOf (w : ℝ) (U : Submodule Tame (J →₀ Tame)) : Submodule Tame (J →₀ Tame) :=
  sSup {X | X.FG ∧ X ≤ U ∧ ∀ Y ≤ U, Y.FG → w * rank.real Y ⊥ - hgt Y ≤ w * rank.real X ⊥ - hgt X}

theorem stepOf_le : stepOf w U ≤ U := sSup_le fun _ h => h.2.1

theorem h0_eq_step (a : Bdl A) (w) : h0 ⊥ A w = w * rk (step ⊥ A (-w)) - ht (step ⊥ A (-w)) := by simpa [neg_add_eq_sub] using h0_step ⟨Bdl.bot, a, bot_le⟩ (-w)

theorem le_h0_block (a : Bdl A) (l : X ≤ block e A) (x : X.FG) : w * rank.real X ⊥ - hgt X ≤ h0 ⊥ A w := by
  obtain ⟨B, b, k, rfl⟩ := exists_block x l
  simpa [b, neg_add_eq_sub] using le_h0 ⟨Bdl.bot, a, bot_le⟩ b bot_le k w

theorem stepOf_block (a : Bdl A) : stepOf w (block e A) = block e (step ⊥ A (-w)) := by
  have q : IsSubbundlePair ⊥ A := ⟨Bdl.bot, a, bot_le⟩
  have s := bundle_step q (-w)
  refine le_antisymm (sSup_le fun X ⟨x, l, h⟩ => ?_) (le_sSup ⟨fg_block s, block_mono (step_le q _), fun Y l y => (le_h0_block a l y).trans (by simp [s, h0_eq_step a])⟩)
  obtain ⟨B, b, k, rfl⟩ := exists_block x l
  exact block_mono (le_step_of_max q b bot_le k (by simpa [s, b, h0_eq_step a, neg_add_eq_sub] using h _ (block_mono (step_le q _)) (fg_block s)))

theorem stepOf_fg (h : U.FG) : (stepOf w U).FG := by
  obtain ⟨s, A, a, rfl⟩ := (eventually_block h).exists
  exact stepOf_block (e := within s) a ▸ fg_block (bundle_step ⟨Bdl.bot, a, bot_le⟩ _)

theorem le_stepOf (w) (u : U.FG) (x : X.FG) (l : X ≤ U) : w * rank.real X ⊥ - hgt X ≤ w * rank.real (stepOf w U) ⊥ - hgt (stepOf w U) := by
  obtain ⟨s, A, a, rfl⟩ := (eventually_block u).exists
  exact (le_h0_block a l x).trans (by simp [stepOf_block a, bundle_step ⟨Bdl.bot, a, bot_le⟩, h0_eq_step a])

theorem map_stepOf (p : Poles D f) (u : U.FG) (v : V.FG) (h : U ≤ V.comap f) (l : w + ddeg D ≤ w') : (stepOf w U).map f ≤ stepOf w' V := by
  have x := stepOf_fg (w := w) u; have y := stepOf_fg (w := w') v
  have k : (stepOf w U).map f ⊔ stepOf w' V ≤ V := sup_le (map_le_iff_le_comap.2 (stepOf_le.trans h)) stepOf_le
  refine le_sup_left.trans (le_sSup ⟨(x.map f).sup y, k, fun Y m g => ?_⟩)
  have := le_stepOf w u (fg_inf_comap f x y) (inf_le_left.trans stepOf_le)
  rw [rank_real_inf x, ← rank.real_map_left] at this
  rw [rank_real_sup (x.map f) y]
  linarith [le_stepOf w' v g m, p.fibre x y, mul_le_mul_of_nonneg_right l (rank.real_nonneg ((stepOf w U).map f) (stepOf w' V))]

theorem mul_mem_stepOf {S} (h : LiesOn S U) (u : U.FG) (o : Lies Sᶜ x) {m} (i : m ∈ stepOf w U) : m.mapRange (· * x) (zero_mul x) ∈ stepOf w U := by
  obtain ⟨Y, l, -, t, k⟩ := h.isOld U le_rfl u
  obtain ⟨s, A, a, rfl⟩ := (eventually_block u).exists
  rw [stepOf_block a, mem_block] at i ⊢
  exact ⟨fun j n => by simp [i.1 j n], fun v =>
    Op.apply_mem ⟨S, on_step ⟨Bdl.bot, a, bot_le⟩ (On S).bot ((lies_block a).1 (l.antisymm k ▸ t)) _, Op.lies_iff.1 (Mirror.lies_symm (Tame.lies_val.2 o))⟩ (i.2 v)⟩

theorem rank_stepOf (u : U.FG) : w * rank.real U (stepOf w U) ≤ hgt U := by
  rw [rank_real_sub u stepOf_le]; linarith [le_stepOf w u u le_rfl, height_submodule_nonneg (stepOf w U)]

theorem mass_stepOf (p : Poles 0 f) (u : U.FG) (pos : 0 ≤ w) :
    mass (stepOf w (U ⊓ f.ker)) (stepOf w U) ≤ .ofReal w * (rank (stepOf w U) (stepOf w (U ⊓ f.ker)) + rank (U.map f) ⊥) := by
  have k : (U ⊓ f.ker).FG := fg_inf_comap f u fg_bot
  have x := stepOf_fg (w := w) k; have y := stepOf_fg (w := w) u
  have l : stepOf w (U ⊓ f.ker) ≤ stepOf w U := by simpa using map_stepOf (w := w) .id k u inf_le_left (by simp)
  have t : height.Part _ _ := ⟨x, l⟩
  rw [mass, Height.mass, Height.h0_coherent x l, Height.h1_coherent x y l, ENNReal.ofReal_of_nonpos, zero_add]
  · grw [← le_self_add (a := rank _ _), ← rank.ofReal_real (rank_ne_top y _), ← ENNReal.ofReal_mul pos, rank_real_sub y l]
    refine ENNReal.ofReal_le_ofReal (sub_le_comm.1 (t.le_least fun Z z m => ?_))
    simp only [height_toFun]
    linarith [le_stepOf w u z.1 (z.2.trans stepOf_le), mul_le_mul_of_nonneg_left (rank.real_mono m le_rfl (rank_ne_top z.1 ⊥)) pos]
  refine sub_nonpos.2 (t.le_least fun Z z m => ?_)
  have g := fg_inf_comap f z.1 fg_bot
  have := p.fibre z.1 fg_bot
  simp only [height_toFun, map_zero, height_bot₂] at this ⊢
  linarith [le_stepOf w k g (inf_le_inf_right _ (z.2.trans stepOf_le)), height_submodule_nonneg (Z.map f ⊔ ⊥),
    mul_le_mul_of_nonneg_left (rank.real_mono (le_inf m (stepOf_le.trans inf_le_right)) le_rfl (rank_ne_top g ⊥) (X' := Z ⊓ comap f ⊥)) pos]

theorem integral_stepOf (p : Poles 0 f) (u : U.FG) (pos : 0 ≤ w') :
    ∫ w in 0..w', (rank.real (stepOf w U) ⊥ - rank.real (stepOf w (U ⊓ f.ker)) ⊥) ≤ w' * rank.real (U.map f) ⊥ := by
  have one {U : Submodule Tame (J →₀ Tame)} (u : U.FG) : Monotone (fun w => rank.real (stepOf w U) ⊥) ∧
      ∫ w in 0..w', rank.real (stepOf w U) ⊥ = w' * rank.real (stepOf w' U) ⊥ - hgt (stepOf w' U) := by
    refine ⟨fun a b l => rank.real_mono (by simpa using map_stepOf (w := a) .id u u le_rfl (by simpa)) le_rfl (rank_ne_top (stepOf_fg u) _), ?_⟩
    obtain ⟨s, A, a, rfl⟩ := (eventually_block u).exists
    have q : IsSubbundlePair ⊥ A := ⟨Bdl.bot, a, bot_le⟩
    simpa [stepOf_block a, bundle_step q, h0_eq_step a w', (slopesLe_bot A).h0_eq q (w := 0)] using (h0_sub_h0 q 0 w').symm
  have k : (U ⊓ f.ker).FG := fg_inf_comap f u fg_bot
  have y := stepOf_fg (w := w') u
  rw [intervalIntegral.integral_sub (one u).1.intervalIntegrable (one k).1.intervalIntegrable, (one u).2, (one k).2]
  have a := p.fibre y fg_bot
  have b := le_stepOf w' k (fg_inf_comap f y fg_bot) (inf_le_inf_right _ stepOf_le)
  rw [rank_real_inf y, ← rank.real_map_left] at b
  simp only [map_zero, height_bot₂] at a
  linarith [height_submodule_nonneg ((stepOf w' U).map f ⊔ ⊥), mul_le_mul_of_nonneg_left (rank.real_mono (map_mono (stepOf_le (w := w'))) le_rfl (rank_ne_top (u.map f) ⊥)) pos]

end Arakelov.Lattice
