import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.RankCancellation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.AlmostRegularApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.ComplexTestBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.Fubini

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Join

open CategoryTheory RamanujanBound Filter Topology Transport Values Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Summit.Near (EvenSiteBaseChange)
open Finset (Icc)
open Far.Fine (FillsRow spanned)
open Grand.Variety (ev)
open FormsAsCovers.Summit.Transport.Frame (tiny tiny_spec)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {a b a' b' : Deg H} {v : P → ℝ} {r : ENNReal}
  {M : GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)}

variable (X) in
def AreTied (a b : Deg H) : Prop := ∃ x y : Subring.center X.self.Ring, x.1 ∈ X.self.all.sec ↑(b - a) ∧ y.1 ∈ X.self.all.sec ↑(a - b) ∧ x * y = 1

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety in
set_option maxHeartbeats 800000 in
theorem fills_tied {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {g g' : Deg H} (old : b - a = g) (new : b' - a' = g') (h : FillsRow M g a b r) :
    AreTied X a a' → AreTied X b b' → FillsRow M g' a' b' r := by
  subst old new
  rintro ⟨x, x', mx, -, e⟩ ⟨y, y', my, my', e'⟩
  have mem {s} (m : s ∈ X.self.all.sec ↑(b' - a')) := X.self.all.mul_mem_sub (X.self.all.mul_mem_sub mx m) my'
  have one : y.1 * y' = 1 := congrArg Subtype.val e'
  obtain ⟨u, fin, sub, T, cT, h⟩ := h
  refine (Far.Fine.Fills.map (v := ↑(b' - a')) (f := fun s => (M.act a b (X.self.all.of (b - a) (y'.1 * (s * x.1)))).hom) (U₁ := ⊤) (U₀ := ⊥) (r := r) ⟨u, fin, sub, T, cT, fun ι _ s c k =>
    h (s := fun i => y'.1 * (s i * x.1)) ⟨(mem <| k.1 ·), ?_, k.3⟩⟩ (M.act a a' (X.self.all.of (a' - a) x)).hom (M.act b b' (X.self.all.of (b' - b) y)).hom bot_le fun s m w =>
      congr($((Tests.Filtration.act_of M mx m).trans (.trans (by rw [← mul_assoc y.1, one, one_mul]) (Tests.Filtration.act_of M (mem m) my).symm)) w)).mono le_rfl le_rfl ?_
  · let φ := (𝕋.change.hom.toRingHom.comp X.self.fn).comp (Subring.center _).subtype
    convert ((IsUnit.of_mul_eq_one_right _ e').map φ).mul (k.2.mul ((IsUnit.of_mul_eq_one _ e).map φ)) using 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have comm : Commute (φ x) (Grand.Variety.emb _ _ (c i)) := GaussianFoundations.Laurent.Apart.commute ⟨∅, 𝕋.change.hom.lies_iff.2 (.of_fixed fun γ =>
      let ⟨θ, unit, _, swap⟩ := OpField.swaps γ ∅ (fun _ => X.self.fn x) Set.countable_empty nofun
      unit.mul_left_injective ((swap 0).symm.trans ((UltraPower.mk_surjective late θ).elim fun s e => e ▸ (Commute.map (Subring.mem_center_iff.1 x.2 s) X.self.fn).eq))), (Nominal.lies _).mono (by simp)⟩
    rw [mul_assoc _ _ (φ x), ← comm.eq]; simp [φ, mul_assoc]
  rw [QuaternionForms.Rk.eq_zero (Y := .map (M.act b b' (X.self.all.of (b' - b) y)).hom ⊤) fun w _ => ⟨M.act b' b (X.self.all.of (b - b') y') w, trivial,
    congr($((Tests.Filtration.act_of M my' my).trans (by rw [one, sub_self, show X.self.all.of (0 : Deg H) 1 = 1 from Tests.Filtration.of_one, M.act_one] : _ = 𝟙 _)) w)⟩, zero_add]

theorem fills_slower {C : Whole.Charts X} {e : Summit.Model.Shift C.model.self X.self id} (same : ∀ s, e.ring s = s) (le : v ≤ ↑(b - a))
    (h : FillsRow ((Transport.Frame.rowModuleFunctor _ _).obj M) v a b r) : FillsRow (𝕋 := slowCopier 𝕋 C) ((Transport.Frame.rowModuleFunctor _ _).obj ((slower H e).res M)) v a b r := by
  obtain ⟨u, fin, sub, T, cT, h⟩ := h
  refine ⟨u, fin, sub, T, cT, fun ι _ s c k => le_of_eq_of_le ?_ (h (s := s) (c := c) ⟨fun i => same (s i) ▸ e.mem (k.1 i), k.2, k.3⟩)⟩
  have eq (i) : ((slower H e).res M).act a b (C.model.self.all.of (b - a) (s i)) = M.act a b (X.self.all.of (b - a) (s i)) :=
    (M.restrict_act _ _ _ (Tests.Filtration.of_mem ..)).trans (congrArg (M.act a b) (((slower H e).alg_of (C.model.self.sec_le le (k.1 i))).trans (congrArg _ (same _))))
  exact congrArg (fun f : ι → (M.obj a ⟶ M.obj b) => QuaternionForms.Rk ⊤ (Submodule.span 𝕋.base.Cᵐᵒᵖ
    ((fun x => ∑ i, MulOpposite.op (ev (c i)) • ((Transport.Frame.points _).map (f i).hom).hom x) '' u) ⊔ ⊥)) (funext eq)

theorem fills_spaces {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [Products.Rough.HasLengths M] (h : FillsRow M v a b r) :
    FillsRow ((Transport.Frame.rowModuleFunctor _ _).obj (spaces M)) v a b r := by
  obtain ⟨p, onto⟩ : ∃ p : M ⟶ (Transport.Frame.rowModuleFunctor _ _).obj (spaces M), elen (Limits.cokernel (p.app b)) = 0 :=
    ⟨Transport.Frame.liftToModuleHom (M := M) (𝟙 _), @Transport.Frame.null_liftToModuleHom _ _ _ _ _ _ _ _ _ _ _ _ _ b ⟨fun _ _ e => (cancel_epi (𝟙 _)).1 e⟩⟩
  have null : QuaternionForms.Rk ⊤ (p.app b).hom.range = 0 := .trans (b := QuaternionForms.Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (_ ⧸ (p.app b).hom.range)) ⊥)
    (by rw [← Submodule.range_mkQ, ← Submodule.map_top (Submodule.mkQ _), QuaternionForms.Rk.map_left, Submodule.comap_bot, Submodule.ker_mkQ])
    ((objectLength_congr (ModuleCat.cokernelIsoRangeQuotient _)).symm.trans onto)
  simpa only [null, zero_add] using h.hom p

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Summit.Diagonal Summit.Diagonal.Seeds Summit.Model Far.Halves in
theorem coker_onto {K V W : Type} [OpField K] [AddCommGroup V] [AddCommGroup W] {_ : Module Kᵐᵒᵖ V} {_ : Module Kᵐᵒᵖ W} {σ : K →+* K} (f : V →ₛₗ[σ.op] W)
    (onto : Function.Surjective f) {U U'} (l : U ≤ Submodule.comap f U') : Rk ⊤ U' ≤ Rk ⊤ U :=
  (Rk.mono_left fun w _ => Submodule.subset_span ((onto w).imp fun _ => And.intro trivial)).trans
    ((Rk_image_le σ f.toAddMonoidHom (fun _ _ => f.map_smulₛₗ ..) .univ fun _ i => l i).trans (Rk.mono_left le_top))

open QuaternionForms in
theorem fills_moved {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (le : v ≤ ↑(b - a)) (h : FillsRow M v a b r) : FillsRow ((evenly X).turn.obj M) v a b r := by
  obtain ⟨u, fin, -, T, cT, h⟩ := h
  have turn (c : 𝕋.base.C) : (evenly X).turn.γ • ev (ev (ev (ev c))) = ev c := by simp only [mul_smul, (Compare.reorder_smul _).1]
  have fn (s) : X.self.fn ((evenly X).turn.ring s) = ev (ev (ev (X.self.fn s))) := by simp only [RingHom.comp_apply, (Compare.Twister.even X).comm]; rfl
  generalize (evenly X).turn = m at turn fn
  refine ⟨u, fin, Set.subset_univ _, _, cT.image m.γ, fun ι _ s c k => le_trans ?_ (h (s := (m.ring <| s ·)) (c := fun i => ev (ev (ev (c i)))) ⟨(m.mem <| k.1 ·),
    by simpa only [fn, map_sum, map_mul, Grand.Variety.map_ev] using ((k.2.map ev).map ev).map ev,
    fun x l i => smul_left_cancel m.γ (by rw [smul_mul', smul_mul', turn]; exact k.3 (move_eq (g := m.γ) m.γ.toEmbedding l (fun _ _ => rfl) ▸ lies_move m.γ.toEmbedding l) i)⟩)⟩
  refine coker_onto (m.into (M.obj b)) Function.surjective_id (sup_le (Submodule.span_le.2 (Set.forall_mem_image.2 fun x o => ?_)) bot_le)
  refine Submodule.mem_sup_left (M := (m.obj M).obj b) (Submodule.subset_span ⟨x, o, ?_⟩)
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [m.act_obj (X.self.sec_le le (k.1 i))]
  exact congrArg (fun y : 𝕋.base.C => MulOpposite.op y • (M.act a b (X.self.all.of (b - a) (m.ring (s i)))).hom x) (inv_smul_eq_iff.2 (turn _).symm)

def IsCapped {ι : Type} (𝒰 : Ultrafilter ι) {H : ι → (convex P).Convex} (𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self) (k N : ℕ) (C : ℝ) (p : ∀ i, Deg (H i)) (D₀ : ι → Set (P → ℝ))
    (t : ∀ i, Test (H i)) (σ : Ground H 𝕋 → ℝ) : Prop := ∀ (am : ∀ i, IsAmple (X.self.all.rich (H i)) (p i)) ⦃M : Ground H 𝕋⦄ ⦃D : ι → Set (P → ℝ)⦄ ⦃v : ∀ i, Deg (H i)⦄ ⦃B η δ a s : ℝ⦄,
  Ranks.IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ _ ∅)) N M → 0 < η → (∀ᶠ i : ι in 𝒰, AreSmall X.self (D i) ((k : ℝ)⁻¹ • p i)) →
  (∀ᶠ i : ι in 𝒰, ∃ (M' : _) (f : M i ⟶ M'), IsKilled k (p i) B (D i) M' ∧ ∀ n ∈ Finset.Icc 1 N, isoError (f.app (n • p i)) ≤ η ∧ Ranks.koszulHomologyLength₃ (am i).axes (M i) (n • p i) ≤ η) →
  δ ∈ Set.Ioc 0 (k : ℝ)⁻¹ → 0 ≤ a → η ≤ s → (∀ᶠ i : ι in 𝒰, D₀ i ⊆ D i ∧ Far.Fine.IsSlight X (p i) (v i) ∧ Far.Long.Caps X (t i) (D i) (p i) (v i) ((δ ^ 2 / 2)⁻¹ * √·) a ∧
    ∀ n ∈ Finset.Icc 1 k, FillsRow ((Transport.Frame.rowModuleFunctor _ _).obj (M i)) (v i) (n • p i - v i) (n • p i) (.ofReal η) ∧ len ((M i).obj (n • p i)) ≤ s) →
  |σ M| ≤ C * ((a + δ) * s + η)

variable (d) [NeZero d]

set_option maxHeartbeats 1600000 in
theorem exists_capped : ∃ k > (0 : ℕ), ∀ N > k + d, ∃ C > (0 : ℝ), ∀ {P P₀ ι : Type} [Divisors P] [Divisors P₀] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U}
    {𝒰 : Ultrafilter ι} {L : ι → Compare.Level X pull U} {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {t σ}, Reads 𝒰 L 𝕋 t σ →
    (∀ b, Ranks.IsRank 𝒰 (L := fun i => stage (𝕋 i) (L i).ample (kind _ _ ∅)) N (σ b)) → (∀ᶠ i : ι in 𝒰, (L i).IsProper) → Transport.Deep X 𝒰 t (L · |>.D) (L · |>.p) 1 →
    IsCapped 𝒰 𝕋 k N C (L · |>.p) (L · |>.D) t (σ true) := by
  obtain ⟨K, R, δ₀, p, bound⟩ := Far.Fine.exists_value d
  obtain ⟨b, rounds, b0⟩ := ((Far.Fine.exists_rounds (dial d).one (dial d).sum (dial d).all (dial d).w.o (2 * d + 3) R).and (eventually_gt_atTop 0)).exists
  obtain ⟨c, c0, bound⟩ := bound b b0
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨k, main, wide, l₁, l₂⟩ := ((exists_true (dial d).one (dial d).sum (dial d).all (dial d).w (dial d).K K).and
    ((eventually_ge_atTop (K + (d + 2))).and ((large δ₀⁻¹).and (large (tiny d (dial d).C)⁻¹)))).exists
  have k1 : (1 : ℝ) ≤ k := by norm_cast; omega
  have w0 : 0 ≤ Ranks.weight d := by unfold Ranks.weight; positivity
  refine ⟨k, by omega, fun N late => ⟨c * (k * (3 + Ranks.weight d)) + (c + 1) * (k * (1 + Ranks.weight d)) + c + N * N, by positivity, ?_⟩⟩
  rintro P P₀ ι _ _ X pull U 𝒰 L 𝕋 t σ ⟨μ, eq⟩ rank proper deep _ M D v B η δ a s ⟨m, fit⟩ pos small all ⟨δ0, δk⟩ a0 ηs good
  replace small := proper.and small
  replace deep : Transport.Deep X 𝒰 t D (L · |>.p) 1 := fun ω lim ε z => let ⟨κ, _, b, θ, x, y, k⟩ := deep lim ε z
    ⟨κ, _, b, θ, x, y, (k.and good).mono fun i k Y E f => k.1 ⟨f.1, f.2, f.3.1, fun Z m => f.3.2 Z (k.2.1 m)⟩⟩
  have _ (i) : Fact (X.IsBig (L i).H) := ⟨(L i).big⟩
  have _ (i) : Nonempty _ := ⟨M i⟩
  have even := (Compare.Twister.even X).isSound
  obtain ⟨M', all⟩ := skolem.1 all
  obtain ⟨f, all⟩ := skolem.1 all
  obtain ⟨Γ, h⟩ := skolem.1 <| (all.and small).mono fun i h => h.1.1.covers (L i).ample h.2.2 (η := η + Ranks.weight d * η)
    (fun n l => (Ranks.defect_le_add_of_isoError_le (f i) fun j o => by rw [IsAmple.axes_h, ← add_smul]; exact (h.1.2 _ (by clear * - l late o; grind)).1).2.trans
      (add_le_add (h.1.2 n (Finset.Icc_subset_Icc_right (by omega) l)).2 le_rfl)) (m := (evenly X).turn) ((even.trans even).trans even)
    fun z c => by simp only [RingHom.comp_apply, show (Compare.Twister.even X).ring z = z from evenly_central c]
  have short : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, len ((M' i).obj (n • (L i).p)) ≤ m + η := (all.and fit).mono fun i h n l =>
    (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 ((abs_len_sub_le ((f i).app _)).trans (h.1.2 n l).1)).2).trans (add_le_add (h.2 n l).1 le_rfl)
  have same (b) := (rank b).near f ⟨m, fit⟩ ⟨_, short.mono fun _ l n i => ⟨l n i, nofun⟩⟩ (all.mono fun _ l => Finset.sum_le_card_nsmul _ _ η (l.2 · · |>.1))
  have rows : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 k, len (((evenly X).turn.moved.obj (M' i)).obj (n • (L i).p)) ≤ s + η := (all.and good).mono fun i h n l =>
    (Compare.Mover.len_moved ..).trans_le ((sub_le_iff_le_add'.1 (abs_sub_le_iff.1 ((abs_len_sub_le ((f i).app _)).trans
      (h.1.2 n (Finset.Icc_subset_Icc_right (by omega) l)).1)).2).trans (add_le_add (h.2.2.2.2 n l).2 le_rfl))
  obtain ⟨Q, true', value, conv, x, probe⟩ := main (𝕋 := 𝕋) (fun i => (dial d).sharp (𝕋 i).base.flat (Exact.ample_level (L i) _)) (Γ := Γ) (m := (3 + Ranks.weight d) * s)
    (η := η + Ranks.weight d * η) (small.mono fun _ h => h.1.large)
    (by positivity) ⟨B, fun ω z => eventually_mem_nhdsWithin.mono fun θ o => h.mono fun i h x m => ⟨h.2.1 x m,
      (h.1 (v := θ • (L i).p) ((L i).ample.smul (one_pos.trans_le m.1)) (Divisors.smul_mem (le_of_lt o) (L i).ample.nef)).weaken z.le⟩⟩
    ((rows.and h).mono fun _ l => ⟨l.2.2.2, fun n i => (add_le_add (l.1 n (Finset.mem_Icc.2 i)) le_rfl).trans (by linarith only [ηs, mul_le_mul_of_nonneg_left ηs w0])⟩)
  have s0 := pos.trans_le ηs
  obtain ⟨ε, mε, least⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos)
    (nhdsWithin_le_nhds (((continuous_mul_const (x ⊔ k * ((3 + Ranks.weight d) * s))).tendsto 0).eventually_le_const (u := η) (by simpa)))).exists
  obtain ⟨i, read, prior, ⟨-, slight, caps, fills⟩, small, h, conv, ⟨tame, Q₀, e, has, probe⟩, size, rows, all⟩ := ((value (μ.rank true) (good.mono fun _ => And.left) (μ.reads true)).and <|
    (Far.Fine.tamed_of_deep deep mε).and <| good.and <| small.and <| h.and <| conv.and <| probe.and <| true'.size.and (rows.and all)).exists
  have am := Exact.ample_level (L i) (𝕋 i).base.flat
  have more : η + η ≤ k * (η + Ranks.weight d * η) := by
    grw [← w0, ← show (2 : ℝ) ≤ k by norm_cast; omega]; linarith only
  have key := bound (L i).ample slight (small_of_le small.2 (L i).ample.nef (inv_le_of_inv_le₀ p l₁)) ⟨δ0, δk.trans (inv_le_of_inv_le₀ p l₁)⟩ a0 caps prior h.1 conv
    (e ▸ rounds (L i).big ((dial d).sharp _ am) (small_of_le (Y := (𝕋 i).base.flat) small.2 am.nef (inv_le_of_inv_le₀ (tiny_spec (dial d).one).1 l₂)) ((isThick_iff am).2 has.1) has probe)
    (x := x ⊔ k * ((3 + Ranks.weight d) * s)) (fun θ o => (tame θ o).trans (mul_le_mul_of_nonneg_right le_sup_left (Real.rpow_nonneg o.1.le _))) (by positivity)
    ⟨by positivity, le_sup_right⟩ size fun n o => by
      have o' := Finset.mem_Icc.2 ⟨o.1, o.2.trans wide⟩
      refine ⟨fills_spaces (fills_moved (by rw [sub_sub_cancel]) (Far.Fine.Fills.mono ((fills n o').1.near (f i)) le_rfl le_rfl ?_)), ?_⟩
      · grw [QuaternionForms.Rk.eq_zero le_rfl, zero_add, (all.2 n (Finset.Icc_subset_Icc_right (by omega) o')).1, ← ENNReal.ofReal_add pos.le pos.le, more]
      grw [rows n o', ηs]; linarith only [le_mul_of_one_le_left s0.le k1]
  have plus : |σ true M' - Transport.value (t i) (Q i)| ≤ k * (η + Ranks.weight d * η) := eq ▸ read
  replace same := same true
  simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at same
  linarith only [key, mul_le_mul_of_nonneg_left least c0.le, (abs_sub_abs_le_abs_sub ..).trans plus, (abs_sub_abs_le_abs_sub ..).trans same,
    show 0 ≤ c * (k * (3 + Ranks.weight d)) * η + ((c + 1) * (k * (1 + Ranks.weight d)) + c + N * N) * ((a + δ) * s) by positivity]

end FormsAsCovers.Summit.Robustness.Join
