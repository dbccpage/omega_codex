import Gln.GaussianModel.Arakelov.Currents.Fubini
import Gln.GaussianModel.Arakelov.Currents.CycleModels.ToricProducts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace Arakelov.Current.Infinite
open Filter Topology Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus Submodule
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
open Fintype (card)
variable {σ ι A σ' ι' A' σ'' ι'' A'' X F R E M : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype σ'] [Fintype ι'] [DecidableEq ι']
  [Nonempty ι'] [CommRing A'] [Algebra ℂ A'] [Fintype σ''] [Fintype ι''] [DecidableEq ι''] [Nonempty ι''] [CommRing A''] [Algebra ℂ A''] [OpField F] [OpField R] [Algebra Qbar F]
  [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {Y' : Locus σ' ι' A'} {Y'' : Locus σ'' ι'' A''} {τ : Maass.Scale} [dvd : Divisible τ]
  {𝔓 : Infinite τ γ E} {P : Sample X Y τ} {U : Region X} {p : Y.Map Y'} {q : Y.Map Y''} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [Module E M] [SMulCommClass E (𝒪 E)ᵐᵒᵖ M]
  {D : MetrisedLineBundle σ ι}

theorem _root_.Arakelov.Locus.ScalarPowerAction.eventually_sum {B : Type} [Ring B] {ℬ : Graded _ B} {r} {x : ℬ.Axes r} (φ : Y.ScalarPowerAction R E τ x) (j : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {T : ℬ.Mod (𝒪 E)ᵐᵒᵖ} {m : ℕ}
    {e : Fin j → MetrisedLineBundle σ ι} {u : _ → A}, T.Regular x (Y.ball n) → 0 < m → (∀ k, Y.Sec (m • e k) (u k)) → (∀ k, e k ∈ Y.ball 1) →
      (∀ v, ∃ k, Real.exp (m * (e k).2 v.1) ≤ ‖Y.ev v (u k)‖) → ∀ a ∈ Y.ball 3, ∀ z, ∃ y : ∀ k, T (a - e k), ∑ k, T.act _ a (φ.ring fun i => u k ^ (τ.N i / m)) (y k) = z := by
  let c := j * card σ + 1
  filter_upwards [eventually_ge_atTop (3 + j + j + Graded.Axes.reach r (2 * c))] with n big T m e u reg pos sec ball large a mem z
  have small k : Y.Small (e k) fun i : τ => u k ^ (τ.N i / m) := .of_sec ((dvd.out m pos).mono fun _ d => ((sec k).pow _).cast (by rw [smul_smul, Nat.div_mul_cancel d]))
  have sum (V : Finset _) : ∑ k ∈ V, e k ∈ Y.ball j := ball_le (V.cons_induction (motive := fun V => ∑ k ∈ V, e k ∈ Y.ball #V) (const_mem_ball 0)
    fun k _ _ h => by rw [sum_cons, add_comm, card_cons]; exact ball_succ h (ball k)) (card_finset_fin_le V)
  obtain ⟨z, rfl⟩ := (T.bijective_act_one (sub_add_cancel a (∑ k, e k))).2 z
  have := x.koszulExact (a := a - ∑ k, e k) reg (fun k => φ.central (small k) ⟨_, ball k⟩) (c := 2 * c) (by omega) (fun _ _ i => by
    obtain ⟨f, s, eq⟩ := φ.form i
    obtain ⟨g, s, sum⟩ := multiple_fixed (n := c) dvd.out pos sec large (fun k => (ball k).2.cast) (by simp [c]) ((Y.small τ).pow_mem s _)
    exact ⟨_, fun k => φ.mem (s k) (sub_mem (nsmul_mem unit_mem _) ⟨_, ball k⟩) |> (Graded.cast · (by simp [φ.unit])), fun _ _ _ _ _ m => congrArg (T.act _ _ · m) <| by
      simpa [eq] using (φ.congr (f := ∑ k, (fun i => u k ^ (τ.N i / _)) * g k) (g := f ^ (2 * c)) (by simpa using sum)).symm⟩)
    fun V q l => by rw [φ.unit]; exact ball_mono (Locus.ball_add (Locus.ball_add (Locus.ball_sub mem (sum _)) (sum V)) (nsmul_unit_mem q)) (by norm_cast; omega)
  obtain ⟨y, eq⟩ := LinearMap.mem_range.1 <| @this (Pi.single univ z) <| funext fun V => (T.koszul_apply ..).trans <| sum_eq_zero fun k _ => by
    simp [Pi.single_eq_of_ne (show V.erase k ≠ univ from fun e => notMem_erase k V (e ▸ mem_univ k))]
  have deg k : a - ∑ k, e k + ∑ k ∈ univ.erase k, e k = a - e k := by simp
  refine ⟨fun k => RamanujanBound.Koszul.sign k univ • T.act _ _ 1 (y (univ.erase k)), .trans ?_ (congrArg _ ((congrFun eq univ).trans (Pi.single_eq_same ..)))⟩
  simp only [T.koszul_apply, map_sum, map_zsmul, T.act_act_one (deg _), T.act_one_act (sub_add_cancel ..)]

namespace Space
variable (S : 𝔓.Space M Y) {L : MetrisedLineBundle σ ι → Submodule (𝒪 E)ᵐᵒᵖ M}

variable {S}

theorem Stable.koszulHomologySize_form_le (h : S.Stable (Y.singles τ) L) (μ) {r c e ε} {t : Fin r → τ → A} (pos : 0 < c) (m : e ∈ Y.bounded) (s : ∀ k, Y.Small e (t k))
    (k : ∀ j, Y.Multiple (fun _ => e) (c • .unit) t (Y.seq τ j ^ c)) (l : ∀ m ≤ r, ∀ n ≤ Graded.Axes.reach (card σ) c, koszulHomologySize μ S.axis L .unit (D + m • e + n • .unit) ≤ ε) :
    koszulHomologySize μ (fun k => S.form ⟨_, ((s k).mem m).1⟩) L e D ≤ Graded.Axes.loss (card σ) c * 2 ^ card (Fin r) * ε :=
  Current.koszulHomologySize_le μ pos (fun j => h.mem ((Y.frame τ).mem j)) (fun k => h.mem ((s k).mem m)) (fun j =>
    let ⟨g, m, e⟩ := (k j).mem (nsmul_mem unit_mem _) fun _ => m; ⟨fun k => ⟨_, (m k).1⟩, fun k => h.mem (m k), Subtype.ext (by simpa using! e)⟩) (by simpa using l)

def push (S : 𝔓.Space M Y) (p : Y.Map Y') (h : ∃ c > 0, ∀ j, Y.Multiple (fun _ => p.pull .unit) (c • .unit) (p.ring <| Y'.seq τ · ·) (Y.seq τ j ^ c)) : 𝔓.Space M Y' where
  form := S.form.comp (p.single.restrict _ _ fun _ => p.tame)
  comm _ := S.comm _
  varpi {t} _ m l := by
    rw [← S.varpi ((small_varpi t).mem const_mem).1 m l]
    refine congrArg (S.form · m) (Subtype.ext ?_)
    exact (congrArg Germ.ofFun (funext fun i => p.ring.commutes (Real.exp (-t * τ.N i))))
  faithful m z := let ⟨c, _, h⟩ := h; mem_of_pow (z := S.axis) (L := fun _ : ℤ => ⊥) (u := 1) (a := 0) (by simp) (fun _ _ => S.commute ..) _ (fun _ => c) (Nat.lt_succ_self _)
    (fun _ _ => S.faithful) fun j => by
      obtain ⟨g, i, e⟩ := (h j).mem (nsmul_mem unit_mem _) fun _ => p.bounded unit_mem
      rw [← map_pow, show _ ^ c = (∑ k, ⟨_, (i k).1⟩ * ⟨_, p.tame ((Y'.frame τ).mem k).1⟩ : Y.tame τ) from Subtype.ext (by simpa [mul_comm (g _)] using! e.symm), map_sum, LinearMap.sum_apply]
      exact sum_eq_zero fun k _ => by rw [map_mul]; exact (congrArg (S.form _) (z k)).trans (map_zero _)

theorem Stable.push (s : S.Stable (Y.singles τ) L) (h) (e) : (S.push p h).Stable (Y'.singles τ) fun D => L (p.pull D + e) :=
  ⟨And.left, fun i a m k => by simpa only [map_add, add_right_comm _ e] using! s.mem (p.single_mem i) _ m k⟩

theorem koszulHomologySize_pull (μ h e D) : koszulHomologySize μ (S.push p h).axis (fun D => L (p.pull D + e)) .unit D = koszulHomologySize μ (fun j => S.form ⟨_, p.tame ((Y'.frame τ).mem j).1⟩) L (p.pull .unit) (p.pull D + e) :=
  koszulHomologySize_congr _ fun _ _ => by rw [map_add, map_nsmul, add_right_comm]

def Closed (S : 𝔓.Space M Y) (L : MetrisedLineBundle σ ι → Submodule (𝒪 E)ᵐᵒᵖ M) (n : ℕ) : Prop := S.Stable (Y.singles τ) L ∧ ∀ D ∈ Y.ball n, IsExact S.axis L .unit D

variable (Y 𝔓) in
theorem eventually_mem (w : ℕ) : ∀ᶠ n in atTop, ∀ {X} {S : 𝔓.Space (X → E) Y} {K}, S.Closed K n → ∀ D ∈ Y.ball w, ∀ v,
    (∀ f (h : f ∈ (Y.singles τ).deg ((w + 1) • .unit - D)), S.form ⟨f, h.1⟩ v ∈ K ((w + 1) • .unit)) → v ∈ K D := by
  let c := (card σ + 1) * (2 * w + 1)
  filter_upwards [eventually_ge_atTop (w + ∑ _j : Fin (card σ + 1), c)] with n big X S K k D m v h
  obtain ⟨t, s, d⟩ := exists_divide (τ := τ) m
  refine mem_of_pow (z := S.axis) (fun j => k.1.mem ((Y.frame τ).mem j)) (fun _ _ => S.commute ..) _ (fun _ => c) (Nat.lt_succ_self _)
    (fun j _ _ => (k.2 _ (ball_mono (ball_add m (nsmul_unit_mem j)) (by norm_cast; omega))).mem (fun _ _ => S.commute ..) S.faithful) fun j => ?_
  obtain ⟨g, r, e⟩ := d j
  rw [← map_pow, show _ ^ c = (∑ k, ⟨_, (r k).1⟩ * ⟨_, (s k).1⟩ : Y.tame τ) from Subtype.ext (by simpa [mul_comm (g _)] using! e.symm), map_sum, LinearMap.sum_apply]
  exact sum_mem fun j _ => by rw [map_mul]; exact (congrArg K (by unfold c; module)).le (k.1.mem (r j) _ _ (h _ (s j)))

variable (Y 𝔓) in
theorem eventually_le : ∀ᶠ n in atTop, ∀ {X} {S : 𝔓.Space (X → E) Y} {L K}, S.Closed L n → S.Closed K n → L (3 • .unit) ≤ K (3 • .unit) → ∀ D ∈ Y.ball 2, L D ≤ K D :=
  (eventually_mem Y 𝔓 2).mono fun _ H _ _ L _ h k l D m v i => H k D m v fun _ s => l ((congrArg L (add_sub_cancel ..)).le (h.1.mem s _ v i))

end Space

def Odd (𝔓 : Infinite τ γ E) (U : Region X) : Prop := Disjoint (𝔓.owner ⁻¹' .range (half 0)) U.sites

namespace Model
variable {w : ℕ} {L : ℚ → Lat X E} (N : 𝔓.Model P U w L) (o : 𝔓.Odd U)
include o

theorem fixed : 𝔓.Fixed (half 0) N.obj := fun t a _ => (N.spans a).mul_mem (a := fun _ => 𝔓.consts _ t) fun v m r =>
  Set.mem_of_eq_of_mem (s := N.obj a) (funext fun x => ((𝔓.consts_lie _ t).apart (r.1.apply x) o).commute) (smul_mem _ (op (𝒪.mk _ (𝔓.const _))) m)

abbrev mod := N.stable.mod (N.fixed o)

theorem isLattice : (𝔓.tensorScalarPowerAction Y).IsLattice (N.mod o) := N.stable.isLattice _ N.embeds

theorem regular {n : ℕ} (l : n ≤ w) : (N.mod o).Regular ((Y.frame τ).tensor R) (Y.ball n) :=
  Graded.Mod.regular_iff.2 fun _ m => (N.stable.koszulHomologySize_mod ..).trans (N.exact _ (ball_le m l))

theorem isVolume (l : radius σ (card σ) ≤ w) : Y.IsVolume (volume (N.mod o)) (rank (N.mod o)) := (N.isLattice o).isVolume (N.regular o l)

theorem act_one {a b} (h : Y.Below a b) (m) : Subtype.val ((N.mod o).act a b 1 m) = m.1 :=
  (N.stable.mod_act _ (f := 1) ((Small.one.mono (by simpa using h.le) (by simp [h.fst])).mem (sub_mem h.2 h.1)) 1 m).trans ((Space.form_one ..).trans (by simp))

theorem volume_sub {a b} (h : Y.Below a b) : .ofReal (volume (N.mod o) b - volume (N.mod o) a) = Len (N.obj b) (N.obj a) := by
  rw [(N.isLattice o).volume_sub h, ENNReal.ofReal_toReal ((N.isLattice o).gap_ne_top h), ← Len.top_comap_subtype (N.obj b)]
  rw [gap, show ((N.mod o).act a b 1).range = (N.obj a).comap (N.obj b).subtype from
    Submodule.ext fun m => ⟨fun ⟨v, e⟩ => e ▸ Set.mem_of_eq_of_mem (s := N.obj a) (N.act_one o h v) v.2, fun i => ⟨⟨_, i⟩, Subtype.ext (N.act_one o h _)⟩⟩]

theorem mono {a b} (h : Y.Below a b) : N.obj a ≤ N.obj b := fun v i => Set.mem_of_eq_of_mem (N.act_one o h ⟨v, i⟩).symm (Subtype.prop _)

theorem mulϖ_eq (m : D ∈ Y.bounded) {t} (l : 0 ≤ t) : mulϖ t (N.obj D) = N.obj (D - .const t) := by
  obtain ⟨D, i, rfl⟩ : ∃ E ∈ Y.bounded, E + .const t = D := ⟨_, sub_mem m const_mem, sub_add_cancel ..⟩
  rw [add_sub_cancel_right, ← map_subtype_top (N.obj (D + _)), ← map_mulϖ, ← (N.obj D).range_subtype]
  exact (congrArg _ ((N.isLattice o).range_const i l).symm).trans ((LinearMap.range_comp ..).symm.trans (congrArg _ (LinearMap.ext (N.act_one o (below_const i l)))))

theorem rank_eq (m : D ∈ Y.bounded) : .ofReal (rank (N.mod o) D.1) = Rk (N.obj D) ⊥ :=
  (ENNReal.ofReal_toReal ((N.embeds _ (degree_mem _)).rk_ne_top _ _)).trans (((N.isLattice o).rk_eq (degree_mem _) m rfl).trans (Rk.top_bot_subtype _))

theorem tendsto (l) (m : D ∈ Y.ball 1) {f} (s : Y.Smooth f) (pos : 0 ≤ f) :
    Tendsto (fun n : ℕ => Len (N.obj D) (N.obj (D - (0, (n : ℚ)⁻¹ • f))) / .ofReal (n : ℝ)⁻¹) atTop (𝓝 (.ofReal ((N.isVolume o l).measure D f))) := by
  have := ((N.isVolume o l).tendsto (f := -f) (ball_inner m) (s.comp fun _ => contDiff_neg.contDiffAt)).neg
  rw [map_neg, neg_neg] at this
  refine (ENNReal.tendsto_ofReal this).congr' ((eventually_gt_atTop 0).mono fun n _ => ?_)
  dsimp only
  rw [← N.volume_sub o ⟨sub_mem ⟨_, m⟩ (by simpa using Y.bounded.smul_mem (n : ℚ)⁻¹ (Smooth.mem (D := (0, f)) s)), ⟨_, m⟩, by simp, fun v => sub_le_self _ (div_mem n ⟨pos v, le_rfl⟩).1⟩,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; simp [Locus.slope, fwdDiff, sub_eq_add_neg D]; ring

end Model

theorem eventually_obj (𝔓 : Infinite τ γ E) (s : Splits p q) : ∀ᶠ n in atTop, ∀ {X} {U V W : Region X} {P : Sample X Y τ} {P' L L' w w'} (N : 𝔓.Model P W w L) (N' : 𝔓.Model P' U w' L') (M),
    n ≤ w → n ≤ w' → U.Apart V → P.Over p P' → ∀ e ∈ Y.ball 3, N.obj (p.pull (3 • .unit) + e) = U.times V (N'.obj (3 • .unit)) M →
      ∀ D ∈ Y'.ball 2, N.obj (p.pull D + e) = U.times V (N'.obj D) M := by
  obtain ⟨⟨k, H⟩, c, pos, divide⟩ := (Space.eventually_le Y' 𝔓).exists, s.multiple_left (τ := τ)
  filter_upwards [eventually_ge_atTop (k + 3 + (card σ' + 1) + Graded.Axes.reach (card σ) c)] with n big X U V W P P' L L' w w' N N' M _ _ d a e m eq D i
  have same : (𝔓.space P).push p ⟨c, pos, divide⟩ = 𝔓.space P' := by unfold Space.push; congr 1; ext1 f; exact congrArg (LinearMap.mulLeft _) (a.act f.1)
  have h : (𝔓.space P').Closed (fun D => N.obj (p.pull D + e)) k := same ▸ ⟨N.stable.push _ e, fun D i => (Space.koszulHomologySize_pull ..).trans <| bot_unique <|
    (N.stable.koszulHomologySize_form_le _ pos (p.bounded unit_mem) (fun j => p.small ((Y'.isAxes_seq τ).small j)) divide fun j _ n _ => (N.exact _ (ball_mono (ball_add (ball_add
      (ball_add (p.ball (by simp) i) m) (ball_nsmul (p.ball (by simp) unit_mem_ball) j)) (nsmul_unit_mem n)) (by norm_cast; omega))).le).trans (mul_zero _).le⟩
  have k : (𝔓.space P').Closed (fun D => U.times V (N'.obj D) M) k := ⟨⟨And.left, fun i a _ => Region.mul_mem_left (N'.inside.act i.1) (N'.stable.mem i a)⟩,
    fun D i => d.isExact (fun j => N'.inside.act ((Y'.frame τ).mem j).1) N'.spans M (N'.exact D (ball_le i (by omega)))⟩
  exact (H h k eq.le D i).antisymm (H k h eq.ge D i)

theorem eventually_fubini (𝔓 : Infinite τ γ E) (s : Splits p q) (sp : p.Smooth) (sq : q.Smooth) : ∀ᶠ w in atTop, ∀ {X} {U V W : Region X} {P : Sample X Y τ} {P' P'' L L' L''}
    (N : 𝔓.Model P W w L) (N' : 𝔓.Model P' U w L') (N'' : 𝔓.Model P'' V w L'') (o o' o'' l l' l''), U.Apart V → P.Over p P' → P.Over q P'' → L 3 = U.times V (L' 3) (L'' 3) →
      ∀ a ∈ Y'.ball 1, ∀ b ∈ Y''.ball 1, p.pull a + q.pull b ∈ Y.ball 1 → ∀ f g, Y'.Smooth f → Y''.Smooth g →
        (N.isVolume o l).measure (p.pull a + q.pull b) (f ∘ p.fn * g ∘ q.fn) = (N'.isVolume o' l').measure a f * (N''.isVolume o'' l'').measure b g := by
  filter_upwards [𝔓.eventually_obj s, 𝔓.eventually_obj s.symm, (𝔓.tensorScalarPowerAction Y).eventually_sum 3, eventually_ge_atTop 3] with w left right sum big X U V W P P' P'' L L' L'' N N' N'' o o' o''
    l l' l'' d hp hq eq a ma b mb m f g
  have eq a (i : a ∈ Y'.ball 2) b (j : b ∈ Y''.ball 2) : N.obj (p.pull a + q.pull b) = U.times V (N'.obj a) (N''.obj b) := by
    refine left N N' _ le_rfl le_rfl d hp _ (q.ball (by simp) (ball_mono j (by norm_num))) ?_ a i
    rw [add_comm, d.times_comm]
    refine right N N'' _ le_rfl le_rfl d.symm hq _ (p.ball (by simp) (nsmul_unit_mem 3)) ?_ b j
    rw [map_nsmul, map_nsmul, ← smul_add, s.symm.unit, ← d.times_comm]
    simpa only [← natCast_zsmul, N.agree (3 : ℕ) (by simpa), N'.agree (3 : ℕ) (by simpa), N''.agree (3 : ℕ) (by simpa)] using! eq
  have top := eq a (ball_mono ma one_le_two) b (ball_mono mb one_le_two)
  have fin := (N.rank_eq o ⟨_, m⟩).symm.trans_ne ENNReal.ofReal_ne_top
  refine (N.isVolume o l).measure_mul _ _ sp sq (ball_inner m) (ball_inner ma) (ball_inner mb) ?_ fun f F g G u v => ?_
  · have := congr(($(d.rk (N'.spans a) (N''.spans b))).toReal)
    simpa [← top, ← N.rank_eq o ⟨_, m⟩, ← N'.rank_eq o' ⟨_, ma⟩, ← N''.rank_eq o'' ⟨_, mb⟩, Locus.rank, Graded.Mod.len_nonneg] using this
  set H := F ∘ p.fn * G ∘ q.fn
  have sH : Y.Smooth H := (sp u.2).mul (sq v.2)
  have mH x : H x ∈ Set.Icc 0 1 := unitInterval.mul_mem (u.mem _).2 (v.mem _).2
  rw [← ENNReal.ofReal_le_ofReal_iff ((map_zero _).ge.trans (IsVolume.measure_mono _ (ball_inner m) (.const 0) sH (mH · |>.1))),
    ENNReal.ofReal_mul ((map_zero _).ge.trans (IsVolume.measure_mono _ (ball_inner ma) (.const 0) u.1 (u.mem · |>.1.1)))]
  refine le_of_tendsto (ENNReal.Tendsto.mul (N'.tendsto o' l' ma u.1 (u.mem · |>.1.1)) (by simp) (N''.tendsto o'' l'' mb v.1 (v.mem · |>.1.1)) (by simp)) ?_
  filter_upwards [eventually_div (Smooth.mem (D := (0, f)) u.1) one_pos, eventually_div (Smooth.mem (D := (0, g)) v.1) one_pos] with n nf ng
  have ia : a - (0, (n : ℚ)⁻¹ • f) ∈ Y'.ball 2 := one_add_one_eq_two (R := ℚ) ▸ Locus.ball_sub ma nf
  have ib : b - (0, (n : ℚ)⁻¹ • g) ∈ Y''.ball 2 := one_add_one_eq_two (R := ℚ) ▸ Locus.ball_sub mb ng
  have lf x := div_mem n (u.mem x).1
  have lg x := div_mem n (v.mem x).1
  refine (mul_le_mul' (ENNReal.div_le_of_le_mul' (Len_le_mul_share ((N'.mulϖ_eq o' ⟨_, ma⟩ (by simp)).trans_le (N'.mono o' ⟨sub_mem ⟨_, ma⟩ const_mem, ⟨_, ia⟩, rfl,
    fun x => sub_le_sub_left ((lf x).2.trans (by simp [Rat.smul_def])) _⟩)))) (ENNReal.div_le_of_le_mul' (Len_le_mul_share ((N''.mulϖ_eq o'' ⟨_, mb⟩ (by simp)).trans_le
    (N''.mono o'' ⟨sub_mem ⟨_, mb⟩ const_mem, ⟨_, ib⟩, rfl, fun x => sub_le_sub_left ((lg x).2.trans (by simp [Rat.smul_def])) _⟩))))).trans ?_
  have lim (K K' : Lat X E) := (tendsto_share_mulϖ (X := K) (Y := K') 0).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, by simp⟩)
  simp only [mulϖ_zero] at lim
  refine ENNReal.mul_le_of_forall_lt fun x lx y ly => ge_of_tendsto (N.tendsto o l m sH (mH · |>.1)) ?_
  filter_upwards [(lim ..).eventually_const_le lx, (lim ..).eventually_const_le ly, eventually_gt_atTop 0, eventually_div (Smooth.mem (D := (0, H)) sH) one_pos,
    eventually_div (Smooth.mem (D := (0, 1 - H)) ((Smooth.const 1).sub sH)) one_pos] with k lx ly pos nH nK
  have k0 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by simp
  have le := d.share_le (N'.spans a) (N''.spans b) (N'.mono o' ⟨⟨_, ia⟩, ⟨_, ma⟩, by simp, fun x => sub_le_self _ (lf x).1⟩)
    (N''.mono o'' ⟨⟨_, ib⟩, ⟨_, mb⟩, by simp, fun x => sub_le_self _ (lg x).1⟩) k0
  rw [← top, ← eq _ ia b (ball_mono mb one_le_two), ← eq a (ball_mono ma one_le_two) _ ib, map_sub, map_sub, sub_add_eq_add_sub, ← add_sub_assoc] at le
  generalize p.pull a + q.pull b = D at *
  have level := (N.embeds D ⟨_, m⟩).level (t := (k : ℝ)⁻¹) ⊤
  rw [← Len.map_eq (N.obj D).injective_subtype, map_mulϖ, map_subtype_top, Rk.top_bot_subtype] at level
  grw [ENNReal.le_div_iff_mul_le (by simp [pos.ne']) (by simp), lx, ly, mul_comm]
  refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) fin) (le_self_add.trans le)) (le.trans ?_)
  grw [← level, Len.triangle _ (N.obj (D - (0, (k : ℚ)⁻¹ • H))), add_comm]
  refine add_le_add ((Len.mono_left fun z i => ?_).trans (Len.self_sup ..).le) le_rfl
  let e : Fin 3 → _ := ![(k : ℚ)⁻¹ • (1 - H), ((n : ℚ)⁻¹ • f) ∘ p.fn, ((n : ℚ)⁻¹ • g) ∘ q.fn]
  have he j : (0, e j) ∈ Y.ball 1 ∧ ∀ x, 0 ≤ e j x := by
    fin_cases j
    exacts [⟨nK, fun x => (div_mem k ⟨sub_nonneg.2 (mH x).2, le_rfl⟩).1⟩, ⟨by simpa [Map.pull_eq] using! p.ball zero_le_one nf, fun _ => (lf _).1⟩,
      ⟨by simpa [Map.pull_eq] using! q.ball zero_le_one ng, fun _ => (lg _).1⟩]
  have b : D - (0, (k : ℚ)⁻¹ • H) ∈ Y.ball 3 := ball_mono (Locus.ball_sub m nH) (by norm_num)
  obtain ⟨y, eq⟩ := sum (e := (0, e ·)) (u := 1) (N.regular o le_rfl) one_pos (fun j => Sec.one.mono (by simp [he])) (he · |>.1) (fun x => by
    by_contra! h
    have h j : 0 < e j x := by simpa using h j
    exact (h 0).ne' (by simp [e, H, u.one _ (pos_of_smul_pos_left (a := (n : ℚ)⁻¹) (h 1) (by simp)), v.one _ (pos_of_smul_pos_left (a := (n : ℚ)⁻¹) (h 2) (by simp))])) _ b ⟨z, i⟩
  have c j := Y.bounded.sub_mem ⟨_, b⟩ ⟨_, (he j).1⟩
  have eq : ∑ j, (N.mod o).act _ _ 1 (y j) = _ := .trans (sum_congr rfl fun j _ => congrArg ((N.mod o).act _ _ · (y j)) (by simp [← Pi.one_def])) eq
  rw [show z = _ from congr(($eq).1).symm.trans ((Submodule.coe_sum ..).trans (sum_congr rfl fun j _ => N.act_one o ⟨c j, ⟨_, b⟩, by simp, by simp [he]⟩ _)), Fin.sum_univ_three, add_assoc]
  refine add_mem_sup ((N.mulϖ_eq o ⟨_, m⟩ k0).ge (N.mono o ⟨c 0, sub_mem ⟨_, m⟩ const_mem, by simp, fun x => le_of_eq (by simp [e, Rat.smul_def]; ring)⟩ (y 0).2)) (add_mem_sup
    (N.mono o ⟨c 1, sub_mem ⟨_, m⟩ (p.bounded ⟨_, nf⟩), ?_, ?_⟩ (y 1).2) (N.mono o ⟨c 2, sub_mem ⟨_, m⟩ (q.bounded ⟨_, ng⟩), ?_, ?_⟩ (y 2).2)) <;>
    first | exact fun x => sub_le_sub_right (sub_le_self _ (div_mem k (mH x)).1) _ | simp [Map.pull_eq]

end Arakelov.Current.Infinite
