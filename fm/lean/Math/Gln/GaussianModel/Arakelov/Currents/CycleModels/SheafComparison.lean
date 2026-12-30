import Gln.GaussianModel.Arakelov.Currents.CycleModels.AdditiveFunctions
import Gln.GaussianModel.Arakelov.Currents.CycleModels.Untwisting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current.Infinite
open Filter Topology Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
open GaussianVarieties.Jets (kos kos_apply)
open Fintype (card)
variable {σ ι A σ' ι' A' F R E X : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype σ'] [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
  [CommRing A'] [Algebra ℂ A'] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {Y' : Locus σ' ι' A'}
  {τ : Maass.Scale} [Divisible τ] {𝔓 : Infinite τ γ E} {a b : ι → ℚ} {n r w : ℕ} {H H' : 𝔓.Host Y} {S : Sheaf H} {T : Sheaf H'} {ε : ℝ} {φ : ∀ ⦃H : 𝔓.Host Y⦄, Sheaf H → (ι → ℚ) → ℝ}

variable (H H') in
structure Link where
  map : H.M →ₗ[(𝒪 E)ᵐᵒᵖ] H'.M
  injective : Injective map
  form (f m) : map (H.space.form f m) = H'.space.form f (map m)
  const (t m) : map (𝔓.consts (half 0) t • m) = 𝔓.consts (half 0) t • map m

abbrev Link.hom (u : Link H H') (h : ∀ D, ∀ m ∈ S.obj D, u.map m ∈ T.obj D) : S.Hom T := ⟨u.map, u.form, u.const, h⟩

namespace Sheaf

variable (S) in
@[simps] def map (u : Link H H') : Sheaf H' := ⟨(S.obj · |>.map u.map), ⟨And.left, fun h _ _ ⟨m, i, e⟩ => ⟨_, S.stable.mem h _ m i, e ▸ u.form ..⟩⟩,
  fun t _ _ ⟨m, i, e⟩ => ⟨_, S.fixed t _ m i, e ▸ u.const ..⟩, fun D m => (S.embeds D m).of _ (Submodule.equivMapOfInjective _ u.injective _).symm.injective⟩

theorem defect_map (u : Link H H') : (S.map u).defect a = S.defect a := by
  rw [defect, koszulHomologySize, show chains _ (S.map u).obj .unit (a, 0) = (chains (Fin (card σ + 1)) S.obj .unit (a, 0)).map (u.map.compLeft _) by ext; simp [funext_iff, Classical.skolem, forall_and]]
  exact Rk.homology_map (fun _ => by ext; simp [kos_apply, u.form]) u.injective.comp_left

variable (S) in
theorem volume_sub {a b} (h : Y.Below a b) : volume S.mod b - volume S.mod a = (Len (S.obj b) (S.obj a)).toReal := by
  have e m : Subtype.val (S.mod.act a b 1 m) = m.1 :=
    (S.stable.mod_act _ (f := 1) ((Small.one.mono (by simpa using h.le) (by simp [h.fst])).mem (sub_mem h.2 h.1)) 1 m).trans ((Space.form_one ..).trans (by simp))
  rw [S.isLattice.volume_sub h, ← Len.top_comap_subtype (S.obj b), gap, show (S.mod.act a b 1).range = (S.obj a).comap (S.obj b).subtype from
    Submodule.ext fun m => ⟨fun ⟨v, k⟩ => k ▸ Set.mem_of_eq_of_mem (s := S.obj a) (e v) v.2, fun i => ⟨⟨_, i⟩, Subtype.ext (e _)⟩⟩]

theorem rank_map (u : Link H H') : (S.map u).rank a = S.rank a := by rw [rank, rank, ← Rk.map_eq u.injective, Submodule.map_bot]; rfl

theorem Hom.rk_eq (i : S.Hom T) (inj : Injective i.map) : Rk (T.obj (a, 0)) ((S.obj (a, 0)).map i.map) = .ofReal (T.rank a - S.rank a) := by
  rw [i.rank_eq inj, add_sub_cancel_right, ENNReal.ofReal_toReal (T.rk_ne_top le_rfl _)]

theorem rk_eq {T : Sheaf H} (l : S.obj ≤ T.obj) : Rk (T.obj (a, 0)) (S.obj (a, 0)) = .ofReal (T.rank a - S.rank a) := by simpa using (Hom.incl l).rk_eq injective_id

theorem rank_mono {T : Sheaf H} (l : S.obj ≤ T.obj) (a) : S.rank a ≤ T.rank a := by simp [(Hom.incl l).rank_eq injective_id]

theorem defect_le {T : Sheaf H} (l : S.obj ≤ T.obj) : S.defect a ≤ T.defect a + ∑ V : Finset (Fin (card σ + 1)), .ofReal (T.rank (a + #V) - S.rank (a + #V)) :=
  (Rk.triangle _ ((chains _ T.obj .unit (a, 0)).map (kos H.space.axis)) _).trans (add_le_add (Rk.mono_left (inf_le_inf_right _ (Submodule.pi_mono fun _ _ => l _)))
    ((Rk.map_le ..).trans_eq ((Rk.pi ..).trans (sum_congr rfl fun V _ => by rw [← natCast_zsmul, add_units, rk_eq l, Int.cast_natCast]))))

theorem Adds.mono (h : Adds φ n) (l : n ≤ w) : Adds φ w := ⟨h.shift, fun i g _ p q k => h.add' i g p q fun t m => k t (m.trans (mod_cast l))⟩

theorem Adds.hom (h : Adds φ n) (i : S.Hom T) (inj : Injective i.map) (p : S.Good (a - n)) (q : T.Good (a - n)) (e : ∀ b ≥ a - n, T.rank b = S.rank b) : φ T a = φ S a :=
  h.congr i inj fun _ l => ⟨p _ (sub_le_add l), q _ (sub_le_add l), by simp [i.rk_eq inj, e _ (sub_le_add l)]⟩

theorem adds_rank_at {t : ℚ} (l : |t| ≤ n) : Adds (fun (H : 𝔓.Host Y) (S : Sheaf H) a => S.rank (a + t • 1)) n := ⟨by simp [rank, add_right_comm], fun i g _ p q k =>
  adds_rank.add' i g p q fun s e => by simpa [show s = 0 by simpa using e] using k t l⟩

theorem unimodular_axes : Unimodular (fun j => ⟨_, ((Y.frame τ).mem j).1⟩ : _ → Y.tame τ) 1 := ⟨zero_le_one, le_rfl, (Y.frame τ).mem, card σ + 2, by simp, fun j =>
  (multiple_seq le_rfl (seq_pow j _)).mem (nsmul_mem unit_mem _) fun _ => unit_mem⟩

theorem Adds.recurs (h : Adds φ n) {z : Fin (r + 1) → Y.tame τ} {u} (m : Unimodular z u) {o : ℤ} (good : S.Good (a + o • u - n)) : IsEventuallyPolynomial r o fun k => φ S (a + k • u) := fun k l => by
  have good : S.Good (a + k • u - n) := good.mono (by have := m.1; gcongr)
  simpa only [add_smul, natCast_zsmul, add_assoc] using h.koszul m.1 m.mem good (m.null good)

section
variable (p : Y.Map Y') (h : ∃ c > 0, ∀ j, Y.Multiple (fun _ => p.pull .unit) (c • .unit) (p.ring <| Y'.seq τ · ·) (Y.seq τ j ^ c))

include h in
theorem unimodular_pull : Unimodular (fun j => ⟨_, p.tame ((Y'.frame τ).mem j).1⟩) (p.deg 1) := by
  obtain ⟨c, pos, h⟩ := h
  have e : p.pull .unit = (p.deg 1, 0) := rfl
  refine ⟨p.nonneg zero_le_one, p.le, fun j => ?_, c, pos, fun j => ?_⟩ <;> rw [← e] <;> dsimp only
  · exact p.single_mem ((Y'.frame τ).mem j)
  obtain ⟨g, m, k⟩ := (h j).mem (nsmul_mem unit_mem _) fun _ => p.bounded unit_mem
  exact ⟨g, m, .trans (sum_congr rfl fun _ _ => rfl) k⟩

variable (S) in
@[simps] def push : Sheaf ⟨H.space.push p h⟩ := ⟨(S.obj <| p.pull ·), by simpa using S.stable.push h 0, fun t _ => S.fixed t _, fun _ m => S.embeds _ (p.bounded m)⟩

theorem eventually_push : ∀ᶠ n : ℕ in atTop, p.deg 1 = 1 → ∀ {H : 𝔓.Host Y} (S : Sheaf H) μ D, (∀ k ≤ n, koszulHomologySize μ H.space.axis S.obj .unit (p.pull D + k • .unit) = 0) →
    koszulHomologySize μ (H.space.push p h).axis (S.push p h).obj .unit D = 0 := by
  obtain ⟨c, pos, d⟩ := id h
  filter_upwards [eventually_ge_atTop (card σ' + 1 + Graded.Axes.reach (card σ) c)] with n big one H S μ D z
  have := S.stable.koszulHomologySize_form_le μ (D := p.pull D) (ε := 0) pos (p.bounded unit_mem) (fun j => p.small ((Y'.isAxes_seq τ).small j)) d fun j _ k _ => ?_
  · rw [koszulHomologySize_congr μ (L := (S.push p h).obj) (u := .unit) (a := D) (L' := S.obj) (u' := p.pull .unit) (a' := p.pull D) fun _ _ => by rw [push_obj, map_add, map_nsmul]]
    exact bot_unique (le_trans (congrArg (koszulHomologySize μ · S.obj _ _) rfl).le (this.trans (mul_zero _).le))
  have e : p.pull .unit = .unit := Prod.ext one rfl
  rw [show p.pull D + j • p.pull .unit + k • .unit = p.pull D + (j + k) • .unit by rw [e]; module]; exact (z (j + k) (by omega)).le

theorem Adds.push {φ : ∀ ⦃H : 𝔓.Host Y'⦄, Sheaf H → _} (k : Adds φ n) (one : p.deg 1 = 1) : ∃ n, Adds (fun (H : 𝔓.Host Y) (S : Sheaf H) a => φ ((S.shift a).push p h) 0) n := by
  obtain ⟨m, H⟩ := (eventually_push (𝔓 := 𝔓) p h).exists
  refine ⟨n + m, fun S a b => by rw [show (S.shift b).shift a = S.shift (a + b) from Sheaf.ext (funext (by simp [add_assoc]))], fun {_ _ _ S T U} i g a inj z near =>
    k.add' (S := (S.shift a).push p h) (T := (T.shift a).push p h) (U := (U.shift a).push p h) ⟨i.map, fun _ => i.form _, i.const, fun _ => i.mem _⟩ ⟨g.map, fun _ => g.form _, g.const, fun _ => g.mem _⟩ inj (fun _ => z _) fun t l => ?_⟩
  have e : p.pull (0 + t • 1, 0) + (a, 0) = (a + t • 1, 0) := by simp [Map.pull_eq, one, add_comm]
  have d {G : 𝔓.Host Y} (S : Sheaf G) (z : ∀ k : ℚ, |k| ≤ (n + m : ℕ) → S.defect (a + k • 1) ≤ 0) : ((S.shift a).push p h).defect (0 + t • 1) ≤ 0 := le_of_eq <| H one _ _ _ fun j i => by
    rw [show p.pull (0 + t • 1, 0) + j • MetrisedLineBundle.unit = ((t + j) • 1, 0) by ext <;> simp [Map.pull_eq, one], ← defect, defect_shift, add_comm]
    exact bot_unique (z _ (by grw [abs_add_le, l, ← i]; simp))
  have k := near t (l.trans (by simp))
  exact ⟨⟨d _ (near · · |>.1.1), d _ (near · · |>.1.2.1), d _ (near · · |>.1.2.2)⟩, by simpa only [push_obj, shift_obj, e] using k.onto,
    by simpa only [Hom.ker_obj, push_obj, shift_obj, e] using k.exact⟩

end

variable [Y.Manifold] [Theta.Multipliers R] (p : Y.Probe)

theorem mean_eq (h : ∀ D ∈ Y.ball (𝔓.test Y).n, IsExact H.space.axis S.obj .unit D) : mean p S 0 = p.sum (volume S.mod) := by
  rw [mean, show S.shift 0 = S from Sheaf.ext (funext fun D => congrArg S.obj (add_zero D))]
  exact (𝔓.test Y).round.sum_mean p S.isLattice (Graded.Mod.regular_iff.2 fun D m => (Space.Stable.koszulHomologySize_mod ..).trans (h D (ball_le m (le_self_add.trans (𝔓.test Y).reach))))

variable (𝔓) in
theorem exists_bound : ∃ C ≥ 0, ∀ {T ε}, (𝔓.tensorScalarPowerAction Y).IsLattice T → (∀ k : ℤ, |k| ≤ (𝔓.test Y).n → T.len Rk (k • .unit) ≤ ε) → ∀ j, ((𝔓.test Y).round.model T j).len Rk 0 ≤ C * ε := by
  refine ⟨card ((𝔓.test Y).round.K.cx.V 1), by simp, fun {T ε} h l j => ?_⟩
  have := (𝔓.test Y).reach
  grw [← l (j + (𝔓.test Y).round.K.tw 1) (abs_le.2 (by omega)), ← nsmul_eq_mul, Graded.Mod.len, Graded.Mod.len, ← ENNReal.toReal_nsmul]
  refine ENNReal.toReal_mono (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ((h.embeds _ (zsmul_mem unit_mem _)).rk_ne_top _ _))
    ((Rk.top_bot_subtype _).trans_le ((Rk.mono_left le_top).trans_eq ((Graded.Mod.length_pi ..).trans (sum_eq_card_nsmul fun _ _ => congrArg (T.length Rk) ?_))))
  simp only [Theta.term, add_zero, add_smul]

variable (𝔓) in
theorem exists_mean_le : ∃ C, ∀ {H : 𝔓.Host Y} (S : Sheaf H) {a ε}, (∀ k : ℤ, |k| ≤ (𝔓.test Y).n → S.rank (a + k) ≤ ε) → |mean p S a| ≤ C * ε := by
  obtain ⟨⟨C, -, h⟩, t, pos, bound⟩ := exists_bound (Y := Y) 𝔓, p.exists_bound
  refine ⟨∑ j, |(𝔓.test Y).round.κ j| * ((∑ k, |p.c k|) * (t * C)), fun S a ε l => ?_⟩
  rw [mean, ScalarPowerAction.Round.sum_eq _ _ (isLattice _), sum_mul]
  refine norm_sum_le_of_le (E := ℝ) _ fun j _ => (norm_mul_le_of_le le_rfl (p.sum_le (ε := t * (C * ε)) fun k => ?_)).trans (by simp [mul_assoc])
  have lat := (𝔓.test Y).round.model_lattice (S.shift a).isLattice j
  have b := below_of_abs ⟨_, p.ball k⟩ (bound k)
  have x := ENNReal.toReal_nonneg.trans (lat.volume_sub b.1).ge
  have y := ENNReal.toReal_nonneg.trans (lat.volume_sub b.2).ge
  rw [lat.volume_number] at x y
  grw [← h (S.shift a).isLattice (fun k i => le_of_eq_of_le (by rw [rank, ← add_units, add_comm]; exact congrArg ENNReal.toReal (Rk.top_bot_subtype _)) (l k i)) j]
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (𝔓) in
theorem exists_mean_sub : ∃ C, ∀ {H : 𝔓.Host Y} {S T : Sheaf H} {a ε}, S.obj ≤ T.obj → 0 ≤ ε →
    (∀ k : ℤ, |k| ≤ (𝔓.test Y).n → S.defect (a + k) ≤ .ofReal ε ∧ T.defect (a + k) ≤ .ofReal ε ∧ T.rank (a + k) - S.rank (a + k) ≤ ε) → |mean p T a - mean p S a| ≤ C * ε :=
  (exists_near 𝔓 p).imp fun C h H S T a ε l pos k => by
    simpa [(adds_mean p).zero (S := (⊥ : Sheaf H))] using h (U := (⊥ : Sheaf H)) (.incl l) ⟨0, by simp, by simp, by simp⟩ pos injective_id (by simp) fun j i =>
      ⟨⟨(k j i).1, (k j i).2.1, (good_of_bot (by simp) _ le_rfl).trans_le bot_le⟩, by simp, by simpa [rk_eq l] using ENNReal.ofReal_le_ofReal (k j i).2.2⟩

end Sheaf

open Sheaf
variable {P : Sample X Y τ} {U : Region X} {L : ℚ → Lat X E}

@[simps] def Model.sheaf (N : 𝔓.Model P U w L) (o : 𝔓.Odd U) : Sheaf ⟨𝔓.space P⟩ := ⟨N.obj, N.stable, N.fixed o, N.embeds⟩

variable (P w L S a) in
def Presents : Prop := S.Good (a - w) ∧ ∃ u : Link H ⟨𝔓.space P⟩, ∀ t, L t ≤ (S.obj (a + t • 1, 0)).map u.map ∧ (|t| ≤ w → Rk (L t) ⊥ = .ofReal (S.rank (a + t • 1)))

variable (𝔓 Y n) in
theorem eventually_presents : ∀ᶠ w in atTop, ∀ {X U L v} {P : Sample X Y τ} (N : 𝔓.Model P U w L) (o) {H : 𝔓.Host Y} {S : Sheaf H} {a φ}, n ≤ v → Presents a v S P L → Adds φ n →
    φ (N.sheaf o) 0 = φ S a := by
  filter_upwards [Space.eventually_mem Y 𝔓 n, eventually_gt_atTop n] with w mem big X U L v P N o H S a φ wide ⟨good, u, h⟩ adds
  have e (t : ℚ) : (t • .unit : MetrisedLineBundle σ ι) = (t • 1, 0) := by bundles
  have le : (N.sheaf o).obj ≤ ((S.shift a).map u).obj := N.least ((S.shift a).map u).stable fun k => by simpa [← Int.cast_smul_eq_zsmul ℚ, e, add_comm, -zsmul_eq_mul] using (h k).1
  have good : (S.shift a).Good (0 - n) := .shift (good.mono fun _ => by simp; qify at wide; linarith)
  have good' : ((S.shift a).map u).Good (0 - n) := fun b l => (defect_map u).trans (good b l)
  rw [← zero_add a, ← adds.shift, ← adds.hom (u.hom (T := (S.shift a).map u) fun _ _ => Submodule.mem_map_of_mem) u.injective good good' fun _ _ => rank_map u]
  refine (adds.congr (.incl le) injective_id fun t l => ?_).symm
  have ball : (t • 1, 0) ∈ Y.ball n := degree_mem_ball (by simpa using l)
  refine ⟨?_, good' _ (sub_le_add l), ?_⟩ <;> rw [zero_add]
  · exact Rk.eq_zero (Gauge.strict_eq_zero.1 (N.exact _ (ball_le ball big.le)))
  rw [Hom.rk_eq _ injective_id, ENNReal.ofReal_eq_zero, sub_nonpos, rank_map, adds_rank.shift, add_comm]
  refine (ENNReal.ofReal_le_iff_le_toReal ((N.sheaf o).rk_ne_top le_rfl _)).1 (((h t).2 (l.trans (mod_cast wide))).ge.trans (Rk.mono_left fun m i =>
    mem ⟨N.stable, N.exact⟩ _ ball m fun f k => ?_))
  have := N.toric.mem (e := n + 1 - t) (Graded.cast (𝒜 := Y.singles τ) k (by ext <;> simp)) t m i
  exact (congrArg N.obj (natCast_zsmul ..)).le ((N.agree (n + 1 : ℕ) (by rw [Nat.abs_cast]; omega)).ge (by simpa using this))

end Arakelov.Current.Infinite
