import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.SubspaceLimits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Tests.Limit Filter Topology Finset
open Infinity.Thickness (Thick)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r b : ℕ} {𝔸 : Axes 𝒜 r}
  {T : Test 𝔸} {K : ℝ}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem Rounds.esize_le {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {N η E f m}
    (h : Rounds (𝔸 := 𝔸) (ρ := ρ) b N η E f) (l : r ≤ b) (k : ∀ n ≤ r, 𝔤 (N (n • 𝔸.h)) ⊥ ≤ m) : esize E.obj ≤ (r + 1) * (m + (2 * r + 3) * η) := by
  rw [esize_eq (r + 1) fun j p n o => (lt_abs.1 p).elim (h.high _ ·) fun _ => h.neg (o.trans l) j (by omega)]
  refine (sum_le_card_nsmul _ _ (m + (2 * r + 3) * η) fun n o => ?_).trans (by simp [mul_add])
  rw [mem_range_succ_iff] at o
  grw [tsum_three, h.tsum_le (o.trans l) (by simp), h.tsum_le (o.trans l) (by simp), h.homologyLength_le_add₂ (o.trans l), k n o]; exact le_of_eq (by ring)

variable (T) in
theorem Test.exists_bound (m : ℝ≥0) : ∃ C : ℝ, ∀ {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {N η x},
    0 < η → T.Has ρ r N η x → (∀ n ≤ r, 𝔤 (N (n • 𝔸.h)) ⊥ ≤ (m * η : ℝ≥0)) → ‖x / η‖ ≤ C :=
  ⟨(r + 1) * (m + (2 * r + 3)) + 1, fun {_ _ _ _ _ _ _ _ _ η x} p ⟨E, _, h, t, e⟩ l => by
    have := (T.bound E t).trans (ENNReal.toReal_le_coe_of_le_coe (b := (r + 1) * (m * η + (2 * r + 3) * η)) (h.esize_le le_rfl l))
    rw [norm_div, NNReal.norm_eq, div_le_iff₀ (NNReal.coe_pos.2 p), Real.norm_eq_abs]
    push_cast at this; linarith [abs_sub_abs_le_abs_sub x (PartialClassEmbedding.value T.t E), abs_sub_comm x (PartialClassEmbedding.value T.t E)]⟩

variable (T K) in
open Language.Thick in
theorem Test.exists_onto (a : G) : ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] 0, ∀ {R : Type} [Ring R] [BigLength R] {E : 𝔸.Mod R}, T.IsLinear K E → ∀ j,
    |timesRank E (T.ξ δ) (a - δ • T.γ) j - (E.obj.hl a j).toReal| ≤ |C * δ| * ‖E‖ := by
  obtain ⟨c, p, d, e⟩ := ((eventually_ge_atTop 0).and (((Transport.IsAmple.polar (A := T.rich)).eventually a).and ((Transport.IsAmple.polar (A := T.rich)).eventually T.γ))).exists
  refine ⟨Transport.cost r (c + c) * K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).eventually_lt_const one_pos)] with δ m l R _ _ E h j
  have k := (Transport.len_le_row j _ _).trans (Transport.row_le T.rich.mem (K := c + c) (a := a - δ • T.γ)
    (d.sub (((e.smul m.1.le).congr (a := (δ * c) • 𝔸.h) (b := δ • T.γ)).of_le T.rich.mem (mul_le_of_le_one_left p m.2.le))).congr (Tests.Mods.res (T.ξ δ) E))
  have u := (timesRank_le E (T.ξ δ) (a - δ • T.γ) j).2
  have : (0 : ℝ) ≤ Transport.cost r (c + c) := by first | positivity | exact (Transport.cost_twist_constant_pos ..).le | exact Transport.cost_nonneg ..
  grw [len_coh, homologyLength_restriction, Transport.size_polar, h δ m.1 l] at k
  rw [show a - δ • T.γ + (T.ξ δ).g = a by simp [T.powers.deg]] at k u
  have := E.norm_nonneg
  grw [abs_of_nonpos (by linarith), ← le_abs_self]; linarith [(timesRank_le E (T.ξ δ) (a - δ • T.γ) (j + 1)).1]

variable {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0} {V : Fam R} {ρ : ∀ i, B →+* Module.End (R i) (V i)}
  {N : ∀ i, G → Submodule (R i) (V i)} {m : ℝ≥0} (acts : ∀ i, T.Acts (ρ i))
include acts

theorem Sees.keeps_acts {L : Lim R U c} (s : Sees L V) : T.Acts (limAct L ρ) :=
  ⟨(Module.End.isUnit_iff _).1 ((Pi.isUnit_iff.2 fun i => (Module.End.isUnit_iff _).2 (acts i).unit).map (onEnd L V)),
    fun _ p => le_zero_iff.1 ((congrArg (𝔤 · ⊥) (lim_ker ..)).ge.trans (s.le_bot (x := 0) (.of_forall fun i => (mul_eq_zero_of_right _ ((acts i).null p)).le)))⟩

theorem eventually_rounds (far : r ≤ b) {E : ∀ i, 𝔸.Mod (R i)} {ε : I → ℝ≥0} (h : ∀ i, ∃ f, Rounds (ρ := ρ i) b (N i) (ε i) (E i) f ∧ T.IsLinear K (E i))
    (l : ∀ i, c i * esize (E i).obj ≤ m) : ∀ᶠ L in big R U c, ∃ (F : 𝔸.Mod L.S) (g : _), Thick T.ξ F ∧ Tendsto (fun i => c i * PartialClassEmbedding.value T.t (E i)) U (𝓝 (PartialClassEmbedding.value T.t F)) ∧
      ∀ η, (∀ᶠ i in U, c i * ε i ≤ η) → Rounds (ρ := limAct L ρ) b (fun a => lim L (N · a)) η F g := by
  choose f h thin using h
  choose X v sat o using fun i => (h i).1.exists_gives (f i)
  filter_upwards [eventually_shows sat, eventually_sees fun _ : Unit => V, eventually_sees fun (p : ℤ × G) i => ((X i).X p.1).obj p.2] with L shows s s'
  replace s := s ()
  let w : ((mapFamCochainComplex L.Φ).obj (piComplex X)).X 0 ⟶ amb 𝒜 (limAct L ρ) := GrMod.homMk (fun a => L.Φ.map (Y := V) fun i => (v i).app a) fun a b x m => by
    rw [GrMod.mk'_act m]
    exact (L.Φ.map_comp ..).symm.trans (.trans (congrArg _ (funext fun i => ((v i).comm a b x).trans (_ ≫= GrMod.mk'_act m))) (L.Φ.map_comp ..))
  obtain ⟨g, k⟩ := shows.exists_gives (s.keeps_acts acts).ambient (v := w) (GrMod.hom_ext fun a =>
    (L.Φ.map_comp ..).symm.trans ((congrArg _ (funext fun i => congr($((o i).zero).app a))).trans (L.Φ.map_zero ..)))
  have cy j a : cyc ((mapFamCochainComplex L.Φ).obj (piComplex X)) j a = lim L fun i => cyc (X i) j a := (lim_ker ..).symm
  have bd j a : boundary₂ ((mapFamCochainComplex L.Φ).obj (piComplex X)) j a = lim L fun i => boundary₂ (X i) j a := (lim_range ..).symm
  have im a : (cyc _ 0 a).map (w.app a).hom = lim (V := V) L fun i => (cyc (X i) 0 a).map ((v i).app a).hom := by rw [cy]; exact (lim_map ..).symm
  generalize (𝔸.Q L.S).obj ((mapFamCochainComplex L.Φ).obj (piComplex X)) = F at g k
  have bound a j : ∃ x : ℝ≥0, ∀ i, c i * (E i).obj.hl a j ≤ x := let ⟨C, k⟩ := 𝔸.exists_tsum_cohomologyLength_le a
    ⟨C * m, fun i => by grw [ENNReal.le_tsum (f := (E i).obj.hl a) j, k, mul_left_comm, l]; simp⟩
  have hl a j : Tendsto (fun i => c i * (E i).obj.hl a j) U (𝓝 (F.hl a j)) := by
    obtain ⟨x, l⟩ := bound a j
    simp only [k.hl, (o _).hl, cy, bd] at l ⊢; exact (s' (j, a)).tendsto (.of_forall l)
  have times x g a j : Tendsto (fun i => c i * hrank ((E i).obj.times x g) a j) U (𝓝 (hrank (F.times x g) a j)) := by
    obtain ⟨y, l⟩ := bound a j
    replace l i := (mul_le_mul' le_rfl (hrank_le_src ((E i).obj.times x g) a j)).trans (l i)
    simp only [k.times, (o _).times, cy, bd] at l ⊢
    exact ((s' (j, a + g)).tendsto (.of_forall l)).mono_right congr(𝓝 (𝔤 $(lim_map L _ (((piComplex X).X j).act a (a + g) x)) _)).le
  have fin a j : F.hl a j ≠ ∞ := let ⟨_, l⟩ := bound a j; ne_top_of_le_ne_top ENNReal.coe_ne_top (le_of_tendsto' (hl a j) l)
  have real {u : I → ℝ≥0∞} {x} (t : Tendsto (fun i => c i * u i) U (𝓝 x)) (f : x ≠ ∞) : Tendsto (fun i => c i * (u i).toReal) U (𝓝 x.toReal) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal f).comp t
  have zero {a j} (z : ∀ i, (E i).obj.hl a j = 0) : F.hl a j = 0 := le_zero_iff.1 (le_of_tendsto' (hl a j) (by simp [z]))
  have amp a : ∃ n : ℕ, ∀ j : ℤ, n < |j| → ∀ i, (E i).obj.hl a j = 0 := by
    obtain ⟨C, k⟩ := 𝔸.exists_cohomologyLength_le_sum a
    refine ⟨C + r + 1, fun j p i => le_zero_iff.1 ((k _ _ j).trans (mul_eq_zero_of_right _ (sum_eq_zero fun n u => sum_eq_zero fun t v => ?_)).le)⟩
    rw [mem_range] at u; rw [mem_Icc] at v
    exact (lt_abs.1 p).elim (fun _ => (h i).high _ (by omega)) fun _ => (h i).neg (by omega) _ (by omega)
  refine ⟨⟨F, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun n _ => ?_⟩, g, (T.powers.thick_iff _ T.rich.toAmple).2 fun a j => ?_, ?_, fun η e => ?_⟩
  · obtain ⟨C, z⟩ := amp (n • 𝔸.h)
    rw [finiteSupportSum, ite_eq_left ⟨C, fun j l => zero (z j l)⟩, tsum_eq_sum (s := Icc (-C : ℤ) C) fun j l => zero (z j (by rwa [← not_le, abs_le, ← mem_Icc]))]
    exact ENNReal.sum_lt_top.2 fun j _ => (fin _ j).lt_top
  · obtain ⟨C, e⟩ := T.exists_onto K a
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun δ => |C * δ| * m) (e.mono fun δ e => le_of_tendsto'
      ((real (times ..) (ne_top_of_le_ne_top (fin _ j) (hrank_le_src ..))).sub (real (hl a j) (fin a j))).abs fun i => ?_)
      ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds))
    grw [← mul_sub, abs_mul, NNReal.abs_eq, ← ENNReal.toReal_le_coe_of_le_coe (l i), ENNReal.toReal_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (e (thin i) j) (c i).2
  · simp only [PartialClassEmbedding.value, mul_sum, mul_left_comm (c _ : ℝ)]
    refine tendsto_finsetSum _ fun a _ => .const_mul _ ?_
    obtain ⟨C, z⟩ := amp a
    have e {R : Type} [Ring R] [BigLength R] {X : 𝔸.Large R} (z : ∀ j : ℤ, C < |j| → X.hl a j = 0) : X.chi a = ∑ j ∈ Icc (-C : ℤ) C, (-1) ^ j * (X.hl a j).toReal :=
      finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun j l => by simp [z j (by rwa [← not_le, abs_le, ← mem_Icc])])
    simp only [e (zero <| z · ·), fun i => e (z · · i), mul_sum, mul_left_comm (c _ : ℝ)]
    exact tendsto_finsetSum _ fun j _ => (real (hl a j) (fin a j)).const_mul _
  have le {u : I → ℝ≥0∞} (l : ∀ i, u i ≤ ε i) : ∀ᶠ i in U, c i * u i ≤ η := e.mono fun i e => by grw [l i, ← e, ENNReal.coe_mul]
  refine ⟨(s.keeps_acts acts).ambient, fun a j p => zero fun i => (h i).high a p, fun n l j p => zero fun i => (h i).neg l j p,
    fun n l j p => le_of_tendsto (hl ..) (le fun i => (h i).pos l j p), fun n l => ?_, fun n l => ?_, fun n l => ?_⟩
  · obtain ⟨x, u⟩ := bound (n • 𝔸.h) 0
    rw [k.hrank, im, ← lim_bot L]
    exact le_of_tendsto_of_tendsto' (hl ..) (s.tendsto (x := x) (.of_forall fun i => by grw [← (o i).hrank, hrank_le_src, u])) fun i => by grw [← (o i).hrank, (h i).inj l]
  · rw [k.le, im]; exact s.le (le fun i => (o i).le .. ▸ (h i).le l)
  · rw [k.ge, im]; exact s.le (le fun i => (o i).ge .. ▸ (h i).ge l)

open Test in
theorem eventually_has [NeZero r] [∀ i, Algebra ℚ (R i)] (k : ∀ i, Keeps 𝒜 (ρ i) (N i)) (pos : ∀ i, 0 < c i) (l : ∀ n ≤ next r b, ∀ i, c i * 𝔤 (N i (n • 𝔸.h)) ⊥ ≤ m) :
    ∀ᶠ L in big R U c, ∀ (η : ℝ≥0) (x : ℝ),
      ((∀ᶠ i in U, T.Has (ρ i) (next r b) (N i) (η / c i) (x / c i)) → T.Has (limAct L ρ) b (fun a => lim L (N · a)) (next r b * η) x) ∧
      (T.Has (limAct L ρ) (next r b) (fun a => lim L (N · a)) η x → 0 < η → ∀ᶠ i in U, T.Has (ρ i) b (N i) ((next r b + 1) * η / c i) (x / c i)) := by
  obtain ⟨w, lt, le⟩ := le_next (r := r) (b := b)
  have c0 i : (c i : ℝ≥0∞) ≠ 0 := mod_cast (pos i).ne'
  have div {i} {u : ℝ≥0∞} {x : ℝ≥0} : u ≤ (x / c i : ℝ≥0) ↔ c i * u ≤ x := by
    rw [ENNReal.coe_div (pos i).ne', ENNReal.le_div_iff_mul_le (.inl (c0 i)) (by simp), mul_comm]
  have least i : ∃ δ, IsNearlyRegularLattice 𝔸 (ρ i) (next r b) (N i) δ ∧ ∀ η : ℝ≥0, (∀ a : ℤ, r < a → a ≤ next r b → koszulIrregularity ((ρ i).comp 𝔸.toSpace.ring) (N i ∘ 𝔸.toSpace.deg) a ≤ η) → δ ≤ η := by
    obtain ⟨δ, e, -⟩ := ENNReal.le_coe_iff.1 (iSup_le fun a => iSup₂_le fun p q => (((k i).toSpace 𝔸).flaw_le_two_pow_mul (a := a)
      (on_rows (P := fun a => 𝔤 (N i a) ⊥ ≤ (m / c i : ℝ≥0)) (fun n o => div.2 (l n o i)) p q)).trans_eq (ENNReal.coe_mul (2 ^ (r + 1)) _).symm)
    exact ⟨δ, ⟨fun n o => ne_top_of_le_ne_top ENNReal.coe_ne_top (div.2 (l n o i)), by simpa only [iSup_le_iff] using e.le⟩,
      fun η h => ENNReal.coe_le_coe.1 (by simpa only [← e, iSup_le_iff])⟩
  choose δ fair least using least
  obtain ⟨K, -, ex⟩ := T.exists_linear (wider r b)
  choose E h using fun i => ex (acts i) (k i) ((fair i).mono le le_rfl)
  have has i {η} (l : c i * (more r (wider r b) * δ i) ≤ η) : T.Has (ρ i) (wider r b) (N i) (η / c i) (PartialClassEmbedding.value T.t (E i)) :=
    let ⟨f, o, t⟩ := h i; ⟨E i, f, o.mono le_rfl ((le_div_iff₀' (pos i)).2 l), t.thick, by simp only [sub_self, abs_zero, NNReal.zero_le_coe]⟩
  have far : r ≤ wider r b := le_width.1.trans (w.trans le_add_self)
  filter_upwards [eventually_rounds (U := U) (c := c) acts far h (m := (r + 1) * (m + (2 * r + 3) * (more r (wider r b) * (2 ^ (r + 1) * m)))) fun i => div.1 <| by
    grw [(h i).choose_spec.1.esize_le far fun n o => div.2 (l n (by omega) i), least i (2 ^ (r + 1) * (m / c i)) fun a p q =>
      ((k i).toSpace 𝔸).flaw_le_two_pow_mul (on_rows (P := fun a => 𝔤 (N i a) ⊥ ≤ (m / c i : ℝ≥0)) (fun n o => div.2 (l n o i)) p q)]
    norm_cast; exact le_of_eq (by ring), (eventually_all_finset (Ioc (r : ℤ) (next r b))).2 fun a o => eventually_tendsto_koszulIrregularity (U := U) (c := c) (fun i => (k i).toSpace 𝔸)
      (on_rows (P := fun a => ∀ i, c i * 𝔤 (N i a) ⊥ ≤ m) l (mem_Ioc.1 o).1 (mem_Ioc.1 o).2)] with L ⟨F, g, thick, t, o⟩ flaws η x
  obtain ⟨M, eq⟩ : ∃ M : ℕ, more r (wider r b) * (2 ^ (r + 1) * (3 * r + 6)) = M := ⟨_, rfl⟩
  have one : η ≤ M * η := le_mul_of_one_le_left' (mod_cast eq ▸ Nat.mul_pos (by omega) (by positivity))
  have cost : M * η + (sumCost r + 1) * (M * η + M * η) ≤ next r b * η := by
    rw [next_def, eq, Nat.cast_mul]; grw [← Nat.le_ceil]; exact le_of_eq (by ring)
  have small {i} (l : δ i ≤ 2 ^ (r + 1) * (3 * r + 6) * η / c i) : c i * (more r (wider r b) * δ i) ≤ M * η := by
    grw [mul_left_comm, (le_div_iff₀' (pos i)).1 l, ← eq]; simp [mul_assoc]
  have scale i y : |PartialClassEmbedding.value T.t (E i) - x / c i| ≤ y / c i ↔ |c i * PartialClassEmbedding.value T.t (E i) - x| ≤ y := by
    have p : (0 : ℝ) < c i := pos i
    rw [sub_div' p.ne', abs_div, NNReal.abs_eq, div_le_div_iff_of_pos_right p, mul_comm]
  have top e : T.Has (limAct L ρ) (wider r b) _ (M * η) (PartialClassEmbedding.value T.t F) := ⟨F, g, o _ e, thick, by simp only [sub_self, abs_zero, NNReal.zero_le_coe]⟩
  refine ⟨fun e => ?_, fun e p => ?_⟩
  · have s := e.mono fun i e => small ((least i _ (e.isNearlyRegularLattice_of_has (k i)).flaw).trans (by rw [mul_div_assoc]; gcongr; norm_num))
    refine ((top s).congr (δ := ‖PartialClassEmbedding.value T.t F - x‖₊) le_rfl).mono le_self_add (NNReal.coe_le_coe.1 (cost.trans' (add_le_add le_rfl (le_of_tendsto (t.sub_const x).abs ?_))))
    filter_upwards [e, s] with i e s
    exact (scale ..).1 ((((has i s).mono (w.trans le_add_self) le_rfl).unique (e.mono (by grind) (div_le_div_of_nonneg_right one zero_le))).trans_eq (by push_cast; ring))
  have s := ((eventually_all_finset _).2 fun a o => (flaws a o).eventually_le_const (((e.isNearlyRegularLattice_of_has (.lim L k)).flaw a (mem_Ioc.1 o).1 (mem_Ioc.1 o).2).trans_lt
    (ENNReal.coe_lt_coe.2 (show _ < 2 ^ (r + 1) * (3 * r + 6) * η by gcongr; norm_num)))).mono fun i e => small (least i _ fun a p q => div.2 (e a (mem_Ioc.2 ⟨p, q⟩)))
  filter_upwards [s, (t.sub_const x).abs.eventually_le_const ((((top s).mono (w.trans le_add_self) le_rfl).unique (e.mono (by grind) one)).trans_lt
    (lt_add_of_pos_right _ (NNReal.coe_pos.2 p)))] with i s l
  refine ((has i s).congr (δ := ‖PartialClassEmbedding.value T.t (E i) - x / c i‖₊) le_rfl).mono le_self_add (NNReal.coe_le_coe.1 ?_)
  push_cast at l ⊢
  grw [Real.norm_eq_abs, (scale ..).2 l, ← add_div]; gcongr; linarith

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
