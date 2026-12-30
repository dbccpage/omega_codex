import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.GeneratedLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FactorSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology GaussianFoundations.Laurent Tests.Filtration Transport
open Grand.Variety (late iteratedPairUltrafilter ev od)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {D : P → ℝ} {H p : (convex P).Convex} {ε : ℝ}

local notation "𝔽" => X.self.Fn
local notation "𝐖" => X.self.wide

theorem exists_terms (s : 𝔽) : ∃ z : ℕ × ℕ → X.F, mk₂ z = s := mk₂_surjective s

theorem exists_diagonal {α : Type} [Nonempty α] {p : ℝ → ℕ × ℕ → α → Prop} (mono : ∀ {ε δ}, ε ≤ δ → ∀ q u, p ε q u → p δ q u) (h : ∀ ε > 0, ∀ᶠ q in iteratedPairUltrafilter, ∃ u, p ε q u) :
    ∃ u : ℕ × ℕ → α, ∀ ε > 0, ∀ᶠ q in iteratedPairUltrafilter, p ε q (u q) := by
  classical
  refine ⟨fun q => Classical.epsilon (p (1 / (q.1.findGreatest (fun k => ∃ u, p (1 / (k + 1)) q u) + 1)) q), fun ε pos => ?_⟩
  obtain ⟨k, small⟩ := exists_nat_one_div_lt pos
  filter_upwards [h _ (Nat.one_div_pos_of_nat (n := k)), Grand.Variety.eventually_pair_iff_eventually_eventually (p := (k ≤ ·.1)).2
    (Eventually.mono (Nat.hyperfilter_le_atTop (eventually_ge_atTop k)) fun _ l => .of_forall fun _ => l)] with q h l
  exact mono (small.le.trans' (by gcongr; exact Nat.le_findGreatest l h)) _ _ (Classical.epsilon_spec (Nat.findGreatest_spec (P := fun k => ∃ u, p (1 / (k + 1)) q u) l h))

theorem eventually_terms (c : IsConvex D) (pos : 0 < ε) : ∀ᶠ a in X.self.nearby D, ∀ z : ℕ × ℕ → X.F, mk₂ z = a → ∀ᶠ q in iteratedPairUltrafilter, X.IsSystem ε D {z q} := by
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pos 16
  have big := X.isBig_first.smul pη
  refine (Model.Over.nearby_cleared c big.1 big.3 pη).mono ?_
  rintro _ ⟨σ, m, y, large, tiny, h⟩ z rfl
  obtain ⟨β, k, dvd⟩ := Seeds.mem_share.1 (h _ rfl)
  obtain ⟨⟨σ, rfl⟩, β, rfl⟩ := And.intro (exists_terms σ) (exists_terms β)
  have terms {D} {z : ℕ × ℕ → X.F} (c : IsConvex D) (m : mk₂ z ∈ X.self.secs (D + η • X.first)) : ∀ᶠ q in iteratedPairUltrafilter, X.IsSystem (η + η) D {z q} :=
    (Model.tendsto_systems.1 ((mk_mem_secs_iff_tendsto (Divisors.add_mem c big.1)).1 (mem_secs_of_mem_self_secs (Divisors.add_mem c big.1) m)) η pη).mono fun _ h =>
      ⟨h.1, h.2.weaken (by linarith) (smul_le_smul_of_nonneg_right (by linarith) X.first_nonneg) (by rw [add_smul, add_assoc])⟩
  filter_upwards [terms c k, terms (zero_mem (convex P).Convex) (by rwa [zero_add]), (tendsto_mk₂ σ).eventually_const_le (u := 1 - 2 * η) (by linarith),
    (tendsto_mk₂ ((ev <| z ·) * (od <| σ ·) - β)).eventually_le_const (u := η + η) (by
      erw [map_sub, map_mul, ← move_mk₂, ← move_mk₂]; exact (Seeds.norm_le_of_dvd dvd).trans_lt (by linarith))] with q b s large near
  exact (Layers.isSystem_cancel (Set.finite_singleton _) (by linarith) (by positivity) (b.congr (Grand.Variety.finite_tens (by simp) (by simp)) near
    (Grand.Variety.tens_subset.2 fun _ x _ y => x ▸ y ▸ Seeds.mem_share.2 ⟨_, Submodule.subset_span rfl, dvd_rfl⟩)) (s.mono (by linarith))).mono (by linarith)

theorem exists_descent {ι : Type} [Fintype ι] {s : 𝔽} {x : ι → 𝔽} {b : ι → X.self.flat.Fn} (c : IsConvex D) (m : ∀ i, b i ∈ X.self.wideSec D)
    (e : ∑ i, b i * termwise X (x i) = termwise X s) : ∃ b : ι → 𝔽, (∀ i, b i ∈ secs X D) ∧ ∑ i, b i * x i = s := by
  choose a eq lim using fun i => (Model.Over.mem_wideSec c).1 (m i)
  obtain rfl := funext eq
  obtain ⟨⟨s, rfl⟩, x, rfl⟩ := And.intro (exists_terms s) (Function.Surjective.comp_left exists_terms x)
  have term (z : ℕ × ℕ → X.F) : termwise X (mk₂ z) = mk₃ fun q => X.self.embed (z (Seeds.outer q)) := by simp [termwise, mk₂_apply, mk₃_apply]; rfl
  simp only [Function.comp, term, ← map_mul, ← map_sum] at e
  obtain ⟨u, h⟩ := exists_diagonal (p := fun ε q (u : ι → X.F) => (∀ i, X.IsSystem ε D {u i}) ∧ ‖∑ i, u i * x i q - s q‖ ≤ ε)
    (fun l _ _ h => ⟨(h.1 · |>.mono l), h.2.trans l⟩) fun ε p => (Seeds.eventually_outer.1 (((mk₃_eq_iff.1 e).eventually_lt_const p).and
      (eventually_all.2 fun i => (lim i).eventually (eventually_terms c p)))).mono fun q h => by
    obtain ⟨j, small, h⟩ := h.exists
    choose z e using fun i => exists_terms (a i (q.1, q.2, j))
    refine ((eventually_all.2 fun i => h i _ (e i)).and ((tendsto_mk₂ (∑ i, z i * (fun _ => x i q) - fun _ => s q)).eventually_le_const (u := ε) ?_)).exists.elim
      fun t h => ⟨(z · t), by simpa using h⟩
    simpa only [map_sub, map_sum, map_mul, e, Finset.sum_apply] using! small
  refine ⟨fun i => mk₂ (u · i), fun i => (mk_mem_secs_iff_tendsto c).2 (Model.tendsto_systems.2 fun ε p => (h ε p).mono fun _ h => h.1 i), ?_⟩
  simp only [Function.comp, ← map_mul, ← map_sum]
  rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  exact le_of_forall_gt_imp_ge_of_dense fun ε p => le_of_tendsto (tendsto_mk₂ _) ((h ε p).mono fun _ h => by simpa using h.2)

variable (X H) in
abbrev coord (i : Fin (d + 1)) : 𝔽 := X.self.fn (X.self.all.value ((X.self.all.axes H).x i))

theorem coord_mem (i) : coord X H i ∈ secs X H ∧ coord X H i ∈ Subring.center 𝔽 := by
  obtain ⟨x, h⟩ := exists_central X.self.all H
  rw [coord, (h i).2, value_of (g := Tests.Space.polar H) (h i).1]; exact ⟨fn_mem (h i).1, fn_central _⟩

theorem alg_eq {A A' : Type} [Ring A] [Ring A'] {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P) d A'} [F.IsWhole] (f : F.Map F' H p) {g x}
    (m : x ∈ F.deg H g) : f.alg x = F'.of (f.deg g) (f.ring (F.value x)) := (congrArg _ (of_value m).symm).trans (f.alg_of (value_mem m))

theorem exists_skoda_sum_mul_coord_eq {g : Deg H} {s} (c : IsConvex (g.1 - (d + 1) • H.1)) (m : s ∈ secs X g) : ∃ b : Fin (d + 1) → 𝔽, (∀ i, b i ∈ secs X (g - H)) ∧ ∑ i, b i * coord X H i = s := by
  obtain ⟨u, k, e⟩ := exists_sum (F := 𝐖) (g := g) ((proper_term X H).axes ((𝐖).rich H)) H.2 c m
  refine exists_descent (Set.mem_of_eq_of_mem (by module) (Divisors.add_mem c (nsmul_mem H.2 d))) k (.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_) e)
  exact ((congrArg _ (alg_eq (termMap X H) ((X.self.all.axes H).mem i))).trans (value_of (coord_mem i).1)).symm

structure Moves (g : 𝔽 →ₒ 𝔽) (ρ : P → P) : Prop where
  pull {D : P → ℝ} : IsConvex D → IsConvex (D ∘ ρ)
  mem {D s} : s ∈ secs X D → g s ∈ secs X (D ∘ ρ)
  onto {D s} : IsConvex D → s ∈ secs X (D ∘ ρ) → ∃ t ∈ secs X D, g t = s

variable (X) in
theorem moves_id : Moves (.id 𝔽) id := ⟨id, id, fun _ m => ⟨_, m, rfl⟩⟩

theorem moves_twice {φ ψ : X.F →ₒ X.F} {ρ : P → P} (inv : ∀ a, φ (ψ a) = a) (h : ∀ D, IsConvex D → IsConvex (D ∘ ρ) ∧
    Tendsto (φ '' ·) (X.systems D) (X.systems (D ∘ ρ)) ∧ Tendsto (ψ '' ·) (X.systems (D ∘ ρ)) (X.systems D)) : Moves (X := X) (Seeds.twice φ) ρ := by
  have terms (φ : X.F →ₒ X.F) (z) : Seeds.twice φ (mk₂ z) = mk₂ (φ <| z ·) := by simp [Seeds.twice, mk₂_apply]
  have one {φ : X.F →ₒ X.F} {D U s} (c : IsConvex D) (u : IsConvex U) (k : Tendsto (φ '' ·) (X.systems D) (X.systems U)) (m : s ∈ secs X D) : Seeds.twice φ s ∈ secs X U := by
    obtain ⟨z, rfl⟩ := exists_terms s
    exact terms φ z ▸ (mk_mem_secs_iff_tendsto u).2 ((k.comp ((mk_mem_secs_iff_tendsto c).1 m)).congr fun _ => Set.image_singleton)
  refine ⟨(h _ · |>.1), fun {D s} m => ?_, fun {D s} c m => ⟨_, one (h D c).1 c (h D c).2.2 m, (exists_terms s).elim fun z e => e ▸ by erw [terms, terms]; simp only [inv]⟩⟩
  obtain zero | ⟨V, c, l, k⟩ := m
  · rw [(map_eq_zero_iff _ (termwise X).injective).1 zero, map_zero]; exact zero_mem _
  exact sections_mono₂ (fun p => l (ρ p)) (one c (h V c).1 (h V c).2.1 (.inr ⟨V, c, le_rfl, k⟩))

namespace Moves

variable {g : X.self.Fn →ₒ X.self.Fn} {ρ : P → P} (h : Moves g ρ)

include h

theorem under (dom : H.1 ∘ ρ ∈ Deg p) (a : Deg H) : a.1 ∘ ρ ∈ Deg p := by
  obtain ⟨c, x, y⟩ := a.2
  obtain ⟨e, -, k⟩ := Submodule.smul_mem _ c dom
  exact ⟨e, Set.mem_of_eq_of_mem (by ext; dsimp; ring) (Divisors.add_mem k (h.pull x)), Set.mem_of_eq_of_mem (by ext; simp) (Divisors.add_mem k (h.pull y))⟩

abbrev map (dom : H.1 ∘ ρ ∈ Deg p) : X.self.all.Map 𝐖 H p :=
  ⟨.mk' (fun a => ⟨_, h.under dom a⟩) fun _ _ => rfl, ((termwise X).comp g).toRingHom.comp X.self.fn, fun m => h.mem (fn_mem m)⟩

theorem central (dom : H.1 ∘ ρ ∈ Deg p) (i y) : Commute ((h.map dom).alg ((X.self.all.axes H).x i)) y := by
  rw [alg_eq _ ((X.self.all.axes H).mem i)]
  exact (Subring.mem_center_iff.1 ((𝐖).cen _ ⟨_, central_map ((termwise X).comp g) (coord_mem i).2⟩).2 y).symm

theorem mem_ideal (dom : H.1 ∘ ρ ∈ Deg p) {s} {a : Deg p} {b : Fin (d + 1) → _} (m : ∀ i, b i ∈ (𝐖).sec (a.1 - H.1 ∘ ρ)) (e : ∑ i, b i * termwise X (g (coord X H i)) = s) :
    (𝐖).of a s ∈ Ideal.span (.range fun i => (h.map dom).alg ((X.self.all.axes H).x i)) := by
  have k (i) : termwise X (g (coord X H i)) ∈ (𝐖).sec (H.1 ∘ ρ) := h.mem (coord_mem i).1
  rw [← e, of_sum fun i _ => by simpa only [sub_add_cancel] using (𝐖).mul (m i) (k i)]
  exact sum_mem fun i _ => of_mul (g := a - ⟨_, dom⟩) (g' := ⟨_, dom⟩) (m i) (k i) (sub_add_cancel ..) ▸
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, alg_eq _ ((X.self.all.axes H).mem i)⟩)

omit h in
theorem _root_.FormsAsCovers.Summit.Diagonal.LatticeTranslates.of_pow {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A} {a : Deg p} {s} (m : s ∈ F.sec a) (n : ℕ) :
    s ^ n ∈ F.sec ↑(n • a) ∧ F.of a s ^ n = F.of (n • a) (s ^ n) := by
  induction n with
  | zero => simpa using And.intro (F.one le_rfl) of_one.symm
  | succ n ih => rw [pow_succ, pow_succ, succ_nsmul, ih.2]; exact ⟨F.mul ih.1 m, (of_mul ih.1 m rfl).symm⟩

theorem exists_sum {t : ℝ} {s} (l : d ≤ t) (m : s ∈ (𝐖).sec ((t + 1) • H.1 ∘ ρ)) :
    ∃ b : Fin (d + 1) → _, (∀ i, b i ∈ (𝐖).sec (t • H.1 ∘ ρ)) ∧ ∑ i, b i * termwise X (g (coord X H i)) = s := by
  let p : (convex P).Convex := ⟨_, h.pull H.2⟩
  have dom : H.1 ∘ ρ ∈ Deg p := (Tests.Space.polar p).2
  have ample := IsAmple.polar (A := (𝐖).rich p)
  let 𝔹 := ample.axesOf _ (fun i => (h.map dom).alg_mem _ _ ((X.self.all.axes H).mem i)) (h.central dom)
  have : Same ((𝐖).axes p) 𝔹 := IsAmple.same (𝔸' := 𝔹) ample fun j => Model.pow_mem_trans (proper_term X p).central (((𝐖).axes p).central j) ((proper_term X p).noZero j) fun i => by
    obtain ⟨k, e⟩ := of_pow (F := 𝐖) (a := Tests.Space.polar p) (coord_mem (H := p) i).1 (d + 1)
    obtain ⟨z, mem, eq⟩ := h.onto (s := coord X p i ^ (d + 1)) (nsmul_mem H.2 (d + 1)) (by rwa [mem_sections_iff_termwise, map_pow])
    obtain ⟨b, k, rfl⟩ := exists_skoda_sum_mul_coord_eq (g := (d + 1) • Tests.Space.polar H) (Set.mem_of_eq_of_mem (sub_self _) (zero_mem (convex P).Convex)) mem
    refine ⟨d + 1, Set.mem_of_eq_of_mem ((congrArg (· ^ _) (alg_eq (termMap X p) ((X.self.all.axes p).mem i))).trans e) (h.mem_ideal dom (fun i => h.mem (k i)) ?_)⟩
    simpa only [map_sum, map_mul, map_pow] using! congrArg (termwise X) eq
  obtain ⟨b, k, e⟩ := LatticeTranslates.exists_sum (g := (t + 1) • Tests.Space.polar p) 𝔹 p.2
    (Set.mem_of_eq_of_mem (by change (t + 1) • p.1 - (d + 1) • p.1 = _; module) (Divisors.smul_mem (sub_nonneg.2 l) p.2)) m
  refine ⟨b, fun i => sec_le (le_of_eq (by change (t + 1) • p.1 - p.1 = t • p.1; module)) (k i), .trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_) e⟩
  exact ((congrArg _ (alg_eq (h.map dom) ((X.self.all.axes H).mem i))).trans (value_of (h.mem (coord_mem i).1))).symm

abbrev axes (dom : H.1 ∘ ρ ∈ Deg p) : Grand.AxesMap (X.self.all.axes H) ((𝐖).axes p) := ⟨(h.map dom).deg, (h.map dom).alg, (h.map dom).alg_mem, h.central dom, fun j => by
  obtain ⟨y, deg, no⟩ := ((𝐖).rich p).sections (g := ⟨_, dom⟩) (h.pull H.2)
  refine Model.pow_mem_trans (y · |>.central) (((𝐖).axes p).central j) (no j) fun i => ⟨d + 1, ?_⟩
  obtain ⟨s, m, e⟩ := exists_of (SetLike.pow_mem_graded (d + 1) (deg i ▸ (y i).mem))
  obtain ⟨b, k, sum⟩ := h.exists_sum (H := H) (t := d) le_rfl (sec_le (le_of_eq (by change (d + 1) • H.1 ∘ ρ = _; module)) m)
  exact e ▸ h.mem_ideal dom (fun i => sec_le (le_of_eq (by change _ = (d + 1) • H.1 ∘ ρ - _; module)) (k i)) sum⟩

end Moves

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
