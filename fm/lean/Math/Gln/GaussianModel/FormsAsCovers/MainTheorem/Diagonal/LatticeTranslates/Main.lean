import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.GradedPiece

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology GaussianFoundations.Laurent Tests.Filtration Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Mods (res)
open FormsAsCovers.Infinity.Thickness (Thick)
open scoped ENNReal NNReal

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {h p : (convex P).Convex} {g : X.self.Fn →ₒ X.self.Fn} {ρ : P → P}
  {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {w : X.self.flat.Fn →+* Module.End R V}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable (w g) in
abbrev moved : X.self.Fn →+* Module.End R V := w.comp ((termwise X).comp g).toRingHom

theorem sum_mem_spanned {D v} {Z : Submodule R V} {u : Fin (d + 1) → _} (m : ∀ i, u i ∈ X.self.wide.sec D) (z : v ∈ Z) :
    w (∑ i, u i * termwise X (g (coord X h i))) v ∈ ⨆ i, (spanned X.self.wide w Z D).map (moved g w (coord X h i)) := by
  rw [map_sum, LinearMap.sum_apply]
  refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, mem_spanned (m i) z, ?_⟩
  erw [Subring.mem_center_iff.1 (central_map ((termwise X).comp g) (coord_mem (H := h) i).2), map_mul]; rfl

namespace Moves

variable (m : Moves g ρ)

variable (h) in
def joint : (convex P).Convex := ⟨(3⁻¹ : ℝ) • (h.1 + h.1 ∘ ρ + h.1 ⊔ h.1 ∘ ρ),
  Divisors.smul_mem (by simp) (Divisors.add_mem (Divisors.add_mem h.2 (m.pull h.2)) (Divisors.sup_mem h.2 (m.pull h.2)))⟩

theorem dominates {a} (k : a = h.1 ∨ a = h.1 ∘ ρ ∨ a = h.1 ⊔ h.1 ∘ ρ) : (convex P).Dominates ((3 : ℝ) • (m.joint h).1) a := by
  have one {a b c : P → ℝ} (x : IsConvex a) (y : IsConvex b) (z : IsConvex c) : (convex P).Dominates (a + (b + c)) a :=
    ⟨Divisors.add_mem (Divisors.add_mem x (Divisors.add_mem y z)) x, (add_sub_cancel_left a _).symm ▸ Divisors.add_mem y z⟩
  have x := m.pull h.2; have y := Divisors.sup_mem h.2 x
  rw [joint, smul_inv_smul₀ three_ne_zero]
  obtain rfl | rfl | rfl := k <;> [convert one h.2 x y using 1; convert one x y h.2 using 1; convert one y h.2 x using 1] <;> abel

variable (h)

abbrev old := (moves_id X).axes (H := h) (p := m.joint h) ⟨3, m.dominates (.inl rfl)⟩
abbrev new := m.axes (H := h) (p := m.joint h) ⟨3, m.dominates (.inr (.inl rfl))⟩

variable {h}

theorem act_comp (dom : h.1 ∘ ρ ∈ Deg p) : (act X.self.wide w p).comp (m.axes dom).ring = ((IsAction.of (moved g w)).exact h 1).hom :=
  IsAction.ext _ fun _ _ k => (congrArg (act X.self.wide w p) ((m.map dom).alg_of k)).trans (IsAction.hom_of _ ((m.map dom).mem k))

theorem equation {T : PartialClassEmbedding.Test (X.self.all.axes h)} (plain : T.IsPlain) (dom : h.1 ∘ ρ ∈ Deg p) {t : ℝ} (pos : 0 < t) : letI γ := t • (m.axes dom).deg T.γ
    (m.axes dom).deg (T.ξ t).g = γ ∧ (m.axes dom).ring (T.ξ t).x = (eqn X.self.wide γ).x ∧ 1 ∈ X.self.wide.sec γ := by
  have e : (m.axes dom).deg (T.ξ t).g = t • (m.axes dom).deg T.γ := congrArg _ (T.powers.deg t)
  have := And.intro (alg_eq (m.map dom) (T.ξ t).mem) ((m.map dom).mem (value_mem (T.ξ t).mem))
  rw [plain.2 t pos, map_one] at this
  exact e ▸ ⟨rfl, this⟩

theorem has {T : PartialClassEmbedding.Test (X.self.all.axes h)} (plain : T.IsPlain) (dom : h.1 ∘ ρ ∈ Deg p) {Λ 𝒩 b η} {E : (X.self.wide.axes p).Mod R} {f} (c : Common X.self.wide w Λ 𝒩 b η E f)
    (sees : Sees X.self.wide 𝒩 p ⟨_, dom⟩) : T.Has ((IsAction.of (moved g w)).exact h 1).hom b (fun D => Λ (D.1 ∘ ρ)) η (PartialClassEmbedding.value (T.t.mapDomain (m.axes dom).deg) E) := by
  obtain ⟨F, u, o, hl, row⟩ := exists_push (b := b) (m.axes dom) (c.rounds.mono zero_le le_rfl) fun n l => c.rows sees l
  refine m.act_comp (w := w) dom ▸ ⟨F, u, o, squeeze_zero' (.of_forall fun _ => FinPart.norm_nonneg _) (eventually_mem_nhdsWithin.mono fun t (pos : 0 < t) => ?_)
    (by simpa only [mul_zero] using (c.thick fun t pos => (m.equation plain dom pos).2.2).const_mul (cost d 3)), ?_⟩
  · rw [← size_polar, ← size_polar, size_eq_sum]
    refine (size_le (X.self.wide.rich p).mem (K := 3) sees.2.1 _).trans_eq' ((size_eq_sum ..).trans (Finset.sum_congr rfl fun n _ => ?_))
    exact (row _ (eqn _ _) (m.equation plain dom pos).1 (m.equation plain dom pos).2.1 (n • (X.self.all.axes h).h)).symm
  refine (abs_nonpos_iff.2 (sub_eq_zero.2 (.trans ?_ (Finsupp.sum_mapDomain_index (h := fun a t => t * E.obj.chi a) (by simp) (by simp [add_mul])).symm))).trans η.2
  simp only [PartialClassEmbedding.value, Finsupp.sum, Axes.Large.chi, hl]

end Moves

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_translates (K : ℕ) : ∃ C : ℕ, K ≤ C ∧ ∀ {P : Type} [Divisors P] {X : Model P d} {H}, X.IsBig H → 0 ≤ H → ∀ c ≥ (2 * d : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∃ ε > 0,
    ∀ ⦃E⦄ ⦃h : (convex P).Convex⦄, IsConvex E → 0 ≤ E → h.1 = H + E → ∀ {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {w} {Z : Submodule R V} {η},
    letI Λ := spanned X.self.wide w Z; letI 𝒩 := (· + E) '' ball X H ε
    Margins X.self.wide w Z h c (2 * δ) C m η → (∀ S ∈ 𝒩, ∀ S' ∈ 𝒩, ∀ n ≤ C, 𝔤 (Λ ((n + c + δ) • S)) (Λ ((n + c) • S')) ≤ η ∧ 𝔤 (Λ ((n + c) • S)) ⊥ ≤ m * η) ∧
      ∀ ⦃T : PartialClassEmbedding.Test (X.self.all.axes h)⦄ ⦃a⦄, T.IsPlain → T.Has ((IsAction.of w).res (termMap X h)).hom C (fun D => Λ (D + c • h.1)) η a →
        ∀ ⦃g ρ⦄ (k : Moves (X := X) g ρ), E ∘ ρ = E → H ∘ ρ ∈ ball X H ε → (k.joint h).1 ∈ 𝒩 ∧ ∃ (F : (X.self.wide.axes (k.joint h)).Mod R) (f : _),
          Common _ w (fun D => Λ (D + c • h.1)) 𝒩 K (C * η) F f ∧ |PartialClassEmbedding.value (T.t.mapDomain (k.old h).deg) F - a| ≤ C * η ∧
            Fits T K δ m (C * η) (moved g w) (fun D => Λ ((D.1 + c • h.1) ∘ ρ)) (fun n => (𝔤 (Λ ((n + c) • h.1)) ⊥).toNNReal) (PartialClassEmbedding.value (T.t.mapDomain (k.new h).deg) F) := by
  obtain ⟨B, C₀, common⟩ := exists_common d (K + width d)
  have pos := cost_filtration_const_pos (r := d)
  obtain ⟨C, wide, range, next, cost, big⟩ := ((eventually_ge_atTop K).and ((eventually_ge_atTop B).and ((eventually_ge_atTop ((d + 2) * width d)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (C₀ * (2 ^ (d + 1) * (3 * d + 5)) + 1)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((sumCost d + 1) * (C₀ * (2 ^ (d + 1) * (3 * d + 5)) + 1))))))).exists
  refine ⟨C, wide, fun {P _ X H} large z c far δ ⟨pδ, unit⟩ m => ?_⟩
  have dim : (1 : ℝ) ≤ d := Nat.one_le_cast.2 NeZero.one_le
  obtain ⟨θ, pθ, common, small⟩ := ((common m).and (((continuous_const_mul (C + c + 2 * δ)).tendsto' 0 0 (mul_zero _)).eventually_le_const pδ)).exists_gt
  refine (exists_nearby large pθ).imp fun ε ⟨pε, near⟩ => ⟨pε, fun E h cE zE eq R V _ _ _ _ _ w Z η margins => ?_⟩
  replace near := near cE zE
  have room : Room c (2 * δ) θ C := ⟨by positivity, by linarith, by linarith⟩
  have old : h.1 ∈ (· + E) '' ball X H ε := ⟨H, self_mem_ball large.1 z pε, eq.symm⟩
  have margin {a b n} (x y l) := margins.close near old room (a := a) (b := b) (n := n) (t := δ) x y l ⟨pδ.le, by simp⟩
  have close {a b} {n : ℕ} (x y l) := add_zero (n + c : ℝ) ▸ margins.close near old room (a := a) (b := b) (n := n) x y l ⟨le_rfl, by positivity⟩
  refine ⟨fun _ x _ y n l => ⟨margin x y l, margins.le near old room x l⟩, fun T a plain has g ρ k fixed mem => ?_⟩
  have new : h.1 ∘ ρ ∈ (· + E) '' ball X H ε := ⟨_, mem, by rw [eq, Pi.add_comp, fixed]⟩
  have sup := near.sup old new
  have mid : (k.joint h).1 ∈ (· + E) '' ball X H ε := by
    convert near.mean (near.mean old new one_half_pos.le one_half_pos.le (add_halves 1)) sup (a := 2 / 3) (b := 1 / 3) (by norm_num) (by simp) (by norm_num) using 1
    simp only [Moves.joint]; module
  have steady := margins.steady near old room
  have more : (η : ℝ≥0∞) ≤ ↑(2 ^ (d + 1) * (3 * d + 5) * η) := ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' (mod_cast Nat.succ_le_of_lt (by positivity)))
  obtain ⟨F, f, o⟩ := common (k.joint h) (x := fun i => ⟨_, central_map (termwise X) (coord_mem (H := h) i).2⟩) (Λ := fun D => spanned X.self.wide w Z (D + c • h.1))
    ⟨steady.1, fun x y l => ((𝔤).mono_left (steady.mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by gcongr) (near.nef x).2)))).trans ((steady.gap x y (l.trans range)).trans more),
      fun x l => (steady.bounded x (l.trans range)).trans (mul_le_mul_right more _)⟩ near old mid
    (fun i => ⟨(coord_mem i).1, (congrArg ((IsAction.of w).res (termMap X h)).hom ((X.self.all.axes h).toSpace.ring_x i)).trans (IsAction.hom_eq _ ((X.self.all.axes h).mem i))⟩)
    fun n u v => (has.isNearlyRegularLattice_of_has ((IsAction.keeps _).2 fun _ _ _ m => steady.1 (fn_mem m))).flaw n u (by omega)
  have sees {a} (e : a = h.1 ∨ a = h.1 ∘ ρ) (dom) : Sees X.self.wide ((· + E) '' ball X H ε) (k.joint h) ⟨a, dom⟩ :=
    ⟨by grind, k.dominates (by tauto), ⟨_, 3, k.dominates (.inr (.inr rfl))⟩, sup, k.dominates (.inr (.inr rfl)), by obtain rfl | rfl := e <;> simp,
      fun p => by dsimp [Moves.joint]; linarith [le_max_left (h.1 p) (h.1 (ρ p)), le_max_right (h.1 p) (h.1 (ρ p))]⟩
  have total : C₀ * (2 ^ (d + 1) * (3 * d + 5) * η) + η ≤ C * η := by grw [← cost]; exact le_of_eq (by ring)
  have first := ENNReal.coe_le_coe.2 (le_self_add.trans total); have last := ENNReal.coe_le_coe.2 (le_add_self.trans total)
  have row (t : ℝ) {D : Deg h} (e : D.1 = t • h.1) : (D.1 + c • h.1) ∘ ρ = (t + c) • h.1 ∘ ρ := by rw [e, ← add_smul]; rfl
  have nat (n : ℕ) := row n (D := n • Tests.Space.polar h) (Nat.cast_smul_eq_nsmul ..).symm
  refine ⟨mid, F, f, ⟨o.1.mono le_self_add (le_self_add.trans total), fun s l => let ⟨a, b, p, u, v⟩ := o.2 s (le_add_right l); ⟨a, b, (p · · |>.trans first), u.trans first, v.trans first⟩, o.3⟩,
    ?_, fun _ _ s m => spanned_keeps (sec_le (le_of_eq (by ext; simp)) (k.mem m)), ((k.has plain _ o (sees (.inr rfl) _)).mono le_self_add le_rfl |>.near fun n l => ?_).mono le_rfl total,
    fun n l => ?_, fun n l => ?_, fun n l => ?_, fun n l => ((𝔤).eq_zero ?_).trans_le zero_le⟩
  · replace has : T.Has ((IsAction.of (moved (.id _) w)).exact h 1).hom _ _ _ _ := has.mono next le_rfl
    grw [(((moves_id X).has plain _ o (sees (.inl rfl) _)).mono le_add_self le_rfl).unique has, ← big]; exact le_of_eq (by push_cast; ring)
  · obtain ⟨b, x, e⟩ := margins.mixed near old room new n.cast_nonneg
    rw [Nat.cast_smul_eq_nsmul] at e
    erw [nat, e]; exact ⟨close x new (l.trans wide), close new x (l.trans wide)⟩
  · rw [nat, add_comm (𝔤 _ _)]; exact ENNReal.coe_toNNReal_le_self.trans (((𝔤).triangle ..).trans (add_le_add ((close old new (l.trans wide)).trans last) le_rfl))
  · rw [nat]; exact (margins.le near old room new (l.trans wide)).trans (mul_le_mul_right last _)
  · rw [nat, row (n + δ) (by change n • h.1 + δ • h.1 = _; module), add_right_comm]; exact (margin new new (l.trans wide)).trans last
  dsimp only
  rw [row (n - d + 1) (by change n • h.1 - d • h.1 + h.1 = _; module), row (n - d) (by change n • h.1 - d • h.1 = _; module), add_right_comm]
  refine spanned_le fun s m v z => ?_
  obtain ⟨u, mem, rfl⟩ := k.exists_sum (by linarith [n.cast_nonneg (α := ℝ)]) m
  exact sum_mem_spanned mem z

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
