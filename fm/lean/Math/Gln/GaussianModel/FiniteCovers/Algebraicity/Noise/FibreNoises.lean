import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FreeCarriers
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.BoxesClassicalNoises
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Carrier Shtuka₂

variable {I : Index} {φ : Fibre I} {A A' : Carrier I} {B C : FinAb I} {T : Type*} [Plots I T]

namespace Fibre

structure SelfPairedStateNoise (φ : Fibre I) (A : FinAb I) where
  state : φ.State A
  isSelfPairedNoise : state.IsSelfPairedStateNoise

instance : SetLike (φ.SelfPairedStateNoise B) (φ.E B) := ⟨fun Y => Y.state, fun ⟨_, _⟩ ⟨_, _⟩ e => by congr; exact SetLike.coe_injective e⟩
instance : Plots I (φ.SelfPairedStateNoise B) := .induced SelfPairedStateNoise.state

instance : AddSubgroupClass (φ.SelfPairedStateNoise B) (φ.E B) where
  zero_mem Y := zero_mem Y.state
  add_mem {Y} := add_mem (s := Y.state)
  neg_mem {Y} := neg_mem (s := Y.state)

theorem State.sum_app_mem {J : I → Type} [∀ i, Fintype (J i)] (few : I.Tame fun i => Fintype.card (J i)) {f : ∀ i, J i → C i →+ B i}
    {Z : φ.State B} {x : φ.E C} (h : ∀ j : ∀ i, Option (J i), FinAb.Hom.app (fun i => (j i).elim 0 (f i)) x ∈ Z) :
    FinAb.Hom.app (fun i => ∑ j, f i j) x ∈ Z := by
  obtain ⟨n, e⟩ : ∃ n : I.N, ∀ᶠ i in I.𝒰, n.out i = Fintype.card (J i) := ⟨_, Index.N.out_mk few⟩
  let F : C.Hom (B.pow n) := fun i => .mk' (fun a k => (nth (J i) k).elim 0 (f i) a) fun _ _ => by ext; simp
  let s : (B.pow n).Hom B := fun i => ∑ k, Pi.evalAddMonoidHom _ k
  have c := internal_const (X := I.N) Z
  have m : F.app x ∈ pi n fun _ => Z := (mem_pi c).2 fun j lt => by
    rw [FinAb.Hom.app_app (fun i => (nth (J i) (j.out i)).elim 0 (f i))
      ((Index.N.lt_iff_out.1 lt).mono fun i lt a => by simp [FinAb.Hom.eval, lt, F])]
    exact h _
  rw [← FinAb.Hom.app_app (f := F) (g := s) _ (e.mono fun i e a => by simp [← sum_nth (f i), ← e, Finset.sum_range, F, s])]
  refine (mem_pull.1 <| (pi_le_iff c).2 (fun j lt => le_pull_iff.2 ⟨(pi_le_iff c).1 le_rfl j lt, ?_⟩) m).2
  rw [map_map, map_congr (g := .id B) fun x _ => FinAb.Hom.app_congr
    ((Index.N.lt_iff_out.1 lt).mono fun i lt a => by simp [FinAb.Hom.single, lt, s]) x, map_id]

theorem SelfPairedStateNoise.internal_iff {Y : T → φ.SelfPairedStateNoise B} : Internal Y ↔ Internal fun x => (Y x).state := ⟨fun h => ⟨h.plot⟩, fun h => ⟨h.plot⟩⟩

variable (φ)

open SelfPairedStateNoise (internal_iff) in
def model : BoxModel I (I.Seq fun _ => Unit) where
  toFinElements := φ.elements
  Noise := φ.SelfPairedStateNoise
  bot _ := ⟨⊥, State.isSelfPairedNoise_bot⟩
  sup Y Z := ⟨_, Y.2.sup Z.2⟩
  map f Y := ⟨_, Y.2.map f⟩
  pull f Y Z := ⟨_, Y.2.pull f Z.2⟩
  dim _ Y := Y.state.dim
  ray α w := ⟨φ.ray α w, isSelfPairedNoise_ray⟩
  mem_bot := State.mem_bot.1
  mem_sup := State.mem_sup
  mem_map := State.mem_map
  mem_pull := State.mem_pull
  app_eq_zero {_ _ _ f g Y _} m e k := (State.mem_pull.1 <| (State.subgroup_ker g).le <| State.subgroup_mono k <|
    (State.subgroup_ker f).ge (State.mem_pull.2 ⟨Y.2.le_one m, State.mem_bot.2 e⟩)).2 |> State.mem_bot.1
  generic {_ _ _ _ _ _ Z _} few _ h _ := State.sum_app_mem (Z := Z.state) few h
  plot_sup h k := internal_iff.2 (State.internal_sup (internal_iff.1 h) (internal_iff.1 k))
  plot_map f h := internal_iff.2 (State.internal_map' (internal_iff.1 h) f)
  plot_pull f h k := internal_iff.2 (State.internal_pull' (internal_iff.1 h) f (internal_iff.1 k))
  exists_pi n Y h :=
    have k (s) : Internal fun j => (Y s j).state := (internal_iff.1 h).comp₂ (internal_const s) internal_id
    ⟨fun s => ⟨_, State.isSelfPairedNoise_pi (n := n) (k s) fun j _ => (Y s j).2⟩, internal_iff.2 (State.internal_pi n (internal_iff.1 h)),
      fun s j lt => ⟨fun _ m => (State.mem_pi (k s)).1 m j lt, State.map_le_iff.1 ((State.pi_le_iff (k s)).1 le_rfl j lt)⟩⟩
  dim_mono _ le := State.dim_strictMono.monotone le
  dim_map _ f Y := by simpa [add_comm] using Y.state.dim_split f ⊥
  faithful {_ Y Z} le e := SetLike.ext (SetLike.ext_iff.1 (State.eq_of_dim_le (Y := Y.state) (Z := Z.state) le (e fun _ => ())) :)
  plot_dim _ h := State.internal_dim (internal_iff.1 h)
  ray_congr _ h := by simp only [ray_congr h]
  map_ray f α w := by simp only [map_ray]
  ray_smul _ _ _ _ le _ m := ray_smul_le le m
  ray_divide _ _ _ ne _ m := ray_divide ne m
  dim_ray _ := dim_ray
  plot_ray h k := internal_iff.2 (internal_ray h k)

abbrev free : Model I := φ.model.free
abbrev rank : φ.free.Rank := φ.model.rank fun _ => ()

def ev (π : A.To B) : φ.free.E A →+ φ.E B := φ.model.ev π

end Fibre

namespace Model.Noise

def state (Y : φ.free.Noise A) (π : A.To B) : φ.State B := Fibre.SelfPairedStateNoise.state (Y.under π)

variable {Y Y' V : φ.free.Noise A} {π : A.To B} {π' : A.To C} {Z : φ.State B} {t : I.K}

theorem isSelfPairedNoise_state (Y : φ.free.Noise A) (π : A.To B) : (Y.state π).IsSelfPairedStateNoise := Fibre.SelfPairedStateNoise.isSelfPairedNoise _
theorem mem_state {z} : z ∈ Y.state π ↔ ∃ x ∈ Y, φ.ev π x = z := mem_under (M := φ.model)
@[gcongr] theorem state_mono (h : Y ≤ Y') : Y.state π ≤ Y'.state π := under_mono h
theorem state_sup : (Y ⊔ Y').state π = Y.state π ⊔ Y'.state π := congrArg Fibre.SelfPairedStateNoise.state (under_sup (M := φ.model))
@[simp] theorem state_bot : (⊥ : φ.free.Noise A).state π = ⊥ := congrArg Fibre.SelfPairedStateNoise.state (under_bot (M := φ.model))
theorem state_map (f : A.Hom A') (π : A'.To B) : (Y.map f).state π = Y.state fun i => (π i).comp (f.out i) :=
  congrArg Fibre.SelfPairedStateNoise.state (under_map (M := φ.model) f π)
theorem map_state {g : B.Hom C} (h : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) : (Y.state π).map g = Y.state π' :=
  congrArg Fibre.SelfPairedStateNoise.state (map_under (M := φ.model) h)
theorem state_β (π : (int I).To B) (w) : (φ.free.β w).state π = φ.ray (fun i => π i 1) w :=
  congrArg Fibre.SelfPairedStateNoise.state (under_β (M := φ.model) π w)

open scoped Pointwise in
theorem image_points (π : A.To B) (i) (r : A.J i → ℝ) :
    π i '' {a | ∀ j, |A.coord i a j| ≤ r j} = ∑ j, mults (π i (A.unit i (some j))) (r j) := by
  classical
  ext x
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨_, fun j => ⟨_, h j, rfl⟩, by simpa using congrArg (π i) (A.sum_unit i a)⟩
  · rintro ⟨g, h, rfl⟩
    choose n h e using h
    exact ⟨(A.coord i).symm n, by simpa using h, by rw [← A.sum_unit i ((A.coord i).symm n)]; simp [e]⟩

open scoped Pointwise in
theorem box_spec {w : A.Widths} {v : ∀ i, A.J i → ℝ} (π : A.To B)
    (h : ∃ e, I.Tiny e ∧ ∀ᶠ i in I.𝒰, ∀ j, |max (v i j) 0 - max (w.out i j + t.out i) 0| ≤ e i) :
    (((φ.free.box w t).state π).RepresentsState fun i => (φ.slices i).rays (fun j => π i (A.unit i (some j))) (v i · * I.U i)) ∧
    (((φ.free.box w t).state π).Spans fun i => π i '' {a | ∀ j, |A.coord i a j| ≤ Real.exp (v i j * I.U i)}) ∧
    ∀ Z, (φ.free.box w t).state π ≤ Z ↔ ∀ j, φ.ray (fun i => π i (A.unit i (j i))) (w.val j + t) ≤ Z := by
  classical
  obtain ⟨e, tiny, h⟩ := h
  have U (i : I) := I.U_pos i
  have is (j : ∀ i, Option (A.J i)) : I.IsTameRepresentative (fun i => max ((j i).elim (t.out i) (v i)) 0) (max (w.val j + t) 0) :=
    (((w.is_val j).add t.is_out).max I.is_zero).of_near tiny.abs <| h.mono fun i h => by
      cases j i; exacts [by simp, (h _).trans (le_abs_self _)]
  have one (j : ∀ i, Option (A.J i)) : (φ.ray (fun i => π i (A.unit i (j i))) (w.val j + t)).Spans fun i =>
      mults (π i (A.unit i (j i))) (Real.exp ((j i).elim (t.out i) (v i) * I.U i)) := by
    obtain pos | le := lt_or_ge 0 (w.val j + t)
    · have is := max_eq_left pos.le ▸ is j
      exact Fibre.spans_mults <| is.congr <| (is.eventually_pos pos).mono fun i h => by
        rw [max_eq_left ((lt_max_iff.1 h).resolve_right (lt_irrefl _)).le, mul_div_cancel_right₀ _ (U i).ne']
    · refine fun Z => iff_of_true ((Fibre.ray_nonpos le).trans_le bot_le) <|
        (Fibre.State.receives_mults (α := fun i => π i (A.unit i (j i))) (W := fun i => max ((j i).elim (t.out i) (v i)) 0 * I.U i)
        ((is j).congr (by simp [(U _).ne'])) (max_le le le_rfl)).mono le_rfl <| .of_forall fun i _ ⟨n, h, e⟩ => ⟨n, h.trans ?_, e⟩
      have := U i
      gcongr; exact le_max_left ..
  obtain ⟨b, hb, -, le⟩ := Index.tame_uniform (e := fun i (j : Option (A.J i)) => max (j.elim (t.out i) (v i)) 0) fun j => (is j).tame
  obtain ⟨R, noise, -, flag, spans⟩ := φ.exists_rays A.tame (fun i j => π i (A.unit i (some j))) (W := fun i j => v i j * I.U i) <|
    Index.Tame.is <| (A.tame.mul hb).of_le <| le.mono fun i le => by
      simp only [Finset.sum_div, ← max_div_div_right (U i).le, mul_div_cancel_right₀ _ (U i).ne', zero_div]
      exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => le (some j)).trans (by simp))
  simp only [← image_points] at spans
  have lub (Z) : R ≤ Z ↔ ∀ j, φ.ray (fun i => π i (A.unit i (j i))) (w.val j + t) ≤ Z := by
    refine (spans Z).trans ⟨fun h j => (one j).le h <| .of_forall fun i _ ⟨n, h, e⟩ => ⟨n • A.unit i (j i), fun k => ?_, by simp [e]⟩,
      fun h => (Fibre.State.Receives.sum (J := fun i => Option (A.J i)) (T := fun _ => .map .some .univ)
      (s := fun i j => mults (π i (A.unit i j)) (Real.exp (j.elim (t.out i) (v i) * I.U i))) (by simpa using A.tame)
      fun j _ => (one j Z).1 (h j)).mono le_rfl (.of_forall fun i => by rw [image_points, Finset.sum_map]; rfl)⟩
    by_cases c : j i = some k
    · simpa [coord_unit, c] using h
    · simp [coord_unit, c, Real.exp_nonneg]
  obtain rfl : R = (φ.free.box w t).state π :=
    ((lub _).2 ((under_box_le_iff (M := φ.model)).1 le_rfl)).antisymm ((under_box_le_iff (M := φ.model) (Z := ⟨R, noise⟩)).2 ((lub R).1 le_rfl))
  exact ⟨flag, spans, lub⟩

theorem state_box_le_iff {w : A.Widths} :
    (φ.free.box w t).state π ≤ Z ↔ ∀ j, φ.ray (fun i => π i (A.unit i (j i))) (w.val j + t) ≤ Z :=
  (box_spec (v := fun i j => w.out i j + t.out i) π ⟨_, I.tiny_zero, by simp⟩).2.2 Z

theorem spans_box {w : A.Widths} {v : ∀ i, A.J i → ℝ} (π : A.To B)
    (h : ∃ e, I.Tiny e ∧ ∀ᶠ i in I.𝒰, ∀ j, |max (v i j) 0 - max (w.out i j + t.out i) 0| ≤ e i) :
    ((φ.free.box w t).state π).Spans fun i => π i '' {a | ∀ j, |A.coord i a j| ≤ Real.exp (v i j * I.U i)} := (box_spec π h).2.1

theorem is_box (w : A.Widths) (π : A.To B) {r} (h : I.IsTameRepresentative r t) : ((φ.free.box w t).state π).RepresentsState fun i =>
    (φ.slices i).rays (fun j => π i (A.unit i (some j))) fun j => (w.out i j + r i) * I.U i :=
  (box_spec π ⟨_, (h.tiny_sub t.is_out).abs, .of_forall fun _ _ => (abs_max_sub_max_le_abs ..).trans (by simp)⟩).1

theorem state_pi {n} {Y : I.N → φ.free.Noise A} (h : Internal Y) (π : A.To B) :
    (pi n Y).state (B := B.pow n) (fun i => (π i).compLeft _) = .pi n fun j => (Y j).state π := by
  have k : Internal fun j => (Y j).state π := Fibre.SelfPairedStateNoise.internal_iff.1 (h.under π)
  refine le_antisymm (fun x m => (Fibre.State.mem_pi k).2 fun j lt => ?_) ((Fibre.State.pi_le_iff k).2 fun j lt => ?_)
  · refine state_mono (Y := (pi n Y).map (.eval A n j)) (map_le_iff.2 fun _ m => (mem_pi h).1 m j lt) ?_
    rw [state_map]
    exact (map_state (g := .eval B n j) ((Index.N.lt_iff_out.1 lt).mono fun i lt a => by
      simp [FinAb.Hom.eval, Hom.eval, lt])).le (Fibre.State.app_mem_map _ m)
  · refine le_trans ?_ (state_mono (le_iSup (fun j => (Y j).map (.single A n j)) lt))
    rw [state_map]
    exact (map_state ((Index.N.lt_iff_out.1 lt).mono fun i lt a => funext fun l => by
      simp [FinAb.Hom.single, Hom.single, lt, Pi.single_apply, apply_ite (π i)])).le

theorem exists_state (h : Z.IsSelfPairedStateNoise) (le : Z ≤ V.state π) : ∃ Y ≤ V, Y.state π = Z :=
  ⟨V.lift π ⟨Z, h⟩, lift_le, congrArg Fibre.SelfPairedStateNoise.state ((under_lift (M := φ.model) (Z := ⟨Z, h⟩)).trans (inf_eq_right.2 le))⟩

theorem Faithful.le_iff_state (h : V.Faithful π) (le : Y ≤ V) (le' : Y' ≤ V) : Y ≤ Y' ↔ Y.state π ≤ Y'.state π := h.le_iff le le'
theorem Faithful.state_inf (h : (Y ⊔ Y').Faithful π) : (Y ⊓ Y').state π = Y.state π ⊓ Y'.state π :=
  congrArg Fibre.SelfPairedStateNoise.state h.under_inf
theorem Faithful.state_pull {f : A.Hom A'} {V : φ.free.Noise A'} {π' : A'.To C} {g : B.Hom C} (h : (Y.map f ⊔ V).Faithful π')
    (e : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i (f.out i a)) : (Y.pull f V).state π = (Y.state π).pull g (V.state π') :=
  congrArg Fibre.SelfPairedStateNoise.state (h.under_pull e)
theorem Faithful.dim_state (h : Y.Faithful π) : (Y.state π).dim = φ.rank.dim Y := (h.dim_eq _).symm

end Model.Noise

theorem Fibre.le_of_gap {Y Z : φ.free.Noise A} (h : φ.rank.gap Y Z = 0) : Y ≤ Z := Model.Noise.le_of_rank fun _ => h

theorem Internal.state' {Y : T → φ.free.Noise A} {π : T → A.To B} (h : Internal Y) (k : Indexed π) :
    Internal fun x => (Y x).state (π x) := Fibre.SelfPairedStateNoise.internal_iff.1 (h.under' k)

@[fun_prop] theorem Internal.state {Y : T → φ.free.Noise A} (π : A.To B) (h : Internal Y) : Internal fun x => (Y x).state π :=
  h.state' (indexed_const π)

theorem Fibre.internal_of_is {J : I → Type} {β : ∀ i, J i → Type} [∀ i j, AddCommGroup (β i j)] [∀ i j, Finite (β i j)]
    (π : ∀ i j, A i →+ β i j) (y : ∀ i j, (φ.S i).Flag (β i j)) {Y : I.Seq J → φ.free.Noise A} {w : A.Widths}
    {t : I.Seq J → I.K} (ht : Internal t) (le : ∀ j, Y j ≤ φ.free.box w (t j))
    (h : ∀ j : ∀ i, J i, ∃ tame, (φ.free.box w (t j)).Faithful (B := ⟨⟨fun i => β i (j i), tame⟩⟩) (fun i => π i (j i)) ∧
      ((Y j).state (B := ⟨⟨fun i => β i (j i), tame⟩⟩) fun i => π i (j i)).RepresentsState fun i => y i (j i)) : Internal Y := by
  obtain ⟨⟨b, hb⟩, r, hr⟩ := And.intro (ht.box (M := φ.free) (w := w)).le_box ht.isPlot
  obtain ⟨C, ρ, s⟩ := A.exists_separates b
  have one {D} {Z : φ.State D} (h : Z.IsSelfPairedStateNoise) : Z ≤ (1 : I.K) • 1 := by simpa using h.le_one
  refine .of_under (Model.Noise.faithful le_rfl s) (fun j => (le j).trans (hb j)) <| Plots.IsPlot.internal ⟨⟨fun i j =>
    (φ.slices i).push 1 Prod.snd ((φ.slices i).pull 1 Prod.fst ((φ.slices i).rays
      (fun k => (π i j (A.unit i (some k)), ρ i (A.unit i (some k)))) fun k => (w.out i k + r i j) * I.U i) (y i j)) 0,
    fun (j : ∀ i, J i) => ?_⟩, 1, fun j => one ((Y j).isSelfPairedNoise_state ρ)⟩
  obtain ⟨tame, f, is⟩ := h j
  let B : FinAb I := ⟨⟨fun i => β i (j i), tame⟩⟩
  let σ : A.To B := fun i => π i (j i)
  have n := (φ.free.box w (t j)).isSelfPairedNoise_state (BoxModel.both σ ρ)
  have n' := (Y j).isSelfPairedNoise_state σ
  have e : (Y j).state ρ = (((φ.free.box w (t j)).state (BoxModel.both σ ρ)).pull (.fst B C) ((Y j).state σ)).map (.snd B C) ⊔ ⊥ := by
    rw [← Model.Noise.Faithful.state_pull (f := .id A) (π' := σ) (f.mono (by simpa using le j)) (BoxModel.both_fst σ ρ),
      Model.Noise.pull_id, inf_eq_right.2 (le j), sup_bot_eq, Model.Noise.map_state (BoxModel.both_snd σ ρ)]
  change ((Y j).state ρ).RepresentsState _
  rw [e]
  exact Fibre.State.is_push (Fibre.State.is_pull (Model.Noise.is_box w _ (hr j)) is I.is_one zero_le_one (one n) (one n') _)
    Fibre.Flag.is_zero I.is_one zero_le_one (one (n.pull _ n')) bot_le _

end FiniteCoverTheory.DivisibilityMarkings
