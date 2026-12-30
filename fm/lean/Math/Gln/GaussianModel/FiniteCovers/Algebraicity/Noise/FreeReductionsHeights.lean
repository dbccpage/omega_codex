import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.LocalReductions
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FibreNoises
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Height
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Rank
open scoped FiniteCoverTheory.Flags

noncomputable section
open Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre Carrier
variable {G : Type} {W : Ground G} {I : Index} {A A' : Carrier I} {B C : FinAb I} {T : Type*} [Plots I T]

theorem Ground.neutral_rays {A J : Type} [AddCommGroup A] [Finite A] [Fintype J] (α : J → A) (w : J → ℝ) :
    Av.Neutral (L := W.L A) (W.slices.rays α w) := by
  have : NeZero (Nat.card A * ∏ j, (⌊Real.exp (w j)⌋₊ + 1)) := ⟨(Nat.mul_pos Nat.card_pos (by positivity)).ne'⟩
  have whole {Ω : Type} [Finite Ω] [Nonempty Ω] (c) : Av.Neutral (L := W.L Ω) (W.whole Ω c) := W.neutral_chart _ Shtuka₂.isChart_bot
  refine W.neutral_slice (W.neutral_move _ (Av.neutral_flag_add (Av.neutral_flag_add (W.neutral_move _ (W.neutral_oplus
    (Av.neutral_flag_add (W.neutral_chart _ (boxCells_isReading _ fun j => ?_).isChart) (whole _)) Av.neutral_zero))
    (W.neutral_oplus (whole _) Av.neutral_zero)) (W.neutral_oplus (whole _) Av.neutral_zero)))
  exact (Finset.dvd_prod_of_mem (fun j => ⌊Real.exp (w j)⌋₊ + 1) (Finset.mem_univ j)).mul_left _

namespace Fibre.State

theorem neutral_ray (α : ∀ i, B i) (w : I.K) : ((W.generic I).ray α w).Neutral :=
  ⟨_, is_ray (W := fun i => w.out i * I.U i) (w.is_out.congr (.of_forall fun i => (mul_div_cancel_right₀ _ (I.U_pos i).ne').symm)),
    fun _ => by unfold Slices.ray; exact W.neutral_rays _ _⟩

theorem isMark_ray (α : ∀ i, B i) (w : I.K) : ((W.generic I).ray α w).IsMark := ⟨neutral_ray α w, isSelfPairedNoise_ray.le_one⟩

theorem hat_ray (α : ∀ i, B i) (w : I.K) : ((W.generic I).ray α w).hat = ((W.generic I).ray α w).mark :=
  (isMark_ray α w).hat_eq isSelfPairedNoise_ray

variable {φ : Fibre I} {S Y : φ.State B} {P : φ.State C} {g : B.Hom C} {c : I.K}

theorem IsSelfPairedStateNoise.pull_sup_le (h : S.IsSelfPairedStateNoise) (k : P.IsSelfPairedStateNoise) (le : c ≤ 1) : S.pull g (P ⊔ c • 1) ≤ S.pull g P ⊔ c • 1 := fun x m => by
  obtain ⟨m, n⟩ := mem_pull.1 m
  obtain ⟨y, hy, z, hz, e⟩ := mem_sup.1 n
  have : z ∈ (c • S).map g ⊔ c • P := by
    rw [map_smul, ← smul_sup, ← ((h.map g).sup k).smul_inf le, State.one_smul]
    exact mem_inf.2 ⟨mem_sup.2 ⟨_, app_mem_map g m, _, neg_mem hy, by rw [← e]; abel⟩, hz⟩
  obtain ⟨_, a, y', hy', rfl⟩ := mem_sup.1 this
  obtain ⟨x', hx', rfl⟩ := mem_map.1 a
  have l {D} (Z : φ.State D) : c • Z ≤ Z := (smul_le_smul le le_rfl).trans_eq State.one_smul
  refine mem_sup.2 ⟨x - x', mem_pull.2 ⟨sub_mem m (l S hx'), ?_⟩, x', smul_le_smul le_rfl h.le_one hx', sub_add_cancel ..⟩
  rw [show g.app (x - x') = y + y' by rw [FinAb.Hom.app_sub, ← e]; abel]
  exact add_mem hy (l P hy')

theorem shift_map_le_iff (h : 0 ≤ c) : (Y + c • 1).map g ≤ P + c • 1 ↔ Y.map g ≤ P := by
  simp only [← mor_iff, flag_add, flag_smul_one h]
  refine ⟨fun k => ?_, (·.sum (Flag.mor_one _ le_rfl))⟩
  simpa [Y.isState.add_one_add_one, P.isState.add_one_add_one] using k.sum (Flag.mor_one _ (le_refl (-c)))

theorem pull_shift (h : 0 ≤ c) : (Y + c • 1).pull g (P + c • 1) = Y.pull g P + c • 1 := by
  have e (Z : φ.State B) : Z + c • 1 ≤ (Y + c • 1).pull g (P + c • 1) ↔ Z ≤ Y.pull g P := by
    simp only [le_pull_iff, add_smul_one_le_iff, shift_map_le_iff h]
  obtain ⟨Z, k⟩ := exists_shift (bot_add.ge.trans ((e ⊥).2 bot_le))
  exact le_antisymm (k.ge.trans (add_smul_one_le_iff.2 ((e Z).1 k.le))) ((e _).2 le_rfl)

theorem IsSelfPairedStateNoise.smul_add_smul (h : Y.IsSelfPairedStateNoise) (k : S.IsSelfPairedStateNoise) (le : Y ≤ S) {a b : I.K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a • Y + b • S = (a + b) • Y ⊔ b • S := by
  refine (eq_of_dim_le (sup_le ((State.add_smul ha hb).trans_le (by gcongr)) (le_sup_right.trans sup_le_add)) ?_).symm
  have := dim_mono ((inf_le_inf_left _ (smul_le_smul le_rfl k.le_one)).trans_eq (h.smul_inf (le_add_of_nonneg_left ha (a := b))))
  have e := dim_sup_add_inf ((a + b) • Y) (b • S)
  simp only [dim_add, dim_smul ha, dim_smul hb, dim_smul (add_nonneg ha hb)] at *
  linarith

end Fibre.State

theorem Ground.ev_app (π : A.To B) (f : A'.Hom A) (x : (W.generic I).free.E A') :
    (W.generic I).ev π (f x) = (W.generic I).ev (fun i => (π i).comp (f.out i)) x := BoxModel.ev_app π f x

theorem Ground.ev_red_eq_zero {N : I.Z} (h : N ≠ 0) {x} : (W.generic I).ev (A.red N) x = 0 ↔ ∃ y, x = N • y :=
  BoxModel.ev_red_eq_zero (M := (W.generic I).model) h

namespace Ground
open State
variable (W I)

@[reducible] def boxes : BoxModel I (Spot I G) where
  toFinModel := (W.reduced I).toFinModel
  ray α w := ((W.generic I).ray α w).hat
  ray_congr _ h := congrArg _ (ray_congr h)
  map_ray f α w := by rw [hat_ray, hat_ray, ← map_ray]; exact ((isMark_ray α w).mark_map f).symm
  ray_smul _ _ _ _ h := hat_mono (ray_smul_le h)
  ray_divide α N w h := show _ ≤ State.hat _ ⊔ State.hat _ by
    simp only [hat_ray, ← (isMark_ray _ _).mark_sup (isMark_ray _ _)]
    exact (isMark_ray _ _).mark_mono ((isMark_ray _ _).sup (isMark_ray _ _)) (ray_divide h)
  dim_ray k h e := (dim_hat k _).trans (dim_ray h e)
  plot_ray h k := internal_hat (internal_ray h k)

abbrev gen : Model I := (W.generic I).free
protected abbrev loc : Model I := (W.boxes I).free

def hatHom : (W.generic I).model.Hom (W.boxes I) where
  toFun Y := (Fibre.SelfPairedStateNoise.state Y).hat
  map_le h := map_hat_le h
  dim_eq k := ⟨fun _ => (), fun _ => dim_hat k _⟩
  ray _ _ := rfl
  internal := internal_hat ⟨id⟩

variable {I}

def O (t : I.K) : AddSubgroup ((W.loc I).E A) where
  carrier := {x | ∀ B (π : A.To B), (W.boxes I).ev π x ∈ (min (1 - t) 1 • 1 : (W.generic I).State B).mark}
  zero_mem' _ _ := by rw [map_zero]; exact zero_mem _
  add_mem' a b B π := by rw [map_add]; exact add_mem (a B π) (b B π)
  neg_mem' a B π := by rw [map_neg]; exact neg_mem (a B π)

end Ground

namespace Model.Noise

def hat (Y : (W.gen I).Noise A) : (W.loc I).Noise A := (W.hatHom I).free Y

def Neutral (Y : (W.gen I).Noise A) : Prop := ∀ B (π : A.To B), (Y.state π).Neutral

def FreeCarrierHeightLE (Y : (W.gen I).Noise A) (ξ H : I.K) : Prop := ∀ B (π : A.To B), (Y.state π).StateTrueHeightLE ξ.out H

def Embeds (Y : (W.gen I).Noise A) (π : A.To B) : Prop := ∃ V, Y ≤ V ∧ Neutral V ∧ V.Faithful π

variable {Y V : (W.gen I).Noise A} {Z : (W.gen I).Noise A'} {π : A.To B} {π' : A.To C} {f : A.Hom A'} {t c ξ H : I.K}
  {n : (W.generic I).State B} {n' : (W.generic I).State C} {x : (W.loc I).E A}

theorem neutral_box (w : A.Widths) (t : I.K) : ((W.gen I).box w t).Neutral := fun B π => by
  classical
  obtain ⟨s, tame, le⟩ := w.tame
  have : I.Tame fun i => (∑ j, max ((w.out i j + t.out i) * I.U i) 0) / I.U i :=
    (A.tame.mul (tame.add t.is_out.tame.abs)).of_le <| .of_forall fun i => by
      have := I.U_pos i
      rw [abs_of_nonneg (by positivity), div_le_iff₀ this, mul_assoc, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun j _ => max_le (by gcongr; exacts [le_of_abs_le (le i j), le_abs_self _])
        (mul_nonneg (add_nonneg ((abs_nonneg _).trans (le i j)) (abs_nonneg _)) this.le)
  obtain ⟨Y, -, -, h, spans⟩ := (W.generic I).exists_rays A.tame (fun i j => π i (A.unit i (some j))) this.is
  suffices ((W.gen I).box w t).state π = Y from this ▸ ⟨_, h, fun _ => W.neutral_rays _ _⟩
  refine eq_of_forall_ge_iff fun Z => (spans_box (v := fun i j => w.out i j + t.out i) π ⟨_, I.tiny_zero, by simp⟩ Z).trans
    (spans.congr (.of_forall fun i => Set.ext fun x => ?_) Z).symm
  have e (a : A i) : ∑ j, A.coord i a j • π i (A.unit i (some j)) = π i a := by
    simp only [← map_zsmul, ← map_sum, Carrier.unit, Option.elim]
    refine congrArg _ ((AddEquiv.symm_apply_eq _).2 (funext fun k => ?_))
    simp [Pi.single_apply]
  simp only [sum_mults, Set.mem_ofPred_eq, (A.coord i).surjective.exists, e, Set.mem_image, eq_comm (a := x)]

theorem Neutral.isMark (h : V.Neutral) (π : A.To B) : (V.state π).IsMark := ⟨h B π, (V.isSelfPairedNoise_state π).le_one⟩

theorem map_hat_le (h : Y.map f ≤ Z) : Y.hat.map f ≤ Z.hat := (W.hatHom I).free_map_le h
theorem hat_mono (h : Y ≤ V) : Y.hat ≤ V.hat := by simpa using map_hat_le (f := .id A) (by simpa using h)

@[simp] theorem dim_hat (k : Spot I G) (Y : (W.gen I).Noise A) : ((W.boxes I).rank k).dim Y.hat = (W.generic I).rank.dim Y :=
  (W.hatHom I).dim_free fun _ => State.dim_hat k _

@[fun_prop] theorem internal_hat {Y : T → (W.gen I).Noise A} (h : Internal Y) : Internal fun x => (Y x).hat :=
  (W.hatHom I).internal_free.comp h

theorem ev_mem_hat (h : x ∈ Y.hat) (π : A.To B) : (W.boxes I).ev π x ∈ (Y.state π).hat :=
  (W.hatHom I).under_free_le (ev_mem_under h π)

private theorem ev_pair {κ : Type} [Plots I κ] {M : BoxModel I κ} (π : A.To B) (π' : A.To C) (x : M.free.E A) :
    M.ev (B := B.prod C) (fun i => (π i).prod (π' i)) x = FinElements.pair (M.ev π x) (M.ev π' x) :=
  FinElements.prod_ext ((M.app_ev (π' := π) (.of_forall fun _ _ => rfl) x).trans (by simp))
    ((M.app_ev (π' := π') (.of_forall fun _ _ => rfl) x).trans (by simp))

private theorem gen_pair (π : A.To B) (π' : A.To C) (x : (W.gen I).E A) :
    (W.generic I).ev (B := B.prod C) (fun i => (π i).prod (π' i)) x = FinElements.pair ((W.generic I).ev π x) ((W.generic I).ev π' x) :=
  ev_pair (M := (W.generic I).model) π π' x

theorem Neutral.transfer (hV : V.Neutral) (a : n.IsMark) (b : n'.IsMark)
    (h : ∀ x ∈ V, (W.generic I).ev π x ∈ n → (W.generic I).ev π' x ∈ n') (m : x ∈ V.hat)
    (k : (W.boxes I).ev π x ∈ n.mark) : (W.boxes I).ev π' x ∈ n'.mark := by
  have s := hV.isMark (B := B.prod C) fun i => (π i).prod (π' i)
  have := ev_mem_hat (B := B.prod C) m fun i => (π i).prod (π' i)
  rw [s.hat_eq (isSelfPairedNoise_state ..), ev_pair] at this
  refine (s.pull (.fst B C) a).map_mark_le (f := .snd B C) b (State.map_le_iff.2 fun z m => ?_)
    (FinModel.Noise.mem_map.2 ⟨FinElements.pair ((W.boxes I).ev π x) ((W.boxes I).ev π' x), ?_, by simp⟩)
  · obtain ⟨m, k⟩ := State.mem_pull.1 m
    obtain ⟨y, my, rfl⟩ := mem_state.1 m
    rw [gen_pair] at k ⊢
    simpa using h y my (by simpa using k)
  · rw [s.mark_pull _ a]
    exact FinModel.Noise.mem_pull.2 ⟨this, by simpa using k⟩

theorem Neutral.transfer_sup (hV : V.Neutral) (a : n.IsMark) (a' : n.IsSelfPairedStateNoise) (b : n'.IsMark) (le : c ≤ 1)
    (h : ∀ x ∈ V, (W.generic I).ev π x ∈ n → (W.generic I).ev π' x ∈ n') (m : x ∈ V.hat) :
    (W.boxes I).ev π x ∈ (n ⊔ c • 1).mark → (W.boxes I).ev π' x ∈ (n' ⊔ c • 1).mark := by
  refine hV.transfer (a.sup (State.isMark_one.smul le)) (b.sup (State.isMark_one.smul le)) (fun y m k => ?_) m
  obtain ⟨_, u, z, hz, e⟩ := State.mem_sup.1 <| (V.isSelfPairedNoise_state (B := B.prod C) fun i => (π i).prod (π' i)).pull_sup_le
    (g := .fst B C) a' le (State.mem_pull.2 ⟨mem_state.2 ⟨y, m, rfl⟩, by rw [gen_pair]; simpa using k⟩)
  obtain ⟨u, u'⟩ := State.mem_pull.1 u
  obtain ⟨y', m', rfl⟩ := mem_state.1 u
  rw [gen_pair] at u' e
  rw [gen_pair] at e
  exact State.mem_sup.2 ⟨_, h y' m' (by simpa using u'), _, State.map_le_smul_one le_rfl _ (State.app_mem_map (.snd B C) hz),
    by simpa using congrArg (FinAb.Hom.snd B C).app e⟩

theorem Faithful.embeds {w : A.Widths} (h : ((W.gen I).box w t).Faithful π) (le : Y ≤ (W.gen I).box w t) : Y.Embeds π :=
  ⟨_, le, neutral_box w t, h⟩

theorem exists_embeds (Y : (W.gen I).Noise A) : ∃ N : I.Z, N ≠ 0 ∧ ∀ N' ≠ 0, N ∣ N' → Y.Embeds (A.red N') :=
  let ⟨t, le⟩ := (W.gen I).le_box Y
  let ⟨N, a, b⟩ := ((W.gen I).box (0 : A.Widths) t).exists_faithful
  ⟨N, a, fun N' c d => (b N' c d).embeds le⟩

structure Square (f : A.Hom A') (Y : (W.gen I).Noise A) (Z : (W.gen I).Noise A') (π : A.To B) (π' : A'.To C) (g : B.Hom C) : Prop where
  source : Y.Embeds π
  target : Embeds (Y.map f ⊔ Z) π'
  comm : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i (f.out i a)

theorem exists_square (f : A.Hom A') (Y : (W.gen I).Noise A) (Z : (W.gen I).Noise A') :
    ∃ (B C : FinAb I) (π : A.To B) (π' : A'.To C) (g : B.Hom C), Square f Y Z π π' g := by
  obtain ⟨t, a⟩ := (W.gen I).le_box Y
  obtain ⟨t', b⟩ := (W.gen I).le_box (Y.map f ⊔ Z)
  obtain ⟨B, C, π, π', g, h, k, e⟩ := f.exists_square (max t t')
  exact ⟨B, C, π, π', g, (faithful (box_mono (le_max_left ..)) h).embeds a, (faithful (box_mono (le_max_right ..)) k).embeds b, e⟩

namespace Embeds

theorem mono (h : V.Embeds π) (le : Y ≤ V) : Y.Embeds π := Exists.imp (fun _ => And.imp_left le.trans) h
theorem faithful (h : Y.Embeds π) : Y.Faithful π := let ⟨_, a, _, b⟩ := h; b.mono a

theorem faithful_hat (h : Y.Embeds π) : Y.hat.Faithful π := fun x m e => BoxModel.ev_ext fun C π' => by
  obtain ⟨V, le, a, b⟩ := h
  simpa using a.transfer (π := π) (π' := π') State.isMark_bot State.isMark_bot
    (fun y m k => by simp [b y m (State.mem_bot.1 k)]) (hat_mono le m) (by simpa using e)

theorem under_hat (h : Y.Embeds π) : Y.hat.under π = (Y.state π).hat :=
  (W.reduced I).faithful (under_le_iff.2 fun _ m => ev_mem_hat m π) fun k =>
    ((State.dim_hat k _).trans (h.faithful.dim_state.trans ((dim_hat k Y).symm.trans (h.faithful_hat.dim_eq k)))).le

theorem dim_eq_term (h : Y.Embeds π) (a : n.IsMark) {Z : (W.loc I).Noise A}
    (e : ∀ x, x ∈ Z ↔ x ∈ Y.hat ∧ (W.boxes I).ev π x ∈ n.mark) (k : Spot I G) :
    ((W.boxes I).rank k).dim Z = (Y.state π).term (k.p, k.γ) k.δ n := by
  obtain rfl : Z = Y.hat.lift π n.mark := Noise.ext fun x => (e x).trans mem_lift.symm
  rw [(h.faithful_hat.mono fun _ m => (mem_lift.1 m).1).dim_eq, under_lift, h.under_hat]
  exact State.dim_hat_inf k (Y.isSelfPairedNoise_state π).le_one a

theorem mem_O (h : Y.Embeds π) (m : x ∈ Y.hat) : x ∈ W.O t ↔ (W.boxes I).ev π x ∈ (min (1 - t) 1 • 1 : (W.generic I).State B).mark := by
  refine ⟨fun k => k B π, fun k C π' => ?_⟩
  obtain ⟨V, le, a, b⟩ := h
  simpa only [bot_sup_eq] using a.transfer_sup (π := π) (π' := π') State.isMark_bot State.isSelfPairedNoise_bot State.isMark_bot
    (min_le_right (1 - t) 1) (fun y m k => by simp [b y m (State.mem_bot.1 k)]) (hat_mono le m) (by rwa [bot_sup_eq])

variable [Group G] [Finite G]

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Model.Noise.Neutral.ht (h : V.Neutral) (ξ : I.K) : V.FreeCarrierHeightLE ξ 0 := fun B π =>
  let ⟨_, a, b⟩ := (h B π).1; State.ht_neutral a (.of_forall b)

theorem ht_iff (h : Y.Embeds π) : Y.FreeCarrierHeightLE ξ H ↔ (Y.state π).StateTrueHeightLE ξ.out H := by
  refine ⟨fun k => k B π, fun k C π' => ?_⟩
  obtain ⟨V, le, a, b⟩ := h
  have := ((a.ht ξ (B.prod C) fun i => (π i).prod (π' i)).pull (.fst B C) k).map (.snd B C)
  rwa [zero_add, ← Faithful.state_pull (f := .id A) (b.mono (by simpa using le)) (.of_forall fun _ _ => rfl), pull_id,
    inf_eq_right.2 le, map_state (π' := π') (.of_forall fun _ _ => rfl)] at this

end Embeds

namespace Square
variable {π' : A'.To C} {g : B.Hom C} (h : Square f Y Z π π' g)
include h

theorem ev_app {κ : Type} [Plots I κ] {M : BoxModel I κ} (x : M.free.E A) : M.ev π' (f x) = g.app (M.ev π x) :=
  (M.ev_app π' f x).trans (M.app_ev h.comm x).symm

theorem state_pull : (Y.pull f Z).state π = (Y.state π).pull g (Z.state π') := h.target.faithful.state_pull h.comm

theorem state_push : (Y.map f ⊔ Z).state π' = (Y.state π).map g ⊔ Z.state π' := by
  rw [state_sup, state_map, map_state (π' := fun i => (π' i).comp (f.out i)) h.comm]

theorem dim_pull (k : Spot I G) : ((W.boxes I).rank k).dim (Y.hat.pull f Z.hat) =
    (W.reduced I).dim k ((Y.state π).hat.pull g (Z.state π').hat) := by
  rw [(h.source.faithful_hat.mono pull_le).dim_eq,
    (h.target.faithful_hat.mono (sup_le (map_hat_le le_sup_left) (hat_mono le_sup_right))).under_pull h.comm,
    h.source.under_hat, (h.target.mono le_sup_right).under_hat]

end Square

theorem exists_le_hat (Z : (W.loc I).Noise A) : ∃ Y : (W.gen I).Noise A, Z ≤ Y.hat := by
  obtain ⟨t, le⟩ := (W.loc I).le_box Z
  obtain ⟨B, π, h⟩ := A.exists_separates t
  refine ⟨(W.gen I).box 0 t, le_trans (b := (W.loc I).box 0 t) le (((faithful le_rfl h).le_iff le_rfl ((W.hatHom I).free_le_box le_rfl)).2 ?_)⟩
  rw [(W.hatHom I).under_free le_rfl h]
  exact under_box_le_iff.2 fun j => State.hat_mono (state_box_le_iff.1 le_rfl j)

theorem exists_O (Z : (W.loc I).Noise A) (t : I.K) : ∃ Z' : (W.loc I).Noise A, ∀ x, x ∈ Z' ↔ x ∈ Z ∧ x ∈ W.O t := by
  obtain ⟨Y, le⟩ := Z.exists_le_hat
  obtain ⟨N, a, b⟩ := Y.exists_embeds
  exact ⟨Z.lift (A.red N) _, fun x => mem_lift.trans (and_congr_right fun m => ((b N a dvd_rfl).mem_O (le m)).symm)⟩

end Model.Noise
end FiniteCoverTheory.DivisibilityMarkings
