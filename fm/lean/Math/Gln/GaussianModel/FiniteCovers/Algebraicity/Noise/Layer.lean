import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.State
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.TameSums
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

def FiniteCoverTheory.Shtuka₂.System.layerErr (S : System) {A : Type} [AddCommGroup A] (u e : ℝ) (y z : S.Flag A) : ℝ :=
  GaussianFoundations.Flag.mean z ^ 2 + S.sheared (fun x => x) 0 z ^ 2 + S.sheared (fun x => x) z z ^ 2 + S.sheared (fun x => x) z (S.whole A (-1)) ^ 2 +
    |GaussianFoundations.Flag.pair z (S.whole A (-1)) + GaussianFoundations.Flag.pair z (S.whole A 1)| + |‖z‖ ^ 2 - GaussianFoundations.Flag.pair z (S.whole A (-1))| +
    |GaussianFoundations.Flag.pair y z - u * GaussianFoundations.Flag.pair z (S.whole A (-1)) - e|

namespace FiniteCoverTheory.DivisibilityMarkings

@[irreducible] def Slices.layer {S : System} (s : Slices S) {A : Type} [AddCommGroup A] (_U b u : ℝ) (y : S.Flag A) : S.Flag A :=
  let e := GaussianFoundations.Flag.pair (s.push (max b u) id y (S.whole A (-u))) (S.whole A (-1)) - u * Real.log (Nat.card A)
  Classical.epsilon fun z => ∀ z', S.layerErr u e y z ≤ S.layerErr u e y z' + 1

namespace Fibre.State
variable {I : Index} {φ ψ : Fibre I} {A B : FinAb I} {Y Z N N₁ : φ.State A} {Y' N' : φ.State B} {u u' b δ : I.K}

@[irreducible] def above (Y : φ.State A) (u : I.K) : φ.State A := (exists_shift (le_sup_right (a := Y) (b := u • 1))).choose

theorem above_add : Y.above u + u • 1 = Y ⊔ u • 1 := by
  unfold above
  exact (exists_shift (le_sup_right (a := Y) (b := u • 1))).choose_spec

theorem above_le_iff : Y.above u ≤ Z ↔ Y ≤ Z + u • 1 := by
  rw [← add_smul_one_le_iff (b := u), above_add, sup_le_iff, and_iff_left (le_sup_right.trans sup_le_add)]

theorem le_above_add : Y ≤ Y.above u + u • 1 := above_le_iff.1 le_rfl
theorem above_le_self : Y.above u ≤ Y := above_le_iff.2 (le_sup_left.trans sup_le_add)
theorem above_eq_bot : Y.above u = ⊥ ↔ Y ≤ u • 1 := by rw [← le_bot_iff, above_le_iff, bot_add]
theorem above_nonpos (h : u ≤ 0) : Y.above u = Y := by simpa [smul_nonpos h] using above_add (Y := Y) (u := u)
@[simp] theorem above_zero : Y.above 0 = Y := above_nonpos le_rfl

@[gcongr] theorem above_mono (h : Y ≤ Z) (k : u' ≤ u) : Y.above u ≤ Z.above u' :=
  above_le_iff.2 (h.trans (le_above_add.trans (add_le_add le_rfl (smul_le_smul k le_rfl))))

theorem above_above (h : 0 ≤ u) (h' : 0 ≤ u') : (Y.above u).above u' = Y.above (u + u') :=
  eq_of_forall_ge_iff fun Z => by simp only [above_le_iff, shift_shift h' h, add_comm u]

theorem shift_above (h : 0 ≤ u) (k : 0 ≤ b) : (Y + b • 1).above (u + b) = Y.above u :=
  eq_of_forall_ge_iff fun Z => by rw [above_le_iff, above_le_iff, ← shift_shift h k, add_smul_one_le_iff]

theorem smul_above (k : 0 ≤ b) : (b • Y).above (b * u) = b • Y.above u := by
  have e : (b • Y).above (b * u) + (b * u) • 1 = b • Y.above u + (b * u) • 1 := by
    rw [above_add, ← State.smul_smul k, ← State.smul_add, above_add, smul_sup]
  exact (add_smul_one_le_iff.1 e.le).antisymm (add_smul_one_le_iff.1 e.ge)

theorem above_map_le {f : A.Hom B} (h : Y.map f ≤ Y') : (Y.above u).map f ≤ Y'.above u := by
  rcases le_total u 0 with k | k
  · rwa [above_nonpos k, above_nonpos k]
  have e : (Y.above u + u • 1).map f ≤ Y'.above u + u • 1 := by
    rw [above_add, above_add, map_sup]
    exact sup_le_sup h (map_le_smul_one le_rfl f)
  simpa [flag_smul_one k, -flag_smul, (isState _).add_one_add_one, mor_iff] using
    (mor_iff.2 e).sum (Flag.mor_one _ (le_refl (-u)))

theorem flag_above (h : 0 ≤ u) : (Y.above u).flag = (Y ⊔ u • 1).flag + φ.one A (-u) := by
  rw [← above_add, flag_add, flag_smul_one h, (isState _).add_one_add_one]
  simp

theorem dim_above (h : 0 ≤ u) : (Y.above u).dim = (Y ⊔ u • 1).dim - u * A.size := by
  simp [← above_add, dim_smul h]

theorem graph_gate_add_eq_pull_oplus_sup (f : A.Hom B) (pos : 0 ≤ b) (h : Y ≤ b • 1) (k : Y' ≤ b • 1) :
    ((Y.prod Y').flag.move fun i => gate (f i)) + (φ.one A b).oplus (0 : φ.Flag B) + (φ.one A (-b)).oplus (0 : φ.Flag B) =
      (Y.pull f Y').flag.oplus (Y.map f ⊔ Y').flag := by
  let γ := (FinAb.Hom.fst A B).prod (f.coprod (.id B))
  have inj (x) : x ∈ Y.pull f Y' ↔ (FinAb.Hom.inl A B).app x ∈ (Y.prod Y').map γ := by
    rw [mem_pull, mem_map]
    refine ⟨fun m => ⟨FinElements.pair x (-f.app x), by simpa [mem_prod], by simp [γ]⟩, fun ⟨z, m, e⟩ => ?_⟩
    obtain ⟨rfl, z0⟩ : (FinAb.Hom.fst A B).app z = x ∧ f.app ((FinAb.Hom.fst A B).app z) + (FinAb.Hom.snd A B).app z = 0 := by
      simpa [γ] using e
    exact ⟨(mem_prod.1 m).1, eq_neg_of_add_eq_zero_left z0 ▸ neg_mem (mem_prod.1 m).2⟩
  have e := parts_eq (map_le_smul_one (b := b) (Y := Y.prod Y') (by rw [← one_prod_one, smul_prod]; exact prod_mono h k) γ) pos inj
  rwa [map_map, show (FinAb.Hom.snd A B).comp γ = f.coprod (.id B) from rfl, map_coprod, map_id, flag_shear] at e

theorem pair_add_pair_le (X Y Z : φ.State A) : X.pair Z + Y.pair Z ≤ (X ⊓ Y).pair Z + (X ⊔ Y).pair Z := by
  obtain ⟨b, b0, le⟩ := (X ⊔ Y).exists_le_smul_one
  have e := graph_gate_add_eq_pull_oplus_sup (.id A) b0 (le_sup_left.trans le) (le_sup_right.trans le)
  rw [map_id, pull_id] at e
  have z (c) : ((φ.one A c).oplus (0 : φ.Flag A)).pair (Z.flag.oplus Z.flag) = c * Z.dim := by
    simpa using! (isState (⊥ : φ.State A)).pair_add_one Z.isState c
  have h₁ := Flag.le_pair_add ((X.prod Y).flag.move fun i => gate (FinAb.Hom.id A i)) ((φ.one A b).oplus 0) (Z.flag.oplus Z.flag)
  have h₂ := Flag.le_pair_add (((X.prod Y).flag.move fun i => gate (FinAb.Hom.id A i)) + (φ.one A b).oplus 0)
    ((φ.one A (-b)).oplus 0) (Z.flag.oplus Z.flag)
  have h₃ := Flag.pair_move (Y := (X.prod Y).flag) (Z := Z.flag.oplus Z.flag) (Ω' := A.prod A) fun i => gate (FinAb.Hom.id A i)
  have fix := mor_iff.2 (map_id (Y := Z)).le
  rw [Flag.Mor] at fix
  rw [fix] at h₃
  rw [e, z, Flag.pair_oplus] at h₂
  rw [h₃, z, flag_prod, Flag.pair_oplus] at h₁
  simp only [State.pair, flag_prod] at h₂ ⊢
  linarith

private theorem cut_aux (Y : φ.State A) (h : 0 ≤ u) : Y ⊓ u • 1 + Y.above u = Y ∧
    (Y ⊓ u • 1).pair (Y.above u) = u * (Y.above u).dim ∧ ∀ Z, Y.pair Z ≤ (Y ⊓ u • 1).pair Z + (Y.above u).pair Z := by
  have le (Z) : Y.pair Z ≤ (Y ⊓ u • 1).pair Z + (Y.above u).pair Z := by
    have := pair_add_pair_le Y (u • 1) Z
    rw [← above_add, shift_pair h, smul_pair h, one_pair] at this
    linarith
  have n := pair_self_split Y (.id A) (u • 1)
  rw [pull_id, map_id, ← above_add, shift_pair h, State.pair_comm (Y.above u), shift_pair h, smul_pair h, one_pair, dim_add] at n
  have p : (Y ⊓ u • 1).pair (Y.above u) ≤ u * (Y.above u).dim := by
    simpa [smul_pair h] using pair_mono (inf_le_right (a := Y) (b := u • 1)) (le_refl (Y.above u))
  have s := Flag.le_pair_add (Y ⊓ u • 1).flag (Y.above u).flag Y.flag
  have q := Flag.pair_add_add (Y ⊓ u • 1).flag (Y.above u).flag
  have d := Flag.sqDist_nonneg₂ ((Y ⊓ u • 1).flag + (Y.above u).flag) Y.flag
  have := le Y
  refine ⟨State.ext (Flag.eq_of_sqDist_nonpos ?_), ?_, le⟩ <;> simp only [State.pair, Flag.sqDist₂, flag_add] at * <;> linarith

theorem below_add_above : Y ⊓ u • 1 + Y.above u = Y :=
  (le_total u 0).elim (fun h => by simp [smul_nonpos h, above_nonpos h]) fun h => (cut_aux Y h).1

theorem pair_cut (Y Z : φ.State A) (u : I.K) : (Y ⊓ u • 1).pair Z + (Y.above u).pair Z = Y.pair Z := by
  rcases le_total u 0 with h | h
  · simp [smul_nonpos h, above_nonpos h]
  · exact le_antisymm ((Flag.le_pair_add ..).trans_eq (congrArg (·.pair Z) below_add_above)) ((cut_aux Y h).2.2 Z)

theorem dim_cut (Y : φ.State A) (u : I.K) : (Y ⊓ u • 1).dim + (Y.above u).dim = Y.dim := pair_cut Y 1 u
theorem pair_below_above (h : 0 ≤ u) : (Y ⊓ u • 1).pair (Y.above u) = u * (Y.above u).dim := (cut_aux Y h).2.1

theorem pair_above (Y : φ.State A) (h : 0 ≤ u) : Y.pair (Y.above u) = u * (Y.above u).dim + (Y.above u).pair (Y.above u) := by
  rw [← pair_cut Y _ u, pair_below_above h]

theorem pair_self_cut (Y : φ.State A) (h : 0 ≤ u) :
    Y.pair Y = (Y ⊓ u • 1).pair (Y ⊓ u • 1) + 2 * u * (Y.above u).dim + (Y.above u).pair (Y.above u) := by
  rw [← pair_cut Y Y u, State.pair_comm _ Y, State.pair_comm _ Y, pair_above Y h, ← pair_cut Y _ u,
    State.pair_comm (Y.above u) (_ ⊓ _), pair_below_above h]
  ring

theorem pair_above_inf_smul_one_eq (Y Z : φ.State A) (h : 0 ≤ u) (k : 0 ≤ δ) :
    (Y.above u ⊓ δ • 1).pair Z = (Y.above u).pair Z - (Y.above (u + δ)).pair Z := by
  rw [← pair_cut (Y.above u) Z δ, above_above h k, add_sub_cancel_right]

theorem dim_above_inf_smul_one_eq (Y : φ.State A) (h : 0 ≤ u) (k : 0 ≤ δ) :
    (Y.above u ⊓ δ • 1).dim = (Y.above u).dim - (Y.above (u + δ)).dim := pair_above_inf_smul_one_eq Y 1 h k

theorem pair_le_of_le_smul_one (h : Y ≤ b • 1) (k : 0 ≤ b) (Z : φ.State A) : Y.pair Z ≤ b * Z.dim := by
  simpa [smul_pair k] using pair_mono h (le_refl Z)

theorem dim_above_le (Y : φ.State A) (h : 0 ≤ u) (k : 0 ≤ δ) : (Y.above u).dim ≤ (Y.above (u + δ)).dim + δ * A.size := by
  have := dim_mono (inf_le_right (a := Y.above u) (b := δ • 1))
  rw [dim_above_inf_smul_one_eq Y h k, dim_smul k, dim_one] at this
  linarith

@[fun_prop] theorem internal_above {T : Type*} [Plots I T] {Y : T → φ.State A} {u : T → I.K} (h : Internal Y) (k : Internal u) :
    Internal fun x => (Y x).above (u x) := by
  have f : Internal fun x => ((Y x).above (u x)).flag := by
    refine Internal.congr (f := fun x => (Y x ⊔ u x • 1).flag + φ.one A (-max (u x) 0)) (by fun_prop) fun x => ?_
    rcases le_total (u x) 0 with l | l
    · simp [l, smul_nonpos l, above_nonpos l]
    · rw [max_eq_left l, flag_above l]
  exact ⟨fun p => ⟨f.plot p, (h.plot p).2.imp fun _ le j => above_le_self.trans (le j)⟩⟩

structure IsLayer (Y : φ.State A) (u : I.K) (N : φ.State A) : Prop where
  pos : 0 < u
  isSelfPairedNoise : N.IsSelfPairedStateNoise
  smul_le : u • N ≤ Y
  above_le : ∃ b : I.K, Y.above u ≤ b • N

theorem IsSelfPairedStateNoise.le_smul (h : N.IsSelfPairedStateNoise) (le : Y ≤ b • N) (k : Y ≤ u • 1) : Y ≤ u • N :=
  h.smul_inf (le_max_right b u) ▸ le_inf (le.trans (smul_le_smul (le_max_left ..) le_rfl)) k

theorem IsSelfPairedStateNoise.smul_above (h : N.IsSelfPairedStateNoise) (k : 0 ≤ u) (k' : 0 ≤ b) : ((u + b) • N).above u = b • N := by
  refine eq_of_dim_le (above_le_iff.2 ?_) ?_
  · rw [add_comm u, State.add_smul k' k]
    exact add_le_add le_rfl (smul_le_smul le_rfl h.le_one)
  · have := dim_cut ((u + b) • N) u
    rw [h.smul_inf (by linarith), dim_smul k, dim_smul (by linarith)] at this
    rw [dim_smul k']
    linarith

theorem IsLayer.above_inf_smul_one_le (h : Y.IsLayer u N) : Y.above u ⊓ b • 1 ≤ b • N :=
  let ⟨_, le⟩ := h.above_le; h.isSelfPairedNoise.le_smul (inf_le_left.trans le) inf_le_right

theorem IsSelfPairedStateNoise.smul_le_above_inf_of_selfPaired (h : N.IsSelfPairedStateNoise) (le : (u + b) • N ≤ Y) (k : 0 ≤ u) : b • N ≤ Y.above u ⊓ b • 1 := by
  rcases le_total b 0 with l | l
  · simp [smul_nonpos l]
  · exact le_inf (h.smul_above k l ▸ above_mono le le_rfl) (smul_le_smul le_rfl h.le_one)

theorem IsLayer.smul_le_above_inf_of_isLayer (h : Y.IsLayer (u + b) N) (k : 0 ≤ u) : b • N ≤ Y.above u ⊓ b • 1 := h.isSelfPairedNoise.smul_le_above_inf_of_selfPaired h.smul_le k

theorem IsLayer.le_of_smul_le (h : Y.IsLayer u' N₁) (k : N.IsSelfPairedStateNoise) (le : u • N ≤ Y) (lt : u' < u) : N ≤ N₁ :=
  (smul_le_smul_iff (sub_pos.2 lt)).1 ((k.smul_le_above_inf_of_selfPaired (by rwa [add_sub_cancel]) h.pos.le).trans h.above_inf_smul_one_le)

theorem IsLayer.le_layer (h : Y.IsLayer u N) (k : Z.IsLayer u' N₁) (le : Y ≤ Z) (lt : u' < u) : N ≤ N₁ :=
  k.le_of_smul_le h.isSelfPairedNoise (h.smul_le.trans le) lt

theorem IsLayer.map_le {f : A.Hom B} (h : Y'.IsLayer u' N') (k : N.IsSelfPairedStateNoise) (le : (u • N).map f ≤ Y') (lt : u' < u) :
    N.map f ≤ N' := h.le_of_smul_le (k.map f) (map_smul.ge.trans le) lt

theorem pair_le_above (le : N ≤ 1) (h : 0 ≤ u) : Y.pair N ≤ u * N.dim + (Y.above u).dim := by
  rw [← pair_cut Y N u]
  exact _root_.add_le_add (pair_le_of_le_smul_one inf_le_right h N) (pair_mono le_rfl le)

theorem IsSelfPairedStateNoise.pair_eq_dim_iff (h : N.IsSelfPairedStateNoise) : Y.pair N = Y.dim ↔ ∃ b : I.K, Y ≤ b • N := by
  obtain ⟨b, -, le⟩ := Y.exists_le_smul_one
  rw [h.pair_eq le]
  exact ⟨fun e => ⟨b, inf_eq_left.1 (eq_of_dim_le inf_le_left e.ge)⟩, fun ⟨_, k⟩ => by rw [inf_eq_left.2 (h.le_smul k le)]⟩

theorem IsSelfPairedStateNoise.smul_le_iff (h : N.IsSelfPairedStateNoise) (k : 0 ≤ u) : u • N ≤ Y ↔ (Y ⊓ u • 1).pair N = u * N.dim := by
  rw [h.pair_eq inf_le_right, inf_assoc, inf_eq_right.2 (smul_le_smul le_rfl h.le_one), ← dim_smul k]
  exact ⟨fun le => by rw [inf_eq_right.2 le], fun e => inf_eq_right.1 (eq_of_dim_le inf_le_right e.ge)⟩

theorem isLayer_iff (pos : 0 < u) : Y.IsLayer u N ↔ N.IsSelfPairedStateNoise ∧ Y.pair N = u * N.dim + (Y.above u).dim := by
  rw [← pair_cut Y N u]
  refine ⟨fun h => ⟨h.2, by rw [(h.2.smul_le_iff pos.le).1 h.smul_le, h.2.pair_eq_dim_iff.2 h.above_le]⟩, fun ⟨h, e⟩ => ?_⟩
  have a := pair_le_of_le_smul_one (inf_le_right (a := Y)) pos.le N
  have b : (Y.above u).pair N ≤ (Y.above u).dim := pair_mono le_rfl h.le_one
  exact ⟨pos, h, (h.smul_le_iff pos.le).2 (by linarith), h.pair_eq_dim_iff.1 (by linarith)⟩

theorem IsLayer.pair_eq (h : Y.IsLayer u N) : Y.pair N = u * N.dim + (Y.above u).dim := ((isLayer_iff h.pos).1 h).2

theorem IsLayer.le_add (h : Y.IsLayer u N) (le : Y ≤ b • 1) : Y ≤ b • N + u • 1 :=
  above_le_iff.1 ((le_inf le_rfl (above_le_self.trans le)).trans h.above_inf_smul_one_le)

theorem IsLayer.prod (h : Y.IsLayer u N) (k : Y'.IsLayer u N') : (Y.prod Y').IsLayer u (N.prod N') := by
  obtain ⟨b, le⟩ := h.above_le
  obtain ⟨b', le'⟩ := k.above_le
  refine ⟨h.pos, h.2.prod k.2, smul_prod.trans_le (prod_mono h.smul_le k.smul_le), max b b', above_le_iff.2 ?_⟩
  rw [← one_prod_one, smul_prod, smul_prod, prod_add_prod]
  exact prod_mono (above_le_iff.1 (le.trans (smul_le_smul (le_max_left ..) le_rfl)))
    (above_le_iff.1 (le'.trans (smul_le_smul (le_max_right ..) le_rfl)))

theorem IsLayer.smul (h : Y.IsLayer u N) (k : 0 < b) : (b • Y).IsLayer (b * u) N := by
  obtain ⟨c, le⟩ := h.above_le
  refine ⟨mul_pos k h.pos, h.2, ?_, b * c, ?_⟩
  · rw [← State.smul_smul k.le]
    exact smul_le_smul le_rfl h.smul_le
  · rw [smul_above k.le, ← State.smul_smul k.le]
    exact smul_le_smul le_rfl le

theorem IsLayer.shift (h : Y.IsLayer u N) (k : 0 ≤ b) : (Y + b • 1).IsLayer (u + b) N :=
  (isLayer_iff (by linarith [h.pos])).2 ⟨h.2, by rw [shift_pair k, h.pair_eq, shift_above h.pos.le k]; ring⟩

theorem IsLayer.of_shift (h : (Y + b • 1).IsLayer (u + b) N) (pos : 0 < u) (k : 0 ≤ b) : Y.IsLayer u N :=
  (isLayer_iff pos).2 ⟨h.2, by have := h.pair_eq; rw [shift_pair k, shift_above pos.le k] at this; linarith⟩

theorem IsSelfPairedStateNoise.isLayer (h : N.IsSelfPairedStateNoise) (pos : 0 < u) (le : u ≤ b) : (b • N).IsLayer u N :=
  ⟨pos, h, smul_le_smul le le_rfl, b, above_le_self⟩

theorem IsLayer.map (h : Y.IsLayer u N) (f : A.Hom B) : (Y.map f).IsLayer u (N.map f) := by
  obtain ⟨b, le⟩ := h.above_le
  refine ⟨h.pos, h.2.map f, map_smul.ge.trans (map_mono h.smul_le), b, above_le_iff.2 ?_⟩
  exact (map_mono (above_le_iff.1 le)).trans (add_map_le.trans (add_le_add map_smul.le (map_le_smul_one le_rfl f)))

theorem IsLayer.pull (h : Y.IsLayer u N) (f : A.Hom B) (k : Y'.IsLayer u N') : (Y.pull f Y').IsLayer u (N.pull f N') := by
  obtain ⟨b, le⟩ := h.above_le
  obtain ⟨b', le'⟩ := k.above_le
  refine ⟨h.pos, h.2.pull f k.2, smul_pull.trans_le (pull_mono h.smul_le k.smul_le), max b b', ?_⟩
  rw [smul_pull, le_pull_iff]
  exact ⟨((above_mono pull_le le_rfl).trans le).trans (smul_le_smul (le_max_left ..) le_rfl),
    ((above_map_le (le_pull_iff.1 le_rfl).2).trans le').trans (smul_le_smul (le_max_right ..) le_rfl)⟩

theorem IsLayer.sup (h : Y.IsLayer u N) (k : Z.IsLayer u N₁) : (Y ⊔ Z).IsLayer u (N ⊔ N₁) := by
  simpa [map_coprod] using (h.prod k).map (.coprod (.id A) (.id A))

theorem IsLayer.inf (h : Y.IsLayer u N) (k : Z.IsLayer u N₁) : (Y ⊓ Z).IsLayer u (N ⊓ N₁) := by
  simpa using h.pull (.id A) k

theorem IsLayer.sqDist_le_dim_sub_pair (h : Y.IsLayer (1 / 2) N) (le : Y ≤ 1) : Y.flag.sqDist₂ N.flag ≤ Y.dim - Y.pair Y := by
  show Y.pair Y + N.pair N - 2 * Y.pair N ≤ _
  linarith [h.pair_eq, h.2.pair_self, pair_le_above (Y := Y) le h.pos.le]

private theorem exists_approx_layer (Y : φ.State A) (h : 0 ≤ u) {ε : I.K} (pos : 0 < ε) :
    ∃ N : φ.State A, N ≤ 1 ∧ |N.pair N - N.dim| + |Y.pair N - u * N.dim - (Y.above u).dim| < ε := by
  have a0 : 0 ≤ A.size := dim_one (φ := φ) ▸ dim_nonneg 1
  obtain ⟨n, hn⟩ : ∃ n : I.N, 2 * A.size / ε < n.val := ⟨_, (lt_add_one _).trans_le (Index.K.le_ceil _)⟩
  have n0 : 0 < n.val := lt_of_le_of_lt (by positivity) hn
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : I.K, 0 < δ ∧ n.val ^ 2 * δ = 1 := ⟨(n.val ^ 2)⁻¹, by positivity, by field_simp⟩
  have small (v) : (Y.above v ⊓ δ • 1).dim ≤ δ * A.size := by simpa using pair_le_of_le_smul_one inf_le_right δ0.le (1 : φ.State A)
  obtain ⟨j, lt, fall⟩ := n.exists_small_fall (fun j => (Y.above (u + j.val * δ) ⊓ δ • 1).dim) (Index.N.val_pos.1 n0)
  have j0 := j.val_nonneg
  have far := dim_above_le Y h (δ := j.val * δ + δ) (by positivity)
  replace fall := fall.trans ((sub_le_self _ (dim_nonneg _)).trans (small _))
  rw [Index.N.val_add, Index.N.val_one, add_one_mul, ← add_assoc] at fall
  rw [← add_assoc] at far
  set v := u + j.val * δ
  have uv : u ≤ v := le_add_of_nonneg_right (by positivity)
  have v0 := h.trans uv
  have v1 : 0 ≤ v + δ := by positivity
  have cut := pair_self_cut (Y.above v) δ0.le
  have p₁ := pair_below_above (Y := Y.above v) δ0.le
  rw [above_above v0 δ0.le] at cut p₁
  have p₂ := pair_above_inf_smul_one_eq Y Y v0 δ0.le
  rw [State.pair_comm _ Y, State.pair_comm _ Y, State.pair_comm _ Y, pair_above Y v0, pair_above Y v1] at p₂
  have d := dim_above_inf_smul_one_eq Y v0 δ0.le
  have d' := dim_above_inf_smul_one_eq Y v1 δ0.le
  have p₃ := pair_above_inf_smul_one_eq Y (Y.above v ⊓ δ • 1) v1 δ0.le
  set S := Y.above v ⊓ δ • 1
  set S' := Y.above (v + δ) ⊓ δ • 1
  rw [State.pair_comm _ S, State.pair_comm _ S, State.pair_comm _ S] at p₃
  have low : δ * S'.dim ≤ S.pair S := by
    have : 0 ≤ S.pair S + S'.pair S' - 2 * S.pair S' := Flag.sqDist_nonneg₂ ..
    have a := pair_le_of_le_smul_one (Y := S') inf_le_right δ0.le S'
    have b := pair_le_of_le_smul_one (Y := S) inf_le_right δ0.le (Y.above (v + δ + δ))
    rw [d'] at a ⊢
    linarith
  obtain ⟨N, e⟩ : ∃ N, δ • N = S := ⟨δ⁻¹ • S, by rw [State.smul_smul δ0.le, mul_inv_cancel₀ δ0.ne', State.one_smul]⟩
  have le : N ≤ 1 := (smul_le_smul_iff δ0).1 (e.trans_le inf_le_right)
  have q : δ * (u * N.dim + (Y.above (v + δ)).dim) ≤ δ * Y.pair N := by
    rw [← pair_smul δ0.le, mul_add, mul_left_comm, ← dim_smul δ0.le, e]
    have := mul_le_mul_of_nonneg_right uv S.dim_nonneg
    rw [d] at this ⊢
    linarith [S.pair_nonneg S]
  rw [← e, smul_pair δ0.le, pair_smul δ0.le, mul_le_mul_iff_right₀ δ0] at low
  rw [← e, dim_smul δ0.le] at fall
  have h₁ : n.val * (N.dim - N.pair N) ≤ A.size := le_of_mul_le_mul_left (by nlinarith) δ0
  have h₂ : u * N.dim + (Y.above u).dim - Y.pair N ≤ n.val * δ * A.size := by
    have := mul_le_mul_of_nonneg_right (Index.N.val_add_one_le lt) (mul_nonneg δ0.le a0)
    linarith [le_of_mul_le_mul_left q δ0]
  refine ⟨N, le, ?_⟩
  rw [abs_of_nonpos (a := N.pair N - N.dim) (sub_nonpos.2 (pair_mono le_rfl le)), abs_of_nonpos (by linarith [pair_le_above (Y := Y) le h])]
  rw [div_lt_iff₀ pos] at hn
  exact lt_of_mul_lt_mul_left (by linarith [mul_le_mul_of_nonneg_left h₂ n0.le, congrArg (· * A.size) hδ]) n0.le

private theorem is_layerErr {y z : φ.Seq A} {v e : I → ℝ} {E : I.K} (h : Y.RepresentsState y) (k : N.RepresentsState z) (le : N ≤ 1) (hv : I.IsTameRepresentative v u) (he : I.IsTameRepresentative (fun i => e i / I.U i) E) :
    I.IsTameRepresentative (fun i => (φ.S i).layerErr (v i) (e i) (y i) (z i) / I.U i) (|N.pair N - N.dim| + |Y.pair N - u * N.dim - E|) := by
  have o := is_one (φ := φ) (Ω := A) I.is_one
  have d : I.IsTameRepresentative _ N.dim := k.pair o
  have b := (k.pair o).add (k.pair (is_one I.is_one.neg))
  rw [N.isState.balanced] at b
  have t₁ := (Flag.is_zero.mor_iff k).1 N.nonneg
  have t₂ := (k.mor_iff k).1 N.isState.refl
  rw [le_iff_mor, flag_one, k.mor_iff o] at le
  have t := Index.is_zero_iff.2 ((((k.tame.len.add t₁).add t₂).add le).add (Index.is_zero_iff.1 b).abs)
  have := (t.add (k.size.sub d).abs).add (((h.pair k).sub (hv.mul d)).sub he).abs
  rw [zero_add] at this
  refine this.congr (.of_forall fun i => ?_)
  simp only [System.layerErr, ← mul_div_assoc, ← sub_div, ← add_div, abs_div, abs_of_pos (I.U_pos i), neg_neg]

private theorem exists_of_layerErr {y z : φ.Seq A} {v e : I → ℝ}
    (h : I.Tiny fun i => (φ.S i).layerErr (v i) (e i) (y i) (z i) / I.U i) : ∃ N : φ.State A, N.RepresentsState z ∧ N ≤ 1 := by
  have split {f g : I → ℝ} (h : I.Tiny fun i => (f i + g i) / I.U i) (a : ∀ i, 0 ≤ f i) (b : ∀ i, 0 ≤ g i) :
      (I.Tiny fun i => f i / I.U i) ∧ I.Tiny fun i => g i / I.U i := by
    constructor <;> refine h.of_le (.of_forall fun i => ?_) <;>
      rw [abs_div, abs_of_pos (I.U_pos i), abs_of_nonneg (by simp [a, b]), div_le_div_iff_of_pos_right (I.U_pos i)] <;> simp [a, b]
  have unabs {f : I → ℝ} (h : I.Tiny fun i => |f i| / I.U i) : I.Tiny fun i => f i / I.U i := h.mono (by simp [abs_div])
  obtain ⟨h, -⟩ := split h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, sz⟩ := split h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, bal⟩ := split h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, up⟩ := split h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, refl⟩ := split h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, low⟩ := split h (fun _ => by positivity) fun _ => by positivity
  have o := is_one (φ := φ) (Ω := A) I.is_one
  have k : (φ.cls A z).RepresentsFlag z := Tame.is ⟨((o.tame.size.add sz.tame).add sz.tame).of_le (.of_forall fun i => by
    rw [← add_div, ← add_div, abs_div, abs_of_pos (I.U_pos i), abs_sq, div_le_div_iff_of_pos_right (I.U_pos i)]
    nlinarith [le_abs_self (‖z i‖ ^ 2 - GaussianFoundations.Flag.pair (z i) ((φ.S i).whole (A i) (-1))), GaussianFoundations.Flag.pair_le (z i) ((φ.S i).whole (A i) (-1)),
      sq_nonneg (‖z i‖ - ‖(φ.S i).whole (A i) (-1)‖)]), h⟩
  rw [← Flag.is_zero.mor_iff k] at low
  rw [← k.mor_iff o] at up
  refine ⟨⟨φ.cls A z, ⟨(k.mor_iff k).2 refl, ⟨1, ?_, up⟩, ?_⟩, low⟩, k, le_iff_mor.2 up⟩
  · exact Flag.Mor.comp (g := .id A) low (Flag.one_zero (φ := φ) (Ω := A) ▸ Flag.mor_one _ (by simp))
  · exact ((k.pair o).add (k.pair (is_one I.is_one.neg))).unique (Index.is_zero_iff.2 (unabs bal)) (by simp [add_div])

theorem exists_layer_is {y c v} (h : Y.RepresentsState y) (le : Y ≤ b • 1) (hc : I.IsTameRepresentative c b) (hv : I.IsTameRepresentative v u) (pos : 0 < u) :
    ∃ N, Y.IsLayer u N ∧ N.RepresentsState fun i => (φ.slices i).layer (I.U i) (c i) (v i) (y i) := by
  let e (i) := GaussianFoundations.Flag.pair ((φ.slices i).push (max (c i) (v i)) id (y i) ((φ.S i).whole (A i) (-v i))) ((φ.S i).whole (A i) (-1)) -
    v i * Real.log (Nat.card (A i))
  have he : I.IsTameRepresentative (fun i => e i / I.U i) (Y.above u).dim := by
    have p := is_push (Z' := u • 1) h (show Flag.RepresentsFlag _ _ from flag_smul_one (φ := φ) (A := A) pos.le ▸ is_one hv) (hc.max hv)
      (le_max_of_le_right pos.le) (le.trans (smul_le_smul (le_max_left ..) le_rfl)) (smul_le_smul (le_max_right ..) le_rfl) (.id A)
    rw [map_id] at p
    rw [dim_above pos.le]
    exact ((p.pair (is_one I.is_one)).sub (hv.mul A.tame.is)).congr (.of_forall fun i => by rw [← mul_div_assoc, ← sub_div]; rfl)
  have nn (i z) : 0 ≤ (φ.S i).layerErr (v i) (e i) (y i) z := by unfold System.layerErr; positivity
  have min (i) : ∀ z, (φ.S i).layerErr (v i) (e i) (y i) ((φ.slices i).layer (I.U i) (c i) (v i) (y i)) ≤
      (φ.S i).layerErr (v i) (e i) (y i) z + 1 := by
    unfold Slices.layer
    obtain ⟨z, lt⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ z, (φ.S i).layerErr (v i) (e i) (y i) z))
    exact Classical.epsilon_spec (p := fun z => ∀ z', (φ.S i).layerErr (v i) (e i) (y i) z ≤ (φ.S i).layerErr (v i) (e i) (y i) z' + 1)
      ⟨z, fun z' => lt.le.trans (by gcongr; exact ciInf_le ⟨0, Set.forall_mem_range.2 (nn i)⟩ z')⟩
  have tiny : I.Tiny fun i => (φ.S i).layerErr (v i) (e i) (y i) ((φ.slices i).layer (I.U i) (c i) (v i) (y i)) / I.U i := by
    refine Index.tiny_iff.2 fun t ht one => ?_
    have t0 : 0 < I.st t := one_pos.trans_le (I.is_one.le ht.is (.of_forall one))
    obtain ⟨N, le, lt⟩ := exists_approx_layer Y pos.le (inv_pos.2 t0)
    filter_upwards [((is_layerErr h N.flag.is_out le hv he).add (Index.is_zero_iff.2 (I.tame_const 1).div_U)).eventually_lt
      (ht.is.inv t0.ne') (by rwa [add_zero])] with i lt
    rw [abs_of_nonneg (div_nonneg (nn ..) (I.U_pos i).le), ← le_inv_mul_iff₀ (one_pos.trans_le (one i)), mul_one]
    exact le_trans (by rw [← add_div]; exact div_le_div_of_nonneg_right (min i _) (I.U_pos i).le) lt.le
  obtain ⟨N, k, le⟩ := exists_of_layerErr tiny
  have z := (is_layerErr h k le hv he).unique (Index.is_zero_iff.2 tiny) (.of_forall fun _ => rfl)
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_eq_zero, abs_eq_zero] at z
  exact ⟨N, (isLayer_iff pos).2 ⟨⟨le, sub_eq_zero.1 z.1⟩, by linarith [z.2]⟩, k⟩

theorem exists_layers (Y : φ.State A) : ∃ N : I.K → φ.State A, (∀ u > 0, Y.IsLayer u (N u)) ∧
    ∃ z : ∀ i, ℝ → (φ.S i).Flag (A i), ∀ u > 0, (N u).RepresentsState fun i => z i (u.out i) := by
  obtain ⟨b, -, le⟩ := Y.exists_le_smul_one
  have : Nonempty (φ.State A) := ⟨Y⟩
  choose! N h k using fun u : I.K => exists_layer_is Y.flag.is_out le b.is_out u.is_out
  exact ⟨N, h, fun i v => (φ.slices i).layer (I.U i) (b.out i) v (Y.flag.out i), k⟩

def layer (Y : φ.State A) : I.K → φ.State A := Y.exists_layers.choose

theorem isLayer_layer (Y : φ.State A) (pos : 0 < u) : Y.IsLayer u (Y.layer u) := Y.exists_layers.choose_spec.1 u pos
theorem exists_layer (Y : φ.State A) (pos : 0 < u) : ∃ N, Y.IsLayer u N := ⟨_, Y.isLayer_layer pos⟩

theorem internal_layer {T : Type*} [Plots I T] (Y : φ.State A) {u : T → I.K} (h : Exact u) (pos : ∀ x, 0 < u x) :
    Internal fun x => Y.layer (u x) := by
  obtain ⟨z, hz⟩ := Y.exists_layers.choose_spec.2
  refine ⟨fun p => ⟨?_, 1, fun j => by simpa using (Y.isLayer_layer (pos _)).2.le_one⟩⟩
  obtain ⟨g, e⟩ := h.indexed.plot p
  exact ⟨fun i j => z i (g i j), fun j => (hz _ (pos _)).congr ((e j).mono fun i => congrArg _)⟩

theorem IsLayer.pair_above_le (h : Y.IsLayer u N) (k : 0 ≤ δ) (Z : φ.State A) :
    (Y.above u).pair Z ≤ (Y.above (u + δ)).pair Z + δ * N.pair Z := by
  have := pair_mono (h.above_inf_smul_one_le (b := δ)) (le_refl Z)
  rw [pair_above_inf_smul_one_eq Y Z h.pos.le k, smul_pair k] at this
  linarith

theorem IsSelfPairedStateNoise.le_pair_above (h : N.IsSelfPairedStateNoise) (le : (u + δ) • N ≤ Y) (hu : 0 ≤ u) (k : 0 ≤ δ) (Z : φ.State A) :
    (Y.above (u + δ)).pair Z + δ * N.pair Z ≤ (Y.above u).pair Z := by
  have := pair_mono (h.smul_le_above_inf_of_selfPaired le hu) (le_refl Z)
  rw [pair_above_inf_smul_one_eq Y Z hu k, smul_pair k] at this
  linarith

variable {n : I.N} {L : I.N → φ.State A}

theorem sum_le_pair (pos : 0 ≤ δ) (int : Internal L) (h : ∀ j < n, (L j).IsSelfPairedStateNoise ∧ ((j.val + 1) * δ) • L j ≤ Y) (Z : φ.State A) :
    δ * (n.sum fun j => (L j).pair Z) ≤ Y.pair Z := by
  have := n.add_sum_le (fun j => -(Y.above (j.val * δ)).pair Z) (g := fun j => δ * (L j).pair Z) fun j lt => by
    have := (h j lt).1.le_pair_above (add_one_mul j.val δ ▸ (h j lt).2) (mul_nonneg j.val_nonneg pos) pos Z
    rw [Index.N.val_add, Index.N.val_one, add_one_mul]
    linarith
  rw [n.sum_const_mul δ, Index.N.val_zero, zero_mul, above_zero] at this
  linarith [(Y.above (n.val * δ)).pair_nonneg Z]

theorem pair_le_sum (pos : 0 ≤ δ) (int : Internal L) (h : ∀ j < n, Y.IsLayer ((j.val + 1) * δ) (L j))
    (le : Y ≤ ((n.val + 1) * δ) • 1) (Z : φ.State A) : Y.pair Z ≤ δ * (n.sum fun j => (L j).pair Z) + δ * Z.dim := by
  have := n.le_add_sum (fun j => -(Y.above ((j.val + 1) * δ)).pair Z) (g := fun j => δ * (L j).pair Z) fun j lt => by
    rw [Index.N.val_add, Index.N.val_one, add_one_mul (j.val + 1)]
    linarith [(h j lt).pair_above_le pos Z]
  rw [n.sum_const_mul δ, Index.N.val_zero, zero_add, one_mul, above_eq_bot.2 le, bot_pair] at this
  linarith [pair_cut Y Z δ, pair_le_of_le_smul_one (inf_le_right (a := Y)) pos Z]

theorem pair_self_le_sum (pos : 0 ≤ δ) (le : Y ≤ (n.val * δ) • 1) :
    Y.pair Y ≤ 2 * δ * n.sum fun j => (Y.above (j.val * δ)).dim := by
  have := n.le_add_sum (fun j => -(Y.above (j.val * δ)).pair (Y.above (j.val * δ)))
      (g := fun j => 2 * δ * (Y.above (j.val * δ)).dim) fun j _ => by
    rw [Index.N.val_add, Index.N.val_one, add_one_mul, ← above_above (mul_nonneg j.val_nonneg pos) pos]
    generalize Y.above (j.val * δ) = X
    rw [pair_self_cut X pos, ← dim_cut X δ]
    linarith [pair_le_of_le_smul_one (inf_le_right (a := X)) pos (X ⊓ δ • 1), mul_nonneg pos (X ⊓ δ • 1).dim_nonneg]
  rw [n.sum_const_mul (2 * δ), Index.N.val_zero, zero_mul, above_zero, above_eq_bot.2 le, bot_pair] at this
  linarith

theorem sum_le_pair_self (Y : φ.State A) (n : I.N) (pos : 0 ≤ δ) :
    2 * δ * (n.sum fun j => (Y.above (j.val * δ)).dim) ≤ Y.pair Y + 2 * δ * Y.dim := by
  have := n.add_sum_le (fun j => -((Y.above (j.val * δ)).pair (Y.above (j.val * δ)) + 2 * δ * (Y.above (j.val * δ)).dim))
      (g := fun j => 2 * δ * (Y.above (j.val * δ)).dim) fun j _ => by
    rw [Index.N.val_add, Index.N.val_one, add_one_mul, ← above_above (mul_nonneg j.val_nonneg pos) pos]
    generalize Y.above (j.val * δ) = X
    linarith [pair_self_cut X pos, (X ⊓ δ • 1).pair_nonneg (X ⊓ δ • 1)]
  rw [n.sum_const_mul (2 * δ), Index.N.val_zero, zero_mul, above_zero] at this
  linarith [(Y.above (n.val * δ)).pair_nonneg (Y.above (n.val * δ)), mul_nonneg pos (Y.above (n.val * δ)).dim_nonneg]

theorem le_of_layers (h : ∀ u N, Y.IsLayer u N → ∀ u' < u, u' • N ≤ Z) : Y ≤ Z := by
  have a0 : 0 ≤ A.size := dim_one (φ := φ) ▸ dim_nonneg 1
  have key (δ : I.K) (pos : 0 < δ) : Y.dim ≤ (Y ⊓ Z).dim + 2 * δ * A.size := by
    obtain ⟨b, -, le⟩ := Y.exists_le_smul_one
    have := (b / δ).ceil.le_add_mul (fun j => ((Y ⊓ Z).above (j.val * δ)).dim - (Y.above (j.val * δ + 2 * δ)).dim) (c := 0)
      fun j _ => by
        have j0 := j.val_nonneg
        obtain ⟨N, l⟩ := Y.exists_layer (u := j.val * δ + 2 * δ) (by positivity)
        have a := l.pair_above_le pos.le 1
        have b := l.2.le_pair_above (Y := Y ⊓ Z) (u := j.val * δ) (δ := δ)
          (le_inf ((smul_le_smul (by linarith) le_rfl).trans l.smul_le) (h _ _ l _ (by linarith))) (by positivity) pos.le 1
        rw [Index.N.val_add, Index.N.val_one, add_one_mul, add_right_comm _ δ]
        simp only [pair_one] at a b
        linarith
    rw [above_eq_bot.2 (le.trans (smul_le_smul (by linarith [(div_le_iff₀ pos).1 (b / δ).le_ceil]) le_rfl))] at this
    have far := dim_above_le Y le_rfl (δ := 2 * δ) (by positivity)
    simp only [Index.N.val_zero, zero_mul, zero_add, above_zero, dim_bot] at this far
    linarith [((Y ⊓ Z).above ((b / δ).ceil.val * δ)).dim_nonneg]
  refine inf_eq_left.1 (eq_of_dim_le inf_le_left (le_of_forall_pos_le_add fun ε pos => ?_))
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos (2 * A.size)
  linarith [key δ δ0]

end State

variable {I : Index} {φ ψ : Fibre I} {Ω Ω' : Space I} {A B : FinAb I} {u b : I.K} (r : ∀ i, (φ.S i).Hom (ψ.S i))

namespace Flag
variable {Y Z : φ.Flag Ω} {V : φ.Flag A}

def red (Y : φ.Flag Ω) : ψ.Flag Ω := ψ.cls Ω fun i => (r i).flag (Y.out i)

theorem RepresentsFlag.red {y} (h : Y.RepresentsFlag y) : (Y.red r).RepresentsFlag fun i => (r i).flag (y i) := by
  have t := Y.is_out.tame
  refine (Tame.is ⟨by simpa using t.size, by simpa using t.len⟩).of_near (Index.Tiny.of_le h.near (.of_forall fun i => ?_))
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exact (r i).dist_flag_le ..

@[simp] theorem red_zero : (0 : φ.Flag Ω).red r = 0 := (is_zero.red r).unique (by simpa using is_zero)
@[simp] theorem red_one : (φ.one Ω b).red r = ψ.one Ω b := ((is_one b.is_out).red r).unique (by simpa using is_one b.is_out)

@[simp] theorem red_smul : (b • Y).red r = b • Y.red r :=
  ((Y.is_out.smul b.is_out).red r).unique (by simpa only [System.Hom.flag_dil] using (Y.is_out.red r).smul b.is_out)

@[simp] theorem red_move (e : ∀ i, Ω i ≃ Ω' i) : (Y.move e).red r = (Y.red r).move e :=
  ((Y.is_out.move e).red r).unique (by simpa only [System.Hom.flag_move] using (Y.is_out.red r).move e)

@[simp] theorem red_oplus {Y' : φ.Flag Ω'} : (Y.oplus Y').red r = (Y.red r).oplus (Y'.red r) :=
  ((Y.is_out.oplus Y'.is_out).red r).unique
    (((Y.is_out.red r).oplus (Y'.is_out.red r)).congr (.of_forall fun i => ((r i).flag_oplus _ _ (φ.exact i)).symm))

theorem le_pair_red (Y Z : φ.Flag Ω) : Y.pair Z ≤ (Y.red r).pair (Z.red r) :=
  (Y.is_out.pair Z.is_out).le ((Y.is_out.red r).pair (Z.is_out.red r)) 
    (.of_forall fun i => div_le_div_of_nonneg_right ((r i).le_pair_flag ..) (I.U_pos i).le)

@[simp] theorem pair_red_self (Y : φ.Flag Ω) : (Y.red r).pair (Y.red r) = Y.pair Y :=
  (Y.is_out.red r).size.unique Y.is_out.size (by simp)

theorem red_add (h : (Y.red r).pair (Z.red r) ≤ Y.pair Z) : (Y + Z).red r = Y.red r + Z.red r := by
  refine (eq_of_sqDist_nonpos ?_).symm
  have a := le_pair_red r (Y + Z) Y
  have b := le_pair_red r (Y + Z) Z
  rw [pair_add_self, pair_comm Z, pair_comm (red r _)] at a
  rw [pair_comm (red r _)] at b
  conv_lhs at b => rw [add_comm, pair_add_self]
  simp only [sqDist₂, pair_red_self, pair_add_add]
  linarith [le_pair_add (Y.red r) (Z.red r) ((Y + Z).red r)]

theorem Mor.red {f : ∀ i, Ω i → A i} (h : Mor f Y V) : Mor f (Y.red r) (V.red r) := by
  simpa only [Mor, red_move, red_oplus] using congrArg (Flag.red r) h

theorem IsState.pair_red_one (h : V.IsState) (b : I.K) : (V.red r).pair (ψ.one A b) = V.pair (φ.one A b) := by
  have e (c) : V.pair (φ.one A c) = c * V.pair (φ.one A 1) := by
    simpa [pair_comm V] using (isState_one 0).pair_add_one h c
  have a := le_pair_red r V (φ.one A b)
  have a' := le_pair_red r V (φ.one A (-b))
  have s := le_pair_add (ψ.one A b) (ψ.one A (-b)) (V.red r)
  simp only [red_one, one_add_one, add_neg_cancel, one_zero, pair_comm _ (V.red r), pair_zero] at a a' s
  linarith [e b, e (-b)]

theorem IsState.red (h : V.IsState) : (V.red r).IsState :=
  ⟨h.refl.red r, h.bound.imp fun _ k => ⟨by simpa using k.1.red r, by simpa using k.2.red r⟩,
    by rw [h.pair_red_one, h.pair_red_one, h.balanced]⟩

end Flag

namespace State
variable {Y Z N : φ.State A} {Y' : φ.State B}

def red (Y : φ.State A) : ψ.State A := ⟨Y.flag.red r, Y.isState.red r, by simpa using Y.nonneg.red r⟩

@[simp] theorem flag_red : (Y.red r).flag = Y.flag.red r := rfl
theorem is_red {y} (h : Y.RepresentsState y) : (Y.red r).RepresentsState fun i => (r i).flag (y i) := Flag.RepresentsFlag.red r h
theorem red_map_le {f : A.Hom B} (h : Y.map f ≤ Y') : (Y.red r).map f ≤ Y'.red r := mor_iff.1 ((mor_iff.2 h).red r)
theorem red_mono (h : Y ≤ Z) : Y.red r ≤ Z.red r := le_iff_mor.2 ((le_iff_mor.1 h).red r)
@[simp] theorem dim_red : (Y.red r).dim = Y.dim := Y.isState.pair_red_one r 1
@[simp] theorem red_bot : (⊥ : φ.State A).red r = ⊥ := State.ext (Flag.red_zero r)
@[simp] theorem red_one : (1 : φ.State A).red r = 1 := State.ext (Flag.red_one r)
@[simp] theorem red_smul : (b • Y).red r = b • Y.red r := State.ext (Flag.red_smul r)
@[simp] theorem red_prod : (Y.prod Y').red r = (Y.red r).prod (Y'.red r) := State.ext (Flag.red_oplus r)

theorem red_shift : (Y + b • 1).red r = Y.red r + b • 1 := by
  rcases le_total b 0 with h | h
  · simp [smul_nonpos h]
  · refine State.ext ?_
    simp only [flag_red, flag_add, flag_smul_one h]
    rw [Flag.red_add r (by rw [Flag.red_one, Y.isState.pair_red_one]), Flag.red_one]

theorem gap_red_le (Y Z : φ.State A) : (Y.red r).gap (Z.red r) ≤ Y.gap Z := by
  simpa [gap] using dim_mono (sup_le (red_mono r (le_sup_left (a := Y) (b := Z))) (red_mono r le_sup_right))

theorem IsSelfPairedStateNoise.red (h : N.IsSelfPairedStateNoise) : (N.red r).IsSelfPairedStateNoise :=
  ⟨by simpa using red_mono r h.le_one, by rw [dim_red, ← h.pair_self]; exact Flag.pair_red_self r _⟩

theorem IsLayer.red (h : Y.IsLayer u N) : (Y.red r).IsLayer u (N.red r) :=
  ⟨h.pos, h.2.red r, by simpa using red_mono r h.smul_le,
    h.above_le.imp fun _ le => above_le_iff.2 (by simpa [red_shift] using red_mono r (above_le_iff.1 le))⟩

end Fibre.State
end FiniteCoverTheory.DivisibilityMarkings
