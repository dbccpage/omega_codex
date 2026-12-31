import Gln.GaussianModel.AllRanks.Heights.Limit
import Gln.GaussianModel.AllRanks.ShtukaField.Defs
import Gln.GaussianModel.AllRanks.SmallDirections.Defs

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Scalar NumberField Real
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {ι : Type} [Finite ι] {c c' : ℝ}

variable (W n) in
structure FarHeight extends GenericPoint W n where
  side : ℕ → ℝ
  excess : ℕ → ℝ
  K : ℕ → Type
  [isField : ∀ k, Field (K k)]
  [numberField : ∀ k, NumberField (K k)]
  e (k) : K k →+* Qbar
  dir (k) : SmallDir n (excess k) (side k) (K k)
  lattice_eq (k) : (pt k).g = shrink n (side k)
  site_eq (k t) : (pt k).site t = e k ((dir k).site t)
  tendsto_side : Tendsto side 𝒰 atTop
  offset : ℕ → ∀ k, K k
  offset_mem (j) : ∀ᶠ k in 𝒰, offset j k ∈ (dir k).members ∧ house (offset j k) ≤ exp (2 * excess k)
  offset_indep {J : ℕ} {m : Fin J → ℤ} {S : Set (Fin n → 𝔸)} : m ≠ 0 → IsCompact S →
    ∀ᶠ k in 𝒰, ∀ t, addr (side k) t ∈ S → ∑ j, m j • offset j k ≠ (dir k).site t

attribute [instance] FarHeight.isField FarHeight.numberField

namespace FarHeight
variable (H : FarHeight W n) (k : ℕ)

def unit : ℝ := H.side k ^ n * H.excess k

theorem side_pos : 0 < H.side k := one_pos.trans_le (H.dir k).one_le

theorem one_le_excess : 1 ≤ H.excess k := (H.dir k).one_le_const

theorem excess_pos : 0 < H.excess k := one_pos.trans_le (H.one_le_excess k)

theorem le_unit : H.side k ^ n ≤ H.unit k := le_mul_of_one_le_right (pow_pos (H.side_pos k) n).le (H.one_le_excess k)

theorem one_le_unit : 1 ≤ H.unit k := (one_le_pow₀ (H.dir k).one_le).trans (H.le_unit k)

theorem unit_pos : 0 < H.unit k := one_pos.trans_le (H.one_le_unit k)

theorem tendsto_unit [NeZero n] : Tendsto H.unit H.𝒰 atTop := tendsto_atTop_mono H.le_unit ((tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side)

theorem density_eq : density (H.pt k).g = H.side k ^ n := by rw [lattice_eq, density_shrink (H.side_pos k)]

theorem address_eq (t) : address (H.pt k).g t = addr (H.side k) t := funext fun i => by rw [lattice_eq, address_shrink (H.side_pos k).ne', addr_apply]

theorem exists_ultralimit_model : ∃ (M : Lin) (_ : World M), Nonempty (ModelUltralimit H.𝒰 (fun _ => L) H.unit M) := HasLimits.out _ _ _ H.le_atTop H.unit_pos

def world : Lin := H.exists_ultralimit_model.choose

instance : World H.world := H.exists_ultralimit_model.choose_spec.choose

def limit : ModelUltralimit H.𝒰 (fun _ => L) H.unit H.world := H.exists_ultralimit_model.choose_spec.choose_spec.some

abbrev incl : SitedFieldEmbedding H.world H.field := H.limit.toUProd

theorem tame_const (X : L.Sub ι) : Tame H.𝒰 H.unit fun _ => X := fun _ p =>
  have ⟨_, B, b, _, d⟩ := exists_hasSize X p
  ⟨ht B, .of_forall fun k => ⟨B, b, d, div_le_self (ht_nonneg b) (H.one_le_unit k)⟩⟩

theorem exists_diag : ∃ i : SitedFieldEmbedding L H.world, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), H.incl (i X) = udiag H.𝒰 L X :=
  H.incl.exists_lift _ fun _ _ X => ulim_const_eq_ultrapowerDiagonal (𝒰 := H.𝒰) X ▸ H.limit.range_toUProd.2 (H.tame_const X)

def diag : SitedFieldEmbedding L H.world := H.exists_diag.choose

@[simp] theorem incl_diag (X : L.Sub ι) : H.incl (H.diag X) = udiag H.𝒰 L X := H.exists_diag.choose_spec X

theorem to_diag (X : L.Sub ι) : H.limit.To (fun _ => X) (H.diag X) := H.limit.to_iff.2 (by simp)

theorem neutral_diag [NeZero n] (X : L.Sub ι) : Neutral (H.diag X) := neutral_iff_le.2 <| (H.limit.ht_le_iff (H.to_diag X)).2 fun _ p =>
  have ⟨_, B, b, _, d⟩ := exists_hasSize X p
  ((H.tendsto_unit.const_div_atTop (ht B)).eventually_le_const p).mono fun _ h => ⟨B, b, d, by simpa⟩

def coeff : SitedFieldEmbedding (Const L) H.world := H.diag.comp (constants L).incl

theorem incl_comp_coeff : H.incl.comp H.coeff = H.const := SitedFieldEmbedding.ext fun _ _ _ => H.incl_diag _

theorem neutral_coeff (C : (Const L).Sub ι) : Neutral (H.coeff C) :=
  have n : Neutral ((constants L).incl C) := (constants L).incl_mem C
  neutral_iff_le.2 ((H.to_diag _).ht_le (.of_forall fun _ => ⟨n.1, by simp [n.2]⟩))

theorem hasSwaps [Integers.Large L] : (Neutral : Class H.world).HasSwaps := H.limit.hasSwaps fun _ => Integers.Large.swaps

theorem rich_farHeight_constants [Integers.Large L] : (constants H.world).Rich := .of_hasSwaps (fun ι _ _ => World.exists_packing ι) H.hasSwaps le_rfl

instance [Integers.Large L] : IsRich H.world := ⟨.of_hasSwaps (k := constants H.world) H.rich_farHeight_constants.packings H.hasSwaps le_top⟩

structure IsOffset (b : ∀ k, H.K k) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  out : ∀ᶠ k in H.𝒰, b k ∈ (H.dir k).members ∧ house (b k) ≤ exp (c * H.excess k)

theorem isOffset_offset (j) : H.IsOffset (H.offset j) 2 := ⟨zero_le_two, H.offset_mem j⟩

namespace IsOffset
variable {H} {b b' : ∀ k, H.K k}

protected theorem zero : H.IsOffset 0 0 := ⟨le_rfl, .of_forall fun _ => by simp [house]⟩

theorem mono (h : H.IsOffset b c) (l : c ≤ c') : H.IsOffset b c' :=
  ⟨h.1.trans l, h.out.mono fun k h => ⟨h.1, h.2.trans (by have := H.excess_pos k; gcongr)⟩⟩

protected theorem neg (h : H.IsOffset b c) : H.IsOffset (-b) c := ⟨h.1, h.out.mono fun _ h => by simpa [house] using h⟩

protected theorem add (h : H.IsOffset b c) (h' : H.IsOffset b' c') : H.IsOffset (b + b') (max c c' + 1) := by
  refine ⟨by have := h.1; positivity, ?_⟩
  filter_upwards [(h.mono (le_max_left c c')).out, (h'.mono (le_max_right c c')).out] with k h h'
  refine ⟨add_mem h.1 h'.1, (house_add_le ..).trans ?_⟩
  grw [h.2, h'.2, add_one_mul, exp_add, ← add_one_le_exp (H.excess k)]
  nlinarith [H.one_le_excess k, exp_pos (max c c' * H.excess k)]

theorem posLog_le (h : H.IsOffset b c) : ∀ᶠ k in H.𝒰, b k ∈ (H.dir k).members ∧ log⁺ (house (b k)) ≤ c * H.excess k := h.out.mono fun k m =>
  ⟨m.1, (posLog_le_posLog (by linarith [house_nonneg (b k)]) m.2).trans (by simp [posLog_def, mul_nonneg h.1 (H.excess_pos k).le])⟩

end IsOffset

def offsets : AddSubgroup (∀ k, H.K k) where
  carrier := {b | ∃ c, H.IsOffset b c}
  zero_mem' := ⟨0, .zero⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩

end FarHeight
end Grand
