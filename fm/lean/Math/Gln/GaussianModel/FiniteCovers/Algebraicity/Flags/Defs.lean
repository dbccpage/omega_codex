import Mathlib
import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Barycentres
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory

scoped notation "dist₁" => @Dist.dist (GaussianFoundations.Flag _) (@PseudoMetricSpace.toDist _ (@MetricSpace.toPseudoMetricSpace _ GaussianFoundations.Flag.instMetricSpace))

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

scoped instance meanSquare : MetricSpace (GaussianFoundations.Flag α) := .induced Flag.Sq.mk (fun _ _ h => congrArg Flag.Sq.val h) inferInstance

theorem dist_eq_d2 (y z : GaussianFoundations.Flag α) : dist y z = Flag.d2 y z := rfl
def toSq : GaussianFoundations.Flag α ≃ᵢ Flag.Sq α := ⟨⟨Flag.Sq.mk, Flag.Sq.val, fun _ => rfl, fun _ => rfl⟩, .of_dist_eq fun _ _ => rfl⟩
scoped instance instCompleteSpaceFlag [CompleteSpace α] : CompleteSpace (GaussianFoundations.Flag α) := toSq.completeSpace

variable (α) in
abbrev completeLattice [CompleteSpace α] : CompleteLattice α where
  __ := ‹Lattice α›
  __ := ‹BoundedOrder α›
  sSup s := Flag.lub fun X : s => X.1
  sInf s := Flag.glb fun X : s => X.1
  isLUB_sSup s := ⟨fun X m => Flag.le_lub (fun X : s => X.1) ⟨X, m⟩, fun _ h => Flag.lub_le fun X => h X.2⟩
  isGLB_sInf s := ⟨fun X m => Flag.glb_le (fun X : s => X.1) ⟨X, m⟩, fun _ h => Flag.le_glb fun X => h X.2⟩
end

variable {L M : Type*} [CompleteLattice L] [RankLattice L] [CompleteSpace L] [CompleteLattice M] [RankLattice M] [CompleteSpace M]

def clip (y : GaussianFoundations.Flag L) (a b : ℝ) : GaussianFoundations.Flag L := y ⊓ .const b ⊔ .const a
def clamp (y z : GaussianFoundations.Flag L) (m : ℝ) : GaussianFoundations.Flag L := z ⊓ y.shift m ⊔ y.shift (-m)
def differenceLaw (y z : GaussianFoundations.Flag L) : Measure ℝ := (Flag.joint y z).map fun p => p.2 - p.1
def strike (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ t, max (t - s) 0 ∂μ
def tailLen (g : ℝ → L) (t : ℝ) : ℝ := rk (g t) - if t ≤ 0 then rk (⊤ : L) else 0
def Capped (y : GaussianFoundations.Flag L) : Prop := ∃ a b, y ∈ Set.Icc (Flag.const a) (Flag.const b)
def chord (y z : GaussianFoundations.Flag L) (t : unitInterval) : GaussianFoundations.Flag L := (1 - t : ℝ) • y + (t : ℝ) • z
def bar {κ : Type*} (y : κ → GaussianFoundations.Flag L) : GaussianFoundations.Flag L :=
  letI : MeasurableSpace κ := ⊤; Flag.bary (ProbabilityTheory.uniformOn .univ) y

open Classical in
def flagImage₂ (f : L → M) (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag M := if h : ∃ g : Flag.Map L M, ⇑g = f then y.map h.choose else 0

variable (y z : GaussianFoundations.Flag L) (a t : ℝ)

theorem flagImage_eq_map (g : Flag.Map L M) : flagImage₂ g y = y.map g := by
  have h : ∃ g' : Flag.Map L M, ⇑g' = ⇑g := ⟨g, rfl⟩
  ext t
  rw [flagImage₂, dif_pos h, Flag.map_apply, Flag.map_apply, h.choose_spec]
@[simp] theorem push_id : flagImage₂ id y = y :=
  (flagImage_eq_map y .id).trans y.map_id
theorem const_eq_shift : (Flag.const a : GaussianFoundations.Flag L) = Flag.shift 0 a := by
  rw [← Flag.const_zero, Flag.shift_const, zero_add]
theorem norm_eq_dist : ‖y‖ = dist y 0 :=
  y.d2_zero.symm
theorem excess_eq_shift : Flag.excess z y t = Flag.excess z (y.shift t) 0 := by
  rw [Flag.excess_eq, Flag.excess_eq, ← Flag.dist_shift (z.shift (-t)) y t]
  simp only [Flag.shift_shift, neg_add_cancel, neg_zero, Flag.mean_shift]
  ring
theorem inCap_iff_val {a b : ℝ} {y : GaussianFoundations.Flag L} : y ∈ Set.Icc (Flag.const a) (Flag.const b) ↔ y.LawSupportedIn (.Icc a b) := by
  rw [Flag.lawSupportedIn_Icc_iff]
  refine and_congr ⟨fun h => top_unique (by simpa [Flag.const_apply] using h a), fun h t => ?_⟩
    ⟨fun h t l => bot_unique (by simpa [Flag.const_apply, l.not_ge] using h t), fun h t => ?_⟩
  · change Flag.const a t ≤ y t
    rw [Flag.const_apply]
    split_ifs with l
    exacts [h ▸ y.step_le l, bot_le]
  · change y t ≤ Flag.const b t
    rw [Flag.const_apply]
    split_ifs with l
    exacts [le_top, (h t (not_le.1 l)).le]

end FiniteCoverTheory.Flags
