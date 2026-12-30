import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Units.Kernel

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem isHom_apply_one {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) : l 1 = 0 := by
  have := hl.2 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  exact left_eq_add.mp this

theorem isHom_apply_inv {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) {v : F} (hv : v ∈ V) :
    l v⁻¹ = -l v := by
  have := hl.2 v hv v⁻¹ (V.inv_mem hv)
  rw [mul_inv_cancel, isHom_apply_one p hl] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

def powDivisibleSubgroup (V : Subgroup F) {h : ℕ} (ab : F → Fin h → ℤ_[p]) (hab : ∀ i, IsHom p V fun y => ab y i)
    (n : ℕ) : Subgroup F where
  carrier := {v | v ∈ V ∧ ∀ i, (p : ℤ_[p]) ^ n ∣ ab v i}
  mul_mem' := fun {a b} ha hb => ⟨V.mul_mem ha.1 hb.1, fun i => by
    have e := (hab i).2 a ha.1 b hb.1
    dsimp only at e
    rw [e]; exact dvd_add (ha.2 i) (hb.2 i)⟩
  one_mem' := ⟨V.one_mem, fun i => by
    have e := isHom_apply_one p (hab i)
    rw [e]; exact dvd_zero _⟩
  inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, fun i => by
    have e := isHom_apply_inv p (hab i) ha.1
    rw [e]; exact (ha.2 i).neg_right⟩

theorem isOpen_divisibilitySubgroup {V : Subgroup F} (hVo : IsOpen (V : Set F)) {h : ℕ} (ab : F → Fin h → ℤ_[p])
    (hab : ∀ i, IsHom p V fun y => ab y i) (n : ℕ) : IsOpen (powDivisibleSubgroup p V ab hab n : Set F) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hV1 : (V : Set F) ∈ 𝓝 (1 : F) := hVo.mem_nhds V.one_mem
  have hball : ∀ᶠ a in 𝓝 (0 : ℤ_[p]), (p : ℤ_[p]) ^ n ∣ a := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p])
      (show (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) by have := (Fact.out : p.Prime).pos; positivity)] with a ha
    rw [Metric.mem_closedBall, dist_zero_right] at ha
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp ha)
  have hi : ∀ i, ∀ᶠ y in 𝓝 (1 : F), (p : ℤ_[p]) ^ n ∣ ab y i := fun i => by
    have hc : ContinuousAt (fun y => ab y i) 1 := (hab i).1.continuousAt hV1
    have e : ab 1 i = 0 := isHom_apply_one p (hab i)
    have := hc.tendsto
    simp only [e] at this
    exact this hball
  filter_upwards [hV1, Filter.eventually_all.2 hi] with y hy1 hy2
  exact ⟨hy1, hy2⟩

def rightCosetRepresentative (V : Subgroup F) (y : F) : F := (Quotient.mk (QuotientGroup.rightRel V) y).out

theorem mul_inv_rightCosetRepresentative_mem (V : Subgroup F) (y : F) : y * (rightCosetRepresentative V y)⁻¹ ∈ V :=
  QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := QuotientGroup.rightRel V) y)

theorem rightCosetRepresentative_mul (V : Subgroup F) {v : F} (hv : v ∈ V) (y : F) : rightCosetRepresentative V (v * y) = rightCosetRepresentative V y := by
  unfold rightCosetRepresentative
  congr 1
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa [mul_inv_rev] using V.inv_mem hv))

open Classical in
def extendCrossedMap (W V : Subgroup F) {X : Type} (D : F → X) (y : F) : X :=
  if y ∈ W then D y else D (y * (rightCosetRepresentative V y)⁻¹)
end
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
