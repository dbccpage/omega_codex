import Gln.GaussianModel.AllRanks.Values.Frames
import Gln.GaussianModel.AllRanks.Values.Defs
import Gln.GaussianModel.AllRanks.Units.SmoothCells
import Gln.GaussianModel.AllRanks.TestFunctions.CompactSupportDense
import Gln.GaussianModel.AllRanks.Theta.SmoothProfiles

noncomputable section

namespace Grand.Value
open Maass Filter Topology MeasureTheory Pointwise

variable {n : ℕ} {f f' : (Fin n → 𝔸) → ℝ} {u : Fin n → 𝔸}

variable (n) in
def smooth : Set (Profile (FarGroup n)) := {ψ | Test.IsTest fun u => ψ (shift u)}

def profileOf (h : Ball.IsProfile f) : Profile (FarGroup n) :=
  .ofFun (fun g => f (shift.symm g)) (fun _ => h.nonneg _) (h.continuous.comp shift.symm.continuous) (h.compact.comp_homeomorph _)

@[simp] theorem profileOf_apply (h : Ball.IsProfile f) (g) : profileOf h g = f (shift.symm g) := rfl

theorem ample_smooth : Ample (smooth n) := by
  obtain ⟨D, c, p, d⟩ := Test.exists_countable_dense (ι := Fin n)
  have := c.to_subtype
  refine ⟨⟨.range fun φ : D => profileOf ⟨φ.1.continuous, (p φ φ.2).2, (p φ φ.2).1⟩, Set.range_subset_iff.2 fun φ => φ.1.isTest, Set.countable_range _,
    fun ψ ε q => ?_⟩, fun {K O} c o l M => ?_⟩
  · obtain ⟨φ, m, l⟩ := d (fun u => ψ (shift u)) ψ.integrable (fun _ => ψ.nonneg _) ε q
    refine ⟨_, ⟨⟨φ, m⟩, rfl⟩, le_of_eq_of_le ?_ l⟩
    rw [← Divisor.mass_add, Divisor.mass_eq_integral, ← integral_shift]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simpa using max_zero_add_max_neg_zero_eq_abs_self (ψ (shift u) - φ u)
  · obtain ⟨χ, p, s, t, one⟩ := Theta.exists_bump (n := n) (K := K) (U := O) c o l
    refine ⟨M • profileOf ⟨χ.continuous, s, p⟩, Jets.isTest_smul χ.isTest M, (tsupport_mul_subset_right (f := fun _ => max M 0)).trans t, fun g m => ?_⟩
    exact (le_max_left M 0).trans (le_mul_of_one_le_right (le_max_right ..) (one g m))

namespace IsBump
variable (h : IsBump f) (h' : IsBump f')

def profile : Profile (FarGroup n) := profileOf h.toIsProfile

@[simp] theorem mass_profile [NeZero n] : h.profile.mass = 1 := (Divisor.mass_eq_integral _).trans h.mass

theorem smooth : h.profile ∈ smooth n := h.test

theorem mem_sub (m : shift u ∈ (tsupport h'.profile)⁻¹ * tsupport h.profile) : u ∈ tsupport f - tsupport f' :=
  have ⟨a, p, b, q, e⟩ := m
  ⟨shift.symm b, q, -shift.symm a, p, (sub_neg_eq_add ..).trans ((add_comm ..).trans e)⟩

end IsBump

namespace Triple
variable (d : Triple n)

def cell (u : Fin n → 𝔸) : Profile (FarGroup n) := d.hβ.profile.about (shift u)

@[simp] theorem cell_apply (u x) : d.cell u (shift x) = d.β (x - u) := by simp [cell, IsBump.profile, sub_eq_add_neg]

@[simp] theorem mass_cell [NeZero n] (u) : (d.cell u).mass = 1 := by simp [cell]

theorem tendsto_cell [NeZero n] (u) : Tendsto (fun x => (d.cell u - d.cell x).mass + (d.cell x - d.cell u).mass) (𝓝 u) (𝓝 0) := by
  have e (x) : (d.cell x - d.cell u).mass = (d.cell u - d.cell x).mass := by
    simpa using congrArg Divisor.mass (show d.cell u + (d.cell x - d.cell u) = d.cell x + (d.cell u - d.cell x) by ext; simp [add_max, max_comm])
  have t := (d.cell u).tendsto_mass_about.comp ((shift.continuous.comp (continuous_sub_right u)).tendsto' u 1 (by simp))
  have k (x) : (d.cell u).about (shift (x - u)) = d.cell x := by rw [cell, Divisor.about_about]; simp [cell]
  simpa only [Function.comp, k, e, add_zero] using t.add t

theorem isCompact_poles : IsCompact d.poles := by
  rw [poles, sub_eq_add_neg]; exact (d.hψ.compact.isCompact.union d.hψ'.compact).add d.hβ.compact.isCompact.neg

theorem disjoint_profile : Disjoint d.hψ.profile d.hψ'.profile := Divisor.disjoint_def.2 fun x => by
  by_contra! n; exact d.disjoint.notMem_of_mem_left (subset_tsupport d.ψ n.1) (subset_tsupport d.ψ' n.2)

theorem disjoint_tsupport (m : u ∉ d.poles) : Disjoint (tsupport fun x => d.cell u (shift x)) (tsupport d.ψ ∪ tsupport d.ψ') := by
  simp only [cell_apply]
  exact Set.disjoint_left.2 fun x a b => m ⟨x, b, x - u, tsupport_comp_subset_preimage d.β (continuous_sub_right u) a, sub_sub_cancel ..⟩

theorem disjoint_cell (m : u ∉ d.poles) : Disjoint d.hψ.profile (d.cell u) ∧ Disjoint d.hψ'.profile (d.cell u) := by
  simp only [Divisor.disjoint_def, or_iff_not_imp_right, ← forall_and]
  exact fun x n => (not_or.1 ((d.disjoint_tsupport m).notMem_of_mem_left (a := shift.symm x) (subset_tsupport _ n))).imp
    (image_eq_zero_of_notMem_tsupport (f := d.ψ)) (image_eq_zero_of_notMem_tsupport (f := d.ψ'))

def diff : Test (Fin n) ℝ := ⟨d.ψ, d.hψ.test⟩ - ⟨d.ψ', d.hψ'.test⟩

theorem integral_diff : ∫ x, d.diff x = 0 := (map_sub Test.mass ..).trans (by simp [d.hψ.mass, d.hψ'.mass])

theorem apart [NeZero n] (m : u ∉ d.poles) : Jets.Apart (d.cell u) d.diff :=
  ⟨by simp only [cell_apply]; exact (Test.translate u ⟨d.β, d.hβ.test⟩).isTest, by simp, (d.disjoint_tsupport m).mono_right (tsupport_sub d.ψ d.ψ')⟩

theorem τ_apply (x) : d.τ x = ∫ y, d.diff (y + x) * d.β y := by
  have i {f} (h : IsBump f) : Integrable fun y => f (y + x) * d.β y :=
    ((h.continuous.comp (continuous_add_const x)).mul d.hβ.continuous).integrable_of_hasCompactSupport d.hβ.compact.mul_left
  simp [τ, corr, diff, sub_mul, integral_sub (i d.hψ) (i d.hψ')]

theorem integral_cell (u x) : ∫ y, d.diff (y + x) * d.cell u (shift y) = d.τ (x + u) := by
  rw [τ_apply, ← integral_add_right_eq_self _ u]; simp [add_assoc, add_comm u]

theorem τ_eq_zero (m : u ∉ d.poles) : d.τ u = 0 := (d.τ_apply u).trans <| integral_eq_zero_of_ae <| .of_forall fun y => mul_eq_zero.2 <| by
  by_contra! n
  exact m ⟨_, tsupport_sub d.ψ d.ψ' (subset_tsupport d.diff n.1), y, subset_tsupport _ n.2, add_sub_cancel_left ..⟩

end Triple

def Linked.exponent (d : Linked n) (p : ↥d.polesᶜ × ↥d.polesᶜ) : Exponent n :=
  ⟨Test.translate (-p.1.1) d.div - Test.translate (-p.2.1) d.div, by simp [d.div_eq, d.τ_eq_zero p.1.2, d.τ_eq_zero p.2.2],
    (map_sub Test.mass ..).trans (by simp [integral_add_right_eq_self d.div])⟩

end Grand.Value
