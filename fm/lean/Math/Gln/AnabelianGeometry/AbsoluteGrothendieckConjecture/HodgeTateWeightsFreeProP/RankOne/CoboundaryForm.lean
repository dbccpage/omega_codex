import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

def crossedHomDeterminedOnGenerators (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] (x y : F) :
    Prop :=
  ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ∀ a b : ℂ_[p],
    ∃! φ : (⊤ : Subgroup F) → ℂ_[p],
      φ ∈ crossedHomSubmodule p ⊤ ψ ∧ φ (toTopSubgroup x) = a ∧ φ (toTopSubgroup y) = b

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

def coboundaryKillingForm (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (f : (⊤ : Subgroup F) → ℂ_[p]) :
    ℂ_[p] :=
  ((ψ (toTopSubgroup y) : ℂ_[p]) - 1) * f (toTopSubgroup x) -
    ((ψ (toTopSubgroup x) : ℂ_[p]) - 1) * f (toTopSubgroup y)

theorem mem_crossedHomSubmodule_top_iff (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (φ : (⊤ : Subgroup F) → ℂ_[p]) :
    φ ∈ crossedHomSubmodule p ⊤ ψ ↔ Continuous φ ∧ ∀ v w, φ (v * w) = φ v + (ψ v : ℂ_[p]) * φ w :=
  Iff.rfl

theorem mem_coboundarySubmodule_top_iff (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (f : (⊤ : Subgroup F) → ℂ_[p]) :
    f ∈ coboundarySubmodule p ⊤ ψ ↔ ∃ a : ℂ_[p], a • (fun v => (ψ v : ℂ_[p]) - 1) = f := by
  unfold coboundarySubmodule
  exact Submodule.mem_span_singleton

theorem char_sub_one_mem_crossedHomSubmodule_top (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p ⊤ ψ) :
    (fun v => (ψ v : ℂ_[p]) - 1) ∈ crossedHomSubmodule p ⊤ ψ := by
  refine ⟨(hψ.1.comp (fun u : ℂ_[p]ˣ => (u : ℂ_[p]) - 1)).continuous, fun v w => ?_⟩
  simp only [map_mul, Units.val_mul]
  ring

theorem mem_crossedHomSubmodule_of_mem_coboundary (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p ⊤ ψ)
    {f : (⊤ : Subgroup F) → ℂ_[p]} (hf : f ∈ coboundarySubmodule p ⊤ ψ) : f ∈ crossedHomSubmodule p ⊤ ψ := by
  obtain ⟨a, rfl⟩ := (mem_coboundarySubmodule_top_iff ψ f).1 hf
  exact (crossedHomSubmodule p ⊤ ψ).smul_mem a (char_sub_one_mem_crossedHomSubmodule_top ψ hψ)

theorem coboundaryKillingForm_B {x y : F} {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {f : (⊤ : Subgroup F) → ℂ_[p]}
    (hf : f ∈ coboundarySubmodule p ⊤ ψ) : coboundaryKillingForm x y ψ f = 0 := by
  obtain ⟨a, rfl⟩ := (mem_coboundarySubmodule_top_iff ψ f).1 hf
  simp only [coboundaryKillingForm, Pi.smul_apply, smul_eq_mul]
  ring

theorem coboundaryKillingForm_sub (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (f g : (⊤ : Subgroup F) → ℂ_[p]) :
    coboundaryKillingForm x y ψ (f - g) = coboundaryKillingForm x y ψ f - coboundaryKillingForm x y ψ g := by
  simp only [coboundaryKillingForm, Pi.sub_apply]
  ring

theorem coboundaryKillingForm_add (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (f g : (⊤ : Subgroup F) → ℂ_[p]) :
    coboundaryKillingForm x y ψ (f + g) = coboundaryKillingForm x y ψ f + coboundaryKillingForm x y ψ g := by
  simp only [coboundaryKillingForm, Pi.add_apply]
  ring

theorem coboundaryKillingForm_smul (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (a : ℂ_[p])
    (f : (⊤ : Subgroup F) → ℂ_[p]) : coboundaryKillingForm x y ψ (a • f) = a * coboundaryKillingForm x y ψ f := by
  simp only [coboundaryKillingForm, Pi.smul_apply, smul_eq_mul]
  ring

section Det

variable {x y : F} (hD : crossedHomDeterminedOnGenerators p F x y)
include hD

theorem crossedHom_ext_of_eq_at_free_pair {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ)
    {f g : (⊤ : Subgroup F) → ℂ_[p]} (hf : f ∈ crossedHomSubmodule p ⊤ ψ) (hg : g ∈ crossedHomSubmodule p ⊤ ψ)
    (hx : f (toTopSubgroup x) = g (toTopSubgroup x)) (hy : f (toTopSubgroup y) = g (toTopSubgroup y)) : f = g := by
  obtain ⟨φ, _, huniq⟩ := hD ψ hψ (g (toTopSubgroup x)) (g (toTopSubgroup y))
  rw [huniq f ⟨hf, hx, hy⟩, huniq g ⟨hg, rfl, rfl⟩]

theorem char_ne_one_or_ne_one_of_ne_one {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1) :
    (ψ (toTopSubgroup x) : ℂ_[p]) ≠ 1 ∨ (ψ (toTopSubgroup y) : ℂ_[p]) ≠ 1 := by
  by_contra h
  simp only [not_or, not_not] at h
  apply hne
  have h1 := crossedHom_ext_of_eq_at_free_pair hD hψ (char_sub_one_mem_crossedHomSubmodule_top ψ hψ) (crossedHomSubmodule p ⊤ ψ).zero_mem
    (by simp [h.1]) (by simp [h.2])
  refine MonoidHom.ext fun v => Units.ext ?_
  have hv := congrFun h1 v
  simp only [Pi.zero_apply, sub_eq_zero] at hv
  simpa using hv

theorem mem_coboundary_of_coboundaryKillingForm_eq_zero {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1)
    {f : (⊤ : Subgroup F) → ℂ_[p]} (hf : f ∈ crossedHomSubmodule p ⊤ ψ) (h0 : coboundaryKillingForm x y ψ f = 0) :
    f ∈ coboundarySubmodule p ⊤ ψ := by
  rw [mem_coboundarySubmodule_top_iff]
  have h0' : ((ψ (toTopSubgroup y) : ℂ_[p]) - 1) * f (toTopSubgroup x) =
      ((ψ (toTopSubgroup x) : ℂ_[p]) - 1) * f (toTopSubgroup y) := sub_eq_zero.1 h0
  rcases char_ne_one_or_ne_one_of_ne_one hD hψ hne with hx | hy
  · have hs : (ψ (toTopSubgroup x) : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 hx
    refine ⟨f (toTopSubgroup x) / ((ψ (toTopSubgroup x) : ℂ_[p]) - 1),
      crossedHom_ext_of_eq_at_free_pair hD hψ ((crossedHomSubmodule p ⊤ ψ).smul_mem _ (char_sub_one_mem_crossedHomSubmodule_top ψ hψ)) hf ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h0'
  · have ht : (ψ (toTopSubgroup y) : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 hy
    refine ⟨f (toTopSubgroup y) / ((ψ (toTopSubgroup y) : ℂ_[p]) - 1),
      crossedHom_ext_of_eq_at_free_pair hD hψ ((crossedHomSubmodule p ⊤ ψ).smul_mem _ (char_sub_one_mem_crossedHomSubmodule_top ψ hψ)) hf ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h0'
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

theorem notB_iff {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1)
    {f : (⊤ : Subgroup F) → ℂ_[p]} (hf : f ∈ crossedHomSubmodule p ⊤ ψ) :
    f ∉ coboundarySubmodule p ⊤ ψ ↔ coboundaryKillingForm x y ψ f ≠ 0 :=
  ⟨fun h h0 => h (mem_coboundary_of_coboundaryKillingForm_eq_zero hD hψ hne hf h0), fun h hB => h (coboundaryKillingForm_B hB)⟩

theorem sub_div_smul_mem_coboundarySubmodule {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) (hD0 : coboundaryKillingForm x y ψ φ ≠ 0)
    {f : (⊤ : Subgroup F) → ℂ_[p]} (hf : f ∈ crossedHomSubmodule p ⊤ ψ) :
    f - (coboundaryKillingForm x y ψ f / coboundaryKillingForm x y ψ φ) • φ ∈ coboundarySubmodule p ⊤ ψ := by
  refine mem_coboundary_of_coboundaryKillingForm_eq_zero hD hψ hne ((crossedHomSubmodule p ⊤ ψ).sub_mem hf ((crossedHomSubmodule p ⊤ ψ).smul_mem _ hφ)) ?_
  rw [coboundaryKillingForm_sub, coboundaryKillingForm_smul]
  field_simp
  ring

end Det

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
