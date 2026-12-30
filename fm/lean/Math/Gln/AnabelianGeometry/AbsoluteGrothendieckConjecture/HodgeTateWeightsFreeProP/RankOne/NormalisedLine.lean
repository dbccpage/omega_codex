import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.CharacterStabilizer

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {x y : F}

theorem exists_normalised_crossedHom_galois_fixed_values (hD : crossedHomDeterminedOnGenerators p F x y) {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1) :
    ∃ φ : (⊤ : Subgroup F) → ℂ_[p], φ ∈ crossedHomSubmodule p ⊤ ψ ∧ coboundaryKillingForm x y ψ φ ≠ 0 ∧
      ∀ τ : padicAbsGaloisGroup p, τ • φ (toTopSubgroup x) = φ (toTopSubgroup x) ∧
        τ • φ (toTopSubgroup y) = φ (toTopSubgroup y) := by
  by_cases hy : (ψ (toTopSubgroup y) : ℂ_[p]) = 1
  · have hx : (ψ (toTopSubgroup x) : ℂ_[p]) ≠ 1 := by
      rcases char_ne_one_or_ne_one_of_ne_one hD hψ hne with h | h
      · exact h
      · exact absurd hy h
    obtain ⟨φ, ⟨hφ, h0, h1⟩, -⟩ := hD ψ hψ 0 1
    refine ⟨φ, hφ, ?_, fun τ => ⟨by rw [h0, padicAbsGalois_smul_zero], by rw [h1, galois_smul_one_padicComplex]⟩⟩
    rw [coboundaryKillingForm, h0, h1, hy]
    intro h
    apply hx
    linear_combination -h
  · obtain ⟨φ, ⟨hφ, h0, h1⟩, -⟩ := hD ψ hψ 1 0
    refine ⟨φ, hφ, ?_, fun τ => ⟨by rw [h0, galois_smul_one_padicComplex], by rw [h1, padicAbsGalois_smul_zero]⟩⟩
    rw [coboundaryKillingForm, h0, h1]
    intro h
    apply hy
    linear_combination h

theorem smul_crossedHom_eq_of_fixed_at_free_pair (hD : crossedHomDeterminedOnGenerators p F x y) {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    (hψ : IsPPowerOrderChar p ⊤ ψ) {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ)
    {σ : padicInertiaSubgroup p} (hσψ : ∀ v, σ • (ψ v : ℂ_[p]) = ψ v)
    (hx : σ • φ (toTopSubgroup x) = φ (toTopSubgroup x)) (hy : σ • φ (toTopSubgroup y) = φ (toTopSubgroup y))
    (v : (⊤ : Subgroup F)) : σ • φ v = φ v :=
  congrFun (crossedHom_ext_of_eq_at_free_pair hD hψ (smulH_mem σ hσψ hφ) hφ hx hy) v

variable {H0 : Subgroup (padicInertiaSubgroup p)}

theorem comp_action_mem_crossedHomSubmodule (ρ : H0 →* MulAut F) (hρ : isJointlyContinuousAction p H0 F ρ)
    {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ)
    {σ : H0} (hσ : σ ∈ characterStabilizer₂ ρ ψ) :
    (fun v : (⊤ : Subgroup F) => φ (toTopSubgroup (ρ σ (v : F)))) ∈ crossedHomSubmodule p ⊤ ψ := by
  refine ⟨hφ.1.comp (Continuous.subtype_mk (hρ.comp (continuous_const.prodMk
    continuous_subtype_val)) _), fun v w => ?_⟩
  have e : toTopSubgroup (ρ σ ((v * w : (⊤ : Subgroup F)) : F)) =
      toTopSubgroup (ρ σ (v : F)) * toTopSubgroup (ρ σ (w : F)) := by
    apply Subtype.ext
    simp [Subgroup.coe_mul, map_mul]
  simp only
  rw [e, hφ.2, hσ (v : F)]

open Classical in
def lineFactor (ρ : H0 →* MulAut F) (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ)
    (φ : (⊤ : Subgroup F) → ℂ_[p]) (s : padicInertiaSubgroup p) : ℂ_[p] :=
  if h : s ∈ H0 then
    coboundaryKillingForm x y ψ (fun v => φ (toTopSubgroup (ρ ⟨s, h⟩ (v : F)))) / coboundaryKillingForm x y ψ φ
  else 0

def lineOpenSubgroup (ρ : H0 →* MulAut F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (n : ℕ) :
    Subgroup (padicInertiaSubgroup p) :=
  (characterStabilizer₂ ρ ψ).map H0.subtype ⊓ cyclotomicKerModPow p n

theorem lineOpenSubgroup_mem {ρ : H0 →* MulAut F} {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {n : ℕ}
    {σ : H0} (hσ : (σ : padicInertiaSubgroup p) ∈ lineOpenSubgroup ρ ψ n) :
    σ ∈ characterStabilizer₂ ρ ψ ∧ (σ : padicInertiaSubgroup p) ∈ cyclotomicKerModPow p n := by
  obtain ⟨⟨σ', h1, h2⟩, h3⟩ := hσ
  have : σ' = σ := Subtype.ext h2
  subst this
  exact ⟨h1, h3⟩

theorem lineOpenSubgroup_le {ρ : H0 →* MulAut F} {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {n : ℕ} :
    lineOpenSubgroup ρ ψ n ≤ H0 := by
  rintro σ ⟨⟨σ', -, rfl⟩, -⟩
  exact σ'.2

theorem lineOpenSubgroup_open [CompactSpace F] (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    {ρ : H0 →* MulAut F} (hρ : isJointlyContinuousAction p H0 F ρ) {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    (hψ : IsLocallyConstant ψ) (n : ℕ) :
    IsOpen (lineOpenSubgroup ρ ψ n : Set (padicInertiaSubgroup p)) := by
  rw [lineOpenSubgroup, Subgroup.coe_inf, Subgroup.coe_map, Subgroup.coe_subtype]
  exact (hH0.isOpenMap_subtype_val _ (characterStabilizer₂_open ρ hρ ψ hψ)).inter (cyclotomicKerModPow_open n)

theorem lineOpenSubgroup_keeps {ρ : H0 →* MulAut F} {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {n : ℕ}
    (hn : 1 ≤ n) (hψn : ∀ v, ψ v ^ (p ^ n) = 1) :
    PreservesSubgroupChar p ρ (lineOpenSubgroup ρ ψ n) ⊤ ψ := by
  refine ⟨fun σ _ u => by simp, fun σ hσ v h => ?_⟩
  obtain ⟨h1, h2⟩ := lineOpenSubgroup_mem hσ
  rw [cyclotomicKerModPow_fix_psi hn hψn h2 v]
  have := h1 (v : F)
  exact congrArg Units.val this

theorem line_exists [CompactSpace F] (hD : crossedHomDeterminedOnGenerators p F x y)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (ρ : H0 →* MulAut F) (hρ : isJointlyContinuousAction p H0 F ρ)
    {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1) :
    ∃ φ H c, isCrossedHomLine p ρ ψ φ H c := by
  obtain ⟨φ, hφ, hD0, hfix⟩ := exists_normalised_crossedHom_galois_fixed_values hD hψ hne
  obtain ⟨n, hn, hψn⟩ := exists_pow_prime_pow_eq_one_of_isPPowerOrderChar hψ
  have hfixall : ∀ σ ∈ cyclotomicKerModPow p n, ∀ v, σ • φ v = φ v := fun σ hσ v =>
    smul_crossedHom_eq_of_fixed_at_free_pair hD hψ hφ (cyclotomicKerModPow_fix_psi hn hψn hσ) (hfix σ).1 (hfix σ).2 v
  refine ⟨φ, lineOpenSubgroup ρ ψ n, lineFactor ρ x y ψ φ, hφ, (notB_iff hD hψ hne hφ).2 hD0,
    fun f hf => ⟨_, sub_div_smul_mem_coboundarySubmodule hD hψ hne hφ hD0 hf⟩, ⟨cyclotomicKerModPow p n, cyclotomicKerModPow_open n,
      hfixall⟩, lineOpenSubgroup_open hH0 hρ hψ.1 n, lineOpenSubgroup_le, lineOpenSubgroup_keeps hn hψn,
      fun σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := lineOpenSubgroup_mem hσ
  have hc : lineFactor ρ x y ψ φ (σ : padicInertiaSubgroup p) =
      coboundaryKillingForm x y ψ (fun v => φ (toTopSubgroup (ρ σ (v : F)))) / coboundaryKillingForm x y ψ φ := by
    rw [lineFactor, dif_pos σ.2]
  have e : (fun v : (⊤ : Subgroup F) => φ (toTopSubgroup (ρ σ (v : F))) -
      lineFactor ρ x y ψ φ σ * ((σ : padicInertiaSubgroup p) • φ v)) =
      (fun v : (⊤ : Subgroup F) => φ (toTopSubgroup (ρ σ (v : F)))) -
        lineFactor ρ x y ψ φ σ • φ := by
    funext v
    simp [hfixall _ h2 v]
  rw [e]
  refine mem_coboundary_of_coboundaryKillingForm_eq_zero hD hψ hne ((crossedHomSubmodule p ⊤ ψ).sub_mem (comp_action_mem_crossedHomSubmodule ρ hρ hφ h1)
    ((crossedHomSubmodule p ⊤ ψ).smul_mem _ hφ)) ?_
  rw [coboundaryKillingForm_sub, coboundaryKillingForm_smul, hc]
  field_simp
  ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
