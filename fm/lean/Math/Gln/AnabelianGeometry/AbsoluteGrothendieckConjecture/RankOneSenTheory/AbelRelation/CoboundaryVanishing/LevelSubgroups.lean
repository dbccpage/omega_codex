import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.StableExtensions.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.Approximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.AxLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.AlgebraMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOnKernel

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicComplex_norm_add_le_of_le₂ {x y : ℂ_[p]} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x + y‖ ≤ t :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem padicComplex_norm_sub_le_of_le {x y : ℂ_[p]} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x - y‖ ≤ t := by
  rw [sub_eq_add_neg]; exact padicComplex_norm_add_le_of_le₂ hx (by rwa [norm_neg])

theorem padicComplex_norm_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ t) : ‖∑ i ∈ s, f i‖ ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact padicComplex_norm_add_le_of_le₂ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem norm_inertia_smul_padicComplex (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ := norm_padicAbsGalois_smul _ _

theorem inertia_mul_smul_padicComplex (ρ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (ρ * τ) • x = ρ • τ • x := mul_smul _ _ _
theorem inertia_one_smul_padicComplex (x : ℂ_[p]) : (1 : padicInertiaSubgroup p) • x = x := one_smul _ _
theorem inertia_smul_add_padicComplex₂ (ρ : padicInertiaSubgroup p) (x y : ℂ_[p]) : ρ • (x + y) = ρ • x + ρ • y := smul_add _ _ _
theorem inertia_smul_sub_padicComplex (ρ : padicInertiaSubgroup p) (x y : ℂ_[p]) : ρ • (x - y) = ρ • x - ρ • y := smul_sub _ _ _
theorem inertia_smul_mul_padicComplex (ρ : padicInertiaSubgroup p) (x y : ℂ_[p]) : ρ • (x * y) = ρ • x * ρ • y := smul_mul' _ _ _
theorem inertia_smul_one_padicComplex (ρ : padicInertiaSubgroup p) : ρ • (1 : ℂ_[p]) = 1 := smul_one _
theorem inertia_smul_zero_padicComplex (ρ : padicInertiaSubgroup p) : ρ • (0 : ℂ_[p]) = 0 := smul_zero _
theorem inertia_smul_neg_padicComplex (ρ : padicInertiaSubgroup p) (x : ℂ_[p]) : ρ • (-x) = -(ρ • x) := smul_neg _ _
theorem inertia_smul_pow_padicComplex (ρ : padicInertiaSubgroup p) (x : ℂ_[p]) (k : ℕ) : ρ • x ^ k = (ρ • x) ^ k := smul_pow' _ _ _
theorem inertia_smul_eq_inertiaAlgHom (ρ : padicInertiaSubgroup p) (x : ℂ_[p]) : ρ • x = AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.inertiaAlgHom ρ x := rfl
theorem inertia_smul_natCast_padicComplex (ρ : padicInertiaSubgroup p) (n : ℕ) : ρ • (n : ℂ_[p]) = n := by
  rw [inertia_smul_eq_inertiaAlgHom, map_natCast]
theorem inertia_smul_div_padicComplex (ρ : padicInertiaSubgroup p) (x y : ℂ_[p]) : ρ • (x / y) = ρ • x / ρ • y := by
  rw [inertia_smul_eq_inertiaAlgHom, inertia_smul_eq_inertiaAlgHom, inertia_smul_eq_inertiaAlgHom, map_div₀]
theorem inertia_smul_sum_padicComplex {ι : Type*} (ρ : padicInertiaSubgroup p) (s : Finset ι) (f : ι → ℂ_[p]) :
    ρ • ∑ i ∈ s, f i = ∑ i ∈ s, ρ • f i := by
  simp only [inertia_smul_eq_inertiaAlgHom, map_sum]
theorem inertia_smul_prod_padicComplex {ι : Type*} (ρ : padicInertiaSubgroup p) (s : Finset ι) (f : ι → ℂ_[p]) :
    ρ • ∏ i ∈ s, f i = ∏ i ∈ s, ρ • f i := by
  simp only [inertia_smul_eq_inertiaAlgHom, map_prod]
theorem inertia_smul_eq_of_mem_completedMaxUnramified (ρ : padicInertiaSubgroup p) {x : ℂ_[p]} (hx : x ∈ completedMaxUnramified p) : ρ • x = x :=
  completedMaxUnramified_fix ρ x hx

theorem norm_pow_smul_sub_le_norm_smul_sub (σ : padicInertiaSubgroup p) (y : ℂ_[p]) (k : ℕ) : ‖σ ^ k • y - y‖ ≤ ‖σ • y - y‖ := by
  induction k with
  | zero => rw [pow_zero, inertia_one_smul_padicComplex, sub_self, norm_zero]; exact norm_nonneg _
  | succ k ih =>
    have : σ ^ (k + 1) • y - y = σ ^ k • (σ • y - y) + (σ ^ k • y - y) := by
      rw [pow_succ, inertia_mul_smul_padicComplex, inertia_smul_sub_padicComplex]; ring
    rw [this]
    exact padicComplex_norm_add_le_of_le₂ (by rw [norm_inertia_smul_padicComplex]) ih

def isFixedAtHomLevel (H : Subgroup (padicInertiaSubgroup p)) (g : padicInertiaSubgroup p → ℤ_[p]) (m : ℕ) (x : ℂ_[p]) : Prop :=
  ∀ τ ∈ H, (p : ℤ_[p]) ^ m ∣ g τ → τ • x = x

section Grp

variable {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]}
  (hadd : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ)
include hadd

theorem additive_hom_map_one : g 1 = 0 := by
  have h := hadd 1 H.one_mem 1 H.one_mem
  rw [mul_one] at h
  linear_combination -h

theorem additiveHom_inv_eq_neg {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) : g σ⁻¹ = - g σ := by
  have h := hadd σ⁻¹ (H.inv_mem hσ) σ hσ
  rw [inv_mul_cancel, additive_hom_map_one hadd] at h
  linear_combination -h

theorem additiveHom_pow_eq_natCast_mul {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) (k : ℕ) : g (σ ^ k) = (k : ℤ_[p]) * g σ := by
  induction k with
  | zero => simp [additive_hom_map_one hadd]
  | succ k ih =>
    rw [pow_succ, hadd _ (H.pow_mem hσ k) _ hσ, ih]
    push_cast; ring

theorem additiveHom_conj_eq {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H) (hτ : τ ∈ H) : g (σ⁻¹ * τ * σ) = g τ := by
  rw [hadd _ (H.mul_mem (H.inv_mem hσ) hτ) _ hσ, hadd _ (H.inv_mem hσ) _ hτ,
    additiveHom_inv_eq_neg hadd hσ]
  ring

def homLevelSubgroup (m : ℕ) : Subgroup (padicInertiaSubgroup p) where
  carrier := {τ | τ ∈ H ∧ (p : ℤ_[p]) ^ m ∣ g τ}
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by
    rw [hadd _ ha.1 _ hb.1]; exact dvd_add ha.2 hb.2⟩
  one_mem' := ⟨H.one_mem, by rw [additive_hom_map_one hadd]; exact dvd_zero _⟩
  inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by
    rw [additiveHom_inv_eq_neg hadd ha.1]; exact (dvd_neg).2 ha.2⟩

theorem mem_homLevelSubgroup_iff {m : ℕ} {τ : padicInertiaSubgroup p} :
    τ ∈ homLevelSubgroup hadd m ↔ τ ∈ H ∧ (p : ℤ_[p]) ^ m ∣ g τ := Iff.rfl

theorem isFixedAtHomLevel_iff {m : ℕ} {x : ℂ_[p]} :
    isFixedAtHomLevel H g m x ↔ ∀ τ ∈ homLevelSubgroup hadd m, τ • x = x :=
  ⟨fun h τ hτ => h τ hτ.1 hτ.2, fun h τ hτ hd => h τ ⟨hτ, hd⟩⟩

theorem isFixedAtHomLevel_smul {m : ℕ} {x : ℂ_[p]} (hx : isFixedAtHomLevel H g m x) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ H) : isFixedAtHomLevel H g m (σ • x) := by
  intro τ hτ hd
  have key : (σ⁻¹ * τ * σ) • x = x :=
    hx _ (H.mul_mem (H.mul_mem (H.inv_mem hσ) hτ) hσ) (by rw [additiveHom_conj_eq hadd hσ hτ]; exact hd)
  calc τ • σ • x = σ • (σ⁻¹ * τ * σ) • x := by
        rw [← inertia_mul_smul_padicComplex, ← inertia_mul_smul_padicComplex]; congr 1; group
    _ = σ • x := by rw [key]

theorem hom_pow_prime_pow_pow_eq_mul {γ : padicInertiaSubgroup p} (hγ : γ ∈ H) (hg : g γ = 1) (m j : ℕ) :
    g ((γ ^ p ^ m) ^ j) = (p : ℤ_[p]) ^ m * j := by
  rw [← pow_mul, additiveHom_pow_eq_natCast_mul hadd hγ, hg]; push_cast; ring

theorem exists_level_subgroup_decomposition {γ : padicInertiaSubgroup p} (hγ : γ ∈ H) (hg : g γ = 1) {m : ℕ} {τ : padicInertiaSubgroup p}
    (hτ : τ ∈ H) (hd : (p : ℤ_[p]) ^ m ∣ g τ) :
    ∃ j < p, ∃ h ∈ H, (p : ℤ_[p]) ^ (m + 1) ∣ g h ∧ τ = (γ ^ p ^ m) ^ j * h := by
  obtain ⟨c, hc⟩ := hd
  have hu : (γ ^ p ^ m) ^ (c.appr 1) ∈ H := H.pow_mem (H.pow_mem hγ _) _
  refine ⟨c.appr 1, by simpa using PadicInt.appr_lt c 1, ((γ ^ p ^ m) ^ (c.appr 1))⁻¹ * τ,
    H.mul_mem (H.inv_mem hu) hτ, ?_, by group⟩
  rw [hadd _ (H.inv_mem hu) _ hτ, additiveHom_inv_eq_neg hadd hu, hom_pow_prime_pow_pow_eq_mul hadd hγ hg, hc]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 c)
  refine ⟨e, ?_⟩
  rw [pow_one] at he
  linear_combination (p : ℤ_[p]) ^ m * he

end Grp

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
