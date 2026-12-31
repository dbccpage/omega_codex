import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.LargeOrderCharacters
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Level
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.KummerMultiples

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LargeOrderClassesInjOn : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk], B.IsFunField k Fk → (∃ g' ≥ 2, B.IsGenus k Fk g') → IsNonIsotrivial k Fk →
  ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ x : B.Pic k Fk, addOrderOf x = l ^ (2 * i) ∧
    ∀ (a : ℕ) (M : CurveModelData k Ω Fk) (Δ : CoordinateDerivation₂ M.C) (D : B.HDiv k Fk), ¬ l ∣ a → M.ok →
      (QuotientAddGroup.mk D : B.Pic k Fk) = a • x → Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F)

theorem character_eq_one_of_mem_stabilizer {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X]
    [Group G] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ)
    (y : X) (hy : y ≠ 0) (he : ∀ g : N, ρ g y = ((χ g : kˣ) : k) • y) (g : N)
    (hg : (g : G) ∈ Sab d ρ (({y} : Finset X) : Set X)) : χ g = 1 := by
  have h1 : ρ g y = y := ((mem_levelStabilizer_iff d ρ _ _).mp hg).2 y (by simp)
  rw [he g, Algebra.smul_def] at h1
  have h2 : algebraMap k X ((χ g : kˣ) : k) = algebraMap k X 1 := by
    rw [map_one]
    exact mul_right_cancel₀ hy (by rw [one_mul]; exact h1)
  exact Units.ext ((algebraMap k X).injective h2)

end PadicSections.G.Mv

namespace PadicSections.G.Mv

theorem largeOrderCharacters_of_classesInjOn (hcv : LargeOrderClassesInjOn) (hLv0 : TowerLevelProperty) : LargeOrderCharacters := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU hU'
  have hFF : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have := (hOK.2.1.2 ∅).1
    rwa [Finset.coe_empty] at this
  obtain ⟨i₀, hi⟩ := hcv p l K k hlp hfg Ω hU hU' _ hFF hOK.2.2.2.1 hOK.2.2.2.2
  refine ⟨i₀, fun i hi' => ?_⟩
  obtain ⟨x, hxo, hxI⟩ := hi i hi'
  have hLv : 𝒯.IsTowerPairLevel (Sab 𝒯.d 𝒯.ρ' ∅) := ⟨∅, by rw [Finset.coe_empty]⟩
  obtain ⟨-, -, -, h4, h5⟩ := hLv0 p l K k hlp hfg 𝒯 hOK _ hLv
  have hxp : x ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))) l :=
    AddCommGroup.mem_primaryComponent.2 ⟨2 * i, by rw [← hxo]; exact addOrderOf_nsmul_eq_zero x⟩
  obtain ⟨χ, hχ, -⟩ := h4 x hxp
  obtain ⟨n, y, f, D₀, hyf, hf0, -, -, he⟩ := id hχ
  have hy : y ≠ 0 := by
    rintro rfl
    apply hf0
    have : ((f : 𝒯.T') ) = 0 := by
      rw [← hyf, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)]
    exact_mod_cast this
  have htriv := character_eq_one_of_mem_stabilizer (K := K) (k := k) 𝒯.d 𝒯.ρ' _ χ y hy he
  have hKu0 : IsKummerClass₂ (k := k) l 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) 1 0 := by
    have := KummerClassPrimary.isKummerClass_zsmul l 𝒯.ρ' _ χ x hχ 0
    simpa using this
  have hKa : ∀ a : ℕ, IsKummerClass₂ l 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) (χ ^ a) (a • x) := fun a => by
    have := KummerClassPrimary.isKummerClass_zsmul l 𝒯.ρ' _ χ x hχ (a : ℤ)
    simpa [zpow_natCast, natCast_zsmul] using this
  have hlvl : ∀ a : ℕ, ∃ N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N₁ ∧
      ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N₁ → (χ ^ a) g = 1 := fun a =>
    ⟨Sab 𝒯.d 𝒯.ρ' (({y} : Finset 𝒯.T') : Set 𝒯.T'), ⟨{y}, rfl⟩, fun g hg => by
      rw [MonoidHom.pow_apply, htriv g hg, one_pow]⟩
  refine ⟨χ, {y}, ?_, ?_, htriv⟩
  · rw [← hxo]
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      have h0 := hKa (addOrderOf x)
      rw [addOrderOf_nsmul_eq_zero] at h0
      exact (h4 0 (AddSubgroup.zero_mem _)).unique h0 hKu0
    · apply addOrderOf_dvd_of_nsmul_eq_zero
      have h0 := hKa (orderOf χ)
      rw [pow_orderOf_eq_one] at h0
      exact (h5 1 ⟨_, hLv, fun _ _ => rfl⟩).1.unique h0 hKu0
  · intro a M Δ D hla hM hK
    apply hxI a M Δ D hla hM
    exact (h5 (χ ^ a) (hlvl a)).1.unique hK (hKa a)

end PadicSections.G.Mv
