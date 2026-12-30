import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.StabiliserCyclicKummer
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.LeastExponentKummer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem galoisLayer_decompositionGroup_over_openLayer (hB : twBase k L A l) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (N : Subgroup (towerGaloisGroup₂ k L A l S)) [N.Normal]
    (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) (hNH : N ≤ H) (W : towerPlace k L A l S)
    (si : towerGaloisGroup₂ k L A l S) (hsiW : si ∈ twStab W) (γ : ℕ)
    (hiffN : ∀ j : ℕ, si ^ j ∈ N ↔ l ^ γ ∣ j)
    (hdec : haveI : IsGalois L (IntermediateField.fixedField N) := isGalois_fixedField_of_isOpen_tower N hN
      ∀ τ ∈ valuationDecompositionGroup (F' := L) (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W),
        ∃ j : ℕ, τ = AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) (si ^ j)) :
    letI := layerConstantAlgebra H
    ∀ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
    ∀ tV : towerLayerField H, IsUnif V tV →
    ∃ r : ℕ, sInf {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} * r = l ^ γ ∧
      ∃ π' : IntermediateField.fixedField N, π' ≠ 0 ∧
        (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation π' < 1 ∧
        (∀ y : IntermediateField.fixedField N, y ≠ 0 → ∃ j : ℤ,
          (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation y =
            (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation π' ^ j) ∧
        (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation
            (IntermediateField.inclusion (IntermediateField.fixedField_antitone hNH) tV) =
          (intermediateFieldPlaceBelow (IntermediateField.fixedField N) W).valuation π' ^ r := by
  classical
  letI := layerConstantAlgebra H
  intro V hVW tV htV
  set M := IntermediateField.fixedField N with hMdef
  have hle : IntermediateField.fixedField H ≤ M := IntermediateField.fixedField_antitone hNH
  have hl : l.Prime := hB.2.2.2.2.1
  haveI : IsAlgClosed k := hB.1
  haveI : IsGalois L M := isGalois_fixedField_of_isOpen_tower N hN
  haveI : FiniteDimensional L M := finiteDimensional_openLayer N hN
  letI : Algebra (towerLayerField H) M := (IntermediateField.inclusion hle).toAlgebra
  haveI : IsScalarTower L (towerLayerField H) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra k M := RingHom.toAlgebra ((algebraMap L M).comp (algebraMap k L))
  haveI : IsScalarTower k (towerLayerField H) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module (towerLayerField H) M := Algebra.toModule
  haveI : FiniteDimensional (towerLayerField H) M := FiniteDimensional.right L (towerLayerField H) M
  haveI : IsGalois (towerLayerField H) M := IsGalois.tower_top_of_isGalois L (towerLayerField H) M
  have hLH : IsFunField k (towerLayerField H) := isFunField_openLayer hB.1 hB.2.1 H hH
  set Wm := intermediateFieldPlaceBelow M W with hWm
  have hV' : Wm.comap (algebraMap (towerLayerField H) M) = V.1 := by
    rw [← hVW]; ext a; simp only [ValuationSubring.mem_comap]; rfl
  have hWtop : Wm ≠ ⊤ := by
    intro h
    have ht0 : V.1.valuation tV ≠ 0 := Voc_unif_ne_zero V htV
    have hmem : algebraMap (towerLayerField H) M tV⁻¹ ∈ Wm := by rw [h]; exact ValuationSubring.mem_top _
    have h2 : tV⁻¹ ∈ V.1 := by rw [← hV']; exact hmem
    rw [← V.1.valuation_le_one_iff, map_inv₀] at h2
    exact absurd htV.1 (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 ht0)).1 h2))
  have hk : ∀ c : k, algebraMap k M c ∈ Wm := fun c => const_mem_comap_towerPlace_layer M W c
  obtain ⟨π', hπ'0, hπ'1, hgen', hpt', -⟩ := exists_uniformizer_pow_card_decomposition hLH Wm hWtop hk V hV' htV
  set e0 := sInf {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} with hyp386
  have hγN : si ^ (l ^ γ) ∈ N := (hiffN _).2 dvd_rfl
  have hγ1 : 1 ≤ l ^ γ := Nat.one_le_pow _ _ hl.pos
  have hiffH := pow_mem_iff_leastExponent_dvd H si (l ^ γ) hγ1 (hNH hγN)
  have he0pos : 1 ≤ e0 := one_le_leastExponent_mem_subgroup H si (l ^ γ) hγ1 (hNH hγN)
  obtain ⟨r, hr⟩ := (hiffH _).1 (hNH hγN)
  have he0H : si ^ e0 ∈ H := (hiffH e0).2 dvd_rfl
  set σ := AlgEquiv.restrictNormalHom M (si ^ e0) with hσ
  have hσfix : ∀ a : towerLayerField H, σ (algebraMap (towerLayerField H) M a) = algebraMap (towerLayerField H) M a := by
    intro a
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes (si ^ e0) M (algebraMap (towerLayerField H) M a)
    exact h1.trans ((IntermediateField.mem_fixedField_iff _ _).1 a.2 _ he0H)
  let s' : M ≃ₐ[towerLayerField H] M := { σ with commutes' := hσfix }
  let ρ : (M ≃ₐ[towerLayerField H] M) →* (M ≃ₐ[L] M) :=
    { toFun := AlgEquiv.restrictScalars L
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  have hρinj : Function.Injective ρ := AlgEquiv.restrictScalars_injective L
  have hρs' : ρ s' = σ := AlgEquiv.ext fun _ => rfl
  set D' := valuationDecompositionGroup (F' := towerLayerField H) Wm with hD'
  have hs'D : s' ∈ D' := fun a => restrictNormalHom_mem_comap_towerPlace_iff M W (si ^ e0) ((twStab W).pow_mem hsiW e0) a
  have hfixN : ∀ g : towerGaloisGroup₂ k L A l S, AlgEquiv.restrictNormalHom M g = 1 ↔ g ∈ N := fun g =>
    (tower_restrictNormalHom_eq_one_iff M g).trans (mem_iff_fix_fixedField_of_isOpen_tower N hN g).symm
  have hmap : D'.map ρ = Subgroup.zpowers σ := by
    ext g
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨j, hj⟩ := hdec (ρ τ) hτ
      have hjH : si ^ j ∈ H := by
        apply (mem_iff_fix_fixedField_of_isOpen_tower H hH (si ^ j)).2
        intro y hy
        have h1 : (ρ τ) (algebraMap (towerLayerField H) M ⟨y, hy⟩) = algebraMap (towerLayerField H) M ⟨y, hy⟩ :=
          τ.commutes _
        rw [hj] at h1
        have h2 := AlgEquiv.restrictNormal_commutes (si ^ j) M (algebraMap (towerLayerField H) M ⟨y, hy⟩)
        have h3 := congrArg (algebraMap M (twT k L A l S)) h1
        exact h2.symm.trans h3
      obtain ⟨q, rfl⟩ := (hiffH j).1 hjH
      refine Subgroup.mem_zpowers_iff.2 ⟨(q : ℤ), ?_⟩
      rw [zpow_natCast, hj, pow_mul, map_pow]
    · intro hg
      obtain ⟨q, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      exact ⟨s' ^ q, D'.zpow_mem hs'D q, by rw [map_zpow, hρs']⟩
  have hpowσ : ∀ n : ℕ, σ ^ n = 1 ↔ r ∣ n := by
    intro n
    rw [hσ, ← map_pow, ← pow_mul, hfixN, hiffN, hr]
    exact Nat.mul_dvd_mul_iff_left (by omega)
  have hordσ : orderOf σ = r := Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.2 ((hpowσ r).2 dvd_rfl)) ((hpowσ _).1 (pow_orderOf_eq_one σ))
  have hcard : Nat.card D' = r := by
    rw [← Subgroup.card_map_of_injective hρinj, hmap, Nat.card_zpowers, hordσ]
  refine ⟨r, hr.symm, π', hπ'0, hπ'1, hgen', ?_⟩
  rw [← hcard]
  exact hpt'

end G
end PadicSections

end
