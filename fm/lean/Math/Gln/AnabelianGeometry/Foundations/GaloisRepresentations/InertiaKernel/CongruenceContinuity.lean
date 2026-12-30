import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.InertiaKernel.CongruenceSubgroups

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open FunctionFieldLFunctionRoots

theorem congruenceSubgroupPowIndex_cont {l : ℕ} [Fact l.Prime] {K E : Type} [Field K] [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (hW : IsUnramifiedOneModCube l W)
    (s : HE.GK K →* (EllAdicAlgClosure l)ˣ) (hsc : Continuous (fun g => (s g : EllAdicAlgClosure l))) (i k : Fin 2) :
    Continuous fun g => normalizedRepMatrix j W s g i k := by
  have hj : Continuous j := IsModuleTopology.continuous_of_linearMap j.toLinearMap
  have hWc : Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i k := hW.1.1 i k
  simp only [normalizedRepMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
  exact (hsc.inv₀ fun g => (s g).ne_zero).mul (hj.comp hWc)

theorem congruenceSubgroupPowIndex_holds : CongruenceSubgroupPowIndex := by
  intro l _ K _ E _ _ _ _ _ j W hW s hsc hs2 hs1 L' c
  have hR2 : ∀ g, EntriesNormLePow l 2 (normalizedRepMatrix j W s g - 1) := fun g i k => by
    rw [Matrix.sub_apply]; exact dualInvariantsVanishOpen_close j W hW s hs1 g i k
  have hR0 : ∀ g, EntriesNormLePow l 0 (normalizedRepMatrix j W s g) := fun g => by
    have := entriesNormLePow_add (entriesNormLePow_mono (by omega : 0 ≤ 2) (hR2 g)) (entriesNormLePow_one (l := l))
    rwa [sub_add_cancel] at this
  have hW1 : normalizedRepMatrix j W s 1 = 1 := by
    ext i k; simp [normalizedRepMatrix, Matrix.one_apply]
  have hWinv : ∀ a, normalizedRepMatrix j W s a⁻¹ * normalizedRepMatrix j W s a = 1 := fun a => by
    rw [← dualInvariantsVanishOpen_W0mul, inv_mul_cancel, hW1]
  have hWinv' : ∀ a, normalizedRepMatrix j W s a * normalizedRepMatrix j W s a⁻¹ = 1 := fun a => by
    rw [← dualInvariantsVanishOpen_W0mul, mul_inv_cancel, hW1]
  let M : Subgroup (HE.GK K) :=
  { carrier := {h | EntriesNormLePow l (c + 2) (normalizedRepMatrix j W s h - 1)}
    one_mem' := by
      simp only [Set.mem_setOf_eq, hW1, sub_self]
      exact entriesNormLePow_zero _
    mul_mem' := by
      intro a b ha hb
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      rw [dualInvariantsVanishOpen_W0mul]
      have e : normalizedRepMatrix j W s a * normalizedRepMatrix j W s b - 1 =
          (normalizedRepMatrix j W s a - 1) * normalizedRepMatrix j W s b + (normalizedRepMatrix j W s b - 1) := by
        noncomm_ring
      rw [e]
      have := entriesNormLePow_mul ha (hR0 b)
      rw [add_zero] at this
      exact entriesNormLePow_add this hb
    inv_mem' := by
      intro a ha
      simp only [Set.mem_setOf_eq] at ha ⊢
      have e : normalizedRepMatrix j W s a⁻¹ - 1 =
          -(normalizedRepMatrix j W s a⁻¹ * (normalizedRepMatrix j W s a - 1)) := by
        rw [mul_sub, mul_one, hWinv]
        abel
      rw [e]
      have := entriesNormLePow_mul (hR0 a⁻¹) ha
      rw [zero_add] at this
      exact entriesNormLePow_neg this }
  have hMn : M.Normal := ⟨fun a ha g => by
    show EntriesNormLePow l (c + 2) (normalizedRepMatrix j W s (g * a * g⁻¹) - 1)
    have e : normalizedRepMatrix j W s (g * a * g⁻¹) - 1 = normalizedRepMatrix j W s g *
        (normalizedRepMatrix j W s a - 1) * normalizedRepMatrix j W s g⁻¹ := by
      rw [dualInvariantsVanishOpen_W0mul, dualInvariantsVanishOpen_W0mul, mul_sub, sub_mul, mul_one, hWinv']
    rw [e]
    have := entriesNormLePow_mul (entriesNormLePow_mul (hR0 g) ha) (hR0 g⁻¹)
    rwa [zero_add, add_zero] at this⟩
  have hMo : (M : Set (HE.GK K)) ∈ nhds (1 : HE.GK K) := by
    have h1 : ∀ i k, ∀ᶠ g in nhds (1 : HE.GK K),
        ‖(normalizedRepMatrix j W s g - 1) i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ (c + 2) := by
      intro i k
      have hcg : Continuous fun g : HE.GK K => (normalizedRepMatrix j W s g - 1) i k := by
        simp only [Matrix.sub_apply]
        exact (congruenceSubgroupPowIndex_cont j W hW s hsc i k).sub continuous_const
      have h0 := hcg.continuousAt (x := 1)
      have hv : (normalizedRepMatrix j W s 1 - 1) i k = 0 := by rw [hW1, sub_self]; rfl
      rw [ContinuousAt, hv] at h0
      have hball : Metric.closedBall (0 : EllAdicAlgClosure l) (‖(l : EllAdicAlgClosure l)‖ ^ (c + 2)) ∈ nhds (0 : EllAdicAlgClosure l) :=
        Metric.closedBall_mem_nhds _ (pow_pos (ellAdicAlgClosure_norm_prime_pos l) _)
      filter_upwards [h0 hball] with g hg
      simpa using hg
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h1 i)] with g hg
    exact hg
  obtain ⟨F0, hF0, hF0M⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).mp hMo
  have := hF0
  let b := Module.finBasis K F0
  let T : Set (HE.Cl K) := Set.range fun i => ((b i : F0) : HE.Cl K)
  have hTf : T.Finite := Set.finite_range _
  have hTM : ∀ h : HE.GK K, (∀ t ∈ T, h t = t) → h ∈ M := by
    intro h ht
    apply hF0M
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hx' : (⟨x, hx⟩ : F0) = ∑ i, (b.repr ⟨x, hx⟩ i) • b i := (b.sum_repr _).symm
    have hxs : x = ∑ i, (b.repr ⟨x, hx⟩ i) • ((b i : F0) : HE.Cl K) := by
      conv_lhs => rw [show x = ((⟨x, hx⟩ : F0) : HE.Cl K) from rfl, hx']
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
    rw [hxs, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ht _ ⟨i, rfl⟩]
  let ρ : (HE.Cl K ≃ₐ[L'] HE.Cl K) →* HE.GK K :=
    { toFun := fun g => AlgEquiv.restrictScalars K g
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  let N : Subgroup (HE.Cl K ≃ₐ[L'] HE.Cl K) := M.comap ρ
  haveI hNn : N.Normal := hMn.comap ρ
  have hT : ∀ g : HE.Cl K ≃ₐ[L'] HE.Cl K, (∀ t ∈ T, g t = t) → g ∈ N :=
    fun g hg => hTM (ρ g) hg
  obtain ⟨q, hq⟩ := ExpChar.exists K
  have : ExpChar L' q := expChar_of_injective_algebraMap (algebraMap K L').injective q
  have : ExpChar (HE.Cl K) q :=
    expChar_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective q
  have : Algebra.IsAlgebraic L' (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) L'
  let F := FixedFieldOpenNormal.SeparableFixedField₃ N
  haveI : FiniteDimensional L' F := FixedFieldOpenNormal.finiteDimensional_EN_of_finite q N T hTf hT
  haveI : Normal L' F := FixedFieldOpenNormal.normal_EN_of_normal_subgroup N
  have hfix : ∀ g : HE.Cl K ≃ₐ[L'] HE.Cl K, (∀ x ∈ F, g x = x) → g ∈ N :=
    FixedFieldOpenNormal.mem_of_fixes_EN q N T hTf hT
  let φ : (HE.Cl K ≃ₐ[L'] HE.Cl K) →* (F ≃ₐ[L'] F) := AlgEquiv.restrictNormalHom F
  have hφs : Function.Surjective φ := AlgEquiv.restrictNormalHom_surjective (HE.Cl K)
  have hφ : ∀ (g : HE.Cl K ≃ₐ[L'] HE.Cl K) (y : F), ((φ g y : F) : HE.Cl K) = g y :=
    fun g y => AlgEquiv.restrictNormal_commutes g F y
  have hk : φ.ker = N := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      apply hfix
      intro x hx
      have := hφ g ⟨x, hx⟩
      rw [h] at this
      exact this.symm
    · intro hg
      apply AlgEquiv.ext
      intro y
      apply Subtype.ext
      rw [hφ]
      exact (FixedFieldOpenNormal.mem_EN_iff_isSeparable_and_fixed.mp y.2).2 g hg
  let eQ : ((HE.Cl K ≃ₐ[L'] HE.Cl K) ⧸ N) ≃* (F ≃ₐ[L'] F) :=
    (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφs)
  have hQf : Finite ((HE.Cl K ≃ₐ[L'] HE.Cl K) ⧸ N) := Finite.of_equiv _ eQ.symm.toEquiv
  have hpg : IsPGroup l ((HE.Cl K ≃ₐ[L'] HE.Cl K) ⧸ N) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨c, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_comap]
    show EntriesNormLePow l (c + 2) (normalizedRepMatrix j W s (ρ (g ^ l ^ c)) - 1)
    rw [map_pow, dualInvariantsVanishOpen_W0pow]
    exact entriesNormLePow_pow_prime_pow_sub_one (hR0 _) (hR2 _) c
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hpg
  refine ⟨N, hNn, ⟨T, hTf, hT⟩, hQf, ⟨a, ha⟩, ?_, ?_⟩
  · intro g hg
    rw [Subgroup.mem_comap]
    show EntriesNormLePow l (c + 2) (normalizedRepMatrix j W s (AlgEquiv.restrictScalars K g) - 1)
    rw [hg, sub_self]
    exact entriesNormLePow_zero _
  · intro g hg i k
    exact (hg : EntriesNormLePow l (c + 2) (normalizedRepMatrix j W s (AlgEquiv.restrictScalars K g) - 1)) i k

end G
end PadicSections
