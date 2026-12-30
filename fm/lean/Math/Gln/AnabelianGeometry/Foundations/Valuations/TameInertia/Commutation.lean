import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.TameInertiaReduction
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProcyclicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProPrimePart
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.SylowRestrictScalars
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserReduction

noncomputable section

namespace PadicSections
namespace G

open TameInertiaKummerExponent InertiaFixesRootsOfUnity ClosureOfAutomorphismPowers InertiaProPrimePart

private theorem inertAt_iff_isInertiaElement {C : Type} [Field C] {g : HE.GK C} {w : ValuationSubring (HE.Cl C)} :
    HE.InertAt g w ↔ IsInertiaElement (g : GaloisClosureAutGroup C (HE.Cl C)) w := by
  unfold IsInertiaElement HE.InertAt
  rw [fixesValuationSubring_iff]

private theorem mul_inv_mem_closure_zpowers {C : Type} [Field C] {σ x y : HE.GK C}
    (hx : x ∈ closure (Subgroup.zpowers σ : Set (HE.GK C)))
    (hy : y ∈ closure (Subgroup.zpowers σ : Set (HE.GK C))) :
    x * y⁻¹ ∈ closure (Subgroup.zpowers σ : Set (HE.GK C)) := by
  rw [← Subgroup.topologicalClosure_coe] at *
  exact (Subgroup.zpowers σ).topologicalClosure.mul_mem hx
    ((Subgroup.zpowers σ).topologicalClosure.inv_mem hy)

private theorem closure_zpowers_subset_closure_zpowers {C : Type} [Field C] {σ ta : HE.GK C}
    (h : σ ∈ closure (Subgroup.zpowers ta : Set (HE.GK C))) :
    closure (Subgroup.zpowers σ : Set (HE.GK C)) ⊆
      closure (Subgroup.zpowers ta : Set (HE.GK C)) := by
  rw [← Subgroup.topologicalClosure_coe] at h ⊢
  exact closure_zpowers_subset_of_isClosed _ (Subgroup.isClosed_topologicalClosure _) h

theorem exists_inertia_conj_commute_generator (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p]
    [Field K'] [Algebra F K'] (hK : B.IsFunField F K') (r r' : ℕ)
    (s : ValuationSubring (HE.Cl K')) (hs : s ≠ ⊤) (ta ta' : HE.GK K') (hr : r.Prime)
    (hr' : r'.Prime) (hrp : r ≠ p) (hrp' : r' ≠ p) (hta : HE.IsProLElement r ta) (hits : HE.InertAt ta s)
    (hsyl : ∀ x, HE.InertAt x s → HE.IsProLElement r x → ∃ g, HE.InertAt g s ∧
      g * x * g⁻¹ ∈ closure (Subgroup.zpowers ta : Set (HE.GK K')))
    (hta' : HE.IsProLElement r' ta') (hits' : HE.InertAt ta' s) :
    ∃ h, HE.InertAt h s ∧ Commute (h⁻¹ * ta' * h) ta := by
  have hS : IsFiniteFunctionFieldSetting p F K' (HE.Cl K') :=
    ⟨Fact.out, inferInstance, inferInstance, hK, inferInstance⟩
  have : Fact r.Prime := ⟨hr⟩
  have : Fact r'.Prime := ⟨hr'⟩
  have hp : p.Prime := Fact.out
  have hR : IsProPrimeElement r (ta : GaloisClosureAutGroup K' (HE.Cl K')) := (proL_iff_isProPrimeElement r ta).mp hta
  have hR' : IsProPrimeElement r' (ta' : GaloisClosureAutGroup K' (HE.Cl K')) := (proL_iff_isProPrimeElement r' ta').mp hta'
  have hI : IsInertiaElement (ta : GaloisClosureAutGroup K' (HE.Cl K')) s := inertAt_iff_isInertiaElement.mp hits
  have hI' : IsInertiaElement (ta' : GaloisClosureAutGroup K' (HE.Cl K')) s := inertAt_iff_isInertiaElement.mp hits'
  obtain ⟨τ, t, sN, ζ, hτI, hτR, hτK⟩ := tameKummerElementOfPrime_holds p F K' (HE.Cl K') r hr hS hrp s hs
  obtain ⟨ht0, -, hsN⟩ := id hτK
  have hpos : ∀ N, 0 < r ^ N := fun N => pow_pos hr.pos N
  have hfx : ∀ {x : GaloisClosureAutGroup K' (HE.Cl K')}, IsInertiaElement x s → ∀ N, x (ζ N) = ζ N :=
    fun hx N => fix_root hS hr hrp hx N (hsN N).2.1.pow_eq_one
  have hcj : ∀ {g x : GaloisClosureAutGroup K' (HE.Cl K')}, IsInertiaElement g s → IsInertiaElement x s → ∀ N (a : ℤ),
      x (sN N) = ζ N ^ a * sN N → (g * x * g⁻¹) (sN N) = ζ N ^ a * sN N :=
    fun hg hx N _ h => conj_act (hpos N) ht0 (hsN N).1 (hsN N).2.1 (hfx hg N) (hfx hx N) h
  obtain ⟨g0, hg0, hg0T⟩ := hsyl τ (inertAt_iff_isInertiaElement.mpr hτI) ((proL_iff_isProPrimeElement r τ).mpr hτR)
  have hg0' := inertAt_iff_isInertiaElement.mp hg0
  set σ : HE.GK K' := g0 * τ * g0⁻¹ with hσdef
  have hσI : IsInertiaElement (σ : GaloisClosureAutGroup K' (HE.Cl K')) s :=
    inert_mul (inert_mul hg0' hτI) (inert_inv hg0')
  have hσR : IsProPrimeElement r (σ : GaloisClosureAutGroup K' (HE.Cl K')) := isProPrimeElement_conj hτR g0
  have hσK : IsUniformizerKummerDatum K' (HE.Cl K') r s σ t sN ζ := kummer_conj hS hr hrp hg0' hτI hτK
  have hσT := closure_zpowers_subset_closure_zpowers hg0T
  have hB : ta ∈ closure (Subgroup.zpowers σ : Set (HE.GK K')) := by
    obtain ⟨w, hwI, -, b, hb⟩ :=
      proInertiaConjugacyOfFunctionField_holds p F K' (HE.Cl K') r hS hrp s hs σ t sN ζ hσI hσR hσK ta hI hR
    have hyC := mem_closure_zpowers_of_isPadicPow r σ (w * ta * w⁻¹) hσR b hb
    have heq : (w * ta * w⁻¹ : HE.GK K') = ta := by
      refine eq_of_isProPrimeElement_of_same_root_action hS hrp hs hσI hσR hσK (inert_mul (inert_mul hwI hI) (inert_inv hwI)) hI
        (isProPrimeElement_of_mem_closure_zpowers hR (mul_inv_mem_closure_zpowers (hσT hyC) (subset_closure (Subgroup.mem_zpowers ta)))) ?_
      intro N
      obtain ⟨a, ha⟩ := exp_of (hpos N) ht0 (hsN N).1 (hsN N).2.1 ta
      exact ⟨a, hcj hwI hI N a ha, ha⟩
    rw [← heq]; exact hyC
  have hxI : IsInertiaElement (ta' * σ * ta'⁻¹ : GaloisClosureAutGroup K' (HE.Cl K')) s :=
    inert_mul (inert_mul hI' hσI) (inert_inv hI')
  obtain ⟨w, hwI, hwP, b, hb⟩ := proInertiaConjugacyOfFunctionField_holds p F K' (HE.Cl K') r hS hrp s hs σ t sN ζ hσI hσR
    hσK (ta' * σ * ta'⁻¹) hxI (isProPrimeElement_conj hσR ta')
  have hyC := mem_closure_zpowers_of_isPadicPow r σ (w * (ta' * σ * ta'⁻¹) * w⁻¹) hσR b hb
  have hσs : ∀ N, σ (sN N) = ζ N ^ (1 : ℤ) * sN N := fun N => by
    rw [zpow_one]; exact (hσK.2.2 N).2.2
  have heqC : (w * (ta' * σ * ta'⁻¹) * w⁻¹ : HE.GK K') = σ := by
    refine eq_of_isProPrimeElement_of_same_root_action hS hrp hs hσI hσR hσK (inert_mul (inert_mul hwI hxI) (inert_inv hwI)) hσI
      (isProPrimeElement_of_mem_closure_zpowers hσR (mul_inv_mem_closure_zpowers hyC (subset_closure (Subgroup.mem_zpowers σ)))) ?_
    intro N
    exact ⟨1, hcj hwI hxI N 1 (hcj hI' hσI N 1 (hσs N)), hσs N⟩
  have huc : Commute (w * ta') σ := by
    have : w * ta' * σ * (w * ta')⁻¹ = σ := by
      calc w * ta' * σ * (w * ta')⁻¹ = w * (ta' * σ * ta'⁻¹) * w⁻¹ := by group
        _ = σ := heqC
    exact mul_inv_eq_iff_eq_mul.mp this
  have huI : IsInertiaElement (w * ta' : GaloisClosureAutGroup K' (HE.Cl K')) s := inert_mul hwI hI'
  have hu'I : IsInertiaElement (ProPartAut hr' (w * ta')) s := tau_inert hr' huI
  have hu'R : IsProPrimeElement r' (ProPartAut hr' (w * ta')) := isProPrimeElement_proPartAut₂ hr' _
  have hu'c : Commute (ProPartAut hr' (w * ta') : HE.GK K') σ := (tau_comm hr' huc.symm).symm
  obtain ⟨τ', t', sN', ζ', hτ'I, hτ'R, hτ'K⟩ := tameKummerElementOfPrime_holds p F K' (HE.Cl K') r' hr' hS hrp' s hs
  obtain ⟨ht0', -, hsN'⟩ := id hτ'K
  have hpos' : ∀ N, 0 < r' ^ N := fun N => pow_pos hr'.pos N
  have hfx' : ∀ {x : GaloisClosureAutGroup K' (HE.Cl K')}, IsInertiaElement x s → ∀ N, x (ζ' N) = ζ' N :=
    fun hx N => fix_root hS hr' hrp' hx N (hsN' N).2.1.pow_eq_one
  obtain ⟨w1, hw1I, -, b1, hb1⟩ :=
    proInertiaConjugacyOfFunctionField_holds p F K' (HE.Cl K') r' hS hrp' s hs τ' t' sN' ζ' hτ'I hτ'R hτ'K ta' hI' hR'
  obtain ⟨w2, hw2I, -, b2, hb2⟩ := proInertiaConjugacyOfFunctionField_holds p F K' (HE.Cl K') r' hS hrp' s hs τ' t' sN' ζ'
    hτ'I hτ'R hτ'K _ hu'I hu'R
  have h1C := mem_closure_zpowers_of_isPadicPow r' τ' (w1 * ta' * w1⁻¹) hτ'R b1 hb1
  have h2C := mem_closure_zpowers_of_isPadicPow r' τ' (w2 * ProPartAut hr' (w * ta') * w2⁻¹) hτ'R b2 hb2
  have heqD : (w1 * ta' * w1⁻¹ : HE.GK K') = w2 * ProPartAut hr' (w * ta') * w2⁻¹ := by
    refine eq_of_isProPrimeElement_of_same_root_action hS hrp' hs hτ'I hτ'R hτ'K (inert_mul (inert_mul hw1I hI') (inert_inv hw1I))
      (inert_mul (inert_mul hw2I hu'I) (inert_inv hw2I)) (isProPrimeElement_of_mem_closure_zpowers hτ'R (mul_inv_mem_closure_zpowers h1C h2C)) ?_
    intro N
    have hprim := (hsN' N).2.1
    obtain ⟨a, ha⟩ := exp_of (hpos' N) ht0' (hsN' N).1 hprim ta'
    obtain ⟨c, hc⟩ := exp_of (hpos' N) ht0' (hsN' N).1 hprim w
    have hw0 := wild_fix hp hr' hrp' hwP hprim (hfx' hwI N) hc
    have hu := act_mul (hfx' hwI N) hw0 ha (hprim.ne_zero (hpos' N).ne')
    rw [zero_add] at hu
    have hu' := tau_act hr' hprim (hfx' huI N) hu
    exact ⟨a, conj_act (hpos' N) ht0' (hsN' N).1 hprim (hfx' hw1I N) (hfx' hI' N) ha,
      conj_act (hpos' N) ht0' (hsN' N).1 hprim (hfx' hw2I N) (hfx' hu'I N) hu'⟩
  refine ⟨w1⁻¹ * w2, inertAt_iff_isInertiaElement.mpr (inert_mul (inert_inv hw1I) hw2I), ?_⟩
  have hconj : (w1⁻¹ * w2)⁻¹ * ta' * (w1⁻¹ * w2) = ProPartAut hr' (w * ta') := by
    calc (w1⁻¹ * w2)⁻¹ * ta' * (w1⁻¹ * w2) = w2⁻¹ * (w1 * ta' * w1⁻¹) * w2 := by group
      _ = w2⁻¹ * (w2 * ProPartAut hr' (w * ta') * w2⁻¹) * w2 := by rw [heqD]
      _ = ProPartAut hr' (w * ta') := by group
  rw [hconj]
  exact comm hu'c hB

theorem tame_inertia_conj_commute : TameInertiaProperty := by
  intro p _ F K' _ _ _ _ _ hK r r' s ta ta' hr hr' hrp hrp' hta hits hsyl hta' hits'
  by_cases hs : s = ⊤
  · subst hs
    have h1 : ta' = 1 := eq_one_of_inertAt_top hits'
    refine ⟨1, inertAt_iff_isInertiaElement.mpr (isInertiaElement_one _), ?_⟩
    rw [h1]
    simp only [inv_one, mul_one]
    exact subset_closure (Subgroup.mem_zpowers ta)
  · obtain ⟨h, hh, hc⟩ :=
      exists_inertia_conj_commute_generator p F K' hK r r' s hs ta ta' hr hr' hrp hrp' hta hits hsyl hta' hits'
    refine ⟨h, hh, ?_⟩
    rw [hc.eq, mul_inv_cancel_right]
    exact subset_closure (Subgroup.mem_zpowers ta)


theorem inertialPair_inertia_commute : InertiaNormalizerCommutes := by
  intro p _ F K' _ _ _ _ _ hK r s ta y hr hrp hta hits hy hmem
  by_cases hs : s = ⊤
  · subst hs
    rw [eq_one_of_inertAt_top hits]
    exact Commute.one_right y
  have hS : IsFiniteFunctionFieldSetting p F K' (HE.Cl K') :=
    ⟨Fact.out, inferInstance, inferInstance, hK, inferInstance⟩
  have : Fact r.Prime := ⟨hr⟩
  have hR : IsProPrimeElement r (ta : GaloisClosureAutGroup K' (HE.Cl K')) := (proL_iff_isProPrimeElement r ta).mp hta
  have hI : IsInertiaElement (ta : GaloisClosureAutGroup K' (HE.Cl K')) s := inertAt_iff_isInertiaElement.mp hits
  have hyI : IsInertiaElement (y : GaloisClosureAutGroup K' (HE.Cl K')) s := inertAt_iff_isInertiaElement.mp hy
  obtain ⟨τ, t, sN, ζ, hτI, hτR, hτK⟩ := tameKummerElementOfPrime_holds p F K' (HE.Cl K') r hr hS hrp s hs
  obtain ⟨ht0, -, hsN⟩ := id hτK
  have heq : (y * ta * y⁻¹ : HE.GK K') = ta := by
    refine eq_of_isProPrimeElement_of_same_root_action hS hrp hs hτI hτR hτK (inert_mul (inert_mul hyI hI) (inert_inv hyI)) hI
      (isProPrimeElement_of_mem_closure_zpowers hR (mul_inv_mem_closure_zpowers hmem (subset_closure (Subgroup.mem_zpowers ta)))) ?_
    intro N
    have hprim := (hsN N).2.1
    obtain ⟨a, ha⟩ := exp_of (pow_pos hr.pos N) ht0 (hsN N).1 hprim ta
    exact ⟨a, conj_act (pow_pos hr.pos N) ht0 (hsN N).1 hprim
      (fix_root hS hr hrp hyI N hprim.pow_eq_one) (fix_root hS hr hrp hI N hprim.pow_eq_one) ha,
      ha⟩
  exact mul_inv_eq_iff_eq_mul.mp heq

end G
end PadicSections
