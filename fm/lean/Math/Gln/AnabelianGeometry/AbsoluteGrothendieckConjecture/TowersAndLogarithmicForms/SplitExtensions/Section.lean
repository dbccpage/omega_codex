import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.NormalizingElements

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* G1) [CompactSpace pr.ker]
  {n : ℕ} {α β : Fin 0 → pr.ker} (x : Fin n → pr.ker) (l : pr.ker → ℤ_[p]) (c c2 : Fin n)

theorem normalizingSectionSet_injOn (hp : p ≠ 2) (hP : ProP p pr.ker) (hM : MarkSys p α β x) (hl : IsHom p ⊤ l)
    (hlc : l (x c) = 1) (hlc2 : l (x c2) = 0) {t t' : E} (ht : t ∈ normalizingSectionSet pr x l c c2)
    (ht' : t' ∈ normalizingSectionSet pr x l c c2) (he : pr t = pr t') : t = t' := by
  obtain ⟨htN, ⟨r, γ2⟩, ⟨hr, hγ2⟩, rfl⟩ := ht
  obtain ⟨htN', ⟨r', γ2'⟩, ⟨hr', hγ2'⟩, rfl⟩ := ht'
  simp only at htN htN' he hr hr' hγ2 hγ2' ⊢
  have hk : pr (((r' : E) * γ2') * ((r : E) * γ2)⁻¹) = 1 := by
    rw [map_mul, map_inv, ← he, mul_inv_cancel]
  have hi : pr (γ2' * γ2⁻¹) = 1 := by
    have h1 : pr (r : E) = 1 := r.2
    have h2 : pr (r' : E) = 1 := r'.2
    simp only [map_mul, h1, h2, one_mul] at he
    rw [map_mul, map_inv, ← he, mul_inv_cancel]
  have hd := mul_inv_mem_procyclic_of_cuspNormalizerSet pr x hp hP hM c htN htN' hk
  have hiC := mul_inv_mem_procyclic_of_cuspNormalizerSet pr x hp hP hM c2 hγ2 hγ2' hi
  have hl0 : l ⟨γ2' * γ2⁻¹, hi⟩ = 0 := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_ker p hl hlc2 hiC
  have heq : (⟨((r' : E) * γ2') * ((r : E) * γ2)⁻¹, hk⟩ : pr.ker) = r' * ⟨γ2' * γ2⁻¹, hi⟩ * r⁻¹ := by
    apply Subtype.ext; push_cast; group
  have hld : l ⟨((r' : E) * γ2') * ((r : E) * γ2)⁻¹, hk⟩ = 0 := by
    rw [heq, hl.2 _ trivial _ trivial, hl.2 _ trivial _ trivial, hl0, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hl trivial, hr, hr']
    ring
  have h1 := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_inj p hP hl (c := x c) (by rw [hlc]; exact one_ne_zero) hd hld
  have h2 := congrArg Subtype.val h1
  simp only [OneMemClass.coe_one] at h2
  exact (mul_inv_eq_one.1 h2).symm

theorem mul_mem_normalizingSectionSet (hM : MarkSys p α β x)
    (hmk : ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* pr.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ γ : E, ∃ t : pr.ker, γ * x c * γ⁻¹ =
        ((t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : pr.ker) : E))
    (hl : IsHom p ⊤ l) {t u : E} (ht : t ∈ normalizingSectionSet pr x l c c2) (hu : u ∈ normalizingSectionSet pr x l c c2) :
    t * u ∈ normalizingSectionSet pr x l c c2 := by
  refine ⟨mul_mem_Nc pr x c ht.1 hu.1, ?_⟩
  obtain ⟨-, ⟨r, γ2⟩, ⟨hr, hγ2⟩, h1⟩ := ht
  obtain ⟨-, ⟨r2, δ2⟩, ⟨hr2, hδ2⟩, h2⟩ := hu
  simp only at h1 h2 hr hr2 hγ2 hδ2
  refine ⟨⟨r * conjOnKernel₃ pr γ2 r2, γ2 * δ2⟩, ⟨?_, mul_mem_Nc pr x c2 hγ2 hδ2⟩, ?_⟩
  · show l (r * conjOnKernel₃ pr γ2 r2) = 0
    rw [hl.2 _ trivial _ trivial, isHom_kerConj_eq_cyclotomicChar_mul pr hM hmk hl, hr, hr2]
    ring
  · simp only
    rw [← h1, ← h2]
    push_cast
    rw [coe_kerConj]
    group

theorem one_mem_normalizingSectionSet (hl : IsHom p ⊤ l) : (1 : E) ∈ normalizingSectionSet pr x l c c2 := by
  refine ⟨⟨x c, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _, by group⟩, ⟨1, 1⟩, ⟨?_, ⟨x c2, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _, by group⟩⟩, ?_⟩
  · exact AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hl
  · simp

theorem normalizingSectionSet_surjOn (hsurj : Function.Surjective pr)
    (hmk : ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* pr.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ γ : E, ∃ t : pr.ker, γ * x c * γ⁻¹ =
        ((t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : pr.ker) : E))
    (hl : IsHom p ⊤ l) (hlc : l (x c) = 1) (σ : G1) : ∃ t ∈ normalizingSectionSet pr x l c c2, pr t = σ := by
  obtain ⟨γ0, rfl⟩ := hsurj σ
  obtain ⟨γ1, hγ1, k1, rfl⟩ := exists_mem_cuspNormalizerSet_eq_mul pr x hmk c γ0
  obtain ⟨γ2, hγ2, k2, rfl⟩ := exists_mem_cuspNormalizerSet_eq_mul pr x hmk c2 γ0
  obtain ⟨e, he, he1, -⟩ := hmk c
  set a := l (k1 * k2⁻¹) with ha
  have hea : e (Multiplicative.ofAdd (-a)) ∈ Cyc (x c) := by
    rw [← he1]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p e he _
  refine ⟨(e (Multiplicative.ofAdd (-a)) : E) * ((k1 : E) * γ0), ⟨?_, ⟨e (Multiplicative.ofAdd (-a)) * (k1 * k2⁻¹),
    (k2 : E) * γ0⟩, ⟨?_, hγ2⟩, ?_⟩, ?_⟩
  · obtain ⟨z, hz, hzd⟩ := hγ1
    refine ⟨z, hz, ?_⟩
    have hc := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_comm hea hz
    have : (e (Multiplicative.ofAdd (-a)) : E) * ((k1 : E) * γ0) * (x c : E) *
        ((e (Multiplicative.ofAdd (-a)) : E) * ((k1 : E) * γ0))⁻¹ =
        (e (Multiplicative.ofAdd (-a)) : E) * (((k1 : E) * γ0) * (x c : E) * ((k1 : E) * γ0)⁻¹) *
          (e (Multiplicative.ofAdd (-a)) : E)⁻¹ := by group
    rw [this, hzd]
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [hc']
    group
  · show l (e (Multiplicative.ofAdd (-a)) * (k1 * k2⁻¹)) = 0
    rw [hl.2 _ trivial _ trivial, isHom_kernel_apply_padicHom pr hl e he, he1, hlc, ← ha]
    ring
  · simp only
    push_cast
    group
  · have h1 : pr (e (Multiplicative.ofAdd (-a)) : E) = 1 := (e _).2
    have h2 : pr (k1 : E) = 1 := k1.2
    rw [map_mul, map_mul, h1, h2, one_mul, one_mul]

end
end
end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
