import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LevelSubgroup

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sh_of_zero {h n : ℕ} : groupRingOf p (0 : levelQuotientGroup₂ p h n) = 1 := rfl

theorem sh_of_add {h n : ℕ} (a b : levelQuotientGroup₂ p h n) : groupRingOf p (a + b) = groupRingOf p a * groupRingOf p b := by
  simp [groupRingOf, AddMonoidAlgebra.single_mul_single]

theorem sh_coeff_of_mul {h n : ℕ} (a : levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) (t : levelQuotientGroup₂ p h n) :
    (groupRingOf p a * r).coeff t = r.coeff (-a + t) := by
  simp [groupRingOf, AddMonoidAlgebra.coeff_single_mul_apply]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]
variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}

theorem levelCrossedHom_apply_one {n : ℕ} {c : F → levelGroupRing p h n} (hπ : ∀ i, IsHom p V (π i))
    (hcr : isContinuousCrossedHom p V π n c) : c 1 = 0 := by
  have := hcr.2 1 V.one_mem 1 V.one_mem
  rw [mul_one, lev_bar_one p hπ, sh_of_zero, one_mul] at this
  linear_combination -this

theorem levelCrossedHom_mul_of_mem_NN (hc : isAbelianizationCoords p V h π) {n : ℕ} {c : F → levelGroupRing p h n}
    (hcr : isContinuousCrossedHom p V π n c) (x : F) (hx : x ∈ NN p n V) (y : F) (hy : y ∈ V) :
    c (x * y) = c x + c y := by
  rw [hcr.2 x hx.1 y hy, ((lev_mem_NN p hc n x).1 hx).2, sh_of_zero, one_mul]

theorem levelCrossedHom_conj (hc : isAbelianizationCoords p V h π) {n : ℕ} {c : F → levelGroupRing p h n}
    (hcr : isContinuousCrossedHom p V π n c) (g : F) (hg : g ∈ V) (y : F) (hy : y ∈ NN p n V) :
    c (g * y * g⁻¹) = groupRingOf p (levelClass₂ p π n g) * c y := by
  have hyV : y ∈ V := hy.1
  have hyb : levelClass₂ p π n y = 0 := ((lev_mem_NN p hc n y).1 hy).2
  have h1 := hcr.2 (g * y) (V.mul_mem hg hyV) g⁻¹ (V.inv_mem hg)
  have h2 := hcr.2 g hg y hyV
  have h3 := hcr.2 g hg g⁻¹ (V.inv_mem hg)
  rw [mul_inv_cancel, levelCrossedHom_apply_one p hc.1 hcr] at h3
  rw [h1, h2, lev_bar_mul p hc.1 n g hg y hyV, hyb, add_zero]
  linear_combination -h3

theorem sh_conj_mem (hc : isAbelianizationCoords p V h π) {n : ℕ} (g : F) (hg : g ∈ V) (y : F)
    (hy : y ∈ NN p n V) : g * y * g⁻¹ ∈ NN p n V := by
  have hyb : levelClass₂ p π n y = 0 := ((lev_mem_NN p hc n y).1 hy).2
  rw [lev_mem_NN p hc]
  refine ⟨V.mul_mem (V.mul_mem hg hy.1) (V.inv_mem hg), ?_⟩
  rw [lev_bar_mul p hc.1 n _ (V.mul_mem hg hy.1) _ (V.inv_mem hg),
    lev_bar_mul p hc.1 n _ hg _ hy.1, lev_bar_inv p hc.1 n _ hg, hyb]
  abel

theorem coe_NS_eq_NN (hc : isAbelianizationCoords p V h π) (n : ℕ) :
    (LevelKernelClosure p n V : Set F) = NN p n V := by
  ext x
  exact mem_NS_iff_mem_NN p hc n x

def levelClassSection (hc : isAbelianizationCoords p V h π) (n : ℕ) (q : levelQuotientGroup₂ p h n) : F :=
  if q = 0 then 1 else Classical.choose (lev_bar_surj p hc n q)

theorem sh_tau_mem (hc : isAbelianizationCoords p V h π) (n : ℕ) (q : levelQuotientGroup₂ p h n) :
    levelClassSection p hc n q ∈ V := by
  unfold levelClassSection
  split_ifs
  · exact V.one_mem
  · exact (Classical.choose_spec (lev_bar_surj p hc n q)).1

theorem sh_tau_bar (hc : isAbelianizationCoords p V h π) (n : ℕ) (q : levelQuotientGroup₂ p h n) :
    levelClass₂ p π n (levelClassSection p hc n q) = q := by
  unfold levelClassSection
  split_ifs with hq
  · rw [hq, lev_bar_one p hc.1]
  · exact (Classical.choose_spec (lev_bar_surj p hc n q)).2

theorem sh_tau_zero (hc : isAbelianizationCoords p V h π) (n : ℕ) : levelClassSection p hc n 0 = 1 := by
  simp [levelClassSection]

def sectionCocycleElement (hc : isAbelianizationCoords p V h π) (n : ℕ) (t : levelQuotientGroup₂ p h n) (x : F) : F :=
  (levelClassSection p hc n t)⁻¹ * x * levelClassSection p hc n (t - levelClass₂ p π n x)

theorem el_mem_NN (hc : isAbelianizationCoords p V h π) (n : ℕ) (t : levelQuotientGroup₂ p h n) (x : F) (hx : x ∈ V) :
    sectionCocycleElement p hc n t x ∈ NN p n V := by
  have h1 := sh_tau_mem p hc n t
  have h2 := sh_tau_mem p hc n (t - levelClass₂ p π n x)
  rw [lev_mem_NN p hc]
  refine ⟨V.mul_mem (V.mul_mem (V.inv_mem h1) hx) h2, ?_⟩
  unfold sectionCocycleElement
  rw [lev_bar_mul p hc.1 n _ (V.mul_mem (V.inv_mem h1) hx) _ h2,
    lev_bar_mul p hc.1 n _ (V.inv_mem h1) _ hx, lev_bar_inv p hc.1 n _ h1,
    sh_tau_bar, sh_tau_bar]
  abel

def inducedCrossedHom (hc : isAbelianizationCoords p V h π) (n : ℕ) (lam : F → ℤ_[p]) (x : F) : levelGroupRing p h n :=
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun t => lam (sectionCocycleElement p hc n t x))

theorem sh_lift_coeff (hc : isAbelianizationCoords p V h π) (n : ℕ) (lam : F → ℤ_[p]) (x : F)
    (t : levelQuotientGroup₂ p h n) : (inducedCrossedHom p hc n lam x).coeff t = lam (sectionCocycleElement p hc n t x) := by
  simp [inducedCrossedHom]

theorem levelCrossedHom_lift [IsTopologicalGroup F] (hV : IsOpen (V : Set F)) (hc : isAbelianizationCoords p V h π)
    (n : ℕ) (lam : F → ℤ_[p]) (hlam : IsHom p (LevelKernelClosure p n V) lam) :
    isContinuousCrossedHom p V π n (inducedCrossedHom p hc n lam) := by
  have hNS := coe_NS_eq_NN p hc n
  have hopen : IsOpen (NN p n V) := lev_isOpen p hV hc n
  have hlc : ContinuousOn lam (NN p n V) := hNS ▸ hlam.1
  have hadd : ∀ x ∈ NN p n V, ∀ y ∈ NN p n V, lam (x * y) = lam x + lam y := by
    intro x hx y hy
    exact hlam.2 x ((mem_NS_iff_mem_NN p hc n x).2 hx) y ((mem_NS_iff_mem_NN p hc n y).2 hy)
  refine ⟨fun t => ?_, fun x hx y hy => ?_⟩
  · intro x0 hx0
    refine ContinuousAt.continuousWithinAt ?_
    simp only [sh_lift_coeff]
    have hO : IsOpen {x : F | x0⁻¹ * x ∈ NN p n V} :=
      hopen.preimage (continuous_const.mul continuous_id)
    have hx0O : x0 ∈ {x : F | x0⁻¹ * x ∈ NN p n V} := by
      simp only [Set.mem_setOf_eq, inv_mul_cancel]
      exact (levelKernelSubgroup p hc n).one_mem
    have hev : (fun x => lam ((levelClassSection p hc n t)⁻¹ * x *
        levelClassSection p hc n (t - levelClass₂ p π n x0))) =ᶠ[nhds x0]
        fun x => lam (sectionCocycleElement p hc n t x) := by
      filter_upwards [hO.mem_nhds hx0O] with x hx
      have hxV : x ∈ V := by
        have := V.mul_mem hx0 hx.1
        rwa [mul_inv_cancel_left] at this
      have hb : levelClass₂ p π n x = levelClass₂ p π n x0 := by
        have h1 := lev_bar_mul p hc.1 n x0 hx0 (x0⁻¹ * x) hx.1
        rw [mul_inv_cancel_left, ((lev_mem_NN p hc n _).1 hx).2, add_zero] at h1
        exact h1
      simp only [sectionCocycleElement, hb]
    have hin : Continuous (fun x : F => (levelClassSection p hc n t)⁻¹ * x *
        levelClassSection p hc n (t - levelClass₂ p π n x0)) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hm : (levelClassSection p hc n t)⁻¹ * x0 * levelClassSection p hc n (t - levelClass₂ p π n x0) ∈
        NN p n V := el_mem_NN p hc n t x0 hx0
    have hg : ContinuousAt (fun x => lam ((levelClassSection p hc n t)⁻¹ * x *
        levelClassSection p hc n (t - levelClass₂ p π n x0))) x0 :=
      ContinuousAt.comp (g := lam) (f := fun x : F => (levelClassSection p hc n t)⁻¹ * x *
        levelClassSection p hc n (t - levelClass₂ p π n x0)) (hlc.continuousAt (hopen.mem_nhds hm))
        hin.continuousAt
    exact hg.congr hev
  · ext t
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, sh_coeff_of_mul, sh_lift_coeff,
      sh_lift_coeff, sh_lift_coeff]
    have hs : t - levelClass₂ p π n x = -levelClass₂ p π n x + t := by abel
    rw [← hadd _ (el_mem_NN p hc n t x hx) _ (el_mem_NN p hc n _ y hy)]
    congr 1
    unfold sectionCocycleElement
    rw [hs, lev_bar_mul p hc.1 n x hx y hy]
    have hs2 : t - (levelClass₂ p π n x + levelClass₂ p π n y) = -levelClass₂ p π n x + t - levelClass₂ p π n y := by
      abel
    rw [hs2]
    group

theorem sh_isHom (hc : isAbelianizationCoords p V h π) (n : ℕ) (c : F → levelGroupRing p h n)
    (hcr : isContinuousCrossedHom p V π n c) : IsHom p (LevelKernelClosure p n V) (crossedHomZeroCoeff p c) := by
  refine ⟨(hcr.1 0).mono ?_, fun x hx y hy => ?_⟩
  · intro x hx
    exact ((mem_NS_iff_mem_NN p hc n x).1 hx).1
  · rw [mem_NS_iff_mem_NN p hc] at hx hy
    simp only [crossedHomZeroCoeff]
    rw [levelCrossedHom_mul_of_mem_NN p hc hcr x hx y hy.1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem exists_crossedHom_zeroCoeff_eq [IsTopologicalGroup F] (hV : IsOpen (V : Set F)) (hc : isAbelianizationCoords p V h π)
    (n : ℕ) (lam : F → ℤ_[p]) (hlam : IsHom p (LevelKernelClosure p n V) lam) :
    ∃ c, isContinuousCrossedHom p V π n c ∧ ∀ y ∈ NN p n V, crossedHomZeroCoeff p c y = lam y := by
  refine ⟨inducedCrossedHom p hc n lam, levelCrossedHom_lift p hV hc n lam hlam, fun y hy => ?_⟩
  simp only [crossedHomZeroCoeff, sh_lift_coeff, sectionCocycleElement, ((lev_mem_NN p hc n y).1 hy).2, sub_zero,
    sh_tau_zero, inv_one, one_mul, mul_one]

theorem crossedHom_eq_zero_of_zeroCoeff_eq_zero (hc : isAbelianizationCoords p V h π) (n : ℕ) (c : F → levelGroupRing p h n)
    (hcr : isContinuousCrossedHom p V π n c) (h0 : ∀ y ∈ NN p n V, crossedHomZeroCoeff p c y = 0) :
    ∀ y ∈ NN p n V, c y = 0 := by
  intro y hy
  ext t
  obtain ⟨g, hg, hgb⟩ := lev_bar_surj p hc n (-t)
  have := h0 _ (sh_conj_mem p hc g hg y hy)
  simp only [crossedHomZeroCoeff] at this
  rw [levelCrossedHom_conj p hc hcr g hg y hy, sh_coeff_of_mul, hgb, neg_neg, add_zero] at this
  simpa using this

theorem crossedHomZeroCoeff_mul_eq_conj (hc : isAbelianizationCoords p V h π) (n : ℕ) (c : F → levelGroupRing p h n)
    (hcr : isContinuousCrossedHom p V π n c) (g : F) (hg : g ∈ V) (y : F) (hy : y ∈ NN p n V) :
    crossedHomZeroCoeff p (fun z => groupRingOf p (levelClass₂ p π n g) * c z) y = crossedHomZeroCoeff p c (g * y * g⁻¹) := by
  simp only [crossedHomZeroCoeff]
  rw [levelCrossedHom_conj p hc hcr g hg y hy]

end Group

theorem Sh_thm (_hL : levelSubgroupIsKernel p) : crossedHomsLevelHomsCorrespondence p := by
  intro F _ _ _ _ _ _ V h π hV hc n
  exact ⟨sh_isHom p hc n, exists_crossedHom_zeroCoeff_eq p hV hc n, crossedHom_eq_zero_of_zeroCoeff_eq_zero p hc n, crossedHomZeroCoeff_mul_eq_conj p hc n⟩

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
