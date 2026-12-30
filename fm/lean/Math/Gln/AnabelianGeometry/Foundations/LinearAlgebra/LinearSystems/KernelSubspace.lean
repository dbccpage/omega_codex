import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField

open Classical

namespace PadicSections.G.LocalCurveModels.Q

def SolutionSubmodule {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {IA IN IN' IA' IC : Type} [Fintype IA]
    [Fintype IN] [Fintype IN'] [Fintype IA'] (Em : Set (IA → Rg)) (E' : Set (IN' → Rg))
    (μ : IA → IN' → IC → Rg) (μ' : IN → IA' → IC → Rg) (s : IN → L) : Submodule L (IA → L) where
  carrier := KernelTransporter φ Em E' μ μ' s
  zero_mem' := by
    refine ⟨fun e _ => by simp, fun s' _ => ⟨0, fun c => by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun e he => ?_, fun s' hs' => ?_⟩
    · have h1 := hx1 e he
      have h2 := hy1 e he
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
    · obtain ⟨x', hx'⟩ := hx2 s' hs'
      obtain ⟨y', hy'⟩ := hy2 s' hs'
      refine ⟨x' + y', fun c => ?_⟩
      have h1 := hx' c
      have h2 := hy' c
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, h1, h2]
  smul_mem' := by
    rintro a x ⟨hx1, hx2⟩
    refine ⟨fun e he => ?_, fun s' hs' => ?_⟩
    · have h1 := hx1 e he
      calc ∑ i, φ (e i) * (a • x) i = a * ∑ i, φ (e i) * x i := by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 0 := by rw [h1, mul_zero]
    · obtain ⟨x', hx'⟩ := hx2 s' hs'
      refine ⟨a • x', fun c => ?_⟩
      have h1 := hx' c
      calc ∑ i, ∑ j, φ (μ i j c) * (a • x) i * s' j = a * ∑ i, ∑ j, φ (μ i j c) * x i * s' j := by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
        _ = a * ∑ i, ∑ j, φ (μ' i j c) * s i * x' j := by rw [h1]
        _ = ∑ i, ∑ j, φ (μ' i j c) * s i * (a • x') j := by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem exists_pivot_basis_span_eq {K : Type} [Field K] {IA : Type} [Fintype IA] (W : Submodule K (IA → K)) :
    ∃ (p : ℕ) (v : Fin p → IA → K) (piv : Fin p → IA), (∀ i i', v i (piv i') = if i = i' then 1 else 0) ∧
      (Submodule.span K (Set.range v) : Set (IA → K)) = W := by
  let f : IA → Module.Dual K W := fun q => (LinearMap.proj q).comp W.subtype
  have hf : Submodule.span K (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨Φ, hΦ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set w := (Module.evalEquiv K W).symm Φ with hw
    have hΦ : Φ = Module.evalEquiv K W w := by rw [hw, LinearEquiv.apply_symm_apply]
    apply hΦ0
    have hw0 : w = 0 := by
      apply Subtype.ext
      funext q
      have h1 := hle (Submodule.subset_span ⟨q, rfl⟩)
      rw [LinearMap.mem_ker, hΦ] at h1
      simpa [f] using h1
    rw [hΦ, hw0, map_zero]
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent K (Set.range f)
  rw [hf] at hbspan
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  have : Finite b := Module.Finite.finite_basis B
  let _ : Fintype b := Fintype.ofFinite b
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let w : b → W := fun β => (Module.evalEquiv K W).symm (B.dualBasis β)
  have hwβ : ∀ β β' : b, (β' : Module.Dual K W) (w β) = if β' = β then 1 else 0 := by
    intro β β'
    have h1 : (β' : Module.Dual K W) (w β) = B.dualBasis β (B β') := by
      have h2 : B β' = (β' : Module.Dual K W) := by simp [B]
      rw [h2]
      show _ = (B.dualBasis β) ((β' : Module.Dual K W))
      have h3 : Module.evalEquiv K W (w β) = B.dualBasis β := LinearEquiv.apply_symm_apply _ _
      rw [← h3, Module.evalEquiv_apply, Module.Dual.eval_apply]
    rw [h1, Module.Basis.dualBasis_apply_self]
  choose piv0 hpiv0 using fun β : b => hbS β.2
  refine ⟨Fintype.card b, fun i => (w (e i) : IA → K), fun i => piv0 (e i), ?_, ?_⟩
  · intro i i'
    have h1 := hwβ (e i) (e i')
    rw [← hpiv0 (e i')] at h1
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply] at h1
    show (w (e i) : IA → K) (piv0 (e i')) = _
    rw [h1]
    simp only [e.injective.eq_iff]
    exact if_congr eq_comm rfl rfl
  · let BW : Module.Basis b K W := B.dualBasis.map (Module.evalEquiv K W).symm
    have hBW : ∀ β, BW β = w β := fun β => rfl
    have hspanW : Submodule.span K (Set.range w) = ⊤ := by
      rw [← BW.span_eq]
      exact congrArg (fun g => Submodule.span K (Set.range g)) (funext hBW).symm
    have h3 : Set.range (fun i => (w (e i) : IA → K)) = W.subtype '' Set.range w := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨w (e i), ⟨e i, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨β, rfl⟩, rfl⟩; exact ⟨e.symm β, by simp⟩
    rw [h3, Submodule.span_image, hspanW, Submodule.map_top, Submodule.range_subtype]

theorem SyP_4R_holds : PivotRowsSpanTransporter := by
  intro R1 _ _ IN IN' IA IA' IC _ _ _ _ E1' Em μ μ' s₁
  obtain ⟨p, v, piv, hpiv, hspan⟩ :=
    exists_pivot_basis_span_eq (SolutionSubmodule (algebraMap R1 (FractionRing R1)) Em E1' μ μ' (fun i => algebraMap R1 _ (s₁ i)))
  choose cn cd hcd hv using fun i q => IsFractionRing.div_surjective (A := R1) (v i q)
  refine ⟨p, cn, cd, piv, fun i q => nonZeroDivisors.ne_zero (hcd i q), ?_, ?_⟩
  · intro i i'
    rw [hv]
    exact hpiv i i'
  · have h1 : (fun i q => algebraMap R1 (FractionRing R1) (cn i q) / algebraMap R1 _ (cd i q)) = v :=
      funext fun i => funext fun q => hv i q
    rw [h1]
    exact hspan

end PadicSections.G.LocalCurveModels.Q
