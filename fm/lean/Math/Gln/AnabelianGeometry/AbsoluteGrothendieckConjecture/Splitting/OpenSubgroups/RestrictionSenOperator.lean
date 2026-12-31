import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.Restriction

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}

def characterOnImage (V' : Subgroup V) (ψ : V' →* ℂ_[p]ˣ) : V'.map V.subtype →* ℂ_[p]ˣ :=
  ψ.comp (V'.equivMapOfInjective V.subtype V.subtype_injective).symm.toMonoidHom

theorem coe_equivMapOfInjective_symm (V' : Subgroup V) (_ψ : V' →* ℂ_[p]ˣ) (v : V'.map V.subtype) :
    (((V'.equivMapOfInjective V.subtype V.subtype_injective).symm v : V) : F) = v := by
  have h := Subgroup.coe_equivMapOfInjective_apply V' V.subtype V.subtype_injective
    ((V'.equivMapOfInjective V.subtype V.subtype_injective).symm v)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

theorem characterOnImage_apply (V' : Subgroup V) (ψ : V' →* ℂ_[p]ˣ) (v : V') :
    characterOnImage p V' ψ (V'.equivMapOfInjective V.subtype V.subtype_injective v) = ψ v := by
  simp [characterOnImage]

theorem characterOnImage_eq_one_iff (V' : Subgroup V) (ψ : V' →* ℂ_[p]ˣ) : characterOnImage p V' ψ = 1 ↔ ψ = 1 := by
  constructor
  · intro h
    ext v
    have := congrArg (fun f => ((f (V'.equivMapOfInjective V.subtype V.subtype_injective v) : ℂ_[p]ˣ) : ℂ_[p])) h
    simpa [characterOnImage_apply] using this
  · intro h
    rw [characterOnImage, h]
    rfl

variable (M : Subgroup V) (N : Subgroup F) (hNB : N ≤ M.map V.subtype)

theorem homRestrictToNormal_mem_isotypic (V' : Subgroup V) (hMV : M ≤ V') (ψ : V' →* ℂ_[p]ˣ) (φ : ContinuousPadicComplexHoms p M)
    (hφ : φ ∈ Iso p M V' ψ) : homRestrictToNormal p M N hNB φ ∈ Iso p N (V'.map V.subtype) (characterOnImage p V' ψ) := by
  intro v x y hxy
  have hv := coe_equivMapOfInjective_symm p V' ψ v
  set w := (V'.equivMapOfInjective V.subtype V.subtype_injective).symm v with hw
  have h1 : ((normalSubgroupInclusion M N hNB y : M) : V) = (w : V) * (normalSubgroupInclusion M N hNB x : V) * (w : V)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, J_coe]
    rw [hv]
    exact hxy
  have := hφ w (normalSubgroupInclusion M N hNB x) (normalSubgroupInclusion M N hNB y) h1
  rw [homRestrictToNormal_apply, homRestrictToNormal_apply, this]
  congr 2

variable [IsTopologicalGroup F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {H1 : Subgroup (padicInertiaSubgroup p)} {h10 : H1 ≤ H0}
  {ρ1 : H1 →* MulAut V} (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v)
include hρ1

theorem homRestrictToNormal_senOperator (hV : IsOpen (V : Set F)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (hM : IsOpen (M : Set V)) (hNo : IsOpen (N : Set F))
    {Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)} (hTh : ThSpec p ρ1 M Th)
    {ThN : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)} (hThN : ThSpec p ρ N ThN) (φ : ContinuousPadicComplexHoms p M) :
    homRestrictToNormal p M N hNB (Th φ) = ThN (homRestrictToNormal p M N hNB φ) := by
  classical
  obtain ⟨H', hH'o, hH'1, hK', hdec⟩ := restriction_g1 p ρ1 hρ1 hV hH1 hG1 M hM
  obtain ⟨HN, hHNo, hHN0, hKN, -⟩ := hG1 N hNo
  obtain ⟨n, c, ψs, ks, hψs, he⟩ := hdec (φ : M → ℂ_[p]) φ.2
  let b : Fin n → ContinuousPadicComplexHoms p M := fun i => ⟨ψs i, (hψs i).1⟩
  have hφ : φ = ∑ i, c i • b i := by
    apply Subtype.ext
    rw [he]
    ext u
    simp [b, Finset.sum_apply]
  have hThb : ∀ i, Th (b i) = ((ks i : ℤ) : ℂ_[p]) • b i := fun i =>
    hTh H' (ks i) (b i) hH'o hH'1 hK' (hψs i)
  have hEig : ∀ i, isCyclotomicEigenHom p ρ N (H' ⊓ HN) (ks i) (homRestrictToNormal p M N hNB (b i) : N → ℂ_[p]) := by
    intro i
    refine ⟨(homRestrictToNormal p M N hNB (b i)).2, fun σ hσ u h => ?_⟩
    let σ1 : H1 := ⟨σ, hH'1 hσ.1⟩
    have e1 : ρ1 σ1 (normalSubgroupInclusion M N hNB u : V) = (normalSubgroupInclusion M N hNB ⟨ρ σ u, h⟩ : V) :=
      Subtype.ext (by rw [hρ1]; rfl)
    have h' : ρ1 σ1 (normalSubgroupInclusion M N hNB u : V) ∈ M := e1 ▸ (normalSubgroupInclusion M N hNB ⟨ρ σ u, h⟩).2
    have := (hψs i).2 σ1 hσ.1 (normalSubgroupInclusion M N hNB u) h'
    have e2 : (⟨ρ1 σ1 (normalSubgroupInclusion M N hNB u : V), h'⟩ : M) = normalSubgroupInclusion M N hNB ⟨ρ σ u, h⟩ := Subtype.ext e1
    rw [e2] at this
    exact this
  have hThNb : ∀ i, ThN (homRestrictToNormal p M N hNB (b i)) = ((ks i : ℤ) : ℂ_[p]) • homRestrictToNormal p M N hNB (b i) :=
    fun i => hThN (H' ⊓ HN) (ks i) _ (by rw [Subgroup.coe_inf]; exact hH'o.inter hHNo)
      (inf_le_right.trans hHN0) (fun σ hσ => hKN σ hσ.2) (hEig i)
  rw [hφ]
  simp only [map_sum, map_smul, hThb, hThNb]
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
