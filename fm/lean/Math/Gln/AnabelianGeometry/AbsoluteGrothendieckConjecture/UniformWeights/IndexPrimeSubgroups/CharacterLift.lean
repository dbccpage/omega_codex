import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.QuotientFactorization
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

def characterOfLocallyConstant (V : Subgroup F) (l : F → ZMod p) (hl : IsLocallyConstantCharacter₂ p V l) : V →* Multiplicative (ZMod p) where
  toFun v := Multiplicative.ofAdd (l v)
  map_one' := by
    have := hl.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    have h0 : l 1 = 0 := by linear_combination -this
    simp [h0]
  map_mul' x y := by simp only [Subgroup.coe_mul, hl.2 _ x.2 _ y.2, ofAdd_add]

theorem co_lift {V N : Subgroup F} {h : ℕ} (hV : IsOpen (V : Set F)) (hS : IsProPSurfaceQuotient p V N h) (h2 : 2 ≤ h)
    (l : F → ZMod p) (hl : IsLocallyConstantCharacter₂ p V l) (hN : ∀ y ∈ V, y ∈ N → l y = 0) :
    ∃ M : F → ℤ_[p], IsContinuousHomKilling p V N M ∧ ∀ x ∈ V, PadicInt.toZMod (M x) = l x := by
  classical
  obtain ⟨Γ, _, _, _, _, _, _, π, a, b, hQ, hSr⟩ := hS
  obtain ⟨t, htl, ht⟩ := co_fac hV hQ (characterOfLocallyConstant p V l hl)
    (hl.1.comp (Multiplicative.ofAdd : ZMod p → Multiplicative (ZMod p)) :)
    (fun v hv => by simp [characterOfLocallyConstant, hN _ v.2 hv])
  let l2 : Γ → ZMod p := fun γ => Multiplicative.toAdd (t ⟨γ, trivial⟩)
  have hl2 : AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing.isLocallyConstantHomOn p (⊤ : Subgroup Γ) l2 := by
    refine ⟨?_, fun x _ y _ => ?_⟩
    · exact htl.comp _
    · show Multiplicative.toAdd (t ⟨x * y, trivial⟩) = _
      have : (⟨x * y, trivial⟩ : (⊤ : Subgroup Γ)) = ⟨x, trivial⟩ * ⟨y, trivial⟩ := rfl
      rw [this, map_mul, toAdd_mul]
  obtain ⟨M0, hM0, hM0e⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_padicHom_lift_of_homP p (V := (⊤ : Subgroup Γ)) ⟨h2, hSr⟩ hl2
  refine ⟨fun f => if hf : f ∈ V then M0 (π ⟨f, hf⟩) else 0, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (V : Set F).domRestrict (fun f => if hf : f ∈ V then M0 (π ⟨f, hf⟩) else 0) = fun v : V => M0 (π v) := by
      ext v; simp [Set.domRestrict]
    rw [this]
    have hc : Continuous M0 := by
      have := hM0.1
      rw [show ((⊤ : Subgroup Γ) : Set Γ) = Set.univ from rfl, continuousOn_univ] at this
      exact this
    exact hc.comp hQ.1
  · intro x hx y hy
    simp only [hx, hy, V.mul_mem hx hy, dif_pos]
    have : (⟨x * y, V.mul_mem hx hy⟩ : V) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul]
    exact hM0.2 _ trivial _ trivial
  · intro y hy
    by_cases hyV : y ∈ V
    · simp only [hyV, dif_pos]
      rw [(hQ.2.2 ⟨y, hyV⟩).2 hy]
      exact AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.padicHom_map_one p hM0
    · simp [hyV]
  · intro x hx
    simp only [hx, dif_pos]
    rw [hM0e _ trivial]
    show Multiplicative.toAdd (t ⟨π ⟨x, hx⟩, trivial⟩) = l x
    rw [ht]; rfl

end

end
end AbsoluteGrothendieck.UniformWeights.Core
