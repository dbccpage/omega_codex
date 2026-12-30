import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.EigenBasis

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def normalSubgroupConj₂ (N : Subgroup F) (hN : N.Normal) (d : F) (x : N) : N :=
  ⟨d * x * d⁻¹, hN.conj_mem x x.2 d⟩

theorem normalSubgroupConj_mul (N : Subgroup F) (hN : N.Normal) (d : F) (x y : N) :
    normalSubgroupConj₂ N hN d (x * y) = normalSubgroupConj₂ N hN d x * normalSubgroupConj₂ N hN d y := by
  apply Subtype.ext
  simp only [normalSubgroupConj₂, Subgroup.coe_mul]
  group

variable [IsTopologicalGroup F]

def th_conj (N : Subgroup F) (hN : N.Normal) (d : F) : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N) where
  toFun φ := ⟨fun x => (φ : N → ℂ_[p]) (normalSubgroupConj₂ N hN d x),
    ⟨φ.2.1.comp (Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).mul continuous_const) _),
      fun x y => by
        simp only [normalSubgroupConj_mul]
        exact φ.2.2 _ _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem th_conj_spec (N : Subgroup F) (hN : N.Normal) (d : F) :
    CSpecC p N d (th_conj N hN d) := by
  intro φ x y hy
  change (φ : N → ℂ_[p]) (normalSubgroupConj₂ N hN d x) = _
  rw [show normalSubgroupConj₂ N hN d x = y from Subtype.ext (by rw [hy]; rfl)]

theorem th_conj_unique (N : Subgroup F) (hN : N.Normal) (d : F)
    (c c' : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (h1 : CSpecC p N d c) (h2 : CSpecC p N d c') : c = c' := by
  ext φ x
  rw [h1 φ x (normalSubgroupConj₂ N hN d x) rfl, h2 φ x (normalSubgroupConj₂ N hN d x) rfl]

def th_stab (ρ : H0 →* MulAut F) (N : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H N) (d : F) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | ∃ h : σ ∈ H, d⁻¹ * ρ ⟨σ, hHH0 h⟩ d ∈ N}
  mul_mem' := by
    rintro σ τ ⟨hσ, hn⟩ ⟨hτ, hm⟩
    refine ⟨H.mul_mem hσ hτ, ?_⟩
    have e : (⟨σ * τ, hHH0 (H.mul_mem hσ hτ)⟩ : H0) = ⟨σ, hHH0 hσ⟩ * ⟨τ, hHH0 hτ⟩ := rfl
    have h2 := (hK ⟨σ, hHH0 hσ⟩ hσ _).2 hm
    rw [e, map_mul, MulAut.mul_apply]
    have : d⁻¹ * ρ ⟨σ, hHH0 hσ⟩ (ρ ⟨τ, hHH0 hτ⟩ d) =
        (d⁻¹ * ρ ⟨σ, hHH0 hσ⟩ d) * ρ ⟨σ, hHH0 hσ⟩ (d⁻¹ * ρ ⟨τ, hHH0 hτ⟩ d) := by
      rw [map_mul, map_inv]; group
    rw [this]
    exact N.mul_mem hn h2
  one_mem' := by
    refine ⟨H.one_mem, ?_⟩
    rw [show (⟨1, hHH0 H.one_mem⟩ : H0) = 1 from rfl, map_one, MulAut.one_apply, inv_mul_cancel]
    exact N.one_mem
  inv_mem' := by
    rintro σ ⟨hσ, hn⟩
    have hσi : σ⁻¹ ∈ H := H.inv_mem hσ
    refine ⟨hσi, ?_⟩
    have e : (⟨σ⁻¹, hHH0 hσi⟩ : H0) = (⟨σ, hHH0 hσ⟩ : H0)⁻¹ := rfl
    have h1 := (hK ⟨σ⁻¹, hHH0 hσi⟩ hσi (d⁻¹ * ρ ⟨σ, hHH0 hσ⟩ d)).2 hn
    rw [e, map_inv, map_mul, MulAut.inv_apply_self, map_inv] at h1
    have h3 := N.inv_mem h1
    rw [e, map_inv]
    simpa [mul_inv_rev] using h3

theorem th_stab_le (ρ : H0 →* MulAut F) (N : Subgroup F) (H : Subgroup (padicInertiaSubgroup p))
    (hHH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H N) (d : F) : th_stab ρ N H hHH0 hK d ≤ H :=
  fun _ h => h.1

theorem th_stab_open (ρ : H0 →* MulAut F) (hAct : isJointlyContinuousAction p H0 F ρ)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (N : Subgroup F) (hNo : IsOpen (N : Set F))
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H N) (d : F) :
    IsOpen (th_stab ρ N H hHH0 hK d : Set (padicInertiaSubgroup p)) := by
  set S0 : Set H0 := {σ0 | d⁻¹ * ρ σ0 d ∈ N}
  have hS0 : IsOpen S0 := by
    have hc : Continuous fun σ0 : H0 => d⁻¹ * ρ σ0 d :=
      continuous_const.mul (hAct.comp (continuous_id.prodMk continuous_const))
    exact hNo.preimage hc
  have hS : IsOpen ((Subtype.val : H0 → padicInertiaSubgroup p) '' S0) := hH0.isOpenMap_subtype_val _ hS0
  have e : (th_stab ρ N H hHH0 hK d : Set (padicInertiaSubgroup p)) = (H : Set (padicInertiaSubgroup p)) ∩
      (Subtype.val : H0 → padicInertiaSubgroup p) '' S0 := by
    ext σ
    constructor
    · rintro ⟨hσ, hn⟩
      exact ⟨hσ, ⟨σ, hHH0 hσ⟩, hn, rfl⟩
    · rintro ⟨hσ, ⟨σ0, hn, rfl⟩⟩
      exact ⟨hσ, hn⟩
  rw [e]
  exact hH.inter hS

theorem th_conj_eig (ρ : H0 →* MulAut F) (N : Subgroup F) (hN : N.Normal) (d : F)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hc : CSpecC p N d c) (H : Subgroup (padicInertiaSubgroup p))
    (hHH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H N) (k : ℤ) (φ : ContinuousPadicComplexHoms p N)
    (hφ : isCyclotomicEigenHom p ρ N H k (φ : N → ℂ_[p])) :
    isCyclotomicEigenHom p ρ N (th_stab ρ N H hHH0 hK d) k ((c φ : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) := by
  refine ⟨(c φ).2, ?_⟩
  rintro σ0 ⟨hσH, hn⟩ u hu
  have hv : ρ σ0 ((normalSubgroupConj₂ N hN d u : N) : F) ∈ N := (hK σ0 hσH _).2 (normalSubgroupConj₂ N hN d u).2
  rw [hc φ ⟨ρ σ0 u, hu⟩ (normalSubgroupConj₂ N hN d ⟨ρ σ0 u, hu⟩) rfl, hc φ u (normalSubgroupConj₂ N hN d u) rfl,
    ← hφ.2 σ0 hσH (normalSubgroupConj₂ N hN d u) hv]
  set m : F := ρ σ0 d * d⁻¹
  have hm : m ∈ N := by
    have := hN.conj_mem _ hn d
    simpa [m, mul_assoc] using this
  have e : (⟨ρ σ0 ((normalSubgroupConj₂ N hN d u : N) : F), hv⟩ : N) =
      ⟨m, hm⟩ * normalSubgroupConj₂ N hN d ⟨ρ σ0 u, hu⟩ * (⟨m, hm⟩ : N)⁻¹ := by
    apply Subtype.ext
    simp only [normalSubgroupConj₂, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, m]
    group
  rw [e, th_hom_conj φ.2.2]

theorem th_comm (ρ : H0 →* MulAut F) (hAct : isJointlyContinuousAction p H0 F ρ)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (N : Subgroup F) (hN : N.Normal)
    (hNo : IsOpen (N : Set F)) {ι : Type} (bs : Module.Basis ι ℂ_[p] (ContinuousPadicComplexHoms p N)) (w : ι → ℤ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H N) (hw : ∀ i, isCyclotomicEigenHom p ρ N H (w i) (bs i : N → ℂ_[p])) (d : F)
    (Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ N Th) (hc : CSpecC p N d c) :
    Th * c = c * Th := by
  apply bs.ext
  intro i
  rw [Module.End.mul_apply, Module.End.mul_apply, hTh H (w i) (bs i) hH hHH0 hK (hw i), map_smul]
  exact hTh _ (w i) (c (bs i)) (th_stab_open ρ hAct hH0 N hNo H hH hHH0 hK d)
    ((th_stab_le ρ N H hHH0 hK d).trans hHH0)
    (fun σ hσ u => hK σ (th_stab_le ρ N H hHH0 hK d hσ) u)
    (th_conj_eig ρ N hN d c hc H hHH0 hK (w i) (bs i) (hw i))

end
end
end AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
