import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.TwistedClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.RestrictionIsomorphism

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem crossedHom_apply_one₂ {V : Subgroup F} {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p V ψ) : φ 1 = 0 := by
  have h := hφ.2 1 1
  simp only [mul_one, map_one, Units.val_one, one_mul] at h
  linear_combination -h

theorem crossedHom_conj_of_char_eq_one₃ {V : Subgroup F} {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p V ψ) (v x : V) (hx : ψ x = 1) :
    φ (v * x * v⁻¹) = (ψ v : ℂ_[p]) * φ x := by
  have h1 := hφ.2 (v * x) v⁻¹
  have h2 := hφ.2 v x
  have h3 := hφ.2 v v⁻¹
  rw [mul_inv_cancel, crossedHom_apply_one₂ hφ] at h3
  rw [h1, h2, map_mul, Units.val_mul, hx, Units.val_one, mul_one]
  linear_combination -h3
end

theorem isotypicProjection_eq_sum_weights {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) (hVo : IsOpen (V : Set F)) (ψ : V →* ℂ_[p]ˣ)
    (hψ : IsPPowerOrderChar p V ψ) (M : Subgroup F) (hMV : M ≤ V)
    (hMo : IsOpen (M : Set F)) (hMn : M.Normal) (hψM : ∀ v : V, (v : F) ∈ M → ψ v = 1)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)] (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hTh : ThSpec p ρ M Th)
    (H' : Subgroup (padicInertiaSubgroup p)) (hH'o : IsOpen (H' : Set (padicInertiaSubgroup p))) (hK' : actionPreservesSubgroup p ρ H' M)
    {r : ℕ} {ks : Fin r → ℤ} (hW : HasCohomologyWeights p ρ V ψ r ks) :
    pj p M V ψ Th 1 = ∑ i, (ks i : ℂ_[p]) := by
  classical
  obtain ⟨H, hHo, hHH0, -, φ, hφZ, hφli, hφsp, hφtw⟩ := hW
  let t : M → V := fun u => ⟨u, hMV u.2⟩
  have hT : Continuous t := Continuous.subtype_mk continuous_subtype_val _
  have hψt : ∀ u : M, ψ (t u) = 1 := fun u => hψM _ u.2
  have hhom : ∀ φ' ∈ crossedHomSubmodule p V ψ, isContinuousHomToCp p M (fun u => φ' (t u)) := fun φ' h =>
    ⟨h.1.comp hT, fun u v => by
      have := h.2 (t u) (t v)
      rw [hψt, Units.val_one, one_mul] at this
      exact this⟩
  let f : Fin r → ContinuousPadicComplexHoms p M := fun i => ⟨fun u => φ i (t u), hhom _ (hφZ i)⟩
  have hB0 : ∀ g ∈ coboundarySubmodule p V ψ, ∀ u : M, g (t u) = 0 := by
    intro g hg u
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
    simp [hψt]
  have heig : ∀ i, isCyclotomicEigenHom p ρ M (H ⊓ H') (ks i) (f i : M → ℂ_[p]) := by
    intro i
    refine ⟨(f i).2, fun σ hσ u hu => ?_⟩
    have h := hB0 _ (hφtw σ (Subgroup.mem_inf.mp hσ).1 i) u
    simp only [twistedEquivarianceDefect] at h
    rw [dif_pos (show ρ σ ((t u : V) : F) ∈ V from hMV hu)] at h
    exact sub_eq_zero.mp h
  have hThf : ∀ i, Th (f i) = (ks i : ℂ_[p]) • f i := fun i =>
    hTh (H ⊓ H') (ks i) (f i) (by rw [Subgroup.coe_inf]; exact hHo.inter hH'o)
      (fun σ hσ => hHH0 hσ.1) (fun σ hσ => hK' σ hσ.2) (heig i)
  have hN : ∀ v ∈ V, ∀ u ∈ M, v * u * v⁻¹ ∈ M := fun v _ u hu => hMn.conj_mem u hu v
  have hres := crossedHom_restriction_iso_psiPart p F V M hMV hVo hMo hN ψ hψ (fun u => hψM _ u.2)
  have li : LinearIndependent ℂ_[p] f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hZ' : (∑ i, c i • φ i) ∈ crossedHomSubmodule p V ψ :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφZ i)
    have h0 : ∀ u : M, (∑ i, c i • φ i) ⟨u, hMV u.2⟩ = 0 := by
      intro u
      have := congrArg (fun g : ContinuousPadicComplexHoms p M => (g : M → ℂ_[p]) u) hc
      simpa [f, t, Finset.sum_apply, Submodule.coe_sum] using this
    exact congrFun (hφli c ((hres.1 _ hZ').1 h0))
  have hS : Iso p M V ψ ≤ Submodule.span ℂ_[p] (Set.range f) := by
    intro y hy
    obtain ⟨φ', hφ'Z, hφ'y⟩ := hres.2 (y : M → ℂ_[p]) y.2 (fun v u => hy v u _ rfl)
    obtain ⟨c, hc⟩ := hφsp φ' hφ'Z
    refine (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).2 ⟨c, Subtype.ext (funext fun u => ?_)⟩
    have h1 := hB0 _ hc u
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
    rw [← hφ'y u]
    linear_combination -h1
  have hfI : ∀ i, f i ∈ Iso p M V ψ := by
    intro i v x y hxy
    show φ i (t y) = (ψ v : ℂ_[p]) * φ i (t x)
    have e : t y = v * t x * v⁻¹ := Subtype.ext hxy
    rw [e]
    exact crossedHom_conj_of_char_eq_one₃ (hφZ i) v (t x) (hψt x)
  have hcnt : ∀ k : ℤ, Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ :
      Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) = Fintype.card {i // ks i = k} := by
    intro k
    refine le_antisymm (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.link_eig_span Th f ks hThf li _ hS k) ?_
    have li' : LinearIndependent ℂ_[p] (fun i : {i // ks i = k} => f i) :=
      li.comp _ Subtype.val_injective
    rw [← finrank_span_eq_card li']
    refine Submodule.finrank_mono ?_
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, hfI i⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hThf, i.2]
  unfold pj
  simp_rw [hcnt, pow_one]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image ks) ?_]
  · rw [Finset.sum_comp (fun k : ℤ => (k : ℂ_[p])) ks]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.card_subtype, nsmul_eq_mul, mul_comm]
  · intro k hk
    simp only [Function.mem_support] at hk
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    apply hk
    have : Fintype.card {i // ks i = k} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun i => hne ⟨i, i.2⟩⟩
    rw [this]
    simp

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
