import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.IsotypicHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.RestrictionIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport

theorem id_cocyc_conj {G : Type*} [Group G] (χ : G →* ℂ_[p]ˣ) (φ : G → ℂ_[p])
    (h : ∀ v w, φ (v * w) = φ v + (χ v : ℂ_[p]) * φ w) (v u : G) (hu : χ u = 1) :
    φ (v * u * v⁻¹) = (χ v : ℂ_[p]) * φ u := by
  have h1 : φ 1 = 0 := by
    have := h 1 1
    simp only [mul_one, map_one, Units.val_one, one_mul] at this
    linear_combination -this
  have hinv : φ v + (χ v : ℂ_[p]) * φ v⁻¹ = 0 := by
    rw [← h, mul_inv_cancel, h1]
  rw [h, h, map_mul, Units.val_mul, hu, Units.val_one, mul_one]
  linear_combination hinv

theorem id_res {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) (hV : IsOpen (V : Set F)) (χ : V →* ℂ_[p]ˣ)
    (hχ : IsPPowerOrderChar p V χ) (ψ' : LocallyConstant F ℂ_[p]) (hψ' : IsChr p V ψ')
    (hψχ : ∀ v : V, ψ' v = (((χ v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))
    (e : ℕ) (ks : Fin e → ℤ) (hW : HasCohomologyWeights p ρ V χ e ks)
    (N : Subgroup F) (hNn : N.Normal) (hNo : IsOpen (N : Set F)) (hNV : N ≤ V)
    (hN1 : ∀ n ∈ N, ψ' n = 1)
    (hKeep : ∀ H : Subgroup (padicInertiaSubgroup p), PreservesSubgroupChar p ρ H V χ → actionPreservesSubgroup p ρ H N)
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ N Th) :
    ∃ f : Fin e → ContinuousPadicComplexHoms p N, LinearIndependent ℂ_[p] f ∧
      (∀ φ, idW p V N ψ' φ ↔ ∃ c : Fin e → ℂ_[p], φ = ∑ i, c i • f i) ∧
      ∀ i, Th (f i) = ((ks i : ℤ) : ℂ_[p]) • f i := by
  obtain ⟨H, hHo, hHH0, hKC, φ, hZ, hind, hspan, htw⟩ := hW
  have hχN : ∀ v : V, (v : F) ∈ N → χ v = 1 := by
    intro v hv
    have := hψχ v
    rw [hN1 _ hv] at this
    exact inv_eq_one.mp (Units.val_eq_one.mp this.symm)
  have hχψ : ∀ v : V, (χ v : ℂ_[p]) * ψ' v = 1 := by
    intro v
    rw [hψχ v, Units.mul_inv]
  have hBvan : ∀ b ∈ coboundarySubmodule p V χ, ∀ v : V, (v : F) ∈ N → b v = 0 := by
    intro b hb v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [hχN v hv]
  let R : (V → ℂ_[p]) →ₗ[ℂ_[p]] (N → ℂ_[p]) :=
    LinearMap.funLeft ℂ_[p] ℂ_[p] (fun u : N => (⟨u, hNV u.2⟩ : V))
  have hR : ∀ g u, R g u = g ⟨u, hNV u.2⟩ := fun g u => rfl
  have hRmem : ∀ g ∈ crossedHomSubmodule p V χ, R g ∈ ContinuousPadicComplexHoms p N := by
    intro g hg
    refine ⟨hg.1.comp (continuous_subtype_val.subtype_mk _), fun u w => ?_⟩
    rw [hR, hR, hR]
    have e1 : (⟨((u * w : N) : F), hNV (u * w).2⟩ : V) = ⟨u, hNV u.2⟩ * ⟨w, hNV w.2⟩ := rfl
    rw [e1, hg.2, hχN _ u.2, Units.val_one, one_mul]
  let f : Fin e → ContinuousPadicComplexHoms p N := fun i => ⟨R (φ i), hRmem _ (hZ i)⟩
  have hsum : ∀ c : Fin e → ℂ_[p], ((∑ i, c i • f i : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) =
      R (∑ i, c i • φ i) := by
    intro c
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    rfl
  have hZs : ∀ c : Fin e → ℂ_[p], (∑ i, c i • φ i) ∈ crossedHomSubmodule p V χ := fun c =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hZ i)
  have hC1 := crossedHom_restriction_iso_psiPart p F V N hNV hV hNo (fun v _ u hu => hNn.conj_mem u hu v) χ hχ
    (fun u => hχN ⟨u, hNV u.2⟩ u.2)
  refine ⟨f, ?_, fun φ0 => ⟨fun h0 => ?_, ?_⟩, fun i => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h1 : ∀ u : N, (∑ i, c i • φ i) ⟨u, hNV u.2⟩ = 0 := by
      intro u
      have := congrFun (congrArg (fun x : ContinuousPadicComplexHoms p N => (x : N → ℂ_[p])) hc) u
      rw [hsum] at this
      exact this
    have hB := (hC1.1 _ (hZs c)).1 h1
    exact congrFun (hind c hB)
  · have hconj : ∀ (v : V) (u : N), (φ0 : N → ℂ_[p])
        ⟨(v : F) * u * (v : F)⁻¹, hNn.conj_mem u u.2 v⟩ = (χ v : ℂ_[p]) * (φ0 : N → ℂ_[p]) u := by
      intro v u
      rw [← h0 v v.2 u ⟨_, hNn.conj_mem u u.2 v⟩ rfl, ← mul_assoc, hχψ, one_mul]
    obtain ⟨g, hg, hgres⟩ := hC1.2 _ φ0.2 hconj
    obtain ⟨c, hc⟩ := hspan g hg
    refine ⟨c, Subtype.ext (funext fun u => ?_)⟩
    rw [hsum, hR, ← hgres u]
    have := hBvan _ hc ⟨u, hNV u.2⟩ u.2
    rw [Pi.sub_apply] at this
    exact sub_eq_zero.mp this
  · rintro ⟨c, rfl⟩ v hv x y hy
    rw [hsum, hR, hR]
    have ey : (⟨(y : F), hNV y.2⟩ : V) = ⟨v, hv⟩ * ⟨x, hNV x.2⟩ * (⟨v, hv⟩ : V)⁻¹ :=
      Subtype.ext hy
    rw [ey, id_cocyc_conj p χ _ (hZs c).2 _ _ (hχN _ x.2), ← mul_assoc, mul_comm (ψ' v),
      hχψ ⟨v, hv⟩, one_mul]
  · refine hTh H (ks i) (f i) hHo hHH0 (hKeep H hKC) ⟨(f i).2, fun σ hσ u h => ?_⟩
    have := hBvan _ (htw σ hσ i) ⟨u, hNV u.2⟩ u.2
    unfold twistedEquivarianceDefect at this
    rw [dif_pos (hNV h)] at this
    exact sub_eq_zero.mp this

end
end AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
