import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.HomFiniteDimensional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.FiniteIndexCoboundary

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V U : Subgroup F} (hN : ∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U)

def conjInvOnNormalSubgroup (w : V) (u : U) : U :=
  ⟨(w : F)⁻¹ * u * w, by simpa using hN _ (V.inv_mem w.2) u u.2⟩

theorem conjInvOnNormalSubgroup_coe (w : V) (u : U) : (conjInvOnNormalSubgroup hN w u : F) = (w : F)⁻¹ * u * w := rfl

variable (ψ : V →* ℂ_[p]ˣ) [Fintype (V ⧸ U.subgroupOf V)]

def characterProjectorOnHom (f : U → ℂ_[p]) (u : U) : ℂ_[p] :=
  (Fintype.card (V ⧸ U.subgroupOf V) : ℂ_[p])⁻¹ *
    ∑ q : V ⧸ U.subgroupOf V, (ψ q.out : ℂ_[p]) * f (conjInvOnNormalSubgroup hN q.out u)

variable {hN ψ}

theorem characterProjectorOnHom_hom {f : U → ℂ_[p]} (hf : isContinuousHomToCp p U f) : isContinuousHomToCp p U (characterProjectorOnHom hN ψ f) := by
  refine ⟨?_, fun u v => ?_⟩
  · refine continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_const.mul ?_)
    refine hf.1.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  · have e : ∀ w : V, conjInvOnNormalSubgroup hN w (u * v) = conjInvOnNormalSubgroup hN w u * conjInvOnNormalSubgroup hN w v := by
      intro w
      apply Subtype.ext
      simp only [conjInvOnNormalSubgroup_coe, Subgroup.coe_mul]
      group
    simp only [characterProjectorOnHom, e, hf.2, mul_add, Finset.sum_add_distrib]

theorem conjInvOnNormalSubgroup_right {f : U → ℂ_[p]} (hf : isContinuousHomToCp p U f) (u : U) (w n : V)
    (hn : n ∈ U.subgroupOf V) : f (conjInvOnNormalSubgroup hN (w * n) u) = f (conjInvOnNormalSubgroup hN w u) := by
  have hn' : (n : F) ∈ U := Subgroup.mem_subgroupOf.mp hn
  have e : conjInvOnNormalSubgroup hN (w * n) u = (⟨n, hn'⟩ : U)⁻¹ * conjInvOnNormalSubgroup hN w u * ⟨n, hn'⟩ := by
    apply Subtype.ext
    simp only [conjInvOnNormalSubgroup_coe, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [e, hf.2, hf.2, map_inv_eq_neg_of_map_mul_eq_add hf.2]
  ring

theorem characterProjectorOnHom_psi (hψ : ∀ n ∈ U.subgroupOf V, ψ n = 1) {f : U → ℂ_[p]} (hf : isContinuousHomToCp p U f)
    (v : V) (u : U) :
    characterProjectorOnHom hN ψ f ⟨(v : F) * u * (v : F)⁻¹, hN v v.2 u u.2⟩ = (ψ v : ℂ_[p]) * characterProjectorOnHom hN ψ f u := by
  set h : V → ℂ_[p] := fun w => (ψ w : ℂ_[p]) * f (conjInvOnNormalSubgroup hN w u) with hh
  have hinv : ∀ g, ∀ n ∈ U.subgroupOf V, h (g * n) = h g := by
    intro g n hn
    simp only [hh, map_mul, hψ n hn, mul_one, conjInvOnNormalSubgroup_right hf u g n hn]
  have hs := sum_mul_out (U.subgroupOf V) h hinv v⁻¹
  have e : ∀ q : V ⧸ U.subgroupOf V, (ψ q.out : ℂ_[p]) *
      f (conjInvOnNormalSubgroup hN q.out ⟨(v : F) * u * (v : F)⁻¹, hN v v.2 u u.2⟩) =
      (ψ v : ℂ_[p]) * h (v⁻¹ * q.out) := by
    intro q
    have e1 : conjInvOnNormalSubgroup hN q.out ⟨(v : F) * u * (v : F)⁻¹, hN v v.2 u u.2⟩ =
        conjInvOnNormalSubgroup hN (v⁻¹ * q.out) u := by
      apply Subtype.ext
      simp only [conjInvOnNormalSubgroup_coe, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have e2 : (ψ q.out : ℂ_[p]) = ψ v * ψ (v⁻¹ * q.out) := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    simp only [hh, e1, e2]
    ring
  simp only [characterProjectorOnHom, e, ← Finset.mul_sum, hs]
  simp only [hh]
  ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
