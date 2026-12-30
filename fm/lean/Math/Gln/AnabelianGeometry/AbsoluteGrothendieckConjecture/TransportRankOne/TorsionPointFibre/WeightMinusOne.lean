import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.ImageCoordinates

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
variable {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p])
  (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ)

theorem cyclotomicCharPow_two (σ : padicInertiaSubgroup p) : cyclotomicCharPow p σ 2 = chi p (σ : padicAbsGaloisGroup p) ^ 2 := by
  rw [chi_pow_eq_cyclotomicCharPow]
  norm_num

theorem mem_range_of_weight_neg_one (hp : 3 ≤ p) (H H0 : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (Tz : Matrix (Fin R) (Fin R) ℂ_[p]) (hw1 : ∀ l, w l ≤ 1)
    (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (hv : ∀ l, ∀ σ ∈ H0, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) {m : ℕ}
    (E : Matrix (Fin R) (Fin m) ℂ_[p]) (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p])
    (hTE : Tz * E = 0)
    (hcol : ∀ σ ∈ H, ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc σ) r j)
    (v0 : Fin R → ℂ_[p])
    (h0 : ∀ σ ∈ H, ∃ a, chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ v0 - v0 = E.mulVec a) :
    ∃ a, v0 = E.mulVec a := by
  have hH' : IsOpen ((H ⊓ H0 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hH0
  set c := v.equivFun v0 with hcdef
  have st1 : ∀ l, c l ≠ 0 → w l = 0 := by
    intro l hl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hw1 l) with h | h
    · exact h
    exfalso
    apply hl
    refine tate_eq_zero_of_weight_ne_zero p hp hH' (k := 2) (by norm_num) fun σ hσ => ?_
    obtain ⟨a, ha⟩ := h0 σ hσ.1
    have e := congrFun (congrArg v.equivFun ha) l
    rw [map_sub, map_smul, equivFun_fib_eq_chi_pow_mul_smul U ζ v w H0 hv σ hσ.2 v0] at e
    have hz : v.equivFun (E.mulVec a) l = 0 := by
      by_contra hne
      have := weight_eq_zero_of_mem_ker v w Tz hT _ (by rw [Matrix.mulVec_mulVec, hTE, Matrix.zero_mulVec]) l hne
      omega
    rw [hz] at e
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h, pow_one] at e
    rw [cyclotomicCharPow_two]
    linear_combination e
  let s : padicInertiaSubgroup p → Fin R → ℂ_[p] := fun σ => chi p (σ : padicAbsGaloisGroup p) • (fun l => σ • c l) - c
  have hs : ∀ σ ∈ H ⊓ H0, s σ ∈ imageCoordinateSubmodule v E := by
    intro σ hσ
    obtain ⟨a, ha⟩ := h0 σ hσ.1
    have e := congrArg v.equivFun ha
    rw [map_sub, map_smul, equivFun_fib_of_weight_zero U ζ v w H0 hv σ hσ.2 v0 st1] at e
    exact (mem_imageCoordinateSubmodule v E _).2 ⟨a, e.symm⟩
  have hform : ∀ σ ∈ H ⊓ H0, ∀ (w1 : Fin R → ℂ_[p]) (t : ℂ_[p]),
      (fun y => σ • (w1 + t • c) y) = (fun y => σ • w1 y) +
        (σ • t * cyclotomicCharPow p σ (-1)) • s σ + (σ • t * cyclotomicCharPow p σ (-1)) • c := by
    intro σ _ w1 t
    funext y
    have hinv := cyclotomicCharPow_neg_one_mul_chi p σ
    simp only [s, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inertia_smul_add₃, inertia_smul_mul₅]
    linear_combination (-(σ • t * σ • c y)) * hinv
  by_contra hno
  have hc : c ∉ imageCoordinateSubmodule v E := by
    rintro hcW
    obtain ⟨a, ha⟩ := (mem_imageCoordinateSubmodule v E c).1 hcW
    exact hno ⟨a, v.equivFun.injective ha.symm⟩
  let W' := imageCoordinateSubmodule v E ⊔ Submodule.span ℂ_[p] {c}
  have hdec : ∀ g ∈ W', ∃ w1 ∈ imageCoordinateSubmodule v E, ∃ t : ℂ_[p], g = w1 + t • c := by
    intro g hg
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hg
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨y, hy, t, rfl⟩
  have hstW := smul_mem_imageCoordinateSubmodule U ζ v w H H0 Tz hT hv E cc hTE hcol
  have hst' : ∀ σ ∈ H ⊓ H0, ∀ g ∈ W', (fun y => σ • g y) ∈ W' := by
    intro σ hσ g hg
    obtain ⟨w1, hw1', t, rfl⟩ := hdec g hg
    rw [hform σ hσ w1 t]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (hstW σ hσ w1 hw1')
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (hs σ hσ))
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c))
  have hle' := le_span_fixed_vectors_of_stable₂ p (H ⊓ H0) W' hst'
  have hS : Submodule.span ℂ_[p] {f | f ∈ W' ∧ ∀ σ ∈ H ⊓ H0, ∀ y, σ • f y = f y} ≤ imageCoordinateSubmodule v E := by
    rw [Submodule.span_le]
    rintro g ⟨hg, hfix⟩
    obtain ⟨w1, hw1', t, rfl⟩ := hdec g hg
    have ht : t = 0 := by
      refine tate_eq_zero_of_weight_ne_zero p hp hH' (k := -1) (by norm_num) fun σ hσ => ?_
      have e : (fun y => σ • (w1 + t • c) y) = w1 + t • c := funext (hfix σ hσ)
      rw [hform σ hσ w1 t] at e
      by_contra hne
      apply hc
      have hk : t - σ • t * cyclotomicCharPow p σ (-1) ≠ 0 := by
        intro h0'
        apply hne
        linear_combination -h0'
      have hmem : (t - σ • t * cyclotomicCharPow p σ (-1)) • c ∈ imageCoordinateSubmodule v E := by
        have e3 : (t - σ • t * cyclotomicCharPow p σ (-1)) • c =
            (fun y => σ • w1 y) + (σ • t * cyclotomicCharPow p σ (-1)) • s σ - w1 := by
          calc (t - σ • t * cyclotomicCharPow p σ (-1)) • c
              = (w1 + t • c) - w1 - (σ • t * cyclotomicCharPow p σ (-1)) • c := by rw [sub_smul]; abel
            _ = _ := by rw [← e]; abel
        rw [e3]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (hstW σ hσ w1 hw1')
          (Submodule.smul_mem _ _ (hs σ hσ))) hw1'
      have := Submodule.smul_mem _ (t - σ • t * cyclotomicCharPow p σ (-1))⁻¹ hmem
      rwa [inv_smul_smul₀ hk] at this
    rw [ht, zero_smul, add_zero]
    exact hw1'
  exact hc (hS (hle' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self c))))

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
