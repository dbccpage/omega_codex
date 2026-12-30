import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.Characters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {k' : Type} [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {n : ℕ}

theorem cont_co (h1 : St_co1) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) : Continuous (co c p φ) := by
  obtain ⟨L, -, hL⟩ := (h1 k n c).clm p
  rw [← hL]; exact (L φ).continuous

theorem per_F0 (hmat : St_mat) {f : G k n → ℂ} {p : ℕ} (hf : IsInvariantRationalUnipotentFromRow p f) (g : G k n) : Per fun w : Fin p → Ad k => f (col p w * g) := by
  intro η w
  show f (col p (ra η + w) * g) = f (col p w * g)
  rw [((hmat (Ad k) n).col p _ _).2.1, ← rat_col (hmat k n), mul_assoc]
  exact hf _ _ (mirabolic_zs (hmat k n) ((hmat k n).col p η 0).1)

theorem core (hpsi : St_psi) (havg : St_avg) (hfour : St_four) (hmat : St_mat) (hrep : St_rep) (h1 : St_co1) (h2 : St_co2)
    (h3 : CoefficientColumnMeanZero) (X : Dat k k') (hc : ∀ x, psi (algebraMap k' _ X.c * X.ι x) = 1)
    (Hav : ∀ (ι : Type) [Fintype ι] (F : (ι → Ad k') → ℂ), Continuous F → Per F →
      avg F = avg fun y : ι → Ad k => avg fun x : ι → Ad k => F fun i => X.ι (x i) + algebraMap k' _ X.θ * X.ι (y i))
    (φ : AdelicBoundedContinuous k' n) (hφ : IsCuspidalFunction₂ φ) (p : ℕ) (hp : p < n) (hp0 : 0 < p) (g : G k' n) :
    Summable (fun ξ : NonzeroVector k p => ‖co X.c (p - 1) φ (rat (up hp.le (GeneralLinearFieldInclusion k k' p (rep ξ.1))) * g)‖) →
    HasSum (fun ξ : NonzeroVector k p => co X.c (p - 1) φ (rat (up hp.le (GeneralLinearFieldInclusion k k' p (rep ξ.1))) * g))
      (avg fun x : Fin p → Ad k => co X.c p φ (col p (X.ι ∘ x) * g)) := by
  intro hs
  set F0 : (Fin p → Ad k') → ℂ := fun w => co X.c p φ (col p w * g) with hF0
  have cF0 : Continuous F0 := (cont_co h1 X.c p φ).comp (cont_col.mul continuous_const)
  have pF0 : Per F0 := per_F0 hmat (h2 k' n X.c φ hφ.1 p).1 g
  set H : (Fin p → Ad k) → ℂ := fun y => avg fun x => F0 (quadraticBasisCombination X x y) with hH
  have cH : Continuous H := (havg k (Fin p)).cont (Fin p → Ad k) (fun y x => F0 (quadraticBasisCombination X x y)) (cF0.comp (continuous_zz X))
  have pH : Per H := by
    intro η y
    show avg (fun x => F0 (quadraticBasisCombination X x (ra η + y))) = avg fun x => F0 (quadraticBasisCombination X x y)
    congr 1; ext x
    rw [zz_ra_add_eq_ra_add_zz]; exact pF0 _ _
  have hcf : ∀ ξ : Fin p → k, cf H ξ = avg fun w => F0 w * conj (psi (algebraMap k' _ X.c * (ra (algebraMap k k' ∘ ξ) ⬝ᵥ w))) := by
    intro ξ
    rw [Hav (Fin p) (fun w => F0 w * conj (psi (algebraMap k' _ X.c * (ra (algebraMap k k' ∘ ξ) ⬝ᵥ w))))
      (cF0.mul (cont_chr hpsi X.c _)) (fun η w => by
      show F0 (ra η + w) * conj (psi (algebraMap k' _ X.c * (ra (algebraMap k k' ∘ ξ) ⬝ᵥ (ra η + w)))) = _
      rw [pF0, psi_per hpsi])]
    unfold cf
    congr 1; ext y
    rw [hH, ← avg_mul_const]
    congr 1; ext x
    show _ = F0 (quadraticBasisCombination X x y) * conj (psi (algebraMap k' _ X.c * (ra (algebraMap k k' ∘ ξ) ⬝ᵥ quadraticBasisCombination X x y)))
    rw [psi_mul_rational_dotProduct_zz hpsi X hc]
  have hcf0 : cf H 0 = 0 := by
    rw [hcf]
    have : (fun w => F0 w * conj (psi (algebraMap k' _ X.c * (ra (algebraMap k k' ∘ (0 : Fin p → k)) ⬝ᵥ w)))) = F0 := by
      ext w
      have : ra (algebraMap k k' ∘ (0 : Fin p → k)) = (0 : Fin p → Ad k') := by ext i; simp [ra]
      rw [this, zero_dotProduct, mul_zero, psi_zero hpsi, map_one, mul_one]
    rw [this]
    exact h3 k' n X.c φ hφ p g hp0 hp
  have hcf1 : ∀ ξ : NonzeroVector k p, cf H ξ.1 = co X.c (p - 1) φ (rat (up hp.le (GeneralLinearFieldInclusion k k' p (rep ξ.1))) * g) := by
    intro ξ
    rw [hcf, ← (h2 k' n X.c φ hφ.1 p).2.2 hp (GeneralLinearFieldInclusion k k' p (rep ξ.1)) g hp0,
      (((hmat k p).map k' (algebraMap k k')).2.2.2 (rep ξ.1)).1, (hrep k n p hp.le hp0).1 ξ.1 ξ.2]
  have hr : ∀ ξ ∉ Set.range (Subtype.val : NonzeroVector k p → Fin p → k), cf H ξ = 0 := by
    intro ξ hξ
    by_cases h0 : ξ = 0
    · rw [h0, hcf0]
    · exact absurd ⟨⟨ξ, h0⟩, rfl⟩ hξ
  have hs' : Summable fun ξ => ‖cf H ξ‖ := by
    rw [← Subtype.val_injective.summable_iff (fun ξ hξ => by rw [hr ξ hξ, norm_zero])]
    refine hs.congr fun ξ => ?_
    simp only [Function.comp, hcf1]
  have hh := hfour k (Fin p) H cH pH hs' 0
  simp only [dotProduct_zero, psi_zero hpsi, mul_one] at hh
  rw [← Subtype.val_injective.hasSum_iff hr] at hh
  have e0 : H 0 = avg fun x : Fin p → Ad k => co X.c p φ (col p (X.ι ∘ x) * g) := by
    rw [hH]; simp only [zz_zero_right, hF0]
  rw [← e0]
  have e1 : (fun ξ : NonzeroVector k p => co X.c (p - 1) φ (rat (up hp.le (GeneralLinearFieldInclusion k k' p (rep ξ.1))) * g)) =
      (fun ξ => cf H ξ) ∘ (Subtype.val : NonzeroVector k p → Fin p → k) := funext fun ξ => (hcf1 ξ).symm
  rw [e1]; exact hh

end GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
