import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.GradedKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.LeafModuleProperties

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}

def rowFunctional (ψ : Fin R → LeafSeriesFractionField m CC) : (Fin R → PS m CC) →ₗ[PS m CC] LeafSeriesFractionField m CC where
  toFun x := ∑ r, ψ r * ik (x r)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

def integralRowFunctional (u : Fin R → PS m CC) : (Fin R → PS m CC) →ₗ[PS m CC] PS m CC where
  toFun x := ∑ r, u r * x r
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

theorem rowFunctional_apply (ψ : Fin R → LeafSeriesFractionField m CC) (x : Fin R → PS m CC) : rowFunctional ψ x = ∑ r, ψ r * ik (x r) := rfl
theorem integralRowFunctional_apply (u x : Fin R → PS m CC) : integralRowFunctional u x = ∑ r, u r * x r := rfl

theorem rowFunctional_integral (u x : Fin R → PS m CC) : rowFunctional (fun r => ik (u r)) x = ik (integralRowFunctional u x) := by
  simp [rowFunctional_apply, integralRowFunctional_apply]

theorem rowFunctional_sub (ψ φ : Fin R → LeafSeriesFractionField m CC) (x : Fin R → PS m CC) : rowFunctional (ψ - φ) x = rowFunctional ψ x - rowFunctional φ x := by
  simp [rowFunctional_apply, sub_mul]

theorem rowFunctional_add (ψ φ : Fin R → LeafSeriesFractionField m CC) (x : Fin R → PS m CC) : rowFunctional (ψ + φ) x = rowFunctional ψ x + rowFunctional φ x := by
  simp [rowFunctional_apply, add_mul, Finset.sum_add_distrib]

theorem rowFunctional_smul (c : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) (x : Fin R → PS m CC) :
    rowFunctional (c • ψ) x = c * rowFunctional ψ x := by
  simp [rowFunctional_apply, Finset.mul_sum, mul_assoc]

theorem rowFunctional_sum {ι : Type} [Fintype ι] (c : ι → LeafSeriesFractionField m CC) (ψ : ι → Fin R → LeafSeriesFractionField m CC) (x : Fin R → PS m CC) :
    rowFunctional (∑ i, c i • ψ i) x = ∑ i, c i * rowFunctional (ψ i) x := by
  simp only [rowFunctional_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable (L : LeafModule₂ p CC m h R f)

def k2_Th : (Fin R → PS m CC) →+ (Fin R → PS m CC) where
  toFun x := fun r => WeightedEulerOperator L.w (x r) + ∑ l, L.T r l * x l
  map_zero' := by ext1 r; simp [seriesEuler_zero]
  map_add' x y := by
    ext1 r
    simp only [Pi.add_apply, seriesEuler_add, mul_add, Finset.sum_add_distrib]
    ring

def k2_N : Submodule (PS m CC) (Fin R → PS m CC) := Submodule.span (PS m CC) (Set.range L.ρ)

theorem k2_Th_apply (x : Fin R → PS m CC) (r : Fin R) : k2_Th L x r = WeightedEulerOperator L.w (x r) + ∑ l, L.T r l * x l := rfl

theorem k2_Th_smul (t : PS m CC) (x : Fin R → PS m CC) : k2_Th L (t • x) = WeightedEulerOperator L.w t • x + t • k2_Th L x := by
  ext1 r
  simp only [k2_Th_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, seriesEuler_mul, mul_add, Finset.mul_sum]
  rw [add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by ring

theorem rowFunctional_sen (ψ : Fin R → LeafSeriesFractionField m CC) (x : Fin R → PS m CC) :
    rowFunctional (L.LeafThetaConnection ψ) x = EulerDerivationFractionField L.w (rowFunctional ψ x) - rowFunctional ψ (k2_Th L x) := by
  simp only [rowFunctional_apply, LeafModule₂.LeafThetaConnection, k2_Th_apply, fractionEuler_sum, fractionEuler_mul, fractionEuler_toFraction, map_add, map_sum, map_mul, sub_mul,
    mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r l => ψ l * ik (L.T l r) * ik (x r))]
  simp only [mul_assoc]
  ring

theorem k2_rho_mem (k : Fin f) : L.ρ k ∈ k2_N L := Submodule.subset_span ⟨k, rfl⟩

theorem k2_N_ker {A : Type} [AddCommGroup A] [Module (PS m CC) A] (g : (Fin R → PS m CC) →ₗ[PS m CC] A)
    (hg : ∀ k, g (L.ρ k) = 0) {x : Fin R → PS m CC} (hx : x ∈ k2_N L) : g x = 0 :=
  (Submodule.span_le (p := LinearMap.ker g)).mpr (by rintro _ ⟨k, rfl⟩; exact hg k) hx

theorem k2_W1_iff (ψ : Fin R → LeafSeriesFractionField m CC) : ψ ∈ L.W1 ↔ ∀ k, rowFunctional ψ (L.ρ k) = 0 := by
  refine ⟨fun hψ k => ?_, fun hψ => Submodule.subset_span hψ⟩
  induction hψ using Submodule.span_induction with
  | mem x hx => exact hx k
  | zero => simp [rowFunctional_apply]
  | add x y _ _ hx hy => rw [rowFunctional_add, hx, hy, add_zero]
  | smul c x _ hx => rw [rowFunctional_smul, hx, mul_zero]

variable {L}

theorem k2_Th_N (H : torsionPointLeafProperties L) {x : Fin R → PS m CC} (hx : x ∈ k2_N L) : k2_Th L x ∈ k2_N L := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨μ, -, hμ⟩ := H.ρth k
    rw [show k2_Th L (L.ρ k) = μ • L.ρ k from funext hμ]
    exact Submodule.smul_mem _ _ (k2_rho_mem L k)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x hx0 hx =>
    rw [k2_Th_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx0) (Submodule.smul_mem _ _ hx)

theorem k2_d_N (H : torsionPointLeafProperties L) {x : Fin R → PS m CC} (hx : x ∈ k2_N L) : integralRowFunctional L.d x = 0 :=
  k2_N_ker L _ (fun k => by rw [← H.dρ k, integralRowFunctional_apply]; simp only [mul_comm]) hx

theorem k2_d_Th (H : torsionPointLeafProperties L) (x : Fin R → PS m CC) : integralRowFunctional L.d (k2_Th L x) = WeightedEulerOperator L.w (integralRowFunctional L.d x) := by
  simp only [integralRowFunctional_apply, k2_Th_apply, seriesEuler_sum, seriesEuler_mul, ← H.auxiliaryDerivationDatum, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [add_comm, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mem_span_d_of_rowFunctional_eq_zero (hd : ∃ r, L.d r ≠ 0) (ψ : Fin R → LeafSeriesFractionField m CC)
    (hψ : ∀ x, integralRowFunctional L.d x = 0 → rowFunctional ψ x = 0) : ψ ∈ L.W0 := by
  classical
  obtain ⟨r, hr⟩ := hd
  refine Submodule.mem_span_singleton.mpr ⟨ψ r / ik (L.d r), funext fun s => ?_⟩
  have := hψ (fun i => (if i = s then L.d r else 0) - if i = r then L.d s else 0)
    (by simp [integralRowFunctional_apply, mul_sub, Finset.sum_sub_distrib, mul_comm (L.d s)])
  simp only [rowFunctional_apply, map_sub, mul_sub, apply_ite ik, map_zero, mul_ite, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  have h2 := toFraction_ne_zero hr
  simp only [Pi.smul_apply, smul_eq_mul, LeafModule₂.dK]
  field_simp
  linear_combination -this

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
