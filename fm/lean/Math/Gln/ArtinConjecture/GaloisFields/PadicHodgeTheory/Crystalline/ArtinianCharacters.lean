import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Crystalline.ArtinianMatrices
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Crystalline

set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.G
open scoped Topology

namespace ArtinGaloisProofs.CrystallineTensorDual
noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {R : Type} [CommRing R] [Algebra (Qp p) R]

theorem deg_pow {g : Γ p} (h : Deg g 0 0) (n : ℕ) : Deg (g ^ n) 0 0 := by
  have : IsUltrametricDist (Qp p) := .of_normedAlgebra ℚ_[p]
  have h' : ∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := fun x hx => by simpa using h x hx
  suffices k : ∀ x : Qp p, ‖x‖ ≤ 1 → ‖(g ^ n) x - x‖ < 1 from fun x hx => by simpa using k x hx
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hy : ‖(g ^ n) x‖ ≤ 1 := by
      rw [← sub_add_cancel ((g ^ n) x) x]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih x hx).le hx)
    rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((g ^ n) x) x]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h' _ hy) (ih x hx))

theorem pow_mem_nhds {s : Set (Γ p)} (hs : s ∈ 𝓝 (1 : Γ p)) (g : Γ p) : ∃ n, 0 < n ∧ g ^ n ∈ s := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
  have : Finite (Γ p ⧸ E.fixingSubgroup) :=
    E.fixingSubgroup.quotient_finite_of_isOpen E.fixingSubgroup_isOpen
  obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := E.fixingSubgroup)
    (Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩) g
  exact ⟨n, hn, hE h⟩

variable [Module.Finite (Qp p) R]

theorem mulR_rep {c : Γ p → R} (h1 : c 1 = 1) (hm : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b) (hc : CoordinatewiseContinuousOn H c) :
    IsRep H fun g => LinearMap.mulLeft (Qp p) (c g) := by
  refine ⟨LinearMap.ext fun v => ?_, fun a ha b hb => LinearMap.ext fun v => ?_, fun φ v => ?_⟩
  · show c 1 * v = v
    rw [h1, one_mul]
  · show c (a * b) * v = c a * (c b * v)
    rw [hm a ha b hb, mul_assoc]
  · exact co_mul hc (co_const v) φ

theorem crys_unip [IsLocalRing R] {r : R →ₐ[Qp p] Qp p} (ho : IsOpen (H : Set (Γ p))) {c : Γ p → R}
    (h1 : c 1 = 1) (hm : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b) (hc : CoordinatewiseContinuousOn H c) (hr : ∀ g ∈ H, r (c g) = 1)
    (hev : ∀ᶠ g in 𝓝 (1 : Γ p), g ∈ H → Deg g 0 0 → c g = 1) :
    IsCrys H fun g => LinearMap.mulLeft (Qp p) (c g) := by
  refine crys_unr ho (mulR_rep h1 hm hc) fun g hg hd => ?_
  obtain ⟨n, hn, hs⟩ := pow_mem_nhds hev g
  have hp : ∀ k, c (g ^ k) = c g ^ k := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, pow_succ, hm _ (H.pow_mem hg k) _ hg, ih]
  have e : c g ^ n = 1 := (hp n).symm.trans (hs (H.pow_mem hg n) (deg_pow hd n))
  have u : IsUnit (∑ i ∈ Finset.range n, c g ^ i) := by
    by_contra hu
    have hmax : RingHom.ker r = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r fun x => ⟨algebraMap _ R x, r.commutes x⟩)
    have : ∑ i ∈ Finset.range n, c g ^ i ∈ RingHom.ker r := hmax ▸ (IsLocalRing.mem_maximalIdeal _).2 hu
    rw [RingHom.mem_ker, map_sum] at this
    simp only [map_pow, hr g hg, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact (Nat.cast_ne_zero (R := Qp p)).2 hn.ne' this
  have k := geom_sum_mul (c g) n
  rw [e, sub_self, u.mul_right_eq_zero, sub_eq_zero] at k
  rw [k]
  exact LinearMap.ext fun v => one_mul v

omit [Module.Finite (Qp p) R] in
theorem crys_prod_char {ι : Type} (ho : IsOpen (H : Set (Γ p))) (s : Finset ι) {μ : ι → Γ p → (Qp p)ˣ}
    (h : ∀ i ∈ s, IsCrys H (ofChar (μ i))) : IsCrys H (ofChar (∏ i ∈ s, μ i)) := by
  classical
  induction s using Finset.induction with
  | empty => exact crys_congr (crys_triv ho) fun g _ => LinearMap.ext fun x => by simp [ofChar_app]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact crys_char_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem crys_scale {U : Type} [AddCommGroup U] [Module (Qp p) U] [Module.Finite (Qp p) U] {μ : Γ p → (Qp p)ˣ}
    {T T' : Γ p → Module.End (Qp p) U} (h : IsCrys H (ofChar μ)) (hT : IsCrys H T)
    (e : ∀ g ∈ H, ∀ u, T' g u = (μ g : Qp p) • T g u) : IsCrys H T' := by
  refine crys_bilin h hT (LinearMap.lsmul (Qp p) U) ?_ fun g hg x u => ?_
  · exact eq_top_iff.2 fun v _ => Submodule.subset_span ⟨1, v, one_smul _ v⟩
  · simp only [LinearMap.lsmul_apply, ofChar_app, map_smul, e g hg, smul_smul, mul_comm]

theorem crys_mulR_mul {c d : Γ p → R} (hc : IsCrys H fun g => LinearMap.mulLeft (Qp p) (c g))
    (hd : IsCrys H fun g => LinearMap.mulLeft (Qp p) (d g)) :
    IsCrys H fun g => LinearMap.mulLeft (Qp p) (c g * d g) := by
  refine crys_bilin hc hd (LinearMap.mul (Qp p) R) ?_ fun g _ x y => ?_
  · exact eq_top_iff.2 fun v _ => Submodule.subset_span ⟨1, v, one_mul v⟩
  · show c g * d g * (x * y) = c g * x * (d g * y)
    ring

theorem crys_mulR_inv {c d : Γ p → R} (hc : IsCrys H fun g => LinearMap.mulLeft (Qp p) (c g))
    (e : ∀ g ∈ H, c g * d g = 1) : IsCrys H fun g => LinearMap.mulLeft (Qp p) (d g) := by
  have hmat : IsCrys H (ofMatrix fun g => Matrix.of fun _ _ : Fin 1 => c g) :=
    crys_quot hc (LinearMap.pi fun _ => LinearMap.id)
      (fun v => ⟨v 0, funext fun i => congrArg v (Subsingleton.elim 0 i)⟩)
      fun g _ u => funext fun i => by simp [ofMatrix, Matrix.mulVec, dotProduct]
  have hd := ArtinSoluble.Main.CrystallineBoundaryPoints.crys_dual hmat (r' := fun g => Matrix.of fun _ _ : Fin 1 => d g) fun g hg => by
    ext i j
    simp [Matrix.mul_apply, e g hg, Subsingleton.elim i j, Matrix.one_apply]
  exact crys_quot hd (LinearMap.proj 0) (fun x => ⟨fun _ => x, rfl⟩) fun g _ u => by
    simp [ofMatrix, Matrix.vecMul, dotProduct, mul_comm]

end
end ArtinGaloisProofs.CrystallineTensorDual
