import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Module MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {O G : Type} [Group O] [TopologicalSpace O] [Pf O] [Monoid G] [TopologicalSpace G] [T1Space G] (t : O →* G) (c : Continuous t)
include c
theorem nf_gen {g : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g 0 O) (h : ∀ i, t (Sum.elim S.a S.b i) = 1) (x : O) : t x = 1 := by
  by_contra n
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((isOpen_compl_singleton (x := t x)).preimage c) (by simpa using Ne.symm n)
  let N := U.toSubgroup ⊔ t.ker
  have o : IsOpen (N : Set O) := Subgroup.isOpen_mono le_sup_left U.isOpen
  have := Subgroup.quotient_finite_of_isOpen N o
  have := QuotientGroup.discreteTopology o
  obtain ⟨e, he⟩ := S.pro ⟨N, o⟩
  have m : ∀ i, QuotientGroup.mk' N (Sum.elim S.a S.b i) = 1 := fun i => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right (h i))
  have := (S.univ (O ⧸ N) (.of_card he) 1 1 1 (by simp [CuspidalExtension.rel])).unique (y₁ := QuotientGroup.mk' N) (y₂ := 1)
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun i => m (.inl i), fun i => m (.inr i), fun i => i.elim0⟩ ⟨.const 1, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨v, hv, k, hk, e⟩ := (Subgroup.mem_sup_of_normal_right).1 ((QuotientGroup.eq_one_iff (N := N) x).1 (DFunLike.congr_fun this x))
  exact u hv (by rw [← e, map_mul, show t k = 1 from hk, mul_one]; rfl)
theorem nf_lat {d : ℕ} (l : O →ₜ* Multiplicative (Fin d → ℤ_[p])) (s : Function.Surjective l) (h : ∀ x, (l x = 1 → t x = 1) ∧ ∀ i, l x = ofAdd (Pi.single i 1) → t x = 1) (x : O) : t x = 1 := by
  let A := (t.ker.map l.toMonoidHom).toAddSubgroup'
  have k : IsClosed (A : Set (Fin d → ℤ_[p])) := (((isClosed_singleton.preimage c).isCompact.image l.continuous).isClosed)
  have : toAdd (l x) ∈ A := by
    rw [← Finset.univ_sum_single (toAdd (l x))]
    refine sum_mem fun i _ => PadicInt.denseRange_natCast.induction_on (p := fun r => (Pi.single i r : Fin d → ℤ_[p]) ∈ A) (toAdd (l x) i) (k.preimage (continuous_single i)) fun n => ?_
    obtain ⟨y, e⟩ := s (ofAdd (Pi.single i 1))
    have : Pi.single i 1 ∈ A := ⟨y, (h y).2 i e, e⟩
    simpa [← Pi.single_smul'] using A.nsmul_mem this n
  obtain ⟨y, hy, e⟩ := this
  have := (h (x * y⁻¹)).1 (by rw [map_mul, map_inv, show l y = l x from e, mul_inv_cancel])
  rw [← inv_mul_cancel_right x y, map_mul, this, show t y = 1 from hy, mul_one]
end
section
variable {o K : Type} [CommRing o] [Field K] (ι : o →+* K) (d : ℕ)
def nfL : MvPowerSeries (Fin d) o →+ Dual K (Fin d → K) := .mk' (fun u => ∑ k, ι (constantCoeff (CompatibilityTheory.MvPowerSeries.pderiv o k u)) • LinearMap.proj k) fun u v => by
  simp [add_smul, Finset.sum_add_distrib]
def quadraticPartHom (y : Fin d → K) : MvPowerSeries (Fin d) o →+ K := .mk' (fun u => (∑ k, nfL ι d (CompatibilityTheory.MvPowerSeries.pderiv o k u) y * y k) / 2) fun u v => by
  simp [add_mul, Finset.sum_add_distrib, add_div]
variable {d}
theorem nf_l (u y) : nfL ι d u y = ∑ k, ι (constantCoeff (CompatibilityTheory.MvPowerSeries.pderiv o k u)) * y k := by simp [nfL]
theorem nf_h1 (u v y) : nfL ι d (u * v) y = ι (constantCoeff u) * nfL ι d v y + ι (constantCoeff v) * nfL ι d u y := by
  simp [nf_l, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
theorem nf_h2 [CharZero K] (u v y) (a : ι (constantCoeff u) = 0) (b : ι (constantCoeff v) = 0) : quadraticPartHom ι d y (u * v) = nfL ι d u y * nfL ι d v y := by
  have : ∀ u v, ∑ k, ι (constantCoeff (CompatibilityTheory.MvPowerSeries.pderiv o k u)) * nfL ι d v y * y k = nfL ι d u y * nfL ι d v y := fun u v => by
    rw [nf_l ι u, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp [quadraticPartHom, nf_h1, a, b, add_mul, Finset.sum_add_distrib, this, mul_comm (nfL ι d v y)]
theorem nf_x (i y) : nfL ι d (1 + X i) y = y i := by simp [nf_l, pderiv_X, Pi.single_apply, apply_ite]
end
end ProPGrothendieck.MarkedExtensions₂.B
