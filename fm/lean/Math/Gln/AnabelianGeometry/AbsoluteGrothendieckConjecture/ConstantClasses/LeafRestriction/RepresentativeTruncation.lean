import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

def levelMonomialSubmonoid (n : ℕ) : Submonoid S.Ainf where
  carrier := {x | ∃ a ∈ S.lat n, ∃ f ∈ S.PolydiscTateAlgebra ⊤, x = S.mono a f}
  one_mem' := ⟨0, zero_mem _, 1, one_mem _, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, f, hf, rfl⟩ ⟨b, hb, g, hg, rfl⟩
    refine ⟨a + b, add_mem ha hb, f * g, mul_mem hf hg, ?_⟩
    unfold W4Base.mono
    rw [← map_mul, AddMonoidAlgebra.single_mul_single]

theorem A_ind (n : ℕ) (P : S.Ainf → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hneg : ∀ x, P x → P (-x)) (hmono : ∀ a ∈ S.lat n, ∀ f ∈ S.PolydiscTateAlgebra ⊤, P (S.mono a f)) :
    ∀ x ∈ S.A n ⊤, P x := by
  intro x hx
  have hx' : x ∈ Subring.closure ((levelMonomialSubmonoid S n : Submonoid S.Ainf) : Set S.Ainf) := hx
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at hx'
  clear hx
  induction hx' using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hy
    exact hmono a ha f hf
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | neg y _ hy => exact hneg y hy

open Classical in
def latticeTruncationToPlane (c : Fin S.g → K) (n : ℕ) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+ IteratedPowerSeries K :=
  (Finsupp.liftAddHom fun a => if a ∈ S.lat n then
    ((leafGroupRingToPlane S c : _ →+ IteratedPowerSeries K)).comp (AddMonoidAlgebra.singleAddHom a) else 0).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

open Classical in
theorem latticeTruncationToPlane_eq_sum (c : Fin S.g → K) (n : ℕ) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    latticeTruncationToPlane S c n y = ∑ a ∈ y.coeff.support,
      if a ∈ S.lat n then leafRingToPlane S c (S.mono a (y.coeff a)) else 0 := by
  show Finsupp.liftAddHom _ y.coeff = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

open Classical in
theorem latticeTruncationToPlane_single (c : Fin S.g → K) (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    latticeTruncationToPlane S c n (AddMonoidAlgebra.single a f) =
      if a ∈ S.lat n then leafGroupRingToPlane S c (AddMonoidAlgebra.single a f) else 0 := by
  show Finsupp.liftAddHom _ (Finsupp.single a f) = _
  rw [Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

theorem latticeTruncationToPlane_single_mul (c : Fin S.g → K) (n : ℕ) {t : padicRationalSpace p S.h} (ht : t ∈ S.lat n) (g : S.PS)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    latticeTruncationToPlane S c n (AddMonoidAlgebra.single t g * y) = leafGroupRingToPlane S c (AddMonoidAlgebra.single t g) * latticeTruncationToPlane S c n y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
  | single a f =>
    rw [latticeTruncationToPlane_single, AddMonoidAlgebra.single_mul_single, latticeTruncationToPlane_single, ← AddMonoidAlgebra.single_mul_single, map_mul]
    by_cases ha : a ∈ S.lat n
    · rw [if_pos ha, if_pos (add_mem ht ha)]
    · rw [if_neg ha, if_neg (fun h => ha ((add_mem_cancel_left ht).1 h)), mul_zero]

theorem latticeTruncationToPlane_rel_mul (c : Fin S.g → K) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    ∀ z ∈ Ideal.span S.rel, ∀ y, latticeTruncationToPlane S c n (z * y) = 0 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    intro y
    have h0 : leafGroupRingToPlane S c z = 0 := (RingHom.mem_ker).1 (span_rel_le_ker_leafGroupRingToPlane S c (Ideal.subset_span hz))
    obtain ⟨t, ht, rfl⟩ := hz
    rw [sub_mul, map_sub, latticeTruncationToPlane_single_mul S c n (hT ht), latticeTruncationToPlane_single_mul S c n (zero_mem _), ← sub_mul, ← map_sub, h0, zero_mul]
  | zero => intro y; simp
  | add z z' _ _ h h' => intro y; rw [add_mul, map_add, h, h', add_zero]
  | smul r z _ h => intro y; rw [smul_eq_mul, mul_comm r z, mul_assoc, h]

theorem psi_A (c : Fin S.g → K) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    ∀ x ∈ S.A n ⊤, (∃ y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h), (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧
      Ideal.Quotient.mk _ y = x) ∧ ∀ y, Ideal.Quotient.mk _ y = x → latticeTruncationToPlane S c n y = leafRingToPlane S c x := by
  have key : ∀ x ∈ S.A n ⊤, ∃ y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h), (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧
      Ideal.Quotient.mk _ y = x ∧ latticeTruncationToPlane S c n y = leafRingToPlane S c x := by
    refine A_ind S n _ ⟨0, fun a => zero_mem _, map_zero _, by simp⟩ ?_ ?_ ?_
    · rintro x x' ⟨y, h1, h2, h3⟩ ⟨y', h1', h2', h3'⟩
      exact ⟨y + y', fun a => add_mem (h1 a) (h1' a), by rw [map_add, h2, h2'], by rw [map_add, map_add, h3, h3']⟩
    · rintro x ⟨y, h1, h2, h3⟩
      exact ⟨-y, fun a => neg_mem (h1 a), by rw [map_neg, h2], by rw [map_neg, map_neg, h3]⟩
    · intro a ha f hf
      refine ⟨AddMonoidAlgebra.single a f, fun b => ?_, rfl, by rw [latticeTruncationToPlane_single, if_pos ha]; rfl⟩
      classical
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hf
      · exact zero_mem _
  intro x hx
  obtain ⟨y0, h1, h2, h3⟩ := key x hx
  refine ⟨⟨y0, h1, h2⟩, fun y hy => ?_⟩
  have h := latticeTruncationToPlane_rel_mul S c hT (y - y0) (Ideal.Quotient.eq.1 (hy.trans h2.symm)) 1
  rw [mul_one, map_sub, sub_eq_zero] at h
  rw [h, h3]

end
end AbsoluteGrothendieck.ConstantClassPlane.Rho
