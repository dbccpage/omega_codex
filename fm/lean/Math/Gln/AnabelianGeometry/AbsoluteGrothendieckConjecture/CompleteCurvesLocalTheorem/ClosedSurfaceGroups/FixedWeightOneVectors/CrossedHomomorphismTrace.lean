import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.SemidirectProduct

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [CommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [TotallyDisconnectedSpace Γ]

theorem hc_cross {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hP : ProP p Γ) (hS : SurfSys p ⊤ g a b) (π : Γ →* Q)
    (hπ : Continuous π) (hs : Function.Surjective π) (k : ℕ) (hk : ∀ q : Q, q ^ p ^ k = 1) (Sb : Subgroup Q)
    [Fintype Sb] (l : Γ → ℤ_[p]) (hl : Continuous l) (ha : ∀ x y, l (x * y) = l x + l y) :
    ∃ D : Γ → Q → ℤ_[p], Continuous D ∧ (∀ x y q, D (x * y) q = D x q + D y (q * π x)) ∧
      ∀ x q, ∑ t : Sb, D x (t * q) = (p : ℤ_[p]) ^ k * l x := by
  obtain ⟨β, hβ⟩ := hc_beta (O := ℤ_[p]) Sb
  let e : Fin g ⊕ Fin g → Q := Sum.elim (fun i => π (a i)) fun i => π (b i)
  have he : Subgroup.closure (Set.range e) = ⊤ := by
    have := AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation.eq_top_of_isClosed_of_surface_generators_mem p hP hS ((Subgroup.closure (Set.range e)).comap π)
      (by rw [Subgroup.coe_comap]; exact (isClosed_discrete _).preimage hπ) (fun j => Subgroup.subset_closure ⟨.inl j, rfl⟩)
      fun j => Subgroup.subset_closure ⟨.inr j, rfl⟩
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨x, rfl⟩ := hs q
    exact (this ▸ Subgroup.mem_top x : x ∈ (Subgroup.closure (Set.range e)).comap π)
  obtain ⟨κ, hκ, hE⟩ := hc_alg Sb e he (p ^ k) hk
    (fun q => ∑ i, (l (a i) * (β q - β (q * π (b i))) + l (b i) * (β (q * π (a i)) - β q))) fun q => by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc, hβ, sub_self,
        mul_zero, add_zero]
  let A : Fin g → hc_P p Q := fun i =>
    ((fun q => (p : ℤ_[p]) ^ k * l (a i) * β q + κ (.inr i) q, π (a i)) : (Q → ℤ_[p]) × Q)
  let B : Fin g → hc_P p Q := fun i =>
    ((fun q => (p : ℤ_[p]) ^ k * l (b i) * β q - κ (.inl i) q, π (b i)) : (Q → ℤ_[p]) × Q)
  have A1 : ∀ i q, (A i).1 q = (p : ℤ_[p]) ^ k * l (a i) * β q + κ (.inr i) q := fun _ _ => rfl
  have B1 : ∀ i q, (B i).1 q = (p : ℤ_[p]) ^ k * l (b i) * β q - κ (.inl i) q := fun _ _ => rfl
  have A2 : ∀ i, (A i).2 = π (a i) := fun _ => rfl
  have B2 : ∀ i, (B i).2 = π (b i) := fun _ => rfl
  obtain ⟨r2, r1⟩ := hc_list g (fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹) fun i => by
    simp only [hc_m2, hc_i2]
    rw [mul_comm (A i).2, mul_inv_cancel_right, mul_inv_cancel]
  have c1 : ∀ q x y : Q, q * (x * y) * x⁻¹ = q * y := fun q x y => by
    rw [mul_comm x, ← mul_assoc, mul_inv_cancel_right]
  have c2 : ∀ q x y : Q, q * (x * y * x⁻¹) * y⁻¹ = q := fun q x y => by
    rw [mul_comm x, mul_inv_cancel_right, mul_inv_cancel_right]
  obtain ⟨t, htc, hta, htb⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_surfLim p a b hS (hc_P p Q) (hc_prop k hk) A B
    (hc_eq (fun q => by
      have := hE q
      simp only [Fintype.sum_sum_type, e, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Nat.cast_pow,
        ← Finset.sum_add_distrib] at this
      rw [r1, hc_o1, ← sub_eq_zero.2 this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc_m1, hc_m2, hc_i1, hc_i2, c1, c2, A1, B1, A2, B2]
      ring) r2)
  have t2 : ∀ x, (t x).2 = π x := fun x => by
    have := AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation.eq_top_of_isClosed_of_surface_generators_mem p hP hS ((hc_snd.comp t).eqLocus π)
      (isClosed_eq (f := fun x => (t x).2) (hc_cs.comp htc) hπ) (fun j => congrArg Prod.snd (hta j))
      fun j => congrArg Prod.snd (htb j)
    exact (this ▸ Subgroup.mem_top x : x ∈ (hc_snd.comp t).eqLocus π)
  have Dm : ∀ x y q, (t (x * y)).1 q = (t x).1 q + (t y).1 (q * π x) := fun x y q => by
    rw [map_mul, hc_m1, t2]
  have l1 : l 1 = 0 := by simpa using ha 1 1
  let M : Subgroup Γ :=
    { carrier := {x | ∀ q, ∑ s : Sb, (t x).1 (s * q) = (p : ℤ_[p]) ^ k * l x}
      one_mem' := fun q => by simp [hc_o1, l1]
      mul_mem' := fun {x y} hx hy q => by
        simp only [Dm, Finset.sum_add_distrib, mul_assoc, hx q, hy (q * π x), ha, mul_add]
      inv_mem' := fun {x} hx q => by
        have h := ha x x⁻¹
        rw [mul_inv_cancel, l1] at h
        simp only [map_inv, hc_i1, Finset.sum_neg_distrib, mul_assoc, hx (q * (t x).2⁻¹)]
        linear_combination (p : ℤ_[p]) ^ k * h }
  have hM := AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation.eq_top_of_isClosed_of_surface_generators_mem p hP hS M (by
      show IsClosed {x | ∀ q, ∑ s : Sb, (t x).1 (s * q) = (p : ℤ_[p]) ^ k * l x}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun q => isClosed_eq (continuous_finsetSum _ fun s _ =>
        (continuous_apply _).comp (continuous_semidirect_fst₂.comp htc)) (continuous_const.mul hl))
    (fun j q => by simp only [hta, A1, Finset.sum_add_distrib, ← Finset.mul_sum, hβ, hκ _ q, mul_one, add_zero])
    fun j q => by simp only [htb, B1, Finset.sum_sub_distrib, ← Finset.mul_sum, hβ, hκ _ q, mul_one, sub_zero]
  exact ⟨fun x => (t x).1, continuous_semidirect_fst₂.comp htc, Dm, fun x => (hM ▸ Subgroup.mem_top x : x ∈ M)⟩
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
