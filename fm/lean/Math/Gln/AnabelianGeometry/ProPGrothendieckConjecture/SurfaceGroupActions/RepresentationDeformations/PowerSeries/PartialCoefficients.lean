import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions

section
variable {σ τ R : Type} [CommRing R]

def partialCoeff (J : τ →₀ ℕ) : MvPowerSeries (σ ⊕ τ) R →+ MvPowerSeries σ R where
  toFun f I := f (Finsupp.sumElim I J)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem partialCoeff_apply (J : τ →₀ ℕ) (f : MvPowerSeries (σ ⊕ τ) R) (I : σ →₀ ℕ) :
    partialCoeff J f I = f (Finsupp.sumElim I J) := rfl

theorem mapDomain_inl_eq_sumElim (I : σ →₀ ℕ) : I.mapDomain Sum.inl = Finsupp.sumElim I (0 : τ →₀ ℕ) := by
  rw [Finsupp.sumElim_eq_add, Finsupp.mapDomain_zero, add_zero]

theorem partialCoeff_mul_of_lower_eq_zero (J : τ →₀ ℕ) (f h : MvPowerSeries (σ ⊕ τ) R)
    (hf : ∀ J' < J, ∀ I, f (Finsupp.sumElim I J') = 0) :
    partialCoeff J (f * h) = partialCoeff J f * partialCoeff 0 h := by
  classical
  refine MvPowerSeries.ext fun I => ?_
  rw [MvPowerSeries.coeff_mul]
  change MvPowerSeries.coeff (Finsupp.sumElim I J) (f * h) = _
  rw [MvPowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => (Finsupp.sumElim x.1 J, Finsupp.sumElim x.2 0)) ?_ ?_ ?_ ?_
  · intro x hx _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← Finsupp.sumElim_add, hx, add_zero]
  · intro x _ _ y _ _ hxy
    simp only [Prod.mk.injEq] at hxy
    refine Prod.ext (Finsupp.ext fun a => ?_) (Finsupp.ext fun a => ?_)
    · simpa using DFunLike.congr_fun hxy.1 (Sum.inl a)
    · simpa using DFunLike.congr_fun hxy.2 (Sum.inl a)
  · intro y hy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have hf1 : MvPowerSeries.coeff y.1 f ≠ 0 := left_ne_zero_of_mul hne
    obtain ⟨a, c, e1⟩ : ∃ a c, y.1 = Finsupp.sumElim a c :=
      ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain y.1).symm⟩
    obtain ⟨b, d, e2⟩ : ∃ b d, y.2 = Finsupp.sumElim b d :=
      ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain y.2).symm⟩
    rw [e1, e2, ← Finsupp.sumElim_add] at hy
    have hr : ∀ t, c t + d t = J t := fun t => by
      simpa using DFunLike.congr_fun hy (Sum.inr t)
    have hl : a + b = I := Finsupp.ext fun t => by
      simpa using DFunLike.congr_fun hy (Sum.inl t)
    have hcJ : c = J := by
      by_contra hc
      have hlt : c < J := lt_of_le_of_ne (Finsupp.le_def.2 fun t => by have := hr t; omega) hc
      exact hf1 (by rw [e1, MvPowerSeries.coeff_apply]; exact hf c hlt a)
    have hd : d = 0 := Finsupp.ext fun t => by
      have := hr t
      rw [hcJ] at this
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    rw [e1, e2, hcJ, hd] at hne
    refine ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr hl, hne, ?_⟩
    exact Prod.ext (by rw [e1, hcJ]) (by rw [e2, hd])
  · intro x _ _
    rfl

theorem partialCoeff_mul_of_lower_eq_zero_right (J : τ →₀ ℕ) (f h : MvPowerSeries (σ ⊕ τ) R)
    (hf : ∀ J' < J, ∀ I, f (Finsupp.sumElim I J') = 0) :
    partialCoeff J (h * f) = partialCoeff 0 h * partialCoeff J f := by
  rw [mul_comm, partialCoeff_mul_of_lower_eq_zero J f h hf, mul_comm]

theorem map_partialCoeff_matrix_mul {n : Type} [Fintype n] (J : τ →₀ ℕ) (A B : Matrix n n (MvPowerSeries (σ ⊕ τ) R))
    (hA : ∀ J' < J, ∀ I k l, A k l (Finsupp.sumElim I J') = 0) :
    (A * B).map (partialCoeff J) = A.map (partialCoeff J) * B.map (partialCoeff 0) ∧
      (B * A).map (partialCoeff J) = B.map (partialCoeff 0) * A.map (partialCoeff J) := by
  constructor
  · refine Matrix.ext fun k l => ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun m _ => partialCoeff_mul_of_lower_eq_zero J _ _ fun J' h I => hA J' h I k m
  · refine Matrix.ext fun k l => ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun m _ => partialCoeff_mul_of_lower_eq_zero_right J _ _ fun J' h I => hA J' h I m l

end

theorem mi_of_rp : FamiliesDerivationsFromGenerators → FamilyMinors := by
  intro _ p _ X σ n _ _ _ _ ρ0 _ τ _ ρ D D0 _ hr hd _ hsc hinn
  classical
  obtain ⟨o⟩ : Nonempty n := inferInstance
  obtain ⟨s, Z, hs, hZ⟩ := hinn
  obtain ⟨Z', hZ1, hZo⟩ : ∃ Z' : Matrix n n (PS p (σ ⊕ τ)),
      (∀ q, s • D q = Z' * ρ q - ρ q * Z') ∧ Z' o o = 0 := by
    refine ⟨Z - Matrix.scalar n (Z o o), fun q => ?_, ?_⟩
    · rw [hZ q, sub_mul, mul_sub,
        (Matrix.scalar_commute (Z o o) (fun r => Commute.all _ r) (ρ q)).eq]
      abel
    · rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, sub_self]
  have hS : ({J : τ →₀ ℕ | ∃ I, s (Finsupp.sumElim I J) ≠ 0 ∨
      ∃ k l, Z' k l (Finsupp.sumElim I J) ≠ 0} : Set (τ →₀ ℕ)).Nonempty := by
    obtain ⟨K, hK⟩ := Function.ne_iff.mp hs
    refine ⟨K.comapDomain Sum.inr Sum.inr_injective.injOn,
      Set.mem_ofPred_eq.mpr ⟨K.comapDomain Sum.inl Sum.inl_injective.injOn, Or.inl ?_⟩⟩
    rw [Finsupp.comapDomain_sumElim_comapDomain]
    exact hK
  obtain ⟨J, hJS, hJ⟩ := wellFounded_lt.has_min _ hS
  have hlow : ∀ J' < J, ∀ I, s (Finsupp.sumElim I J') = 0 ∧
      ∀ k l, Z' k l (Finsupp.sumElim I J') = 0 := by
    intro J' hJ' I
    by_contra hc
    refine hJ J' (Set.mem_ofPred_eq.mpr ⟨I, ?_⟩) hJ'
    by_contra hc'
    exact hc ⟨not_not.mp fun h1 => hc' (Or.inl h1), fun k l => not_not.mp fun h1 => hc' (Or.inr ⟨k, l, h1⟩)⟩
  have hsm : ∀ J' < J, ∀ I, s (Finsupp.sumElim I J') = 0 := fun J' h I => (hlow J' h I).1
  have hρ0 : ∀ q, (ρ q).map (partialCoeff 0) = ρ0 q := fun q =>
    Matrix.ext fun k l => MvPowerSeries.ext fun I => by
      show ρ q k l (Finsupp.sumElim I 0) = ρ0 q k l I
      rw [hr q k l I, mapDomain_inl_eq_sumElim]
  have hD0 : ∀ q, (D q).map (partialCoeff 0) = D0 q := fun q =>
    Matrix.ext fun k l => MvPowerSeries.ext fun I => by
      show D q k l (Finsupp.sumElim I 0) = D0 q k l I
      rw [hd q k l I, mapDomain_inl_eq_sumElim]
  have key : ∀ q, partialCoeff J s • D0 q = Z'.map (partialCoeff J) * ρ0 q - ρ0 q * Z'.map (partialCoeff J) := by
    intro q
    have hm := map_partialCoeff_matrix_mul J Z' (ρ q) (fun J' h I k l => (hlow J' h I).2 k l)
    have e := congrArg (partialCoeff J).mapMatrix (hZ1 q)
    simp only [map_sub, AddMonoidHom.mapMatrix_apply] at e
    rw [hm.1, hm.2, hρ0] at e
    rw [← e, ← hD0 q]
    exact Matrix.ext fun k l => (partialCoeff_mul_of_lower_eq_zero J s (D q k l) hsm).symm
  refine ⟨partialCoeff J s, Z'.map (partialCoeff J), fun h0 => ?_, key⟩
  have hc : ∀ q, Z'.map (partialCoeff J) * ρ0 q = ρ0 q * Z'.map (partialCoeff J) := fun q => by
    have := key q
    rw [h0, zero_smul] at this
    exact sub_eq_zero.mp this.symm
  obtain ⟨t, ht⟩ := hsc _ hc
  have ht0 : t = 0 := by
    have := congrFun (congrFun ht o) o
    rw [Matrix.map_apply, hZo, map_zero, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at this
    exact this.symm
  rw [ht0, map_zero] at ht
  obtain ⟨I, hI⟩ := hJS
  rcases hI with h | ⟨k, l, h⟩
  · exact h (congrFun h0 I)
  · exact h (congrFun (congrFun (congrFun ht k) l) I)

end ProPGrothendieck.SurfaceGroupOuterActions
