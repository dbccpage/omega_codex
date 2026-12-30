import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Basic
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open scoped Matrix

theorem ext_red : ReductionProperty p := by
  intro X I _ _ a H ν B hD
  classical
  obtain ⟨hHo, hRep, hν⟩ := hD
  set S : Submodule ℤ_[p] (I → ℤ_[p]) := Submodule.span ℤ_[p] (Set.range ν) with hSdef
  have hmem : ∀ y, ν y ∈ ext_sat S := fun y => ext_le_sat S (Submodule.subset_span ⟨y, rfl⟩)
  have hSst : ∀ σ ∈ H, ∀ z ∈ S, B σ *ᵥ z ∈ S := by
    intro σ hσ z hz
    have hle : S ≤ S.comap (Matrix.mulVecLin (B σ)) := by
      rw [hSdef, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      show B σ *ᵥ ν y ∈ Submodule.span ℤ_[p] (Set.range ν)
      have e : B σ *ᵥ ν y = ν (a σ y) := by
        funext i; rw [hν σ hσ y i]; rfl
      rw [e]; exact Submodule.subset_span ⟨_, rfl⟩
    exact hle hz
  have hLst : ∀ σ ∈ H, ∀ z ∈ ext_sat S, B σ *ᵥ z ∈ ext_sat S := by
    rintro σ hσ z ⟨c, hc, hz⟩
    exact ⟨c, hc, by rw [← Matrix.mulVec_smul]; exact hSst σ hσ _ hz⟩
  have hLst' : ∀ σ ∈ H, ∀ z ∈ ext_sat S, Matrix.mulVecLin (B σ) z ∈ ext_sat S := by
    intro σ hσ z hz; rw [Matrix.mulVecLin_apply]; exact hLst σ hσ z hz
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[p] I) (ext_sat S)
  have hsum : ∀ (x : ext_sat S) (i : I),
      (x : I → ℤ_[p]) i = ∑ l, (b l : I → ℤ_[p]) i * b.repr x l := by
    intro x i
    conv_lhs => rw [← b.sum_repr x]
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨m, fun y => ⇑(b.repr ⟨ν y, hmem y⟩),
    fun σ => if hσ : σ ∈ H then LinearMap.toMatrix b b
      ((Matrix.mulVecLin (B σ)).restrict (hLst' σ hσ)) else 1,
    fun i l => (b l : I → ℤ_[p]) i, ⟨hHo, ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro σ hσ τ hτ
    try dsimp only
    rw [dif_pos hσ, dif_pos hτ, dif_pos (H.mul_mem hσ hτ), ← LinearMap.toMatrix_mul]
    refine congrArg (LinearMap.toMatrix b b) (LinearMap.ext fun x => Subtype.ext ?_)
    simp [hRep.1 σ hσ τ hτ, Matrix.mulVec_mulVec]
  · intro k
    filter_upwards [hRep.2 k] with σ h hσ l l'
    try dsimp only
    rw [dif_pos hσ, LinearMap.toMatrix_apply]
    have hd := h hσ
    have e : B σ *ᵥ (b l' : I → ℤ_[p]) - (b l' : I → ℤ_[p]) = (B σ - 1) *ᵥ (b l' : I → ℤ_[p]) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hdiv : ∀ i, (p : ℤ_[p]) ^ k ∣ (B σ *ᵥ (b l' : I → ℤ_[p]) - (b l' : I → ℤ_[p])) i := by
      intro i
      rw [e]
      show _ ∣ ∑ j, (B σ - 1) i j * (b l' : I → ℤ_[p]) j
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hd i j) _
    choose w hw using hdiv
    have e2 : (p : ℤ_[p]) ^ k • w = B σ *ᵥ (b l' : I → ℤ_[p]) - (b l' : I → ℤ_[p]) := by
      funext i; rw [hw i]; rfl
    have hwm : w ∈ ext_sat S := by
      refine ext_sat_div (pow_ne_zero k hp0) ?_
      rw [e2]; exact (ext_sat S).sub_mem (hLst σ hσ _ (b l').2) (b l').2
    have e3 : (Matrix.mulVecLin (B σ)).restrict (hLst' σ hσ) (b l') =
        b l' + (p : ℤ_[p]) ^ k • (⟨w, hwm⟩ : ext_sat S) := by
      apply Subtype.ext
      show B σ *ᵥ (b l' : I → ℤ_[p]) = (b l' : I → ℤ_[p]) + (p : ℤ_[p]) ^ k • w
      rw [e2]; abel
    rw [e3, map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Matrix.one_apply, Finsupp.single_apply]
    refine ⟨b.repr ⟨w, hwm⟩ l, ?_⟩
    by_cases hll : l = l'
    · subst hll; simp
    · simp [hll, Ne.symm hll]
  · intro σ hσ y l
    try dsimp only
    rw [dif_pos hσ]
    have e : (⟨ν (a σ y), hmem (a σ y)⟩ : ext_sat S) =
        (Matrix.mulVecLin (B σ)).restrict (hLst' σ hσ) ⟨ν y, hmem y⟩ := by
      apply Subtype.ext
      show ν (a σ y) = B σ *ᵥ ν y
      funext i; rw [hν σ hσ y i]; rfl
    rw [e, ← LinearMap.toMatrix_mulVec_repr b b]
    rfl
  · intro y i
    exact hsum ⟨ν y, hmem y⟩ i
  · intro σ hσ i l
    try dsimp only
    rw [dif_pos hσ]
    simp only [LinearMap.toMatrix_apply]
    rw [← hsum]
    rfl
  · have hZ : ∀ z ∈ S, ∀ hz' : z ∈ ext_sat S, ⇑(b.repr ⟨z, hz'⟩) ∈
        Submodule.span ℤ_[p] (Set.range fun y => ⇑(b.repr ⟨ν y, hmem y⟩)) := by
      intro z hz
      rw [hSdef] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, rfl⟩ := hx
        intro _
        exact Submodule.subset_span ⟨y, rfl⟩
      | zero =>
        intro hz'
        have e : (⟨0, hz'⟩ : ext_sat S) = 0 := rfl
        rw [e, map_zero, Finsupp.coe_zero]; exact Submodule.zero_mem _
      | add x y hx hy ihx ihy =>
        intro hz'
        have e : (⟨x + y, hz'⟩ : ext_sat S) = ⟨x, ext_le_sat S hx⟩ + ⟨y, ext_le_sat S hy⟩ := rfl
        rw [e, map_add, Finsupp.coe_add]
        exact Submodule.add_mem _ (ihx _) (ihy _)
      | smul r x hx ih =>
        intro hz'
        have e : (⟨r • x, hz'⟩ : ext_sat S) = r • ⟨x, ext_le_sat S hx⟩ := rfl
        rw [e, map_smul, Finsupp.coe_smul]
        exact Submodule.smul_mem _ r (ih _)
    have hc : ∀ l, ∃ c : ℤ_[p], c ≠ 0 ∧
        (fun j => padicIntToComplexPadic p ((c • Pi.single l (1 : ℤ_[p]) : Fin m → ℤ_[p]) j)) ∈
          Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (b.repr ⟨ν y, hmem y⟩ l)) := by
      intro l
      obtain ⟨c, hc0, hcS⟩ := (b l).2
      refine ⟨c, hc0, ?_⟩
      apply padicIntToComplexPadic_mem_span
      have h1 := hZ _ hcS (Submodule.smul_mem _ c (b l).2)
      have e : (⟨c • (b l : I → ℤ_[p]), Submodule.smul_mem _ c (b l).2⟩ : ext_sat S) = c • b l := rfl
      rw [e, map_smul, b.repr_self, Finsupp.coe_smul, Finsupp.single_eq_pi_single] at h1
      exact h1
    rw [eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin m)).span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨c, hc0, h⟩ := hc l
    have e : (fun j => padicIntToComplexPadic p ((c • Pi.single l (1 : ℤ_[p]) : Fin m → ℤ_[p]) j)) =
        padicIntToComplexPadic p c • (Pi.basisFun ℂ_[p] (Fin m) l) := by
      funext j; by_cases hj : j = l <;> simp [hj]
    rw [e] at h
    have hc' : padicIntToComplexPadic p c ≠ 0 := fun h0 => hc0 (padicIntToComplexPadic_injective₂ p (by rw [h0]; simp))
    have h2 := Submodule.smul_mem _ (padicIntToComplexPadic p c)⁻¹ h
    rwa [inv_smul_smul₀ hc'] at h2

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
