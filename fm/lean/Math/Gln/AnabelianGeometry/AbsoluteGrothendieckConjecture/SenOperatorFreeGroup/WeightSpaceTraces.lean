import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Assembly

namespace AbsoluteGrothendieck.SenOperatorFreeProP.WeightSpaceTraces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

theorem galExists_of (hTH : TH_Cut p) : GaloisSenConjOperatorsExist p := by
  intro H0 F _ _ _ _ _ _ ρ hG N hN hNo d
  obtain ⟨-, ⟨Th, hTh⟩, -, -, hC⟩ := hTH H0 F ρ hG N hN hNo
  obtain ⟨⟨c, hc⟩, -, -⟩ := hC d
  exact ⟨Th, c, hTh, hc⟩

theorem sub_mul_basis (s : Finset ℂ_[p]) (i : ℂ_[p]) (hi : i ∈ s) :
    (X - C i) * Lagrange.basis s id i =
      C (∏ j ∈ s.erase i, (i - j)⁻¹) * ∏ j ∈ s, (X - C j) := by
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [← Finset.mul_prod_erase s (fun j => X - C j) hi, Finset.prod_mul_distrib, map_prod]
  simp only [id]
  ring

theorem trace_poly_zero {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
    (Th c : Module.End ℂ_[p] M) (P : ℂ_[p][X]) (h0 : P.eval 0 = 0)
    (hj : ∀ j : ℕ, 1 ≤ j → LinearMap.trace ℂ_[p] M (Th ^ j * c) = 0) :
    LinearMap.trace ℂ_[p] M (aeval Th P * c) = 0 := by
  rw [aeval_eq_sum_range, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [smul_mul_assoc, map_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : P.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact h0
    simp [this]
  · rw [hj n hn, smul_zero]

theorem weightSpaceTraceVanishing_of_galoisTheoryStatement (hGal : GaloisTheoryStatement p) (hTH : TH_Cut p) : GaloisWeightSpaceTraceVanishing p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG N hN hNo k d Th c e hk hTh hc he1 he0 hmiss
  obtain ⟨-, -, -, ⟨S, hS⟩, -⟩ := hTH H0 F ρ hG N hN hNo
  set s : Finset ℂ_[p] := insert 0 (S.image fun k : ℤ => (k : ℂ_[p])) with hs
  have hkill : aeval Th (∏ j ∈ s, (X - C j)) = 0 := by
    have h1 := hS Th hTh
    by_cases h0 : (0 : ℂ_[p]) ∈ S.image fun k : ℤ => (k : ℂ_[p])
    · rw [hs, Finset.insert_eq_of_mem h0, Finset.prod_image]
      · exact h1
      · intro a _ b _ hab
        exact Int.cast_injective (α := ℂ_[p]) hab
    · rw [hs, Finset.prod_insert h0, Finset.prod_image, map_mul, h1, mul_zero]
      intro a _ b _ hab
      exact Int.cast_injective (α := ℂ_[p]) hab
  have hsum : ∀ φ, φ = ∑ i ∈ s, aeval Th (Lagrange.basis s id i) φ := by
    intro φ
    have h := Lagrange.sum_basis (s := s) (v := id) (Set.injOn_id _) ⟨0, Finset.mem_insert_self _ _⟩
    have : (∑ i ∈ s, aeval Th (Lagrange.basis s id i)) φ = φ := by
      rw [← map_sum, h, map_one]; rfl
    exact this.symm.trans (LinearMap.sum_apply _ _ _)
  have heig : ∀ i ∈ s, ∀ φ, Th (aeval Th (Lagrange.basis s id i) φ) =
      i • aeval Th (Lagrange.basis s id i) φ := by
    intro i hi φ
    have h := congrArg (fun P => aeval Th P φ) (sub_mul_basis p s i hi)
    simp only [map_mul, map_sub, aeval_X, aeval_C, hkill, mul_zero, LinearMap.zero_apply,
      Module.End.mul_apply, LinearMap.sub_apply] at h
    rw [sub_eq_zero] at h
    rw [h]; rfl
  have he : e = if (k : ℂ_[p]) ∈ s then aeval Th (Lagrange.basis s id (k : ℂ_[p])) else 0 := by
    ext1 φ
    conv_lhs => rw [hsum φ]
    rw [map_sum]
    have hterm : ∀ i ∈ s, e (aeval Th (Lagrange.basis s id i) φ) =
        if i = (k : ℂ_[p]) then aeval Th (Lagrange.basis s id i) φ else 0 := by
      intro i hi
      split_ifs with hik
      · apply he1; rw [heig i hi φ, hik]
      · exact he0 i _ hik (heig i hi φ)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (k : ℂ_[p])]
    split_ifs <;> simp
  have hgal : ∀ j : ℕ, 1 ≤ j → LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (Th ^ j * c) = 0 :=
    fun j hj => (hGal H0 F ρ hG N hN hNo j d Th c hj hTh hc hmiss).2
  rw [he]
  split_ifs with hks
  · refine trace_poly_zero p Th c _ ?_ hgal
    have := Lagrange.eval_basis_of_ne (s := s) (v := id) (i := (k : ℂ_[p])) (j := 0)
      (by exact_mod_cast hk) (Finset.mem_insert_self _ _)
    simpa using this
  · simp

end
end AbsoluteGrothendieck.SenOperatorFreeProP.WeightSpaceTraces
