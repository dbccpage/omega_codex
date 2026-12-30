import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.Gluing
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]

theorem exists_heisenberg_hom_base_point {n : ℕ} {x : Fin n → F} {i i' : F →* D} {t : Fin n → D} {c0 : Fin n}
    (hUP : doubleUniversalProperty p x i i' t c0) (hi : Continuous i) (hi' : Continuous i') (ht0 : t c0 = 1)
    (hit : ∀ c, i (x c) = t c * i' (x c) * (t c)⁻¹) (hPD : AbsoluteGrothendieck.SecondMomentDistributions.ProP p D)
    {W : Subgroup D} (hWo : IsOpen (W : Set D)) {U : Subgroup F}
    {r : D →* F} (hr : Continuous r) (hri : ∀ f, r (i f) = f) (hWr : ∀ w ∈ W, r w ∈ U)
    {k : ℕ} {Θ : U →* heisenbergZModPow₂ p k} (hΘ : IsLocallyConstant Θ)
    (hΘc : ∀ c (f : F) (m : ℤ) (h : f⁻¹ * x c ^ m * f ∈ U), Θ ⟨_, h⟩ = 1)
    {l : D → ℤ_[p]} (hl : IsHom p W l) (hΘb : ∀ u : U, (Θ u).b = PadicInt.toZModPow k (l (i u)))
    (hlc : ∀ c (f : F) (m : ℤ), f⁻¹ * x c ^ m * f ∈ U →
      PadicInt.toZModPow k (l (i (f⁻¹ * x c ^ m * f))) = 0) :
    ∃ η' : W →* heisenbergZModPow₂ p k, IsLocallyConstant η' ∧
      (∀ w : W, (η' w).b = PadicInt.toZModPow k (l w)) ∧
      (∀ (u : U) (h : i u ∈ W), (η' ⟨i u, h⟩).a = (Θ u).a) ∧
      ∀ (s : D) (d : F) (h : s * i d * s⁻¹ ∈ W), (η' ⟨_, h⟩).a = 0 ∨
        ∃ (f : F) (hf : f⁻¹ * d * f ∈ U), (η' ⟨_, h⟩).a = (Θ ⟨_, hf⟩).a := by
  classical
  obtain ⟨h0, hc0, h0i, hpush⟩ := exists_glued_hom_of_double p hUP hi hi' ht0 hit hPD hWo hr hri hWr hΘ hΘc hl hΘb hlc
  have hσs : ∀ q, ((imageCosetSection i W q : D) : D ⧸ W) = q := imageCosetSection_coe i W
  have hσ0 : imageCosetSection i W ((1 : D) : D ⧸ W) = 1 := imageCosetSection_one i W
  have hfst : ∀ (d : D) (q : D ⧸ W), ((h0 d : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (q, 1)).1 = d • q := by
    intro d q
    have := congrArg (fun w : monomialPermSubgroup D (D ⧸ W) (Multiplicative (ZMod (p ^ k))) =>
      ((w : Equiv.Perm ((D ⧸ W) × Multiplicative (ZMod (p ^ k)))) (q, 1)).1) (DFunLike.congr_fun hpush d)
    simp only [MonoidHom.comp_apply, monomialPermMap_apply, inducedMonomialHom_apply] at this
    exact this
  have happ : ∀ (d : D) (q : D ⧸ W) (a : heisenbergZModPow₂ p k),
      (h0 d : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (q, a) = (d • q, ((h0 d : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (q, 1)).2 * a) := by
    intro d q a; rw [monomialPermSubgroup_eqv, hfst]
  have hW0 : ∀ w ∈ W, w • ((1 : D) : D ⧸ W) = ((1 : D) : D ⧸ W) := fun w hw => smul_one_coset_of_mem W w hw
  let η' : W →* heisenbergZModPow₂ p k :=
    { toFun := fun w => ((h0 w : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2
      map_one' := by simp
      map_mul' := fun w w' => by
        show ((h0 ((w * w' : W) : D) : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2 =
          ((h0 w : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2 * ((h0 w' : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2
        rw [Subgroup.coe_mul, map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, happ (w' : D) ((1 : D) : D ⧸ W) 1,
          hW0 _ w'.2, happ (w : D) ((1 : D) : D ⧸ W), mul_one] }
  have hη' : ∀ w : W, η' w = ((h0 w : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2 := fun _ => rfl
  refine ⟨η', ?_, fun w => ?_, fun u h => ?_, fun s d h => ?_⟩
  · have h1 : IsLocallyConstant (fun w : W => h0 (w : D)) :=
      (IsLocallyConstant.iff_continuous _).2 (hc0.comp continuous_subtype_val)
    exact h1.comp (fun e : monomialPermSubgroup D (D ⧸ W) (heisenbergZModPow₂ p k) => ((e : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2)
  · have := congrArg (fun e : monomialPermSubgroup D (D ⧸ W) (Multiplicative (ZMod (p ^ k))) =>
      ((e : Equiv.Perm ((D ⧸ W) × Multiplicative (ZMod (p ^ k)))) (((1 : D) : D ⧸ W), 1)).2) (DFunLike.congr_fun hpush (w : D))
    simp only [MonoidHom.comp_apply, monomialPermMap_apply, inducedMonomialHom_apply, mul_one] at this
    rw [inducedActionCocycle_V W (imageCosetSection i W) hσs hσ0] at this
    exact Multiplicative.ofAdd.injective this
  · rw [hη', h0i, splicedMonomialHom_apply, monomialPermMk_apply, mul_one]
    unfold splicedCocycle
    rw [if_pos (cuspidalDouble_O_one i W)]
    have e1 := inducedActionCocycle_V W (imageCosetSection i W) hσs hσ0 (retractionPullbackHom r hWr Θ) ⟨i u, h⟩
    show (inducedActionCocycle W (imageCosetSection i W) hσs (retractionPullbackHom r hWr Θ) ((⟨i u, h⟩ : W) : D) ((1 : D) : D ⧸ W)).a = _
    rw [e1, retractionPullbackHom_apply]
    congr 2
    exact Subtype.ext (hri u)
  · set q1 := s⁻¹ • ((1 : D) : D ⧸ W) with hq1
    have hq' : i d • q1 = q1 := by
      have e : (s * i d * s⁻¹) • ((1 : D) : D ⧸ W) = ((1 : D) : D ⧸ W) := hW0 _ h
      rw [hq1, ← mul_smul, show i d * s⁻¹ = s⁻¹ * (s * i d * s⁻¹) by group, mul_smul, e]
    have hinv : ((h0 s : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (q1, 1)).2 * ((h0 s⁻¹ : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2 = 1 := by
      have := congrArg (fun e : monomialPermSubgroup D (D ⧸ W) (heisenbergZModPow₂ p k) => ((e : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2)
        (map_mul h0 s s⁻¹)
      simp only [mul_inv_cancel, map_one, Subgroup.coe_mul, Equiv.Perm.mul_apply] at this
      rw [happ s⁻¹ ((1 : D) : D ⧸ W) 1, mul_one, happ s] at this
      exact this.symm
    have hval : η' ⟨_, h⟩ = ((h0 s : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (q1, 1)).2 * (splicedCocycle i W (retractionPullbackHom r hWr Θ)
        (heisenbergMiddleHom p hl k) d q1 * ((h0 s⁻¹ : Equiv.Perm ((D ⧸ W) × heisenbergZModPow₂ p k)) (((1 : D) : D ⧸ W), 1)).2) := by
      rw [hη']
      simp only [map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply]
      rw [happ s⁻¹ ((1 : D) : D ⧸ W) 1, mul_one, h0i, splicedMonomialHom_apply, monomialPermMk_apply, happ s, ← hq1, hq']
    have ha : (η' ⟨_, h⟩).a = (splicedCocycle i W (retractionPullbackHom r hWr Θ) (heisenbergMiddleHom p hl k) d q1).a := by
      rw [hval, eq_inv_of_mul_eq_one_right hinv]
      simp only [Hs_mul_a, Hs_inv_a]
      ring
    rw [ha]
    unfold splicedCocycle
    split_ifs with hO
    · right
      obtain ⟨f0, hf0⟩ := sig_O i W hO
      have hm := inducedActionCocycle_mem W (imageCosetSection i W) hσs (i d) q1
      have e2 : r ((imageCosetSection i W (i d • q1))⁻¹ * i d * imageCosetSection i W q1) = f0⁻¹ * d * f0 := by
        rw [hq', hf0, map_mul, map_mul, map_inv, hri, hri]
      have hf : f0⁻¹ * d * f0 ∈ U := by rw [← e2]; exact hWr _ hm
      refine ⟨f0, hf, ?_⟩
      show (retractionPullbackHom r hWr Θ ⟨_, hm⟩).a = _
      rw [retractionPullbackHom_apply]
      congr 2
      exact Subtype.ext e2
    · left; rfl
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
