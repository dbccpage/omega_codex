import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.KoszulCochains.Pole

namespace ArtinSoluble.C.Zeta
variable {K : Type} [Field K] [NumberField K] {Cn Mx T : Set (Pl K)} {A X : Type} [CommGroup A] [Zero X]

theorem Ray.isTest (χ : Ray T A) (hT : T.Finite) (hC : Cn ⊆ T) (hM : Mx ⊆ Cn) (hS : (T \ Cn).Nonempty) {N : ℕ}
    (hN : ∀ v ∈ Mx, ∀ x ∈ UnitsAt Cn, χ.loc v x ^ N = 1) (f : A → X) (a : Pl K →₀ ℤ) :
    IsTest Cn Mx N (χ.test Cn f a) := by
  have hW := (hT.subset (Set.diff_subset (t := Cn))).coe_toFinset
  have h0 : Function.extend (MonoidAlgebra.of ℤ A) f 0 0 = 0 := Function.extend_apply' _ _ _ (by simp)
  rw [KoszulCochains.test_eq χ _ hC hW (by simpa using hS) _ h0 (MonoidAlgebra.of_injective.extend_apply f 0)]
  exact ((KoszulCochains.isPeriodicBoundedSupport_phi χ _ hC (KoszulCochains.smCon χ (hT.subset hC) hN) (fun v h => (hW.le h).2) a).map _ h0).isTest
    fun w h => (em' (w ∈ T)).imp_right fun k => hW.ge ⟨k, h⟩

theorem Ray.pull_test (χ : Ray T A) (hT : T.Finite) (hC : Cn ⊆ T) (f : A → X) (a : Pl K →₀ ℤ) (g : UnitsAt Cn)
    (hg : g.1 ∈ UnitsAt Set.univ) : pull g (χ.test Cn f a) = χ.test Cn f a := by
  classical
  ext ⟨x, y⟩
  obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
  · simp [pull, Ray.test]
  change χ.test Cn f a (↑(g.1 * x), g * y) = _
  refine dite_congr (by simp [-Units.val_mul, KoszulCochains.ord_eq, KoszulCochains.mem_unitsAt.1 hg]) (fun _ => ?_) fun _ => rfl
  simp only [Units.mk0_val, Subgroup.coe_mul, map_mul, div_div]
  rw [finprod_mem_mul_distrib (hT.subset Set.diff_subset), finprod_mem_mul_distrib (hT.subset hC), mul_mul_mul_comm,
    KoszulCochains.prod_loc χ hT hC fun v _ => hg v trivial, one_mul]

theorem exists_classes (hC : Cn.Finite) : ∃ R, IsClasses Cn R := by
  exact (KoszulCochains.exists_reps (D := ∅) (by simpa)).imp fun _ h => h.1.isClasses

theorem IsCochain.pole {F : Type} [NormedField F] [IsUltrametricDist F] [CharZero F] {n r : ℕ} {C : ℕ → ℝ} {ρ : F}
    {L : Kˣ → Fin (n + 1) → F} {E} (hE : IsCochain Cn Mx C ρ L E) (hT : T.Finite) (hC : Cn ⊆ T) (hM : Mx ⊆ Cn)
    (u : Fin n → UnitsAt Cn) (hu : IsUnitBasis ∅ fun i => (u i).1) (S : Fin (r + 1) → Pl K) (inj : Function.Injective S)
    (hS : Set.range S = T \ Cn) :
    ∃ (R : Finset (Pl K →₀ ℤ)) (x : Fin (n + 1) ⊕ Fin r → Kˣ) (s : ℤˣ), IsClasses Cn R ∧ IsUnitBasis (T \ Cn) x ∧
      ∀ (A : Type) [CommGroup A] (χ : Ray T A), (∀ v ∈ Mx, ∀ x ∈ UnitsAt Cn, χ.loc v x = 1) →
      ∀ (f ℓ : A → F) (c : F) (δ : ℝ), (∀ a b, ‖diff f r a b - c * ∏ i, ℓ (a i)‖ ≤ δ) →
        ‖∑ a ∈ R, E u (χ.test Cn f a) - c * (s : ℤ) * (classNo (T \ Cn) * ρ *
          (Matrix.of fun i => Sum.elim (L (x i)) fun j => ℓ (χ.loc (S j.succ) (x i))).det)‖ ≤
            C 1 * δ / ‖((n + 1 + r).factorial : F)‖ ^ 2 := by
  obtain ⟨R, x, s, hR, hx, H⟩ := KoszulCochains.pole hE hT hC u hu S inj hS
  refine ⟨R, x, s, hR, hx, fun A _ χ hχ f ℓ c δ hf => ?_⟩
  have := H A χ hχ f ℓ c δ hf
  exact this.trans (le_div_self ((norm_nonneg _).trans this) (pow_pos (by simp [Nat.factorial_ne_zero]) _)
    (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)))

end ArtinSoluble.C.Zeta
