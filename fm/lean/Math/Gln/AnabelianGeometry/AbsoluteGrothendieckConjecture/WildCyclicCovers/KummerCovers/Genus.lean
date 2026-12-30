import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.KummerCovers.Unramified
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.KummerCovers.KummerExtensions

namespace AbsoluteGrothendieck.WildCyclicCovers.Cy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem genus_kummer_cover_eq {y : F'} {f : F} {N : ℕ} {E : Dv k F} {ω : k} {s : F' ≃ₐ[F] F'} (hN : N ≠ 0)
    (hy : y ^ N = algebraMap F F' f) (hf0 : f ≠ 0) (hf : ∀ V : Place k F, ord V f = N * E V) (hE : deg E = 0)
    (hω : IsPrimitiveRoot ω N) (hs : s y = algebraMap k F' ω * y) (b : Module.Basis (Fin N) F F')
    (hb : ∀ n : Fin N, b n = y ^ (n : ℕ)) {g : ℤ} (hg : IsRiemannGenus k F g) : IsRiemannGenus k F' (N * (g - 1) + 1) := by
  classical
  have hr : Module.finrank F F' = N := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hy0 : y ≠ 0 := fun e => hf0 (by simpa [e, hN] using hy.symm)
  have he : ∀ (P : Place k F') (V : Place k F) (t : F), P.1.comap (algebraMap F F') = V.1 → IsUnif V t →
      (1 : ℤ) = ord P (algebraMap F F' t) := fun P V t h ht => (ord_algebraMap_unif_eq_one_of_kummer_cover hN hy hf0 hf hω hs hr h ht).symm
  have ho : ∀ (P : Place k F') (a : F), ord P (algebraMap F F' a) = ord (restrictedPlace (F := F) P) a := fun P a => by
    obtain ⟨t, ht⟩ := exists_isUnif_thm (restrictedPlace (F := F) P)
    rw [ord_aux (comap_eq_restrictedPlace P) ht a, ← he P _ t rfl ht, one_mul]
  have hoy : ∀ P : Place k F', ord P y = E (restrictedPlace (F := F) P) := fun P => by
    obtain ⟨t, ht⟩ := exists_isUnif_thm (restrictedPlace (F := F) P)
    rw [ord_kummer_generator hN hy hf (comap_eq_restrictedPlace P) ht, ← he P _ t rfl ht, one_mul]
  have hab : ∀ V : Place k F, ∃ P : Place k F', restrictedPlace P = V := fun V => by
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    have h := (fund_one F' V t ht).2.2
    by_contra hn
    have h1 : {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun V' hV' => hn ⟨V', comap_eq_iff_restrictedPlace_eq.1 hV'⟩
    rw [h1, finsum_mem_empty] at h
    omega
  obtain ⟨γ, hγ⟩ := riemann (k := k) (F := F')
  obtain ⟨P₀⟩ := exists_place (k := k) (F := F)
  have hg0 := isGenus_nonneg hg
  have hγ0 := isGenus_nonneg hγ
  set D : Dv k F := Finsupp.single P₀ (2 * g + 2 * γ) with hD
  have hdD : deg D = 2 * g + 2 * γ := deg_single _ _
  obtain ⟨h1, h2⟩ := pull_aux (k := k) (F := F) (F' := F') restrictedPlace comap_eq_restrictedPlace (fun _ => 1) he D D.hasFiniteSupport
  let D' : Dv k F' := Finsupp.ofSupportFinite _ h1
  have hD' : ∀ P : Place k F', D' P = D (restrictedPlace P) := fun P => one_mul _
  have hdeg : deg D' = N * deg D := by
    rw [deg_eq_finsum, deg_eq_finsum, ← hr, ← h2]
    rfl
  have hmem : ∀ (n : ℕ) (a : F), algebraMap F F' a * y ^ n ∈ RiemannRochSubmodule₅ D' ↔ a ∈ RiemannRochSubmodule₅ (D + (n : ℤ) • E) := fun n a => by
    by_cases ha : a = 0
    · simp [ha]
    have ha' : algebraMap F F' a ≠ 0 := by simpa using ha
    rw [mem_riemannRochSpace, mem_riemannRochSpace, or_iff_right ha, or_iff_right (mul_ne_zero ha' (pow_ne_zero n hy0))]
    have h3 : ∀ P : Place k F', -D' P ≤ ord P (algebraMap F F' a * y ^ n) ↔
        -(D + (n : ℤ) • E) (restrictedPlace P) ≤ ord (restrictedPlace (F := F) P) a := fun P => by
      rw [ord_mul P ha' (pow_ne_zero n hy0), ord_pow, ho, hoy, hD', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      constructor <;> intro h <;> linarith
    refine ⟨fun h V => ?_, fun h P => (h3 P).2 (h _)⟩
    obtain ⟨P, rfl⟩ := hab V
    exact (h3 P).1 (h P)
  have hst : ∀ z ∈ RiemannRochSubmodule₅ D', s z ∈ RiemannRochSubmodule₅ D' := fun z hz => by
    by_cases h0 : z = 0
    · simp [h0]
    have h0' : s z ≠ 0 := by simpa using h0
    rw [mem_riemannRochSpace, or_iff_right h0] at hz
    refine (mem_riemannRochSpace _ _).2 (Or.inr fun P => ?_)
    obtain ⟨a, ha, e⟩ := exists_ord_eq (restrictedPlace (F := F) P) (D (restrictedPlace P))
    have ha' : algebraMap F F' a ≠ 0 := by simpa using ha
    have h3 : algebraMap F F' a * z ∈ (placeComapAlgEquiv P s).1 := by
      have := hz (placeComapAlgEquiv P s)
      rw [hD', placeComapAlgEquiv_below] at this
      rw [mem_iff_ord, ord_mul _ ha' h0, ho, placeComapAlgEquiv_below, e]
      linarith
    rw [placeComapAlgEquiv_mem, map_mul, s.commutes, mem_iff_ord, ord_mul _ ha' h0', ho, e] at h3
    rw [hD']
    linarith
  let Φ : (∀ n : Fin N, RiemannRochSubmodule₅ (D + ((n : ℕ) : ℤ) • E)) →ₗ[k] F' :=
    { toFun := fun a => ∑ n : Fin N, algebraMap F F' (a n) * y ^ (n : ℕ)
      map_add' := fun a a' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc] }
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun a ha => funext fun n => Subtype.ext
    (Fintype.linearIndependent_iff.1 b.linearIndependent (fun m : Fin N => (a m : F)) (by
      refine Eq.trans ?_ ha
      exact Finset.sum_congr rfl fun m _ => by rw [hb, Algebra.smul_def]) n)
  have hran : LinearMap.range Φ = RiemannRochSubmodule₅ D' := by
    refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨a, rfl⟩
      change ∑ n : Fin N, algebraMap F F' (a n) * y ^ (n : ℕ) ∈ RiemannRochSubmodule₅ D'
      exact Submodule.sum_mem _ fun (n : Fin N) _ => (hmem (n : ℕ) _).2 (a n).2
    have hz' : ∑ n : Fin N, algebraMap F F' (b.repr z n) * y ^ (n : ℕ) = z := by
      conv_rhs => rw [← b.sum_repr z]
      exact Finset.sum_congr rfl fun n _ => by rw [hb, Algebra.smul_def]
    have h4 := eigenvector_mem_of_sum_mem_invariant s (RiemannRochSubmodule₅ D') hst (map_add s) (map_zero s) (fun c a => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k F F', s.commutes])
      (fun n : Fin N => ω ^ (n : ℕ)) (fun i j e => Fin.ext (hω.pow_inj i.2 j.2 e)) Finset.univ
      (fun n : Fin N => algebraMap F F' (b.repr z n) * y ^ (n : ℕ)) (fun n => by
        rw [map_mul, s.commutes, map_pow, hs, Algebra.smul_def, mul_pow, map_pow]
        ring) (by rwa [hz'])
    exact ⟨fun n => ⟨b.repr z n, (hmem n _).1 (h4 n (Finset.mem_univ n))⟩, hz'⟩
  have := fun n : Fin N => finiteDimensional_riemannRochSpace₂ (D + ((n : ℕ) : ℤ) • E)
  have h5 : (dm k (LL D') : ℤ) = N * (deg D + 1 - g) := by
    rw [riemannRochDim_eq_finrank, ← hran, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, Nat.cast_sum,
      Finset.sum_congr rfl (g := fun _ => deg D + 1 - g) fun n _ => ?_]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6 : deg (D + ((n : ℕ) : ℤ) • E) = deg D := by rw [deg_add, deg_smul, hE, mul_zero, add_zero]
    rw [← riemannRochDim_eq_finrank, riemannRoch_of_two_mul_genus_sub_one_le_deg hg (by omega), h6]
  have hN1 : (1 : ℤ) ≤ N := by omega
  have h7 := riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := D') (by rw [hdeg, hdD]; nlinarith)
  have h8 : γ = N * (g - 1) + 1 := by
    rw [h5, hdeg] at h7
    linear_combination h7
  rwa [← h8]

end
end AbsoluteGrothendieck.WildCyclicCovers.Cy
