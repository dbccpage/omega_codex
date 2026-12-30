import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TwoCocycles.PrimeIndexComplement
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

namespace AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
noncomputable section

variable {M E : Type} [Field M] [Field E] [Algebra M E]

theorem hilbert90_subgroup [FiniteDimensional M E] (N : Subgroup (E ≃ₐ[M] E)) (f : N → Eˣ)
    (hf : ∀ n m : N, f (n * m) = (n : E ≃ₐ[M] E) • f m * f n) :
    ∃ e : Eˣ, ∀ n : N, (n : E ≃ₐ[M] E) • e / e = f n := by
  let φ := IntermediateField.subgroupEquivAlgEquiv N
  have hφ : ∀ (n : N) (x : Eˣ), φ n • x = (n : E ≃ₐ[M] E) • x := fun n x => Units.ext rfl
  obtain ⟨e, he⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units (fun g => f (φ.symm g))
    (fun g h => by
      show f (φ.symm (g * h)) = _
      rw [map_mul, hf, ← hφ, φ.apply_symm_apply])
  exact ⟨e, fun n => by rw [← hφ, he]; exact congrArg f (φ.symm_apply_apply n)⟩

theorem hc_prod {G A : Type} [Group G] [CommGroup A] {N : Subgroup G} [Fintype N] {σ : G}
    [Fintype (Subgroup.zpowers σ ⊔ N : Subgroup G)] (hσ : σ ∈ Subgroup.normalizer (N : Set G)) {p : ℕ}
    (hp : p.Prime) (h1 : σ ∉ N) (h2 : σ ^ p ∈ N) (F : G → A) :
    ∏ i ∈ Finset.range p, ∏ n : N, F (σ ^ i * n) = ∏ h : (Subgroup.zpowers σ ⊔ N : Subgroup G), F h := by
  rw [Finset.prod_range, ← Fintype.prod_prod_type' (f := fun (i : Fin p) (n : N) => F (σ ^ (i : ℕ) * n))]
  refine Fintype.prod_bijective (fun x : Fin p × N => (⟨σ ^ (x.1 : ℕ) * x.2,
    (hc_mem_sup hσ _).mpr ⟨(x.1 : ℕ), x.2, x.2.2, by rw [zpow_natCast]⟩⟩ : (Subgroup.zpowers σ ⊔ N : Subgroup G)))
    ⟨?_, ?_⟩ _ _ fun x => rfl
  · rintro ⟨i, n⟩ ⟨j, m⟩ h
    have h3 : σ ^ (i : ℕ) * n = σ ^ (j : ℕ) * m := congrArg Subtype.val h
    have h4 : σ ^ (((i : ℕ) : ℤ) - (j : ℕ)) = m * (n : G)⁻¹ := by
      rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, eq_mul_inv_iff_mul_eq, mul_assoc, h3,
        inv_mul_cancel_left]
    have h5 := hc_dvd hp h1 h2 _ (h4 ▸ N.mul_mem m.2 (N.inv_mem n.2))
    have h6 : i = j := by
      have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; have := i.2; have := j.2; omega)
      exact Fin.ext (by omega)
    subst h6
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h3))
  · rintro ⟨x, hx⟩
    obtain ⟨i, n, hn, rfl⟩ := (hc_mem_sup hσ x).mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have a1 := Int.emod_nonneg i hp0.ne'
    have a2 := Int.emod_lt_of_pos i hp0
    refine ⟨(⟨(i % p).toNat, by omega⟩, ⟨(σ ^ p) ^ (i / p) * n, N.mul_mem (N.zpow_mem h2 _) hn⟩), Subtype.ext ?_⟩
    show σ ^ (i % p).toNat * ((σ ^ p) ^ (i / p) * n) = σ ^ i * n
    rw [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg a1,
      Int.emod_add_mul_ediv]

theorem hc_nrm (hN : NormStatement) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [FiniteDimensional M E] [IsGalois M E] {p : ℕ} (hp : p.Prime)
    (N : Subgroup (E ≃ₐ[M] E)) (σ : E ≃ₐ[M] E) (hσ : σ ∈ Subgroup.normalizer (N : Set (E ≃ₐ[M] E)))
    (h1 : σ ∉ N) (h2 : σ ^ p ∈ N) (a : Eˣ) (haN : ∀ n ∈ N, n • a = a) (haσ : σ • a = a) :
    ∃ β : Eˣ, (∀ n ∈ N, n • β = β) ∧ ∏ i ∈ Finset.range p, σ ^ i • β = a := by
  classical
  let H : Subgroup (E ≃ₐ[M] E) := Subgroup.zpowers σ ⊔ N
  let K := IntermediateField.fixedField H
  have hH : H ≤ MulAction.stabilizer _ a := sup_le (Subgroup.zpowers_le_of_mem haσ) haN
  have haK : (a : E) ∈ K := (IntermediateField.mem_fixedField_iff H _).mpr fun h hh => congrArg Units.val (hH hh)
  let : Algebra (RatFunc k) K := ((algebraMap M K).comp (algebraMap (RatFunc k) M)).toAlgebra
  have : IsScalarTower (RatFunc k) M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (RatFunc k) K := Module.Finite.trans M K
  obtain ⟨b, hb⟩ := hN k K E ⟨a, haK⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at hb
    exact a.ne_zero (congrArg Subtype.val hb).symm
  have h3 := Algebra.norm_eq_prod_automorphisms K b
  rw [hb] at h3
  let u := Units.mk0 b hb0
  have h4 : ∏ h : H, (h : E ≃ₐ[M] E) • u = a := by
    apply Units.ext
    rw [Units.coe_prod]
    refine Eq.trans ?_ h3.symm
    exact Fintype.prod_equiv (IntermediateField.subgroupEquivAlgEquiv H).toEquiv _ _ fun _ => rfl
  refine ⟨∏ n : N, (n : E ≃ₐ[M] E) • u, fun n hn => ?_, ?_⟩
  · rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨n, hn⟩ : N)) _ _ fun m => (mul_smul _ _ _).symm
  · rw [← h4, ← hc_prod hσ hp h1 h2 fun g => g • u]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.smul_prod']
    exact Finset.prod_congr rfl fun m _ => (mul_smul _ _ _).symm

end
end AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
