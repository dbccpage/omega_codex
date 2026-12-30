import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.CharacterEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

theorem exists_linearIndependent_card_le_pow {p : ℕ} [Fact p.Prime] {A W : Type} [AddCommGroup W] [Module (ZMod p) W] (T : Finset A) (v : A → W)
    (hv : Function.Injective v) : ∃ (d : ℕ) (a : Fin d → A), (∀ j, a j ∈ T) ∧
      LinearIndependent (ZMod p) (fun j => v (a j)) ∧ T.card ≤ p ^ d := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (ZMod p) (fun x : T => v x.1)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun j => (a (e j)).1, fun j => (a (e j)).2, hli.comp e e.injective, ?_⟩
  set U := Submodule.span (ZMod p) (Set.range ((fun x : T => v x.1) ∘ a))
  have : Module.Finite (ZMod p) U := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hfin : Finite U := Module.finite_of_finite (ZMod p)
  have hc : Nat.card U = p ^ Fintype.card κ := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, finrank_span_eq_card hli]
  rw [← hc, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun x : T => (⟨v x.1, by
    rw [hsp]; exact Submodule.subset_span ⟨x, rfl⟩⟩ : U)) fun x y h => ?_
  exact Subtype.ext (hv (congrArg Subtype.val h))

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω]

theorem pthPower_independent_of_eigenvectors {d : ℕ} (χ : Fin d → (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p))
    (hli : LinearIndependent (ZMod p) fun (j : Fin d) (γ : Ω ≃ₐ[M] Ω) => Multiplicative.toAdd (χ j γ))
    {ζ : M} (hζ : IsPrimitiveRoot ζ p) (r : Fin d → Ω) (hr0 : ∀ j, r j ≠ 0)
    (hr : ∀ (j : Fin d) (γ : Ω ≃ₐ[M] Ω), γ (r j) = algebraMap M Ω ζ ^ (Multiplicative.toAdd (χ j γ)).val * r j)
    (f : Fin d → M) (hf : ∀ j, algebraMap M Ω (f j) = r j ^ p) : Ind p f := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hζ2 : IsPrimitiveRoot (algebraMap M Ω ζ) p := hζ.map_of_injective (algebraMap M Ω).injective
  refine ⟨fun j h => pow_ne_zero p (hr0 j) (by rw [← hf, h, map_zero]), ?_⟩
  rintro a ⟨g, hg⟩
  set R := ∏ j, r j ^ a j with hR
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hr0 j)
  have hRp : R ^ p = algebraMap M Ω g ^ p := by
    rw [← map_pow, ← hg, map_prod, hR, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hf, ← pow_mul, ← pow_mul, mul_comm]
  have hg0 : algebraMap M Ω g ≠ 0 := fun h => pow_ne_zero p hR0 (by rw [hRp, h, zero_pow hp0])
  obtain ⟨i, -, hi⟩ := hζ2.eq_pow_of_pow_eq_one (show (R / algebraMap M Ω g) ^ p = 1 by
    rw [div_pow, hRp, div_self (pow_ne_zero _ hg0)])
  have hR2 : R = algebraMap M Ω (ζ ^ i * g) := by rw [map_mul, map_pow, hi, div_mul_cancel₀ _ hg0]
  have hz : ∑ j, (a j : ZMod p) • (fun γ : Ω ≃ₐ[M] Ω => Multiplicative.toAdd (χ j γ)) = 0 := by
    funext γ
    have h1 : γ R = R := by rw [hR2, AlgEquiv.commutes]
    have h2 : γ R = algebraMap M Ω ζ ^ (∑ j, (Multiplicative.toAdd (χ j γ)).val * a j) * R := by
      rw [hR, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, hr, mul_pow, ← pow_mul]
    rw [h1] at h2
    have h3 := (ZMod.natCast_eq_zero_iff _ p).2 ((hζ2.pow_eq_one_iff_dvd _).1 ((mul_eq_right₀ hR0).1 h2.symm))
    push_cast at h3
    simp only [ZMod.natCast_zmod_val] at h3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h3]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  intro j
  exact (ZMod.natCast_eq_zero_iff _ p).1 (Fintype.linearIndependent_iff.1 hli _ hz j)

theorem card_unramified_characters_le_pow [IsGalois M Ω] (h : KummerStatement p k M) (S : Finset (Place k M)) (hS : S.Nonempty)
    (T : Finset ((Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p)))
    (hT : ∀ χ ∈ T, IsOpen (χ.ker : Set (Ω ≃ₐ[M] Ω)) ∧ ∀ V ∉ S, ∀ O : ValuationSubring Ω,
      O.comap (algebraMap M Ω) = V.1 → ∀ δ : Ω ≃ₐ[M] Ω, (∀ z : Ω, z ∈ O ↔ δ z ∈ O) → χ δ = 1) :
    ∃ d : ℕ, d + 1 ≤ 2 * gen k M + S.card ∧ T.card ≤ p ^ d := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.2 hp0⟩
  obtain ⟨ζ0, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p k)
    (Polynomial.degree_cyclotomic_pos p _ (Nat.pos_of_ne_zero hp0)).ne'
  have hζ : IsPrimitiveRoot (algebraMap k M ζ0) p :=
    (Polynomial.isRoot_cyclotomic_iff.1 hz).map_of_injective (algebraMap k M).injective
  set ζ := algebraMap k M ζ0
  have hζ2 : IsPrimitiveRoot (algebraMap M Ω ζ) p := hζ.map_of_injective (algebraMap M Ω).injective
  obtain ⟨d, χ, hχ, hli, hc⟩ := exists_linearIndependent_card_le_pow (p := p) T
    (fun (χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p)) (γ : Ω ≃ₐ[M] Ω) => Multiplicative.toAdd (χ γ))
    (fun a b hab => MonoidHom.ext fun γ => congrFun hab γ)
  choose r hr0 hr using fun j => exists_character_eigenvector (χ j) (hT _ (hχ j)).1 hζ
  have hfix : ∀ j, ∃ F : M, algebraMap M Ω F = r j ^ p := by
    intro j
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun γ => ?_
    rw [map_pow, hr j γ, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζ2.pow_eq_one, one_pow, one_mul]
  choose f hf using hfix
  exact ⟨d, h S d f hS (pthPower_independent_of_eigenvectors χ hli hζ r hr0 hr f hf) fun j V hV =>
    dvd_ord_of_character_unramified (χ j) V ((hT _ (hχ j)).2 V hV) hζ2 (hr0 j) (hr j) (hf j), hc⟩

end
end AbsoluteGrothendieck.ClassGroupPTorsion
