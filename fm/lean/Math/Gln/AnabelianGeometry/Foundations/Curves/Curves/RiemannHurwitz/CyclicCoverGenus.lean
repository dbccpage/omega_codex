import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremFiniteField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Eigenspaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.RiemannRochSpaces

namespace PadicSections
namespace V

open B

theorem hurwitz_cyclic_cover_of_riemannRoch : HurwitzCyclicCoverOfRiemannRoch := by
  intro hB hRR k F F' _ _ _ _ _ _ _ _ hF hF' N hN c g g' hg hg'
  obtain ⟨-, hU, hD, -, hinf, -, -⟩ := hB k F hF
  obtain ⟨-, hU', hD', -, -, -, -⟩ := hB k F' hF'
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  have : NeZero (N : k) := ⟨hN⟩
  have hfin : FiniteDimensional F F' := Module.finite_of_finrank_pos (by rw [c.deg]; omega)
  have hf0 : c.f ≠ 0 := by
    intro h0
    have : Nonempty (HPlace k F) := inferInstance
    obtain ⟨V⟩ := this
    obtain ⟨t, ht⟩ := hU V
    have := c.div V t ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) this.symm
  have hy0 : c.y ≠ 0 := by
    intro h0
    have := c.pow
    rw [h0, zero_pow hN0] at this
    exact hf0 ((map_eq_zero _).1 this.symm)
  have hdD : HDiv.deg c.D = 0 := by
    have h1 : HDiv.deg (N • c.D) = 0 := principal_degree_zero_of_riemannRoch hB hRR k F hF _ ⟨c.f, hf0, c.div⟩
    have h2 : HDiv.deg (N • c.D) = N * HDiv.deg c.D := by
      have := (degHom k F).map_nsmul N c.D
      rw [nsmul_eq_mul] at this
      exact this
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hN0)
  have hram := exists_placeOrder_algebraMap_eq_mul hU hD hU' hD'
  have hyo : ∀ (W : HPlace k F') (e : ℤ),
      (∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F F' a) = e * PlaceOrder₂ (PlaceRestriction₄ W) a) →
      PlaceOrder₂ W c.y = e * c.D (PlaceRestriction₄ W) := by
    intro W e h1
    have e1 : (N : ℤ) * PlaceOrder₂ W c.y = PlaceOrder₂ W (algebraMap F F' c.f) := by
      rw [← c.pow, placeOrder_pow hU' hD' hy0]
    rw [h1 c.f hf0, placeOrder_eq_of_isDivOf hU c.div, Finsupp.smul_apply, nsmul_eq_mul] at e1
    have : (N : ℤ) * (PlaceOrder₂ W c.y - e * c.D (PlaceRestriction₄ W)) = 0 := by rw [mul_sub, e1]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast hN0)
    · linarith
  obtain ⟨x, hxt, -⟩ := hF.2.1
  have hxnc : x ∉ Set.range (algebraMap k F) := by
    rintro ⟨a, rfl⟩
    exact hxt (isAlgebraic_algebraMap a)
  have hx0 : x ≠ 0 := fun e => hxnc ⟨0, by rw [e, map_zero]⟩
  obtain ⟨X, hX⟩ := hD x hx0
  have ix0 : algebraMap F F' x ≠ 0 := (map_ne_zero _).2 hx0
  obtain ⟨X', hX'⟩ := hD' _ ix0
  have hxnc' : algebraMap F F' x ∉ Set.range (algebraMap k F') := by
    rintro ⟨a, ha⟩
    apply hxnc
    refine ⟨a, (algebraMap F F').injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ha]
  have dB := deg_poleDivisor_pos hB hF hxnc hX
  have dB' := deg_poleDivisor_pos hB hF' hxnc' hX'
  have hWdata : ∀ (m : ℕ) (W : HPlace k F'), ∃ e : ℤ, 0 < e ∧
      (∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F F' a) = e * PlaceOrder₂ (PlaceRestriction₄ W) a) ∧
      PlaceOrder₂ W c.y = e * c.D (PlaceRestriction₄ W) ∧
      (m • PoleDivisor₅ X') W = e * (m • PoleDivisor₅ X) (PlaceRestriction₄ W) := by
    intro m W
    obtain ⟨e, he, h1⟩ := hram W
    refine ⟨e, he, h1, hyo W e h1, ?_⟩
    have hmax : ∀ a : ℤ, max (-(e * a)) 0 = e * max (-a) 0 := fun a => by
      rw [mul_max_of_nonneg _ _ he.le, mul_zero, mul_neg]
    simp only [Finsupp.smul_apply, nsmul_eq_mul, poleDivisor_apply₂]
    rw [← placeOrder_eq_of_isDivOf hU' hX' W, ← placeOrder_eq_of_isDivOf hU hX (PlaceRestriction₄ W), h1 x hx0, hmax]
    ring
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  have hint : IsIntegral F c.y := IsIntegral.of_finite F c.y
  let pb := PowerBasis.ofAdjoinEqTop hint c.gen
  have hdim : pb.dim = N := by rw [← pb.finrank, c.deg]
  have hmin : minpoly F c.y = Polynomial.X ^ N - Polynomial.C c.f := by
    have hq : (Polynomial.X ^ N - Polynomial.C c.f : Polynomial F).Monic :=
      Polynomial.monic_X_pow_sub_C _ hN0
    have hq0 : Polynomial.aeval c.y (Polynomial.X ^ N - Polynomial.C c.f) = 0 := by
      rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, c.pow, sub_self]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq
      (minpoly.dvd F c.y hq0) ?_).symm
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact (hdim.symm.trans pb.natDegree_minpoly.symm).le
  have hroot : ∀ i : ℕ, Polynomial.aeval (ζ ^ i • pb.gen) (minpoly F pb.gen) = 0 := by
    intro i
    show Polynomial.aeval (ζ ^ i • c.y) (minpoly F c.y) = 0
    have h1 : (ζ ^ i) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hmin, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, smul_pow, h1, one_smul, c.pow,
      sub_self]
  let σ : ℕ → F' →ₐ[F] F' := fun i => pb.lift (ζ ^ i • pb.gen) (hroot i)
  have hσ : ∀ i, σ i pb.gen = ζ ^ i • pb.gen := fun i => pb.lift_gen _ (hroot i)
  have hσs : ∀ i, Function.Surjective (σ i) := fun i => by
    have hinj : Function.Injective (σ i).toLinearMap := (σ i).toRingHom.injective
    exact LinearMap.injective_iff_surjective.1 hinj
  have hsplit : ∀ m : ℕ, Module.finrank k (LSp (m • PoleDivisor₅ X')) =
      ∑ j : Fin pb.dim, Module.finrank k (LSp (m • PoleDivisor₅ X + (j : ℕ) • c.D)) := by
    intro m
    have : ∀ j : Fin pb.dim, FiniteDimensional k (LSp (m • PoleDivisor₅ X + (j : ℕ) • c.D)) :=
      fun j => (hg.1 _).1
    refine finrank_eq_sum_finrank_components pb (LSp (m • PoleDivisor₅ X')) (fun j => LSp (m • PoleDivisor₅ X + (j : ℕ) • c.D))
      ?_ ?_
    · intro j a
      exact HzD_key hU hD hU' hD' hy0 c.D (m • PoleDivisor₅ X) (m • PoleDivisor₅ X') (hWdata m) j a
    · intro z hz j
      exact powerBasis_component_mem_of_stable N hN hζ pb hdim σ hσ _
        (fun i w hw => map_mem_riemannRochSpace_poleDivisor hU' hD' (σ i) (hσs i) hX' hx0 m hw) hz j
  have g0 : (0 : ℤ) ≤ g := Nat.cast_nonneg g
  have g0' : (0 : ℤ) ≤ g' := Nat.cast_nonneg g'
  have hval : ∀ m : ℕ, 2 * (g : ℤ) + 2 * g' + 2 ≤ m →
      (m : ℤ) * HDiv.deg (PoleDivisor₅ X') + 1 - g' =
        N * ((m : ℤ) * HDiv.deg (PoleDivisor₅ X) + 1 - g) := by
    intro m hm
    have hdegm : ∀ j : ℕ, HDiv.deg (m • PoleDivisor₅ X + j • c.D) = m * HDiv.deg (PoleDivisor₅ X) := by
      intro j
      have e0 := (degHom k F).map_add (m • PoleDivisor₅ X) (j • c.D)
      rw [(degHom k F).map_nsmul, (degHom k F).map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at e0
      change HDiv.deg _ = (m : ℤ) * HDiv.deg _ + (j : ℤ) * HDiv.deg c.D at e0
      rw [e0, hdD, mul_zero, add_zero]
    have hdeg' : HDiv.deg (m • PoleDivisor₅ X') = m * HDiv.deg (PoleDivisor₅ X') := by
      have := (degHom k F').map_nsmul m (PoleDivisor₅ X')
      rw [nsmul_eq_mul] at this
      exact this
    have m0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    have mB : (m : ℤ) * 1 ≤ m * HDiv.deg (PoleDivisor₅ X) := mul_le_mul_of_nonneg_left (by omega) m0
    have mB' : (m : ℤ) * 1 ≤ m * HDiv.deg (PoleDivisor₅ X') := mul_le_mul_of_nonneg_left (by omega) m0
    have e1 := riemannRoch_of_large_degree hB hRR hF' g' hg' (m • PoleDivisor₅ X') (by rw [hdeg']; linarith)
    have e2 : ∀ j : Fin pb.dim, (Module.finrank k (LSp (m • PoleDivisor₅ X + (j : ℕ) • c.D)) : ℤ) =
        m * HDiv.deg (PoleDivisor₅ X) + 1 - g := fun j => by
      rw [riemannRoch_of_large_degree hB hRR hF g hg _ (by rw [hdegm]; linarith), hdegm]
    rw [← hdeg', ← e1, hsplit m]
    push_cast
    rw [Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hdim, nsmul_eq_mul]
  have E1 := hval (2 * g + 2 * g' + 2) (by push_cast; linarith)
  have E2 := hval (2 * g + 2 * g' + 3) (by push_cast; linarith)
  push_cast at E1 E2
  linear_combination ((2 : ℤ) * g + 2 * g' + 2) * E2 - ((2 : ℤ) * g + 2 * g' + 3) * E1

end V
end PadicSections
