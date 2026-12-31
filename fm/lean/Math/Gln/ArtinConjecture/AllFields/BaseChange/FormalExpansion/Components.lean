import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Coordinates
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.RegularSequences
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.BaseChange₃.FormalExpansion
open ArtinSoluble Iwasawa IsLocalRing

theorem dvd_of_minimal {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {z f : R} (hz : z ≠ 0)
    (H : ∀ P ∈ (Ideal.span {z}).minimalPrimes, ∃ s ∉ P, z ∣ s * f) : z ∣ f := by
  obtain ⟨a, b, c, h, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors z hz f
  refine mul_dvd_mul_left _ (IsUnit.dvd (by_contra fun u => ?_))
  obtain ⟨π, i, d⟩ := WfDvdMonoid.exists_irreducible_factor u (right_ne_zero_of_mul hz)
  obtain ⟨s, n, e⟩ := H (.span {π}) ⟨⟨(Ideal.span_singleton_prime i.ne_zero).2 i.prime, Ideal.span_singleton_le_span_singleton.2 (d.mul_left c)⟩,
    fun Q hQ le => by
      obtain ⟨q, m, hq⟩ := hQ.1.exists_mem_prime_of_ne_bot (ne_bot_of_le_ne_bot (mt Ideal.span_singleton_eq_bot.1 hz) hQ.2)
      exact Q.span_singleton_le_iff_mem.2 (Q.mem_of_dvd (i.dvd_symm hq.irreducible (Ideal.mem_span_singleton.1 (le m))) m)⟩
  rw [mul_left_comm, mul_dvd_mul_iff_left (left_ne_zero_of_mul hz)] at e
  exact n (Ideal.mem_span_singleton.2 (d.trans (h.dvd_of_dvd_mul_right e)))

open MvPowerSeries in
theorem irreducible_of_coeff {κ σ : Type} [Field κ] {f : MvPowerSeries σ κ} (h : constantCoeff f = 0) {i} (hi : coeff (.single i 1) f ≠ 0) :
    Irreducible f := by
  classical
  refine ⟨by simp [isUnit_iff_constantCoeff, h], fun a b e => ?_⟩
  simp only [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  by_contra! z
  simp [e, coeff_mul, Finset.Nat.antidiagonal_succ, z] at hi

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {T : F.Lev} {A κ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [PComplete p A] [Field κ] [CharP κ p] (c : BasisModTorsion₂ p T.LevelClassGroup)
namespace BasisModTorsion₂

theorem fib_eq : fib T A = RingHom.ker (c.red A) := c.ker_red

theorem fib_sup (z) : fib T A ⊔ .span {z} = (Ideal.span {c.red A z}).comap (c.red A) := by
  rw [c.fib_eq, sup_comm, ← Ideal.comap_map_of_surjective' _ (c.red_surj A), Ideal.map_span, Set.image_singleton]

theorem mem_iff {θ Θ} : Θ ∈ tors A T.LevelClassGroup ⊔ .span {θ} ↔ c.co A Θ ∈ Ideal.span {c.co A θ} := by
  rw [← c.ker_co A, sup_comm, ← Ideal.comap_map_of_surjective' _ (c.surj A), Ideal.map_span, Set.image_singleton]; rfl

theorem red_coef [CharP (ResidueField A) p] (z) : c.red A (coef T A z) = c.co _ (mapCoeff _ (padicIntHom p _) z) := by
  rw [red, RingHom.comp_apply, map_co, mapCoeff_mapCoeff, padicIntHom_unique (RingHom.comp _ _)]

theorem red_taylor [CharP (ResidueField A) p] (x : Pt ℤ_[p] T.LevelClassGroup A) (z) : c.red A (x.taylor z) = c.co _ ((x.map (residue A)).taylor z) := by
  rw [red, RingHom.comp_apply, map_co, Pt.taylor_map]; rfl

theorem test {z θ Θ} (hz : c.red A z ≠ 0) (H : ∀ 𝔓 ∈ (fib T A ⊔ .span {z}).minimalPrimes, DvdAt T 𝔓 θ Θ) :
    Test (c.red A z) (.span {c.co A θ}) (c.co A Θ) := fun f K => by
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin c.n) (ResidueField A))
  have := RegularLocalRings.ufd (A := MvPowerSeries (Fin c.n) (ResidueField A))
  refine dvd_of_minimal hz fun P h => ?_
  rw [c.fib_sup, Ideal.comap_minimalPrimes_eq_of_surjective (c.red_surj A)] at H
  obtain ⟨s, n, m⟩ := H _ ⟨P, h, rfl⟩
  exact ⟨_, n, K (c.co A s) (by rwa [← map_mul, ← mem_iff])⟩

theorem dvd_of_slope (x : Pt ℤ_[p] T.LevelClassGroup κ) (H : x T.zeta = 0 → ∃ η ∈ T.homs ℤ_[p], ∃ η' ∈ T.homs ℤ_[p], ∀ k > 0,
      x (T.zetaMul η * T.zetaMul η' ^ p ^ k - T.zetaMul η' * T.zetaMul η ^ p ^ k) ≠ 0) {z : MvPowerSeries (Fin c.n) (ZMod p)} {j : ZMod p →+* κ}
    (hz : z.map j ≠ 0) (f) : z.map j ∣ c.co κ (x.taylor T.zeta) * f → z.map j ∣ f := by
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin c.n) κ)
  have := RegularLocalRings.ufd (A := MvPowerSeries (Fin c.n) κ)
  refine IsRelPrime.dvd_of_dvd_mul_left (.symm ?_)
  have e := (c.const _).trans (x.aug_taylor T.zeta)
  obtain h | h := ne_or_eq (x T.zeta) 0
  · exact (MvPowerSeries.isUnit_iff_constantCoeff.2 (e.trans_ne h).isUnit).isRelPrime_left
  obtain ⟨η, hη, η', hη', H⟩ := H h
  obtain ⟨v, hv⟩ : ∃ v : Fin c.n → κ, ∀ i, (c.co κ (x.taylor T.zeta)).coeff (.single i 1) = v i := ⟨_, fun _ => rfl⟩
  have L {η} (h : η ∈ T.homs ℤ_[p]) : ∃ a : Fin c.n → κ, x (T.zetaMul η) = v ⬝ᵥ a ∧ ∀ k, (v ⬝ᵥ a) ^ p ^ k = (fun i => v i ^ p ^ k) ⬝ᵥ a := by
    rw [Fld.Lev.apply_zetaMul (Fld.Lev.isFn_of_mem h)]
    obtain ⟨η, rfl⟩ := Fld.Lev.isFn_of_mem h
    have su : Function.Surjective T.toCl := fun a => ⟨_, T.toCl_out a⟩
    rw [Fld.Lev.int_comp, c.moment_measureIntegral_eq_sum_coeff η.continuous (su.forall₂.2 h.1)]
    simp only [hv]
    refine ⟨_, rfl, fun k => ?_⟩
    simp only [dotProduct, ← iterateFrobenius_def, map_sum, map_mul, map_padicIntHom₂]
  obtain ⟨a, a1, a2⟩ := L hη
  obtain ⟨b, b1, b2⟩ := L hη'
  simp only [map_sub, map_mul, map_pow, a1, a2, b1, b2] at H
  have v0 : v ≠ 0 := fun h => H 1 one_pos (by simp [h])
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  refine (irreducible_of_coeff (e.trans h) ((hv i).trans_ne hi)).isRelPrime_iff_not_dvd.2 <|
    not_dvd_of_slope (p := p) hz (by rw [MvPowerSeries.map_map, Subsingleton.elim (RingHom.comp _ j) j]) (e.trans h) fun k hk => ?_
  simp only [hv]
  exact (LinearIndependent.pair_iff' v0).2 fun t e => H k hk (by simp only [← e, smul_dotProduct, smul_eq_mul]; ring)

end BasisModTorsion₂
end ArtinAllFields.BaseChange₃.FormalExpansion
