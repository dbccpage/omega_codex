import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrobeniusFiniteLocalization
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrobeniusFiniteRings

def mono (p : ℕ) {m : ℕ} (α : Fin m → Fin p) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

def part (p : ℕ) {m : ℕ} {O : Type} [CommRing O] (s : MvPowerSeries (Fin m) O) (α : Fin m → Fin p) :
    MvPowerSeries (Fin m) O :=
  fun β => MvPowerSeries.coeff (p • β + mono p α) s

theorem decomp (p : ℕ) [Fact p.Prime] {m : ℕ} {O : Type} [CommRing O] (s : MvPowerSeries (Fin m) O) :
    s = ∑ α : Fin m → Fin p, MvPowerSeries.monomial (mono p α) 1 *
      MvPowerSeries.expand p (Fact.out : p.Prime).ne_zero (part p s α) := by
  classical
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  ext d
  rw [map_sum]
  simp_rw [MvPowerSeries.coeff_monomial_mul, one_mul]
  let α0 : Fin m → Fin p := fun i => ⟨d i % p, Nat.mod_lt _ hpos⟩
  let q : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => d i / p
  have hq : p • q + mono p α0 = d := by
    ext i
    simp [q, mono, α0, Nat.div_add_mod]
  rw [Finset.sum_eq_single α0]
  · have hle : mono p α0 ≤ d := by
      rw [← hq]; exact le_add_self
    rw [if_pos hle]
    have hsub : d - mono p α0 = p • q := by
      conv_lhs => rw [← hq]
      exact add_tsub_cancel_right _ _
    rw [hsub, MvPowerSeries.coeff_expand_smul]
    show _ = MvPowerSeries.coeff (p • q + mono p α0) s
    rw [hq]
  · intro α _ hα
    split_ifs with hle
    · have : ∃ i, α i ≠ α0 i := by
        by_contra hne
        exact hα (funext fun i => by_contra fun h => hne ⟨i, h⟩)
      obtain ⟨i, hi⟩ := this
      apply MvPowerSeries.coeff_expand_of_not_dvd p hp0 _ (i := i)
      intro hdvd
      have hai : (α i : ℕ) ≤ d i := by
        have := hle i
        simpa [mono] using this
      have hsubi : (d - mono p α) i = d i - α i := by simp [mono]
      rw [hsubi] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      have hd : d i = p * t + α i := by
        rw [← ht]; exact (Nat.sub_add_cancel hai).symm
      apply hi
      apply Fin.ext
      show (α i : ℕ) = d i % p
      rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt (α i).2]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

section
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] {m : ℕ} {R : Type} [CommRing R]
  [IsDomain R] (f : MvPowerSeries (Fin m) O →+* R)

theorem f_C_max (hp : (p : R) = 0) (d : O) (hd : d ∈ maximalIdeal O) : f (MvPowerSeries.C d) = 0 := by
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hrad : maximalIdeal O ≤ (Ideal.span {(p : O)}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro J ⟨hJ, hJp⟩
    have hJ0 : J ≠ ⊥ := by
      rintro rfl
      exact hp0 ((Ideal.mem_bot).1 (hJ (Ideal.mem_span_singleton_self _)))
    exact le_of_eq (IsLocalRing.eq_maximalIdeal (hJp.isMaximal hJ0)).symm
  obtain ⟨k, hk⟩ := hrad hd
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hk
  have : f (MvPowerSeries.C d) ^ k = 0 := by
    rw [← map_pow, ← map_pow, ← hy, map_mul, map_mul, map_natCast, map_natCast, hp, mul_zero]
  exact IsReduced.eq_zero _ ⟨k, this⟩

theorem f_of_map_zero (hp : (p : R) = 0) (s : MvPowerSeries (Fin m) O)
    (hs : MvPowerSeries.map (residue O) s = 0) : f s = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hc : ∀ e, ∃ c, c * ϖ = MvPowerSeries.coeff e s := fun e => by
    have : MvPowerSeries.coeff e s ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, ← MvPowerSeries.coeff_map, hs, map_zero]
    rw [hmax] at this
    exact Ideal.mem_span_singleton'.1 this
  choose c hc using hc
  let c' : MvPowerSeries (Fin m) O := c
  have : s = MvPowerSeries.C ϖ * c' := by
    ext e
    rw [MvPowerSeries.coeff_C_mul, ← hc e, mul_comm]
    rfl
  rw [this, map_mul, f_C_max p O f hp ϖ (hmax ▸ Ideal.mem_span_singleton_self ϖ), zero_mul]

theorem f_frob (hp : (p : R) = 0) (s : MvPowerSeries (Fin m) O) :
    ∃ u : (Fin m → Fin p) → MvPowerSeries (Fin m) O,
      f s = ∑ α, f (u α) ^ p * f (MvPowerSeries.monomial (mono p α) 1) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : Finite (ResidueField O) := residue_finite p O
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (residue O), residue_eq_zero_iff]; exact p_mem_max p O)
  let φ : ResidueField O →+* ResidueField O := (frobeniusEquiv (ResidueField O) p).symm.toRingHom
  have hφ : (frobenius (ResidueField O) p).comp φ = RingHom.id _ :=
    RingHom.ext fun x => frobenius_apply_frobeniusEquiv_symm (ResidueField O) p x
  have key : ∀ g : MvPowerSeries (Fin m) O, ∃ u : MvPowerSeries (Fin m) O,
      f (MvPowerSeries.expand p hp0 g) = f u ^ p := by
    intro g
    let v : MvPowerSeries (Fin m) (ResidueField O) := MvPowerSeries.map φ (MvPowerSeries.map (residue O) g)
    let u : MvPowerSeries (Fin m) O := fun e => (residue_surjective (MvPowerSeries.coeff e v)).choose
    have hu : MvPowerSeries.map (residue O) u = v := by
      ext e
      rw [MvPowerSeries.coeff_map]
      exact (residue_surjective (MvPowerSeries.coeff e v)).choose_spec
    have hv : v ^ p = MvPowerSeries.map (residue O) (MvPowerSeries.expand p hp0 g) := by
      rw [← MvPowerSeries.map_frobenius_expand p hp0, MvPowerSeries.map_expand, MvPowerSeries.map_expand,
        MvPowerSeries.map_map, MvPowerSeries.map_map, hφ, RingHom.id_comp]
    refine ⟨u, ?_⟩
    rw [← map_pow]
    rw [← sub_eq_zero, ← map_sub]
    apply f_of_map_zero p O f hp
    rw [map_sub, map_pow, hu, hv, sub_self]
  choose u hu using fun α => key (part p s α)
  refine ⟨u, ?_⟩
  conv_lhs => rw [decomp p s]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, hu α, mul_comm]

theorem frobeniusFinite_of_finite (hf : f.Finite) (hp : (p : R) = 0) : IsFrobeniusFinite R p := by
  classical
  let _ := f.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin m) O) R := hf
  obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' (MvPowerSeries (Fin m) O) R
  let h : Fin n → R := fun i => F (fun j => if i = j then 1 else 0)
  refine ⟨Fin n × (Fin m → Fin p), inferInstance,
    fun x => f (MvPowerSeries.monomial (mono p x.2) 1) * h x.1, fun r => ?_⟩
  obtain ⟨c, rfl⟩ := hF r
  have hc : F c = ∑ i, f (c i) * h i := by
    conv_lhs => rw [pi_eq_sum_univ c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def]
    rfl
  choose u hu using fun i => f_frob p O f hp (c i)
  refine ⟨fun x => f (u x.1 x.2), ?_⟩
  rw [hc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

end

end ArtinGaloisProofs.FrobeniusFiniteRings
