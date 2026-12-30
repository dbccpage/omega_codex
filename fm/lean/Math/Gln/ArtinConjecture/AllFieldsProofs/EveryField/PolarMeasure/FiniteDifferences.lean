import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Polar
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolarMeasureRelations
open ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂ ArtinSoluble Iwasawa IsLocalRing MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem isLocalHom_padicIntHom {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [PComplete p Λ] : IsLocalHom (padicIntHom p Λ) := ⟨fun x hx => by
  by_contra h
  have hm : x ∈ maximalIdeal ℤ_[p] := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨y, rfl⟩ := hm
  rw [map_mul, map_natCast] at hx
  exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (PComplete.mem_maximalIdeal p Λ)) (isUnit_of_mul_isUnit_left hx)⟩

omit [Fact p.Prime] in
theorem pow_p_sub_one {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (hp : (p : Λ) ∈ maximalIdeal Λ) {y : Λ} {m : ℕ}
    (hy : y - 1 ∈ maximalIdeal Λ ^ (m + 1)) : y ^ p - 1 ∈ maximalIdeal Λ ^ (m + 2) := by
  have h1 : y - 1 ∈ maximalIdeal Λ := Ideal.pow_le_self (Nat.succ_ne_zero m) hy
  have hi : ∀ i : ℕ, y ^ i - 1 ∈ maximalIdeal Λ := fun i => by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow y 1 i
    rw [one_pow] at hc
    rw [hc]; exact Ideal.mul_mem_right _ _ h1
  have hs : ∑ i ∈ Finset.range p, y ^ i ∈ maximalIdeal Λ := by
    have e : ∑ i ∈ Finset.range p, y ^ i = ∑ i ∈ Finset.range p, (y ^ i - 1) + (p : Λ) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    exact add_mem (Ideal.sum_mem _ fun i _ => hi i) hp
  rw [← geom_sum_mul, mul_comm, show m + 2 = (m + 1) + 1 from rfl, pow_succ]
  exact Ideal.mul_mem_mul hy hs

omit [Fact p.Prime] in
theorem pow_prime_pow_sub_one_mem₂ {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (hp : (p : Λ) ∈ maximalIdeal Λ) {y : Λ}
    (hy : y - 1 ∈ maximalIdeal Λ) : ∀ m : ℕ, y ^ (p ^ m) - 1 ∈ maximalIdeal Λ ^ (m + 1)
  | 0 => by simpa using hy
  | m + 1 => by
    rw [pow_succ p m, pow_mul]
    exact pow_p_sub_one hp (pow_prime_pow_sub_one_mem₂ hp hy m)

omit [Fact p.Prime] in
theorem isLetter_chr {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ]
    (hp : (p : Λ) ∈ maximalIdeal Λ) (ψ : G →* Λˣ) (small : ∀ g, (ψ g : Λ) - 1 ∈ maximalIdeal Λ) :
    IsLetter fun g => (ψ g : Λ) := fun n => ⟨{ toSubgroup := (powMonoidHom (p ^ (n + 1))).range, isOpen' := IsFiniteZpModule.isOpen_range_pow G (n + 1) }, fun g h hh => by
  obtain ⟨y, rfl⟩ := hh
  simp only [powMonoidHom_apply, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [show ∀ a b : Λ, a * b - a = a * (b - 1) from fun a b => by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (pow_prime_pow_sub_one_mem₂ hp (small y) (n + 1)))⟩

theorem val_add_dvd {R : Type} [CommRing R] (a b : ZMod p) :
    (p : R) ∣ ((a.val : R) + (b.val : R)) - ((a + b).val : R) := by
  rw [ZMod.val_add]
  refine ⟨(((a.val + b.val) / p : ℕ) : R), ?_⟩
  have h := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div (a.val + b.val) p)
  push_cast at h
  linear_combination -h

omit [Fact p.Prime] in
theorem integ_subsets {ι G R : Type} [Fintype ι] [DecidableEq ι] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    [CommRing R] [CA.IsCNL R] {l : G → R} (hl : IsLetter l) (x : G) (b : ι → G) :
    integ (of R x * ∏ v, (1 - of R (b v))) l = ∑ J : Finset ι, (-1) ^ J.card * l (x * ∏ v ∈ J, b v) := by
  have e1 : of R x * ∏ v, (1 - of R (b v)) =
      ∑ J : Finset ι, algebraMap R (Iwasawa R G) ((-1) ^ J.card) * of R (x * ∏ v ∈ J, b v) := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_one_add, Finset.powerset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [Finset.prod_neg, map_mul, map_prod, map_pow, map_neg, map_one]
    ring
  rw [e1]
  have := map_sum (IsLinearMap.mk' (fun μ => integ μ l) (hl.integ_linear (p := p)))
    (fun J : Finset ι => algebraMap R (Iwasawa R G) ((-1) ^ J.card) * of R (x * ∏ v ∈ J, b v)) Finset.univ
  simp only [IsLinearMap.mk'_apply] at this
  rw [this]
  exact Finset.sum_congr rfl fun J _ => ArtinAllFields.CyclicPatchedModules.LetterLinearForms.dirac hl _ _

theorem zeta_not_mem_maximalIdeal_pow {E : ImagQuad p} {F : Fld E} {S : F.Lev} (l2 : S.L2) {r : ℕ} (c : ClassGroupModTorsion S ≃ₜ* Multiplicative (Fin r → ℤ_[p]))
    {k : Type} [Field k] [PComplete p k] (f : ℤ_[p] →+* k) :
    coords k c (mapCoeff _ f (push ℤ_[p] (ClassGroupModTorsion.mk S) S.zeta)) ∉ maximalIdeal (MvPowerSeries (Fin r) k) ^ (S.primes.card - 1) := by
  intro m
  refine l2 ?_
  generalize S.primes.card - 1 = t at m ⊢
  generalize S.zeta = ζ at m ⊢
  rw [coords_mapCoeff, ← CyclicPatchedModules.PolarWords.max_eq, CyclicPatchedModules.PolarWords.mem_ker_pow] at m
  let ρ := (coords ℤ_[p] c).toAlgHom.comp (push ℤ_[p] (ClassGroupModTorsion.mk S))
  have sr : Function.Surjective ρ :=
    (coords ℤ_[p] c).surjective.comp (push_surjective (φ := ClassGroupModTorsion.mk S) (QuotientGroup.mk'_surjective (tor S)))
  have (d) (l : d.degree < t) : (p : ℤ_[p]) ∣ coeff d (ρ ζ) :=
    Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le fun u => (u.map f).ne_zero (m d l))
  choose! a ha using this
  obtain ⟨b, rfl⟩ := sr a
  have le : RingHom.ker constantCoeff ≤ (augIdeal ℤ_[p] Set.univ).map ρ := sr.forall.2 fun x m =>
    Ideal.mem_map_of_mem _ (ker_aug.le (((constantCoeff_coords _ _).trans (aug_push (ClassGroupModTorsion.mk S) x)).symm.trans m))
  have := Ideal.pow_right_mono le t ((CyclicPatchedModules.PolarWords.mem_ker_pow (f := ρ (ζ - p • b))).2 fun d l => by
    simp only [map_sub, map_nsmul]; rw [ha d l, nsmul_eq_mul]; exact sub_self _)
  rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ sr] at this
  obtain ⟨c', hc, e⟩ := this
  rw [show ζ = p * b + (ζ - p • b - c') + c' by simp only [nsmul_eq_mul]; ring]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup (Ideal.mem_span_singleton.2 ⟨b, rfl⟩) ?_) hc
  have hk : ζ - p • b - c' ∈ RingHom.ker (push ℤ_[p] (ClassGroupModTorsion.mk S)) := by
    rw [RingHom.sub_mem_ker_iff]; exact (coords ℤ_[p] c).injective e.symm
  rw [ker_push] at hk
  rw [tors]
  refine (augIdeal_le.2 fun g hg => ?_) hk
  apply of_sub_one_mem_augIdeal
  have hg' : g ∈ tor S := (QuotientGroup.eq_one_iff g).1 hg
  exact Subgroup.topologicalClosure_minimal _ le_rfl (IsFiniteZpModule.isClosed_torsion (p := p)) hg'

end ArtinAllFieldsProofs.PolarMeasureRelations
