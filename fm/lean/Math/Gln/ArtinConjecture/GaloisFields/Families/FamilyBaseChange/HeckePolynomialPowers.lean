import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.SymmetricFunctionsOfPowers
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9o_uniq
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

def rootPowerCoeff {R : Type} [CommRing R] (N e : ℕ) (P : R[X]) (k : ℕ) : R :=
  (-1) ^ k * MvPolynomial.aeval (fun j : Fin N => (-1) ^ (j.val + 1) * P.coeff (j.val + 1)) (ArtinGaloisProofs.F8R_T.pr N e k)

theorem map_rootPowerCoeff {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (N e : ℕ) (P : R[X]) (k : ℕ) :
    g (rootPowerCoeff N e P k) = rootPowerCoeff N e (P.map g) k := by
  simp only [rootPowerCoeff, map_mul, map_pow, map_neg, map_one, ArtinGaloisProofs.F8R_T.map_aeval_int, coeff_map]

theorem rootPowerCoeff_prod {L : Type} [Field L] {N : ℕ} (e : ℕ) (α : Fin N → L) (k : ℕ) :
    rootPowerCoeff N e (∏ i, (1 - C (α i) * X)) k = (∏ i, (1 - C (α i ^ e) * X) : L[X]).coeff k := by
  have h : (fun j : Fin N => (-1) ^ (j.val + 1) * (∏ i, (1 - C (α i) * X) : L[X]).coeff (j.val + 1)) =
      fun j : Fin N => ArtinGaloisProofs.F8R_T.es α (j.val + 1) := by
    funext j
    rw [ArtinGaloisProofs.F8R_T.coeff_prod', ← mul_assoc, ← mul_pow]
    simp
  rw [rootPowerCoeff, h, ArtinGaloisProofs.F8R_T.aeval_esymm_powerPolynomial, ArtinGaloisProofs.F8R_T.coeff_prod']

theorem coeff_at {R L : Type} [CommRing R] [Field L] {N e : ℕ} {P Q : R[X]} (h : PowRoots N e P Q)
    (y : R →+* L) (k : ℕ) : y (Q.coeff k) = y (rootPowerCoeff N e P k) := by
  obtain ⟨α, h1, h2⟩ := h (AlgebraicClosure L) ((algebraMap L (AlgebraicClosure L)).comp y)
  apply (algebraMap L (AlgebraicClosure L)).injective
  have h3 := map_rootPowerCoeff ((algebraMap L (AlgebraicClosure L)).comp y) N e P k
  rw [h1, rootPowerCoeff_prod, ← h2, coeff_map] at h3
  exact h3.symm

theorem unique {R : Type} [CommRing R] [IsDomain R] {N e : ℕ} {P Q Q' : R[X]} (h : PowRoots N e P Q)
    (h' : PowRoots N e P Q') : Q = Q' :=
  Polynomial.ext fun k => IsFractionRing.injective R (FractionRing R)
    ((coeff_at h _ k).trans (coeff_at h' _ k).symm)

theorem of_coeff {R : Type} [CommRing R] {N e : ℕ} {P Q : R[X]}
    (hs : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : R →+* L), ∃ α : Fin N → L, P.map y = ∏ i, (1 - C (α i) * X))
    (h : ∀ k, Q.coeff k = rootPowerCoeff N e P k) : PowRoots N e P Q := fun L _ _ y => by
  obtain ⟨α, hα⟩ := hs L y
  refine ⟨α, hα, Polynomial.ext fun k => ?_⟩
  rw [coeff_map, h, map_rootPowerCoeff, hα, rootPowerCoeff_prod]

section hecke
variable {B : Base} {D : Datum B} {c : Coef B}

theorem map_heckePolynomial_levelProj (w : ℕ → RamanujanSelberg.Pl D.K) (n : ℕ) (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n)) :
    (LimitHeckePolynomial₂ D c w).map (prT D c n) = LevelHeckePolynomial D c n ⟨w n, h⟩ := by
  ext k
  rw [coeff_map, ArtinGaloisProofs.FamilyInductionBase.coeff_limitHeckePolynomial]
  split_ifs with hk
  · show ArtinGaloisProofs.FamilyInductionBase.cst w k n = _
    unfold ArtinGaloisProofs.FamilyInductionBase.cst
    rw [dif_pos h]
  · rw [map_zero]
    symm
    simp only [LevelHeckePolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [if_neg hk]

end hecke

section places
variable {K K' : Fld} [NumberField K] [NumberField K']

theorem deg_bound {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} {e : ℕ} (h : LiesOverWithResidueDegree w' w e) :
    e ≤ Module.finrank ℤ (𝓞 K') := by
  obtain ⟨⟨P, -, h1, h2⟩, hq⟩ := h
  set q := Ideal.absNorm w.asIdeal with hqd
  have hm : (q : 𝓞 K') ∈ w'.asIdeal := by
    have h0 : (q : 𝓞 K) ∈ w.asIdeal := Ideal.absNorm_mem _
    rw [← h2, Ideal.mem_comap, map_natCast] at h0
    rw [← h1, Ideal.mem_comap, map_natCast]
    exact h0
  have hq2 : 2 ≤ q := by
    have a : q ≠ 0 := by rw [hqd, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    have b : q ≠ 1 := by rw [hqd, Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
    omega
  have hd : Ideal.absNorm w'.asIdeal ∣ Ideal.absNorm (Ideal.span {(q : 𝓞 K')}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hm)
  have hn : Ideal.absNorm (Ideal.span {(q : 𝓞 K')}) = q ^ Module.finrank ℤ (𝓞 K') := by
    rw [Ideal.absNorm_span_singleton, show (q : 𝓞 K') = algebraMap ℤ (𝓞 K') (q : ℤ) by simp,
      Algebra.norm_algebraMap]
    simp [Int.natAbs_pow]
  rw [hq, hn] at hd
  exact (Nat.pow_le_pow_iff_right hq2).1 (Nat.le_of_dvd (pow_pos (by omega) _) hd)

theorem deg_const (hK : K ≤ K') (w' : ℕ → RamanujanSelberg.Pl K') :
    ∃ e, ∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (AutomorphicTensorProduct.und hK (w' n)) e := by
  choose f hf using fun n => ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below hK (w' n)
  have : ∀ᶠ n in NatHyperfilter₂, f n ∈ Finset.range (Module.finrank ℤ (𝓞 K') + 1) :=
    Eventually.of_forall fun n => Finset.mem_range.2 (Nat.lt_succ_of_le (deg_bound (hf n)))
  obtain ⟨e, -, he⟩ := ((Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
    (s := fun e : ℕ => {n | f n = e}) (Finset.range (Module.finrank ℤ (𝓞 K') + 1)).finite_toSet).1
    (Filter.mem_of_superset this fun n hn => Set.mem_biUnion (Finset.mem_coe.2 hn) rfl))
  exact ⟨e, Filter.mem_of_superset he fun n (hn : f n = e) => hn ▸ hf n⟩

end places
end ArtinGaloisProofs.F9o_uniq
