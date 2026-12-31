import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.LefschetzFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.AlgebraicallyClosedField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
open Polynomial AlgebraicGeometry
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace PlaceValuationTraitAnyRank

theorem pow_dvd_aux {R : Type} [CommRing R] [IsLocalRing R] (T y : R)
    (hy : y ∈ IsLocalRing.maximalIdeal R) :
    ∀ (i k : ℕ) (Q : R[X]), (∀ j < i, T ∣ Q.coeff j) → IsUnit (Q.coeff i) →
      T ∣ y ^ k * Q.eval y → T ∣ y ^ (k + i) := by
  have hQ : ∀ Q : R[X], Q.eval y = Q.coeff 0 + y * (divX Q).eval y := fun Q => by
    have h := congrArg (eval y) (divX_mul_X_add Q)
    simp only [eval_add, eval_mul, eval_X, eval_C] at h
    linear_combination -h
  intro i
  induction i with
  | zero =>
    intro k Q _ hu hd
    have hunit : IsUnit (Q.eval y) := by
      by_contra h
      have h1 : Q.eval y ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 h
      have h2 : Q.coeff 0 ∈ IsLocalRing.maximalIdeal R := by
        have h3 := Ideal.sub_mem _ h1 (Ideal.mul_mem_right ((divX Q).eval y) _ hy)
        rwa [hQ Q, add_sub_cancel_right] at h3
      exact (IsLocalRing.mem_maximalIdeal _).1 h2 hu
    simpa using hunit.dvd_mul_right.1 hd
  | succ i ih =>
    intro k Q hlow hu hd
    obtain ⟨c, hc⟩ := hlow 0 (Nat.succ_pos i)
    have h1 : T ∣ y ^ (k + 1) * (divX Q).eval y := by
      have h2 : y ^ (k + 1) * (divX Q).eval y = y ^ k * Q.eval y - T * (y ^ k * c) := by
        rw [hQ Q, hc]; ring
      rw [h2]; exact dvd_sub hd (dvd_mul_right _ _)
    have h3 := ih (k + 1) (divX Q) (fun j hj => by rw [coeff_divX]; exact hlow _ (by omega))
      (by rw [coeff_divX]; exact hu) h1
    rwa [show k + 1 + i = k + (i + 1) by omega] at h3

section
variable {K : Type} [Field K] {a : K} (p : MoretBaillyTheory.PlaceOverPoint₂ a)

def φ : K[X] →+* p.O := (algebraMap K[X] (MoretBaillyTheory.AlgClosureRatFunc K)).codRestrict p.O (fun q => (p.pol q).1)

theorem alg_inj : Function.Injective (algebraMap K[X] (MoretBaillyTheory.AlgClosureRatFunc K)) := by
  rw [IsScalarTower.algebraMap_eq K[X] (FractionRing K[X]) (MoretBaillyTheory.AlgClosureRatFunc K)]
  exact (algebraMap (FractionRing K[X]) (MoretBaillyTheory.AlgClosureRatFunc K)).injective.comp
    (IsFractionRing.injective K[X] (FractionRing K[X]))

theorem isAlg : Algebra.IsAlgebraic K[X] (MoretBaillyTheory.AlgClosureRatFunc K) :=
  (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing K[X])).2 inferInstance

theorem unit_of (q : K[X]) (h : q.eval a ≠ 0) : IsUnit (φ p q) := by
  rw [ValuationSubring.valuation_eq_one_iff]
  rcases lt_or_eq_of_le (p.O.valuation_le_one (φ p q)) with hl | he
  · exact absurd (((p.rd.ker _ (p.O.valuation_le_one (φ p q))).2 hl).symm.trans (p.pol q).2 |>.symm) h
  · exact he

theorem ev (q : K[X][X]) (x : p.O) :
    (((q.map (φ p)).eval x : p.O) : MoretBaillyTheory.AlgClosureRatFunc K) = aeval (x : MoretBaillyTheory.AlgClosureRatFunc K) q := by
  have h := hom_eval₂ q (φ p) p.O.subtype x
  rw [eval_map, aeval_def]
  exact h

theorem dvd_T_pow (x : p.O) (hx : x ≠ 0) : ∃ n, x ∣ φ p (X - C a) ^ n := by
  have hx' : (x : MoretBaillyTheory.AlgClosureRatFunc K) ≠ 0 := fun h => hx (Subtype.ext h)
  have := isAlg (K := K)
  obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K[X]) (x : MoretBaillyTheory.AlgClosureRatFunc K)
  obtain ⟨k, q', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hq0 (irreducible_X : Irreducible (X : K[X][X]))
  have hq' : aeval (x : MoretBaillyTheory.AlgClosureRatFunc K) q' = 0 := by simpa [hx'] using hq
  have c0 : q'.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  obtain ⟨n, u, hu, hc⟩ := WfDvdMonoid.max_power_factor c0 (prime_X_sub_C a).irreducible
  have hu' := unit_of p u (fun h => hu (dvd_iff_isRoot.2 h))
  have hQ : (q'.map (φ p)).eval x = 0 := Subtype.ext (by rw [ev, hq']; rfl)
  have h1 := sub_dvd_eval_sub x 0 (q'.map (φ p))
  rw [hQ, sub_zero, zero_sub, dvd_neg, ← coeff_zero_eq_eval_zero, coeff_map, hc, map_mul, map_pow] at h1
  exact ⟨n, hu'.dvd_mul_right.1 h1⟩

theorem T_dvd_pow (y : p.O) (hy : y ∈ IsLocalRing.maximalIdeal p.O) : ∃ i, φ p (X - C a) ∣ y ^ i := by
  have := isAlg (K := K)
  obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K[X]) (y : MoretBaillyTheory.AlgClosureRatFunc K)
  have hirr : Irreducible (C (X - C a) : K[X][X]) := (prime_C_iff.2 (prime_X_sub_C a)).irreducible
  obtain ⟨k, q', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hq0 hirr
  have hT : algebraMap K[X] (MoretBaillyTheory.AlgClosureRatFunc K) (X - C a) ≠ 0 := fun h =>
    X_sub_C_ne_zero a (alg_inj (by rw [h, map_zero]))
  have hq' : aeval (y : MoretBaillyTheory.AlgClosureRatFunc K) q' = 0 := by
    rw [map_mul, map_pow, aeval_C] at hq
    exact (mul_eq_zero.1 hq).resolve_left (pow_ne_zero _ hT)
  have hex : ∃ i, ¬ (X - C a) ∣ q'.coeff i := by
    by_contra h
    exact hnd ((C_dvd_iff_dvd_coeff _ _).2 fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  classical
  refine ⟨0 + Nat.find hex, pow_dvd_aux _ y hy (Nat.find hex) 0 (q'.map (φ p)) ?_ ?_ ?_⟩
  · intro j hj
    rw [coeff_map]
    exact map_dvd (φ p) (not_not.1 (Nat.find_min hex hj))
  · rw [coeff_map]
    exact unit_of p _ (fun h => Nat.find_spec hex (dvd_iff_isRoot.2 h))
  · have hQ : (q'.map (φ p)).eval y = 0 := Subtype.ext (by rw [ev, hq']; rfl)
    rw [hQ, mul_zero]
    exact dvd_zero _

theorem away : IsLocalization.Away (φ p (X - C a)) (MoretBaillyTheory.AlgClosureRatFunc K) := by
  have hinj : Function.Injective (algebraMap p.O (MoretBaillyTheory.AlgClosureRatFunc K)) := Subtype.val_injective
  have hT : algebraMap p.O (MoretBaillyTheory.AlgClosureRatFunc K) (φ p (X - C a)) ≠ 0 := fun h =>
    X_sub_C_ne_zero a (alg_inj (by rw [map_zero]; exact h))
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {u v} h => ⟨1, by rw [hinj h]⟩⟩
  · obtain ⟨n, hn⟩ := y.2
    refine Ne.isUnit ?_
    rw [← hn, map_pow]
    exact pow_ne_zero n hT
  · rcases p.O.mem_or_inv_mem z with hz | hz
    · exact ⟨(⟨z, hz⟩, 1), by simp⟩
    by_cases h0 : z = 0
    · exact ⟨(0, 1), by simp [h0]⟩
    have hx : (⟨z⁻¹, hz⟩ : p.O) ≠ 0 := fun h => inv_ne_zero h0 (congrArg Subtype.val h)
    obtain ⟨n, w, hw⟩ := dvd_T_pow p _ hx
    refine ⟨(w, ⟨φ p (X - C a) ^ n, n, rfl⟩), ?_⟩
    have h2 : algebraMap p.O (MoretBaillyTheory.AlgClosureRatFunc K) (φ p (X - C a) ^ n) = z⁻¹ * algebraMap p.O (MoretBaillyTheory.AlgClosureRatFunc K) w := by
      rw [hw, map_mul]; rfl
    change z * algebraMap p.O (MoretBaillyTheory.AlgClosureRatFunc K) (φ p (X - C a) ^ n) = algebraMap p.O (MoretBaillyTheory.AlgClosureRatFunc K) w
    rw [h2, mul_inv_cancel_left₀ h0]

theorem two (P : Ideal p.O) (hP : P.IsPrime) : P = ⊥ ∨ P = IsLocalRing.maximalIdeal p.O := by
  by_cases hb : P = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hxP, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨n, w, hw⟩ := dvd_T_pow p x hx
  have hT : φ p (X - C a) ∈ P := hP.mem_of_pow_mem n (hw ▸ P.mul_mem_right w hxP)
  refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) (fun y hy => ?_)
  obtain ⟨i, v, hv⟩ := T_dvd_pow p y hy
  exact hP.mem_of_pow_mem i (hv ▸ P.mul_mem_right v hT)

theorem res : ∃ e : IsLocalRing.ResidueField p.O ≃+* K,
    ∀ z : p.O, e (IsLocalRing.residue p.O z) = p.π z := by
  have hle : ∀ z : p.O, p.O.valuation z ≤ 1 := p.O.valuation_le_one
  have hm : ∀ z : p.O, z ∈ IsLocalRing.maximalIdeal p.O → p.π z = 0 := fun z hz =>
    (p.rd.ker _ (hle z)).2 ((ValuationSubring.valuation_lt_one_iff p.O z).1 hz)
  let f : p.O →+* K :=
    { toFun := fun z => p.π z
      map_one' := p.rd.one
      map_mul' := fun x y => p.rd.mul _ _ (hle x) (hle y)
      map_zero' := hm 0 (Ideal.zero_mem _)
      map_add' := fun x y => p.rd.add _ _ (hle x) (hle y) }
  let g : IsLocalRing.ResidueField p.O →+* K := Ideal.Quotient.lift _ f hm
  have hs : Function.Surjective g := fun x => ⟨IsLocalRing.residue p.O (φ p (C x)), by
    have h := (p.pol (C x)).2
    rw [eval_C] at h
    exact h⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective, hs⟩, fun z => rfl⟩

theorem trait_gen [IsAlgClosed K] : EtaleCohomologyTheory.Trait p.O (MoretBaillyTheory.AlgClosureRatFunc K) := by
  have hH : HenselianLocalRing p.O := ValuationSubring.henselianLocalRing_of_isAlgClosed _
  have hcl : IsAlgClosed (IsLocalRing.ResidueField p.O) := ValuationSubring.isAlgClosed_residueField _
  have := away p
  exact {
    toHenselianLocalRing := hH
    sep := inferInstance
    dom := inferInstance
    fr := inferInstance
    icl := inferInstance
    cl := inferInstance
    cl' := hcl
    two := two p
    op := IsOpenImmersion.of_isLocalization (φ p (X - C a)) }

end
end PlaceValuationTraitAnyRank

theorem trait : DworkFamily.DworkGeometryAllRanks.T.PlaceValuationRingIsTrait := fun _ p => ⟨PlaceValuationTraitAnyRank.trait_gen p, PlaceValuationTraitAnyRank.res p⟩

end DworkFamily.DworkGeometryAllRanks
