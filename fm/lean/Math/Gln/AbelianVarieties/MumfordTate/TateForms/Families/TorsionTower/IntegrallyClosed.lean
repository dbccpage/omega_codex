import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}


theorem mv_closed (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    haveI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

theorem pol_closed (h : Std Φ K l) : IsIntegrallyClosed (Pol Φ K) := by
  haveI := h.fin
  haveI : IsIntegrallyClosed (IntegersAwayFrom₂ K 1) := isIntegrallyClosed_integersAwayFrom_one
  haveI := mv_closed (IntegersAwayFrom₂ K 1) n
  have hinj : Function.Injective (pol Φ K).rangeRestrict := fun x y hxy =>
    pol_inj (K := K) h.fam (congrArg Subtype.val hxy)
  exact IsIntegrallyClosed.of_equiv ((RingEquiv.ofBijective _ ⟨hinj, (pol Φ K).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (pol_range (Φ := Φ) (K := K))))

theorem simple_closure (R F L : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L] {a y : L} (ha : IsIntegral R a) (gen : Algebra.adjoin F {a} = ⊤)
    (hy : IsIntegral R y) : Polynomial.aeval a (minpoly R a).derivative * y ∈ Algebra.adjoin R {a} := by
  have haF : IsIntegral F a := ha.tower_top
  haveI : FiniteDimensional F L :=
    ((Algebra.adjoin.powerBasis' haF).map ((Subalgebra.equivOfEq _ _ gen).trans Subalgebra.topEquiv)).finite
  have key := traceForm_dualSubmodule_adjoin R F gen ha
  have hy' : y ∈ (Algebra.traceForm F L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin R {a})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    have hz' : IsIntegral R z := adjoin_le_integralClosure ha hz
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (hy.mul hz'))
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hy'
  obtain ⟨z, hz, hzy⟩ := hy'
  have hmin : minpoly F a = (minpoly R a).map (algebraMap R F) := minpoly.isIntegrallyClosed_eq_field_fractions' F ha
  have hd : Polynomial.aeval a (minpoly F a).derivative = Polynomial.aeval a (minpoly R a).derivative := by
    rw [hmin, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have hne : Polynomial.aeval a (minpoly F a).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F a).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [← hd, ← hzy, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  exact hz

theorem isIntegrallyClosed_of_clear_denominators (P S L : Type) [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing S] [IsDomain S] [CharZero S]
    [Field L] [Algebra P S] [Algebra S L] [Algebra P L] [IsScalarTower P S L] [IsFractionRing S L]
    (hPS : Function.Injective (algebraMap P S)) (α : S) (A w : Polynomial P) (hA : A.Monic)
    (hAα : Polynomial.aeval α A = 0) (d : P) (C : ℕ)
    (hw : Polynomial.aeval α (w * A.derivative) = algebraMap P S d ^ C) (hd : IsUnit (algebraMap P S d))
    (hclear : ∀ f : S, ∃ (s : ℕ) (Q : Polynomial P), algebraMap P S d ^ s * f = Polynomial.aeval α Q) :
    IsIntegrallyClosed S := by
  classical
  have hSL : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hPL : Function.Injective (algebraMap P L) := by
    rw [IsScalarTower.algebraMap_eq P S L]; exact hSL.comp hPS
  haveI : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective P L).2 hPL
  haveI : Module.IsTorsionFree P L := Module.isTorsionFree_iff_algebraMap_injective.2 hPL
  letI : Algebra (FractionRing P) L := FractionRing.liftAlgebra P L
  haveI : CharZero L := charZero_of_injective_algebraMap hSL
  haveI : CharZero (FractionRing P) := (algebraMap (FractionRing P) L).charZero
  obtain ⟨θ, hθ⟩ : ∃ θ : L, θ = algebraMap S L α := ⟨_, rfl⟩
  have hev : ∀ Q : Polynomial P, Polynomial.aeval θ Q = algebraMap S L (Polynomial.aeval α Q) := fun Q => by
    rw [hθ]; exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom P S L) α Q
  have hθA : Polynomial.aeval θ A = 0 := by rw [hev, hAα, map_zero]
  have hθP : IsIntegral P θ := ⟨A, hA, by rw [← Polynomial.aeval_def]; exact hθA⟩
  have hδS : algebraMap P S d ≠ 0 := hd.ne_zero
  have hδ : algebraMap P L d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply P S L]; exact (map_ne_zero_iff _ hSL).2 hδS
  have hclearL : ∀ f : S, ∃ (s : ℕ) (Q : Polynomial P),
      algebraMap P L d ^ s * algebraMap S L f = Polynomial.aeval θ Q := by
    intro f
    obtain ⟨s, Q, hQ⟩ := hclear f
    exact ⟨s, Q, by rw [hev, ← hQ, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]⟩
  have hθF : IsIntegral (FractionRing P) θ := hθP.tower_top
  have hgen : Algebra.adjoin (FractionRing P) {θ} = ⊤ := by
    apply Algebra.adjoin_eq_top_of_primitive_element hθF.isAlgebraic
    have hsub : Algebra.adjoin P {θ} ≤
        (IntermediateField.adjoin (FractionRing P) {θ}).toSubalgebra.restrictScalars P :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self _ θ))
    have hmem : ∀ f : S, algebraMap S L f ∈ IntermediateField.adjoin (FractionRing P) {θ} := by
      intro f
      obtain ⟨s, Q, hQ⟩ := hclearL f
      have h1 : algebraMap P L d ^ s * algebraMap S L f ∈ IntermediateField.adjoin (FractionRing P) {θ} := by
        rw [hQ]; exact hsub (Polynomial.aeval_mem_adjoin_singleton P θ)
      have h2 : algebraMap P L d ∈ IntermediateField.adjoin (FractionRing P) {θ} := by
        rw [IsScalarTower.algebraMap_apply P (FractionRing P) L]
        exact IntermediateField.algebraMap_mem _ _
      have h3 : algebraMap S L f = (algebraMap P L d ^ s)⁻¹ * (algebraMap P L d ^ s * algebraMap S L f) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ), one_mul]
      rw [h3]
      exact mul_mem (inv_mem (pow_mem h2 _)) h1
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    exact div_mem (hmem p) (hmem q)
  have hint_d : IsIntegral P (algebraMap P L d) := isIntegral_algebraMap
  have hint_aeval : ∀ Q : Polynomial P, IsIntegral P (Polynomial.aeval θ Q) := fun Q =>
    adjoin_le_integralClosure hθP (Polynomial.aeval_mem_adjoin_singleton P θ)
  refine (isIntegrallyClosed_iff L).2 fun {x} hx => ?_
  obtain ⟨p, hpm, hpx⟩ := hx
  choose s Q hsQ using hclear
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = ∑ i ∈ Finset.range (p.natDegree + 1), s (p.coeff i) := ⟨_, rfl⟩
  have hN : ∀ i ≤ p.natDegree, s (p.coeff i) ≤ N := fun i hi => by
    rw [hN_def]
    exact Finset.single_le_sum (f := fun j => s (p.coeff j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  obtain ⟨e, he_def⟩ : ∃ e : S, e = algebraMap P S d ^ N := ⟨_, rfl⟩
  have he : algebraMap S L e = algebraMap P L d ^ N := by
    rw [he_def, map_pow, ← IsScalarTower.algebraMap_apply]
  have hint_e : IsIntegral P (algebraMap S L e) := by rw [he]; exact hint_d.pow _
  have hq0 : Polynomial.eval₂ (algebraMap S L) (algebraMap S L e * x) (p.scaleRoots e) = 0 :=
    Polynomial.scaleRoots_eval₂_eq_zero (algebraMap S L) hpx
  have hqm : (p.scaleRoots e).Monic := (Polynomial.monic_scaleRoots_iff e).2 hpm
  have hc : ∀ i, IsIntegral P (algebraMap S L ((p.scaleRoots e).coeff i)) := by
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · have h1 : IsIntegral P (algebraMap S L (e * p.coeff i)) := by
        have h2 : e * p.coeff i = algebraMap P S d ^ (N - s (p.coeff i)) *
            (algebraMap P S d ^ s (p.coeff i) * p.coeff i) := by
          rw [he_def, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hN i hi.le)]
        rw [h2, hsQ, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← hev]
        exact (hint_d.pow _).mul (hint_aeval _)
      obtain ⟨m, hm⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
      have h3 : p.coeff i * e ^ (p.natDegree - i) = (e * p.coeff i) * e ^ m := by
        rw [hm, pow_succ']
        ring
      rw [h3, map_mul, map_pow]
      exact h1.mul (hint_e.pow _)
    · subst hi
      rw [hpm.coeff_natDegree, Nat.sub_self, pow_zero, one_mul, map_one]
      exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
      exact isIntegral_zero
  have hx' : IsIntegral P (algebraMap S L e * x) := by
    have hl : (p.scaleRoots e).map (algebraMap S L) ∈ Polynomial.lifts (algebraMap (integralClosure P L) L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q', hq'm, -, hq'monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hqm.map _)
    have hV : IsIntegral (integralClosure P L) (algebraMap S L e * x) := ⟨q', hq'monic, by
      rw [← Polynomial.eval_map, hq'm, Polynomial.eval_map]; exact hq0⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 hV
    rw [← hy]; exact y.2
  have hsc := simple_closure P (FractionRing P) L hθP hgen hx'
  obtain ⟨Q0, hQ0⟩ : minpoly P θ ∣ A := minpoly.isIntegrallyClosed_dvd hθP hθA
  have hA' : Polynomial.aeval θ A.derivative =
      Polynomial.aeval θ (minpoly P θ).derivative * Polynomial.aeval θ Q0 := by
    rw [hQ0, Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have hwL : Polynomial.aeval θ (w * A.derivative) = algebraMap P L d ^ C := by
    rw [hev, hw, map_pow, ← IsScalarTower.algebraMap_apply]
  have hkey : algebraMap P L d ^ C * (algebraMap S L e * x) ∈ Algebra.adjoin P {θ} := by
    have h1 : Polynomial.aeval θ (w * A.derivative) * (algebraMap S L e * x) =
        (Polynomial.aeval θ w * Polynomial.aeval θ Q0) *
          (Polynomial.aeval θ (minpoly P θ).derivative * (algebraMap S L e * x)) := by
      rw [map_mul, hA']; ring
    rw [← hwL, h1]
    exact mul_mem (mul_mem (Polynomial.aeval_mem_adjoin_singleton P θ)
      (Polynomial.aeval_mem_adjoin_singleton P θ)) hsc
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hkey
  obtain ⟨Q1, hQ1⟩ := hkey
  obtain ⟨u, hu⟩ := hd
  have hu' : algebraMap S L (↑u⁻¹ : S) * algebraMap P L d = 1 := by
    rw [IsScalarTower.algebraMap_apply P S L, ← hu, ← map_mul, Units.inv_mul, map_one]
  refine ⟨(↑u⁻¹ : S) ^ (C + N) * Polynomial.aeval α Q1, ?_⟩
  rw [map_mul, map_pow, ← hev]
  change _ * (Polynomial.aeval θ) Q1 = x
  rw [show Polynomial.aeval θ Q1 = algebraMap P L d ^ C * (algebraMap S L e * x) from hQ1, he]
  calc _ = (algebraMap S L (↑u⁻¹ : S) * algebraMap P L d) ^ (C + N) * x := by ring
    _ = x := by rw [hu', one_pow, one_mul]

theorem reg_closed (h : Std Φ K l) : IsIntegrallyClosed (RegK Φ K) := by
  classical
  haveI hdom : IsDomain (RegK Φ K) := isDomain_of_le_analyticSubring h.fam (regularSubring_le_analyticSubring h.fam)
  letI : Algebra (Pol Φ K) (RegK Φ K) := (Subring.inclusion (pol_le (Φ := Φ) (K := K))).toAlgebra
  have hPS : Function.Injective (algebraMap (Pol Φ K) (RegK Φ K)) := Subring.inclusion_injective _
  haveI : IsDomain (Pol Φ K) := Function.Injective.isDomain (algebraMap (Pol Φ K) (RegK Φ K)) hPS
  haveI : IsIntegrallyClosed (Pol Φ K) := pol_closed h
  haveI : Nonempty Φ.T := by
    by_contra hT
    rw [not_nonempty_iff] at hT
    exact one_ne_zero (Subtype.ext (funext fun τ => (IsEmpty.false τ).elim) : (1 : RegK Φ K) = 0)
  haveI : CharZero (RegK Φ K) := (RegK Φ K).subtype.charZero
  let ι : RegK Φ K →ₐ[Pol Φ K] BaseFunction Φ := { (RegK Φ K).subtype with commutes' := fun _ => rfl }
  have htr : ∀ (β : RegK Φ K) (Q : Polynomial (Pol Φ K)),
      ((Polynomial.aeval β Q : RegK Φ K) : BaseFunction Φ) = Polynomial.aeval (β : BaseFunction Φ) Q :=
    fun β Q => (Polynomial.aeval_algHom_apply ι β Q).symm
  obtain ⟨k, C, A, w, hAm, hA0, hw0⟩ := a_root h
  have ha_mem : (fun τ : Φ.T => Φ.a τ) ∈ RegK Φ K := Subring.subset_closure (Or.inr (Or.inl rfl))
  have hα_mem : (fun τ : Φ.T => Φ.b ^ k * Φ.a τ : BaseFunction Φ) ∈ RegK Φ K := by
    have : (fun τ : Φ.T => Φ.b ^ k * Φ.a τ : BaseFunction Φ) = (Φ.b : BaseFunction Φ) ^ k * (fun τ : Φ.T => Φ.a τ) := by
      funext τ; simp
    rw [this]
    exact mul_mem (pow_mem (natCast_mem _ _) _) ha_mem
  let α : RegK Φ K := ⟨_, hα_mem⟩
  have hbdP : bd Φ ∈ Pol Φ K := by
    obtain ⟨D', hD', -⟩ := bd_pol h
    rw [← pol_range (Φ := Φ) (K := K)]
    exact RingHom.mem_range.2 ⟨_, hD'⟩
  let d : Pol Φ K := ⟨bd Φ, hbdP⟩
  have hinv : (bd Φ)⁻¹ ∈ RegK Φ K := Subring.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have hd : IsUnit (algebraMap (Pol Φ K) (RegK Φ K) d) :=
    isUnit_iff_exists_inv.2 ⟨⟨(bd Φ)⁻¹, hinv⟩, Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ))⟩
  have hAα : Polynomial.aeval α A = 0 := Subtype.ext (by rw [htr]; exact hA0)
  have hw : Polynomial.aeval α (w * A.derivative) = algebraMap (Pol Φ K) (RegK Φ K) d ^ C :=
    Subtype.ext (by rw [htr]; exact hw0.trans (SubmonoidClass.coe_pow (algebraMap (Pol Φ K) (RegK Φ K) d) C).symm)
  have hclear : ∀ f : RegK Φ K, ∃ (s : ℕ) (Q : Polynomial (Pol Φ K)),
      algebraMap (Pol Φ K) (RegK Φ K) d ^ s * f = Polynomial.aeval α Q := by
    intro f
    obtain ⟨s, Q, hQ⟩ := reg_clear h k f.2
    exact ⟨s, Q, Subtype.ext (by
      rw [htr]
      exact (congrArg (· * (f : BaseFunction Φ)) (SubmonoidClass.coe_pow (algebraMap (Pol Φ K) (RegK Φ K) d) s)).trans hQ)⟩
  exact isIntegrallyClosed_of_clear_denominators (Pol Φ K) (RegK Φ K) (FractionRing (RegK Φ K)) hPS α A w hAm hAα d C hw hd hclear

end MumfordTateTateForms.LG
