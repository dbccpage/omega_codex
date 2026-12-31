import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.PrescribedParities
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.RationalSimilitudes
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.MainInvolution
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.IntegralElements
section
open scoped NumberField Classical Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix WithZero
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (SplitE)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PrescribedParities
section ring
variable {R S : Type} [CommRing R] [CommRing S]
lemma map_lin (f : R →+* S) (p q a b : R) (Y : Matrix (Fin 2) (Fin 2) R) :
    (p • (1 : Matrix (Fin 2) (Fin 2) R) + q • (a • (1 : Matrix (Fin 2) (Fin 2) R) + b • Y)).map f =
      f p • (1 : Matrix (Fin 2) (Fin 2) S) + f q • (f a • (1 : Matrix (Fin 2) (Fin 2) S) + f b • Y.map f) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
lemma det_lin (a b : R) (Y : Matrix (Fin 2) (Fin 2) R) :
    (a • (1 : Matrix (Fin 2) (Fin 2) R) + b • Y).det = a ^ 2 + a * b * Y.trace + b ^ 2 * Y.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  simp
  ring
end ring
section adele
variable {K : Type} [Field K] [NumberField K] [IsCMField K] (u₀ : Pl K)
def eU : Ad K := mkAd (fun u => if u = u₀ then 1 else 0) (Set.finite_empty.subset fun u hu => hu (by split_ifs <;> simp))
lemma idempotent_apply_self : eU u₀ u₀ = 1 := if_pos rfl
lemma idempotent_apply_of_ne {u : Pl K} (h : u ≠ u₀) : eU u₀ u = 0 := if_neg h
lemma eU_mul_self : eU u₀ * eU u₀ = eU u₀ := FiniteAdeleRing.ext _ fun u => by
  rw [ad_mul]
  by_cases h : u = u₀
  · subst h; simp [idempotent_apply_self]
  · simp [idempotent_apply_of_ne u₀ h]
variable {u₀} in
lemma adelic_conj_idempotent (C : AdConj K) (hu : conjPlace K u₀ = u₀) : C.c (eU u₀) = eU u₀ := FiniteAdeleRing.ext _ fun u => by
  obtain ⟨u, rfl⟩ : ∃ t, conjPlace K t = u := ⟨_, cPl_cPl u⟩
  rw [c_apply C rfl]
  by_cases h : u = u₀
  · subst h
    have e : eU u (conjPlace K u) = 1 := by rw [hu]; exact idempotent_apply_self u
    rw [e, idempotent_apply_self, map_one]
  · rw [idempotent_apply_of_ne u₀ h, map_zero, idempotent_apply_of_ne u₀ fun e => h (by rw [← cPl_cPl u, e, hu])]
def dl (x : K) : Ad K := (1 - eU u₀) + eU u₀ * algebraMap K (Ad K) x
lemma localAdele_apply_self (x : K) : dl u₀ x u₀ = algebraMap K (Ew K u₀) x := by
  change (1 - eU u₀) u₀ + (eU u₀ * algebraMap K (Ad K) x) u₀ = _
  rw [ad_mul, show (1 - eU u₀) u₀ = 1 - eU u₀ u₀ from rfl, idempotent_apply_self]
  simp; rfl
lemma localAdele_apply_of_ne {u : Pl K} (h : u ≠ u₀) (x : K) : dl u₀ x u = 1 := by
  change (1 - eU u₀) u + (eU u₀ * algebraMap K (Ad K) x) u = _
  rw [ad_mul, show (1 - eU u₀) u = 1 - eU u₀ u from rfl, idempotent_apply_of_ne u₀ h]
  simp
lemma localAdele_mul (x y : K) : dl u₀ x * dl u₀ y = dl u₀ (x * y) := FiniteAdeleRing.ext _ fun u => by
  rw [ad_mul]
  by_cases h : u = u₀
  · subst h; simp [localAdele_apply_self]
  · simp [localAdele_apply_of_ne u₀ h]
lemma localAdele_one : dl u₀ 1 = 1 := by simp [dl]
def singlePlaceIdele (x : Kˣ) : (Ad K)ˣ := ⟨dl u₀ x, dl u₀ (x⁻¹ : Kˣ), by rw [localAdele_mul, Units.mul_inv, localAdele_one], by
  rw [localAdele_mul, Units.inv_mul, localAdele_one]⟩
variable {u₀} in
lemma adelic_conj_localAdele (C : AdConj K) (hu : conjPlace K u₀ = u₀) {x : K} (hx : star x = x) : C.c (dl u₀ x) = dl u₀ x := by
  simp only [dl, map_add, map_sub, map_mul, map_one, adelic_conj_idempotent C hu, C.ext]
  congr 3
def mM (A B : K) (Y : Matrix (Fin 2) (Fin 2) (Ad K)) : Matrix (Fin 2) (Fin 2) (Ad K) :=
  (1 - eU u₀) • (1 : Matrix (Fin 2) (Fin 2) (Ad K)) +
    eU u₀ • (algebraMap K (Ad K) A • (1 : Matrix (Fin 2) (Fin 2) (Ad K)) + algebraMap K (Ad K) B • Y)
lemma commute_mM (A B : K) (Y : Matrix (Fin 2) (Fin 2) (Ad K)) : Commute (mM u₀ A B Y) Y :=
  (((Commute.one_left _).smul_left _).add_left ((((Commute.one_left _).smul_left _).add_left
    ((Commute.refl _).smul_left _)).smul_left _))
variable {u₀} in
lemma map_conj_mM (C : AdConj K) (hu : conjPlace K u₀ = u₀) {A B : K} (hA : star A = A) (hB : star B = B)
    {Y : Matrix (Fin 2) (Fin 2) (Ad K)} (hY : Y.map C.c = Y) : (mM u₀ A B Y).map C.c = mM u₀ A B Y := by
  have := map_lin C.c.toRingHom (1 - eU u₀) (eU u₀) (algebraMap K (Ad K) A) (algebraMap K (Ad K) B) Y
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [mM, this, hY]
  simp only [map_sub, map_one, adelic_conj_idempotent C hu, C.ext]
  congr 5
lemma det_mM (A B T N : K) (Y : Matrix (Fin 2) (Fin 2) (Ad K))
    (hT : (Y.map (ev u₀)).trace = algebraMap K (Ew K u₀) T)
    (hN : (Y.map (ev u₀)).det = algebraMap K (Ew K u₀) N) :
    (mM u₀ A B Y).det = dl u₀ (A ^ 2 + A * B * T + B ^ 2 * N) := FiniteAdeleRing.ext _ fun u => by
  have e : (mM u₀ A B Y).det u = (ev u).toRingHom (mM u₀ A B Y).det := rfl
  rw [e, RingHom.map_det, RingHom.mapMatrix_apply, mM, map_lin]
  by_cases h : u = u₀
  · subst h
    have e1 : (ev u).toRingHom (eU u) = 1 := idempotent_apply_self u
    have e2 : (ev u).toRingHom (1 - eU u) = 0 := by rw [map_sub, e1, map_one, sub_self]
    have hT' := hT
    have hN' := hN
    rw [localAdele_apply_self, e1, e2, zero_smul, zero_add, one_smul]
    erw [det_lin, hT', hN']
    simp [map_add, map_mul, map_pow]
  · have e1 : (ev u).toRingHom (eU u₀) = 0 := idempotent_apply_of_ne u₀ h
    rw [localAdele_apply_of_ne u₀ h, e1, map_sub, e1, zero_smul, add_zero, map_one, sub_zero, one_smul, det_one]
end adele
abbrev sc {K : Type} [Field K] [NumberField K] (z : (Ad K)ˣ) : FiniteAdelicGL2 K := GeneralLinearGroup.scalar (Fin 2) z
section
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
lemma sc_comm (z : (Ad K)ˣ) (g : FiniteAdelicGL2 K) : g * sc z = sc z * g :=
  Units.ext (Matrix.scalar_commute (z : Ad K) (fun _ => Commute.all _ _) g.val).symm.eq
theorem θ_key (C : AdConj K) (M : FiniteAdelicGL2 K) (hM : GeneralLinearGroup.map C.c.toRingHom M = M) (k D ν : (Ad K)ˣ)
    (hD : GeneralLinearGroup.det M = D) (h : ν = C.u k * D * k) : QuaternionJacquetLanglands.θ C (sc k * M) * sc ν = sc k * M := by
  have h1 : GeneralLinearGroup.map C.c.toRingHom (sc k) = sc (C.u k) := by
    ext i j; simp [sc, Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp [AdConj.u]
  have h2 : GeneralLinearGroup.det (sc (C.u k)) = C.u k ^ 2 := by
    ext; simp [sc, sq]
  change GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom (sc k * M)))⁻¹ *
    GeneralLinearGroup.map C.c.toRingHom (sc k * M) * sc ν = _
  rw [map_mul, hM, h1, map_mul, h2, hD, mul_assoc, mul_assoc, sc_comm, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, h]
  congr 2
  rw [sq]
  group
lemma v_unit (x : (Ad K)ˣ) (u : Pl K) : Valued.v (x.val u) ≠ 0 := (Valuation.ne_zero_iff _).2 fun e => by
  have : x.val u * (x⁻¹).val u = 1 := by rw [← ad_mul, x.mul_inv]; rfl
  rw [e, zero_mul] at this
  exact zero_ne_one this
lemma log3 {p q r : ℤᵐ⁰} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) : log (p * q * r⁻¹) = log p + log q - log r := by
  rw [log_mul (mul_ne_zero hp hq) (inv_ne_zero hr), log_mul hp hq, log_inv, sub_eq_add_neg]
end
variable {d : CMQuaternionData} {s : Pl d.K}
theorem asm (hU : UnitaryTraceComparison.CMClassFieldTheory.Unr d.K) {X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {t n : d.F} (y : (FiniteAdeles₄ d.F)ˣ)
    (hs : conjPlace d.K s ≠ s) (hX : HasTraceDetAway d s X t n) {u₀ : Pl d.K} (hu₀ : conjPlace d.K u₀ = u₀) (α β : d.F)
    (hN : α ^ 2 + t * α * β + n * β ^ 2 ≠ 0) (a : d.Fˣ)
    (he : ∀ u, conjPlace d.K u = u → u ≠ u₀ → Even (log (u.valuation d.K (algebraMap d.F d.K a)) +
      log (Valued.v ((aA d y).val u))))
    (h0 : Even (log (u₀.valuation d.K (algebraMap d.F d.K a)) + log (Valued.v ((aA d y).val u₀)) -
      log (u₀.valuation d.K (algebraMap d.F d.K (α ^ 2 + t * α * β + n * β ^ 2))))) :
    ∃ T, Tor d s X T (rationalUnitsToIdeles d a * aA d y) := by
  let Y := X.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)
  have hu₁ : u₀ ≠ s := fun e => hs (e ▸ hu₀)
  have hu₂ : u₀ ≠ conjPlace d.K s := fun e => hs (by rw [← e, ← hu₀, e, cPl_cPl])
  obtain ⟨tr, dt⟩ := hX u₀ hu₁ hu₂
  have hdet : (mM u₀ (algebraMap d.F d.K α) (algebraMap d.F d.K β) Y).det =
      dl u₀ (algebraMap d.F d.K (α ^ 2 + t * α * β + n * β ^ 2)) := by
    rw [det_mM u₀ _ _ (algebraMap d.F d.K t) (algebraMap d.F d.K n) Y tr dt]
    congr 1
    simp only [map_add, map_mul, map_pow]
    ring
  have nN : algebraMap d.F d.K (α ^ 2 + t * α * β + n * β ^ 2) ≠ 0 := (_root_.map_ne_zero _).2 hN
  let Nk : d.Kˣ := Units.mk0 _ nN
  let D := singlePlaceIdele u₀ Nk
  let M : FiniteAdelicGL2 d.K := GeneralLinearGroup.mk'' (mM u₀ (algebraMap d.F d.K α) (algebraMap d.F d.K β) Y)
    (by rw [hdet]; exact D.isUnit)
  have hY : Y.map d.C.c = Y := by
    exact Matrix.ext fun i j => QuaternionJacquetLanglands.AdelicConjugation₂.adelicConj_baseAdele (F := d.F) d.C _
  have cM : GeneralLinearGroup.map d.C.c.toRingHom M = M :=
    Units.ext (map_conj_mM d.C hu₀ (QuaternionJacquetLanglands.AdelicConjugation₂.star_alg α) (QuaternionJacquetLanglands.AdelicConjugation₂.star_alg β) hY)
  have dM : GeneralLinearGroup.det M = D := Units.ext hdet
  let S := (rationalUnitsToIdeles d a * aA d y) * D⁻¹
  have sN : star ((Nk⁻¹ : d.Kˣ) : d.K) = ((Nk⁻¹ : d.Kˣ) : d.K) := by
    rw [Units.val_inv_eq_inv_val, star_inv₀]
    exact congrArg _ (QuaternionJacquetLanglands.AdelicConjugation₂.star_alg (F := d.F) _)
  have eS : S.val = algebraMap d.K (Ad d.K) (algebraMap d.F d.K a) * UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K y *
      dl u₀ ((Nk⁻¹ : d.Kˣ) : d.K) := rfl
  have cS : d.C.c S = S := by
    rw [eS, map_mul, map_mul, d.C.ext, QuaternionJacquetLanglands.AdelicConjugation₂.adelicConj_baseAdele, adelic_conj_localAdele d.C hu₀ sN]
    congr 3
    exact QuaternionJacquetLanglands.AdelicConjugation₂.star_alg (F := d.F) _
  have vS : ∀ u, Valued.v (S.val u) = u.valuation d.K (algebraMap d.F d.K a) * Valued.v ((aA d y).val u) *
      Valued.v (dl u₀ ((Nk⁻¹ : d.Kˣ) : d.K) u) := fun u => by
    rw [eS, ad_mul, ad_mul, map_mul, map_mul]
    congr 2
    exact v_alg u _
  have a0 : ∀ u : Pl d.K, u.valuation d.K (algebraMap d.F d.K a) ≠ 0 := fun u =>
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 a.ne_zero)
  obtain ⟨k, hk⟩ := UnitaryTraceComparison.CMClassFieldTheory.ad_norm d.C hU S cS fun u hu => by
    rw [vS]
    by_cases e : u = u₀
    · subst e
      rw [localAdele_apply_self, v_alg, Units.val_inv_eq_inv_val, map_inv₀, log3 (a0 u) (v_unit _ u)
        ((Valuation.ne_zero_iff _).2 Nk.ne_zero)]
      exact h0
    · rw [localAdele_apply_of_ne u₀ e, map_one, mul_one, log_mul (a0 u) (v_unit _ u)]
      exact he u hu e
  have key := θ_key d.C M cM k D (rationalUnitsToIdeles d a * aA d y) dM (Units.ext (by
    have h1 : ((rationalUnitsToIdeles d a * aA d y : (Ad d.K)ˣ) : Ad d.K) = S.val * D.val := by simp [S]
    rw [h1, hk]
    change d.C.c k * k * D.val = d.C.c k * D.val * k
    ring))
  have c0 : Commute (sc k * M).val Y :=
    (Matrix.scalar_commute (k : Ad d.K) (fun _ => Commute.all _ _) Y).mul_left (commute_mM u₀ _ _ Y)
  exact ⟨sc k * M, fun u _ _ => ⟨c0.map (RingHom.mapMatrix (ev u).toRingHom), congrArg (SimpleTraceFormula.cp u) key⟩⟩
lemma log_ae {K : Type} [Field K] [NumberField K] [IsCMField K] (Y : (Ad K)ˣ) :
    ∀ᶠ u in Filter.cofinite, log (Valued.v (Y.val u)) = 0 :=
  ((Filter.eventually_cofinite.2 (ad_ae Y.val)).and (Filter.eventually_cofinite.2 (ad_ae (Y⁻¹).val))).mono
    fun u h => by
      have e : Valued.v (Y.val u) * Valued.v ((Y⁻¹).val u) = 1 := by
        rw [← map_mul, ← ad_mul, Y.mul_inv]
        exact map_one _
      have : (1 : ℤᵐ⁰) ≤ Valued.v (Y.val u) := e ▸ mul_le_of_le_one_right' h.2
      rw [le_antisymm h.1 this, log_one]
end HilbertGaloisRepresentation.PrescribedParities
namespace HilbertGaloisRepresentation
open HilbertGaloisRepresentation.PrescribedParities
theorem ideleNormDecomposition_holds : IdeleNormDecomposition := by
  intro d s X t n y hsp hX hq
  have hU : UnitaryTraceComparison.CMClassFieldTheory.Unr d.K := d.unr
  have hs : conjPlace d.K s ≠ s := fun e => by
    obtain ⟨x, hx, -, hn⟩ := hsp
    exact hn (by rw [e]; exact hx)
  have hsq : ∀ z : d.K, z ^ 2 ≠ algebraMap d.F d.K (t ^ 2 - 4 * n) := fun z e => hq ⟨algebraMap d.K (Ew d.K s) z, by
    change algebraMap d.K _ (algebraMap d.F d.K _) = _
    rw [← e, map_pow, sq]⟩
  obtain ⟨u₀, hu₀, α, β, ho⟩ := exists_inert_place_odd_norm_valuation hU t n hsq
  obtain ⟨t₁, s₁, p₁, e₁⟩ := exA hU (fun u => log (Valued.v ((aA d y).val u))) (log_ae _) u₀ hu₀
  obtain ⟨a, ha⟩ := ((stH d).hi t₁).1 s₁
  have a0 : a ≠ 0 := fun e => t₁.ne_zero (by rw [← ha, e, map_zero])
  let a' := Units.mk0 a a0
  have pos : ∀ φ, 0 < reF d φ a' := fun φ => by
    change 0 < (φ (algebraMap d.F d.K a)).re
    rw [ha]; exact p₁ φ
  have he : ∀ u, conjPlace d.K u = u → u ≠ u₀ → Even (log (u.valuation d.K (algebraMap d.F d.K a')) +
      log (Valued.v ((aA d y).val u))) := fun u h1 h2 => by
    change Even (log (u.valuation d.K (algebraMap d.F d.K a)) + _)
    rw [ha]; exact e₁ u h1 h2
  have ea : algebraMap d.F d.K a' = t₁ := ha
  by_cases hp : Even (log (u₀.valuation d.K t₁) + log (Valued.v ((aA d y).val u₀)))
  · obtain ⟨T, hT⟩ := asm hU y hs hX hu₀ 1 0 (by simp) a' he (by
      rw [ea]; simpa using hp)
    exact ⟨a', T, pos, hT⟩
  · have hN : α ^ 2 + t * α * β + n * β ^ 2 ≠ 0 := fun e => by
      rw [e, map_zero, map_zero, log_zero] at ho
      exact absurd ho (by decide)
    obtain ⟨T, hT⟩ := asm hU y hs hX hu₀ α β hN a' he (by
      rw [ea]; exact (Int.not_even_iff_odd.1 hp).sub_odd ho)
    exact ⟨a', T, pos, hT⟩
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Cl
section gen
variable {L : Type} [Field L] {B : Type} [Ring B] [Algebra L B]
def cj (h : Bˣ) : B ≃ₐ[L] B where
  toFun b := h * b * h⁻¹.val
  invFun b := h⁻¹.val * b * h
  left_inv b := by simp [mul_assoc]
  right_inv b := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  commutes' a := by simp [Algebra.commutes, mul_assoc]
theorem minpoly_units_conj₂ (h : Bˣ) (g : B) : minpoly L (h * g * h⁻¹.val) = minpoly L g := minpoly.algEquiv_eq (cj h) g
end gen
theorem quad {L : Type} [Field L] [CharZero L] {b c : L} (hd : ¬ IsSquare (b ^ 2 - 4 * c)) :
    Irreducible (X ^ 2 - C b * X + C c : L[X]) ∧ (X ^ 2 - C b * X + C c : L[X]).Monic ∧
      (X ^ 2 - C b * X + C c : L[X]).natDegree = 2 := by
  have hm : (X ^ 2 - C b * X + C c : L[X]).Monic := by monicity!
  have h2 : (X ^ 2 - C b * X + C c : L[X]).natDegree = 2 := by compute_degree!
  refine ⟨(Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega) (by omega)).2 ?_, hm, h2⟩
  refine Multiset.eq_zero_of_forall_notMem fun r hr => hd ?_
  have := (Polynomial.mem_roots'.1 hr).2
  simp [IsRoot] at this
  exact ⟨2 * r - b, by linear_combination (-4 : L) * this⟩
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}
theorem finrank_Bw_eq_two_sq : Module.finrank (Ew d.K s) (LocalAlgebraAt A.B s) = 2 ^ 2 := by
  rw [Module.finrank_baseChange, A.dat.dim]
theorem isCentral_Bw : Algebra.IsCentral (Ew d.K s) (LocalAlgebraAt A.B s) := by
  have := A.dat.central
  refine ⟨fun x hx => ?_⟩
  obtain ⟨a, e⟩ := DefiniteUnitaryGroup.exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
  exact ⟨a, e.symm⟩
theorem match_of {g : GLw s 2} {g' : (LocalAlgebraAt A.B s)ˣ} {P : (Ew d.K s)[X]} (hP : Irreducible P) (hm : P.Monic)
    (h2 : P.natDegree = 2) (hg : g.val.charpoly = P) (ha : aeval g'.val P = 0) : DefiniteUnitaryGroup.Match g g' := by
  letI : TopologicalSpace (LocalAlgebraAt A.B s) := moduleTopology (Ew d.K s) _
  haveI : IsModuleTopology (Ew d.K s) (LocalAlgebraAt A.B s) := ⟨rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hM, -⟩ := SimpleTraceFormula.div d.K s 2 (LocalAlgebraAt A.B s) two_pos
    (A.dat.div s (by simp)) isCentral_Bw finrank_Bw_eq_two_sq
  have e := minpoly.eq_of_irreducible_of_monic hP ha hm
  refine (hM g g').2 ⟨?_, by rw [hg, e]⟩
  rw [SimpleTraceFormula.IsEllipticRegularDivision, ← e, h2]
theorem form_conj (P M : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) :
    star (P *ᵥ y) ⬝ᵥ (M *ᵥ (P *ᵥ y)) = star y ⬝ᵥ ((Pᴴ * M * P) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
theorem psi_sim {h : A.Bˣ} {x : A.B0} {z : d.K} {c : ℚ} (hb : (h : A.B) = z • A.i x)
    (hc : algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star z) = c) :
    (A.I.ψ h)ᴴ * A.I.ψ A.C.b0 * A.I.ψ h = (c : ℂ) • A.I.ψ A.C.b0 := by
  rw [← A.I.arch.2, ← map_mul, ← map_mul, hb, star_b, hc, map_mul, A.I.arch.1, Matrix.smul_eq_diagonal_mul, Matrix.scalar_apply]
  simp
theorem conj_mem_Eset (hU : A.Uni) {w : Pl d.K} (v : Over d.K w) {γ δ : A.G} (hγ : γ ∈ DominantEigenlineElements A.C A.I v)
    (hδ : δ ∈ TwistedShimuraCohomology.Del A.B A.C) : δ * γ * δ⁻¹ ∈ DominantEigenlineElements A.C A.I v := by
  obtain ⟨g, tt, n, lam, u, y, e1, e2, e3, e4, e5, e6, e7⟩ := hγ
  obtain ⟨x, z, c, c0, hv, hc⟩ := (hU.2 δ).1 hδ
  obtain ⟨h, hh⟩ : δ.1 ∈ (UnitaryTraceComparison.rationalToFiniteAdelicUnits (E := d.K) (B := A.B)).range := hδ
  have hb : (h : A.B) = (z : d.K) • A.i x := inc_inj ((congrArg Units.val hh).trans hv)
  have mp : minpoly d.K ((h * g * h⁻¹ : A.Bˣ) : A.B) = minpoly d.K (g : A.B) := minpoly_units_conj₂ h g
  refine ⟨h * g * h⁻¹, tt, n, lam, u, A.I.ψ h *ᵥ y, ?_, by rw [mp, e2], e3, by rw [mp]; exact e4, e5, ?_, ?_⟩
  · simp only [map_mul, map_inv, hh, e1]; rfl
  · rw [Matrix.mulVec_mulVec, Units.val_mul, Units.val_mul, map_mul, map_mul, mul_assoc, ← map_mul, ← map_mul A.I.ψ (h⁻¹ : A.Bˣ).val, Units.inv_mul, map_one,
      mul_one, map_mul, ← Matrix.mulVec_mulVec, e6, Matrix.mulVec_smul]
  · rw [form_conj, psi_sim hb hc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
    simp only [Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero]
    exact mul_pos (Rat.cast_pos.2 c0) e7
theorem x_notin {w : Pl d.K} {v : Over d.K w} {γ : A.G} (hγ : γ ∈ DominantEigenlineElements A.C A.I v) {x : A.B0} {z : d.K}
    (hv : γ.1.val = 1 ⊗ₜ[d.K] (z • A.i x)) : x ∉ (algebraMap d.F A.B0).range := by
  rintro ⟨f, rfl⟩
  obtain ⟨g, tt, n, lam, u, y, e1, e2, -⟩ := hγ
  have hb : (g : A.B) = algebraMap d.K A.B (z * algebraMap d.F d.K f) := by
    rw [map_mul, ← Algebra.smul_def, ← A.i_alg]
    exact inc_inj ((congrArg Units.val e1).trans hv)
  rw [hb, minpoly.eq_X_sub_C] at e2
  have := congrArg natDegree e2
  rw [natDegree_X_sub_C, show (X ^ 2 - C tt * X + C n : d.K[X]).natDegree = 2 by compute_degree!] at this
  omega
theorem x'_notin (hA : QuaternionJacquetLanglands.Alg) {x : A.B0} (hx : x ∉ (algebraMap d.F A.B0).range) {x' : d.Q.D} (ht : A.trd x = d.Q.trd x')
    (hn : A.reducedNorm₂ x = d.Q.reducedNorm₂ x') : x' ∉ (algebraMap d.F d.Q.D).range := by
  rintro ⟨f, rfl⟩
  refine (A.sn x hx).2.1 ?_
  rw [ht, hn, (q_alg hA f).1, (q_alg hA f).2, show (2 * f) ^ 2 - 4 * f ^ 2 = 0 by ring, map_zero]
  exact IsSquare.zero
theorem aeval_smul_reduced_charpoly_eq_zero (x : A.B0) (z : d.K) : aeval (1 ⊗ₜ[d.K] (z • A.i x) : LocalAlgebraAt A.B s) (X ^ 2 -
    C (algebraMap d.K (Ew d.K s) (z * algebraMap d.F d.K (A.trd x))) * X +
    C (algebraMap d.K (Ew d.K s) (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x))) : (Ew d.K s)[X]) = 0 := by
  have e : (X ^ 2 - C (algebraMap d.K (Ew d.K s) (z * algebraMap d.F d.K (A.trd x))) * X +
      C (algebraMap d.K (Ew d.K s) (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x))) : (Ew d.K s)[X]) =
      (X ^ 2 - C (z * algebraMap d.F d.K (A.trd x)) * X + C (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x)) : d.K[X]).map
        (algebraMap d.K (Ew d.K s)) := by simp
  rw [e, aeval_map_algebraMap]
  have h2 : (1 ⊗ₜ[d.K] (z • A.i x) : LocalAlgebraAt A.B s) = Algebra.TensorProduct.includeRight (z • A.i x) := rfl
  rw [h2, aeval_algHom_apply]
  have hc : A.i x * A.i x = algebraMap d.F d.K (A.trd x) • A.i x - algebraMap d.F d.K (A.reducedNorm₂ x) • (1 : A.B) := by
    have := congrArg A.i (A.cay x)
    rw [map_mul, map_sub, A.i_alg, A.i_alg, mul_sub, ← Algebra.commutes, ← Algebra.smul_def] at this
    rw [Algebra.smul_def _ (1 : A.B), mul_one, ← this]; abel
  have this : aeval (z • A.i x) (X ^ 2 - C (z * algebraMap d.F d.K (A.trd x)) * X + C (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x)) : d.K[X]) = 0 := by
    have e3 : aeval (z • A.i x) (X ^ 2 - C (z * algebraMap d.F d.K (A.trd x)) * X + C (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x)) : d.K[X]) =
        (z • A.i x) * (z • A.i x) - (z * algebraMap d.F d.K (A.trd x)) • (z • A.i x) + (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x)) • (1 : A.B) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, pow_two, Algebra.smul_def, mul_one]
    rw [e3, smul_mul_smul_comm, hc]
    module
  rw [this, map_zero]
variable (t : A.Tr)
theorem R_match (hA : QuaternionJacquetLanglands.Alg) {w : Pl d.K} {v : Over d.K w} {γ : H2 d s × A.LocalAlgebraUnits} {γ' : H2 d s × GLw s 2} (h : t.R v γ γ') :
    DefiniteUnitaryGroup.Match γ'.2 γ.2 := by
  obtain ⟨⟨δ, hδ, rfl⟩, -, ⟨x, x', z, h1, h2, ht, hn⟩, -⟩ := h
  rw [MulEquiv.symm_apply_apply] at h1
  have hx := x_notin hδ h1
  have sn := (A.sn x hx).2.1
  have cz : CharZero (Ew d.K s) := charZero_of_injective_algebraMap (algebraMap d.K (Ew d.K s)).injective
  set zs := algebraMap d.K (Ew d.K s) z with hzs
  have z0 : zs ≠ 0 := by simp [hzs]
  have hd : ¬ IsSquare ((algebraMap d.K (Ew d.K s) (z * algebraMap d.F d.K (A.trd x))) ^ 2 -
      4 * algebraMap d.K (Ew d.K s) (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x))) := by
    rintro ⟨r, hr⟩
    refine sn ⟨r / zs, ?_⟩
    have e : fu d s (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) = algebraMap d.K (Ew d.K s) (algebraMap d.F d.K (A.trd x)) ^ 2 -
        4 * algebraMap d.K (Ew d.K s) (algebraMap d.F d.K (A.reducedNorm₂ x)) := by
      rw [map_sub, map_pow, map_mul, map_ofNat]; rfl
    rw [map_mul, map_mul, map_pow, ← hzs] at hr
    rw [e, div_mul_div_comm, eq_div_iff (mul_ne_zero z0 z0)]
    linear_combination hr
  obtain ⟨ir, mo, de⟩ := quad hd
  refine match_of ir mo de ?_ ?_
  · have e1 : γ'.2.val = zs • mw s x'.val := by
      have := eΓ_s t (t.eΓ.symm γ')
      rw [MulEquiv.apply_symm_apply, h2] at this
      exact this.trans (map_ev_smul_mq s z x')
    have e2 : fu d s (d.Q.trd x') = algebraMap d.K (Ew d.K s) (algebraMap d.F d.K (A.trd x)) := by rw [ht]; rfl
    have e3 : fu d s (d.Q.reducedNorm₂ x') = algebraMap d.K (Ew d.K s) (algebraMap d.F d.K (A.reducedNorm₂ x)) := by rw [hn]; rfl
    rw [e1, Matrix.charpoly_fin_two, Matrix.trace_smul, Matrix.det_smul, trace_mw hA, det_mw hA, e2, e3, map_mul, map_mul, map_pow,
      ← hzs, smul_eq_mul, Fintype.card_fin]
    simp only [map_mul, map_pow, ← hzs, C_mul, C_pow]
  · rw [eG_snd_val_of_rational t δ h1]; exact aeval_smul_reduced_charpoly_eq_zero x.val z.val
end Cl
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Cl
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)
def bu (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) : A.B →+* Matrix (Fin 2) (Fin 2) (Ew d.K u) :=
  (A.ψ u hu hu').toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight : A.B →ₐ[d.K] LocalAlgebraAt A.B u).toRingHom
theorem bu_eq_psi_one_tmul (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) (b : A.B) : bu u hu hu' b = A.ψ u hu hu' (1 ⊗ₜ[d.K] b) := rfl
theorem bu_injective (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) : Function.Injective (bu (A := A) u hu hu') := RingHom.injective _
theorem bu_smul (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) (z : d.K) (b : A.B) :
    bu u hu hu' (z • b) = algebraMap d.K (Ew d.K u) z • bu u hu hu' b := by
  rw [bu_eq_psi_one_tmul, bu_eq_psi_one_tmul, ← map_smul]
  congr 1
  rw [TensorProduct.tmul_smul, algebraMap_smul]
theorem bu_algebraMap_add_smul (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) (x : A.B0) (a b : d.F) :
    bu u hu hu' (A.i (algebraMap d.F _ a + b • x)) = fu d u a • 1 + fu d u b • bu u hu hu' (A.i x) := by
  have e : A.i (algebraMap d.F _ a + b • x) = algebraMap d.F d.K a • (1 : A.B) + algebraMap d.F d.K b • A.i x := by
    rw [map_add, Algebra.smul_def b, map_mul, A.i_alg, A.i_alg, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [e, map_add, bu_smul, bu_smul, map_one]; rfl
theorem mw_algebraMap (u : Pl d.K) (a : d.F) : mw u (algebraMap d.F d.Q.D a) = fu d u a • 1 := by
  rw [mw_eq_map_ev, mq_algebraMap]
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact AlgHom.commutes (DefiniteUnitaryGroup.ev u) _
  · simp [h]
theorem mw_algebraMap_add_smul (u : Pl d.K) (x : d.Q.D) (a b : d.F) :
    mw u (algebraMap d.F _ a + b • x) = fu d u a • 1 + fu d u b • mw u x := by
  rw [map_add, mw_algebraMap, Algebra.smul_def b x, map_mul, mw_algebraMap, smul_mul_assoc, one_mul]
def ConjugatesAwayFrom (η : H2 d s) (b : A.B0) (y : d.Q.D) : Prop := ∀ u hu hu',
  bu (A := A) u hu hu' (A.i b) * (p2 d u η.1).val = (p2 d u η.1).val * mw u y
theorem ConjugatesAwayFrom.lin {η : H2 d s} {b : A.B0} {y : d.Q.D} (h : ConjugatesAwayFrom η b y) (α β : d.F) :
    ConjugatesAwayFrom η (algebraMap d.F _ α + β • b) (algebraMap d.F _ α + β • y) := fun u hu hu' => by
  rw [bu_algebraMap_add_smul, mw_algebraMap_add_smul, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h u hu hu', one_mul, mul_one]
theorem ConjugatesAwayFrom.one : ConjugatesAwayFrom (A := A) (1 : H2 d s) 1 1 := fun u hu hu' => by simp
theorem cG {δ : A.G} {b : A.B} (h : δ.1.val = 1 ⊗ₜ[d.K] b) (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) :
    (p2 d u (t.eG δ).1.1).val = bu u hu hu' b := p2_eG_val_of_rational t δ h u hu hu'
theorem cΓ {g : G2 d} {x : d.Q.D} {z : d.K} (h : g.1.val = z • mq x) (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) :
    (p2 d u (t.eΓ g).1.1).val = algebraMap d.K (Ew d.K u) z • mw u x := by
  rw [eΓ_u t g u hu hu', h, map_ev_smul_mq]
theorem rel (hA : QuaternionJacquetLanglands.Alg) {η : H2 d s} {x0 : A.B0} {x0' : d.Q.Dˣ} (hl : ConjugatesAwayFrom η x0 x0'.val) {δ : A.G} {g : G2 d} {z : d.Kˣ}
    {c : ℚ} (h0 : c ≠ 0) (hδ : δ.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x0)) (hg : g.1.val = (z : d.K) • mq x0'.val)
    (hc : algebraMap d.F d.K (A.reducedNorm₂ x0) * (z * star (z : d.K)) = c)
    (hc' : algebraMap d.F d.K (d.Q.reducedNorm₂ x0') * (z * star (z : d.K)) = c) :
    (t.eG δ).1 = η * (t.eΓ g).1 * η⁻¹ := by
  refine (H_conj (eΓ_S2 t hA h0 hg hc') (S2_eG_of_rational t h0 hδ hc) fun u hu hu' => ?_).symm
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, cΓ t hg u hu hu', cG t hδ u hu hu', bu_smul u hu hu', mul_smul_comm, smul_mul_assoc, hl u hu hu']
theorem triv_G (hU : A.Uni) {w : Pl d.K} (hw : w ≠ s) (hw' : w ≠ conjPlace d.K s) {y : H2 d s × A.LocalAlgebraUnits} (hy : y ∈ t.Δ) (h1 : y.1 = 1) :
    y = 1 := by
  obtain ⟨x, z, c, -, hv, -⟩ := (mem_Δ t hU y).1 hy
  have e := cG t hv w hw hw'
  rw [MulEquiv.apply_symm_apply, h1] at e
  have e2 : (z : d.K) • A.i x = 1 := bu_injective w hw hw' (by rw [← e, map_one]; simp)
  have e3 : t.eG.symm y = 1 := Subtype.ext (Units.ext (by rw [hv, e2]; rfl))
  simpa using congrArg t.eG e3
theorem triv_Γ (hA : QuaternionJacquetLanglands.Alg) (hK : SimilitudeGroupFacts d) {w : Pl d.K} (hw : w ≠ s) (hw' : w ≠ conjPlace d.K s) {y : H2 d s × GLw s 2} (hy : y ∈ t.Δ')
    (h1 : y.1 = 1) : y = 1 := by
  obtain ⟨x, z, c, -, hv, -⟩ := (mem_Δ' t hK y).1 hy
  have e := cΓ t (x := x.val) hv w hw hw'
  rw [MulEquiv.apply_symm_apply, h1] at e
  have e1 : algebraMap d.K (Ew d.K w) z • mw w x.val = 1 := by rw [← e]; simp
  have z0 : algebraMap d.K (Ew d.K w) z ≠ 0 := by simp
  have cen : x.val ∈ Subalgebra.center d.F d.Q.D := Subalgebra.mem_center_iff.2 fun b => mw_injective w (by
    have : algebraMap d.K (Ew d.K w) z • (mw w b * mw w x.val) = algebraMap d.K (Ew d.K w) z • (mw w x.val * mw w b) := by
      rw [← mul_smul_comm, ← smul_mul_assoc, e1, mul_one, one_mul]
    rw [map_mul, map_mul]
    exact smul_right_injective _ z0 this)
  obtain ⟨f, hf⟩ := Algebra.mem_bot.1 (d.Q.central.out cen)
  rw [← hf, mw_algebraMap, smul_smul] at e1
  have e2 : (z : d.K) * algebraMap d.F d.K f = 1 := by
    have := congrFun (congrFun e1 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact (algebraMap d.K (Ew d.K w)).injective (by rw [map_mul, map_one]; exact this)
  have e3 : t.eΓ.symm y = 1 := Subtype.ext (Units.ext (by
    change (t.eΓ.symm y).1.val = 1
    rw [hv]
    change (z : d.K) • mq x.val = 1
    rw [← hf, mq_algebraMap, ← algebraMap_smul (Ad d.K) (z : d.K), smul_smul, ← map_mul, e2, map_one, one_smul]))
  simpa using congrArg t.eΓ e3
end Cl
end HilbertGaloisRepresentation
namespace HilbertGaloisRepresentation
namespace Cl
theorem graph {G G' H : Type} [Group G] [Group G'] [Group H] (P : Subgroup G) (P' : Subgroup G') (f : G →* H) (f' : G' →* H)
    (i1 : ∀ a ∈ P, f a = 1 → a = 1) (i2 : ∀ b ∈ P', f' b = 1 → b = 1) (h1 : ∀ a ∈ P, ∃ b ∈ P', f a = f' b)
    (h2 : ∀ b ∈ P', ∃ a ∈ P, f a = f' b) : ∃ j : P ≃* P', ∀ y, f y.1 = f' (j y).1 := by
  choose! p hp hpf using h1
  choose! q hq hqf using h2
  have u1 : ∀ a ∈ P, ∀ a' ∈ P, f a = f a' → a = a' := fun a ha a' ha' e =>
    inv_mul_eq_one.1 (i1 _ (P.mul_mem (P.inv_mem ha) ha') (by rw [map_mul, map_inv, e, inv_mul_cancel]))
  have u2 : ∀ a ∈ P', ∀ a' ∈ P', f' a = f' a' → a = a' := fun a ha a' ha' e =>
    inv_mul_eq_one.1 (i2 _ (P'.mul_mem (P'.inv_mem ha) ha') (by rw [map_mul, map_inv, e, inv_mul_cancel]))
  refine ⟨{ toFun := fun y => ⟨p y.1, hp _ y.2⟩, invFun := fun y => ⟨q y.1, hq _ y.2⟩, left_inv := fun y => Subtype.ext ?_,
            right_inv := fun y => Subtype.ext ?_, map_mul' := fun a b => Subtype.ext ?_ }, fun y => hpf _ y.2⟩
  · exact u1 _ (hq _ (hp _ y.2)) _ y.2 (by rw [hqf _ (hp _ y.2), ← hpf _ y.2])
  · exact u2 _ (hp _ (hq _ y.2)) _ y.2 (by rw [← hpf _ (hq _ y.2), hqf _ y.2])
  · change p (a * b).1 = p a.1 * p b.1
    exact u2 _ (hp _ (a * b).2) _ (P'.mul_mem (hp _ a.2) (hp _ b.2)) (by
      rw [← hpf _ (a * b).2, map_mul f', ← hpf _ a.2, ← hpf _ b.2, Subgroup.coe_mul, map_mul])
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)
theorem comm_B {x0 x : A.B0} {z0 z : d.Kˣ} (h : (1 ⊗ₜ[d.K] ((z0 : d.K) • A.i x0) : Ad d.K ⊗[d.K] A.B) * (1 ⊗ₜ[d.K] ((z : d.K) • A.i x)) =
    (1 ⊗ₜ[d.K] ((z : d.K) • A.i x)) * (1 ⊗ₜ[d.K] ((z0 : d.K) • A.i x0))) : Commute x0 x := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  have e := inc_inj h
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (z : d.K), ← map_mul, ← map_mul] at e
  exact a_inj (smul_right_injective _ (mul_ne_zero z0.ne_zero z.ne_zero) e)
theorem comm_D {a b : d.Q.D} {z0 z : d.Kˣ} (h : ((z0 : d.K) • mq a) * ((z : d.K) • mq b) = ((z : d.K) • mq b) * ((z0 : d.K) • mq a)) :
    Commute a b := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (z : d.K), ← map_mul, ← map_mul] at h
  exact mq_injective (smul_right_injective _ (mul_ne_zero z0.ne_zero z.ne_zero) h)
section
variable {δ0 : A.G} {g0 : G2 d} {x : A.B0ˣ} {x' : d.Q.Dˣ} {z : d.Kˣ} {η : H2 d s}
theorem conjugatesAwayFrom_of_conj (h1 : δ0.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x)) (h2 : g0.1.val = (z : d.K) • mq x'.val)
    (hη : (t.eG δ0).1 = η * (t.eΓ g0).1 * η⁻¹) : ConjugatesAwayFrom η x.val x'.val := fun u hu hu' => by
  have e := congrArg (fun h : H2 d s => p2 d u h.1) hη
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv] at e
  have e2 : p2 d u (t.eG δ0).1.1 * p2 d u η.1 = p2 d u η.1 * p2 d u (t.eΓ g0).1.1 := by rw [e]; group
  have e3 := congrArg Units.val e2
  rw [Units.val_mul, Units.val_mul, cG t h1 u hu hu', cΓ t h2 u hu hu', bu_smul u hu hu', smul_mul_assoc, mul_smul_comm] at e3
  exact smul_right_injective _ (by simp : algebraMap d.K (Ew d.K u) z ≠ 0) e3
theorem to_D (hA : QuaternionJacquetLanglands.Alg) (hK : SimilitudeGroupFacts d) (hU : A.Uni) (h1 : δ0.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x))
    (h2 : g0.1.val = (z : d.K) • mq x'.val) (ht : A.trd x = d.Q.trd x') (hn : A.reducedNorm₂ x = d.Q.reducedNorm₂ x')
    (hx : x.val ∉ (algebraMap d.F A.B0).range) (hl : ConjugatesAwayFrom η x.val x'.val) {y : H2 d s × A.LocalAlgebraUnits} (hy : y ∈ t.Δ)
    (hc0 : y * t.eG δ0 = t.eG δ0 * y) : ∃ y' ∈ t.Δ', y' * t.eΓ g0 = t.eΓ g0 * y' ∧ y.1 = η * y'.1 * η⁻¹ := by
  obtain ⟨x0, z0, c, c0, hv, hc⟩ := (mem_Δ t hU y).1 hy
  have hs : t.eG.symm y * δ0 = δ0 * t.eG.symm y := t.eG.injective (by simpa using hc0)
  have hcm : Commute x0.val x.val := comm_B (z0 := z0) (z := z) (by
    have := congrArg (fun a : A.G => a.1.val) hs
    simp only [Subgroup.coe_mul, Units.val_mul, hv, h1] at this
    exact this)
  obtain ⟨a, b, hab⟩ := ((A.sn x.val hx).1 x0.val).1 hcm
  have hN : d.Q.reducedNorm₂ (algebraMap d.F _ a + b • x'.val) = A.reducedNorm₂ x0 := by rw [reducedNorm_add_smul_definite hA, hab, reducedNorm_add_smul_algebra, ht, hn]
  have hX : algebraMap d.F d.Q.D a + b • x'.val ≠ 0 := fun e => by
    rw [e, ← map_zero (algebraMap d.F d.Q.D), (q_alg hA 0).2] at hN
    have : (c : d.K) = 0 := by rw [← hc, ← hN]; simp
    exact c0.ne' (by exact_mod_cast this)
  have hc' : algebraMap d.F d.K (d.Q.reducedNorm₂ (Units.mk0 _ hX).val) * (z0 * star (z0 : d.K)) = c := by rw [Units.val_mk0, hN, hc]
  obtain ⟨g, hg⟩ := exΓ hA c0.ne' hc'
  refine ⟨t.eΓ g, (mem_Δ' t hK _).2 ⟨Units.mk0 _ hX, z0, c, c0, by rw [MulEquiv.symm_apply_apply]; exact hg, hc'⟩, ?_, ?_⟩
  · rw [← map_mul, ← map_mul]
    refine congrArg _ (Subtype.ext (Units.ext ?_))
    change g.1.val * g0.1.val = g0.1.val * g.1.val
    have hcc : Commute (algebraMap d.F d.Q.D a + b • x'.val) x'.val :=
      ((Algebra.commute_algebraMap_left a _).add_left ((Commute.refl _).smul_left b))
    rw [hg, h2, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (z0 : d.K), ← map_mul, ← map_mul, Units.val_mk0, hcc.eq]
  · have hl' : ConjugatesAwayFrom η x0.val (Units.mk0 _ hX).val := by rw [hab, Units.val_mk0]; exact hl.lin a b
    have := rel t hA hl' c0.ne' hv hg hc hc'
    rwa [MulEquiv.apply_symm_apply] at this
theorem back_D (hA : QuaternionJacquetLanglands.Alg) (hK : SimilitudeGroupFacts d) (hU : A.Uni) (h1 : δ0.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x))
    (h2 : g0.1.val = (z : d.K) • mq x'.val) (ht : A.trd x = d.Q.trd x') (hn : A.reducedNorm₂ x = d.Q.reducedNorm₂ x')
    (hx : x'.val ∉ (algebraMap d.F d.Q.D).range) (hl : ConjugatesAwayFrom η x.val x'.val) {y' : H2 d s × GLw s 2} (hy : y' ∈ t.Δ')
    (hc0 : y' * t.eΓ g0 = t.eΓ g0 * y') : ∃ y ∈ t.Δ, y * t.eG δ0 = t.eG δ0 * y ∧ y.1 = η * y'.1 * η⁻¹ := by
  obtain ⟨x0, z0, c, c0, hv, hc⟩ := (mem_Δ' t hK y').1 hy
  have hs : t.eΓ.symm y' * g0 = g0 * t.eΓ.symm y' := t.eΓ.injective (by simpa using hc0)
  have hcm : Commute x0.val x'.val := comm_D (z0 := z0) (z := z) (by
    have := congrArg (fun a : G2 d => a.1.val) hs
    simp only [Subgroup.coe_mul, Units.val_mul, h2] at this
    rw [hv] at this
    exact this)
  obtain ⟨a, b, hab⟩ := (commute_iff_exists_eq_algebraMap_add_smul hA hx x0.val).1 hcm
  have hN : A.reducedNorm₂ (algebraMap d.F _ a + b • x.val) = d.Q.reducedNorm₂ x0 := by rw [reducedNorm_add_smul_algebra, hab, reducedNorm_add_smul_definite hA, ht, hn]
  have hX : algebraMap d.F A.B0 a + b • x.val ≠ 0 := fun e => by
    have n0 : A.reducedNorm₂ 0 = 0 := by simpa using reducedNorm_add_smul_algebra (A := A) 0 0 0
    rw [e, n0] at hN
    have : (c : d.K) = 0 := by rw [← hc, ← hN]; simp
    exact c0.ne' (by exact_mod_cast this)
  have hc' : algebraMap d.F d.K (A.reducedNorm₂ (Units.mk0 _ hX).val) * (z0 * star (z0 : d.K)) = c := by rw [Units.val_mk0, hN, hc]
  obtain ⟨δ, hδ⟩ := exG c0.ne' hc'
  refine ⟨t.eG δ, (mem_Δ t hU _).2 ⟨Units.mk0 _ hX, z0, c, c0, by rw [MulEquiv.symm_apply_apply]; exact hδ, hc'⟩, ?_, ?_⟩
  · rw [← map_mul, ← map_mul]
    refine congrArg _ (Subtype.ext (Units.ext ?_))
    change δ.1.val * δ0.1.val = δ0.1.val * δ.1.val
    have hcc : Commute (algebraMap d.F A.B0 a + b • x.val) x.val :=
      ((Algebra.commute_algebraMap_left a _).add_left ((Commute.refl _).smul_left b))
    rw [hδ, h1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (z0 : d.K), ← map_mul, ← map_mul, Units.val_mk0, hcc.eq]
  · have hl' : ConjugatesAwayFrom η (Units.mk0 _ hX).val x0.val := by rw [hab, Units.val_mk0]; exact hl.lin a b
    have hg : (t.eΓ.symm y').1.val = (z0 : d.K) • mq x0.val := hv
    have := rel t hA hl' c0.ne' hδ hg hc' hc
    rwa [MulEquiv.apply_symm_apply] at this
end
theorem R_conj (hA : QuaternionJacquetLanglands.Alg) (hK : SimilitudeGroupFacts d) {w : Pl d.K} {v : Over d.K w} {γ : H2 d s × A.LocalAlgebraUnits} {γ' : H2 d s × GLw s 2}
    (h : t.R v γ γ') {g : H2 d s × GLw s 2} (hg : g ∈ t.Δ') : t.R v γ (g * γ' * g⁻¹) := by
  obtain ⟨hE, hΔ, ⟨x, x', z, h1, h2, ht, hn⟩, η, hη⟩ := h
  obtain ⟨y, z0, c, -, hv, -⟩ := (mem_Δ' t hK g).1 hg
  have hv' : (t.eΓ.symm g).1.val = (z0 : d.K) • mq y.val := hv
  have h2' : (t.eΓ.symm γ').1.val = (z : d.K) • mq x'.val := h2
  refine ⟨hE, t.Δ'.mul_mem (t.Δ'.mul_mem hg hΔ) (t.Δ'.inv_mem hg), ⟨x, y * x' * y⁻¹, z, h1, ?_, ?_, ?_⟩, η * g.1⁻¹, ?_⟩
  · change _ = (z : d.K) • mq (y * x' * y⁻¹).val
    have e : (t.eΓ.symm g).1.val * (t.eΓ.symm γ').1.val = ((z : d.K) • mq (y * x' * y⁻¹).val) * (t.eΓ.symm g).1.val := by
      rw [hv', h2', smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (z0 : d.K), ← map_mul, ← map_mul]
      simp [mul_assoc]
    have e4 : (t.eΓ.symm (g * γ' * g⁻¹)).1.val = (t.eΓ.symm g).1.val * (t.eΓ.symm γ').1.val * ((t.eΓ.symm g).1⁻¹).val := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [e4, e]; exact Units.mul_inv_cancel_right _ (t.eΓ.symm g).1
  · rw [ht, Units.val_mul, Units.val_mul]; exact (q_conj hA x'.val y).1.symm
  · rw [hn, Units.val_mul, Units.val_mul]; exact (q_conj hA x'.val y).2.symm
  · rw [hη]; simp only [Prod.fst_mul, Prod.fst_inv]; group
theorem Z_data (hA : QuaternionJacquetLanglands.Alg) (hK : SimilitudeGroupFacts d) (hU : A.Uni) {ζ : d.Kˣ} {z : H2 d s × A.LocalAlgebraUnits} {z' : H2 d s × GLw s 2} (h : t.Z ζ z z') :
    (z ∈ t.Δ ∧ z ∈ Subgroup.center _) ∧ (z' ∈ t.Δ' ∧ z' ∈ Subgroup.center _ ∧ z'.1 = z.1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (t.eG.symm z).1.val = 1 ⊗ₜ[d.K] ((ζ : d.K) • A.i (1 : A.B0ˣ).val) := by
    rw [h2, Units.val_one, map_one, Algebra.algebraMap_eq_smul_one]
  have hv' : (t.eΓ.symm z').1.val = (ζ : d.K) • mq (1 : d.Q.Dˣ).val := by
    rw [h3, Units.val_one, map_one, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, algebraMap_smul]
  have hc : algebraMap d.F d.K (A.reducedNorm₂ (1 : A.B0ˣ).val) * (ζ * star (ζ : d.K)) = ((1 : ℚ) : d.K) := by
    rw [Units.val_one, map_one, map_one, one_mul, h1, Rat.cast_one]
  have hc' : algebraMap d.F d.K (d.Q.reducedNorm₂ (1 : d.Q.Dˣ).val) * (ζ * star (ζ : d.K)) = ((1 : ℚ) : d.K) := by
    rw [Units.val_one, q_one hA, map_one, one_mul, h1, Rat.cast_one]
  refine ⟨⟨(mem_Δ t hU z).2 ⟨1, ζ, 1, one_pos, hv, hc⟩, ?_⟩, (mem_Δ' t hK z').2 ⟨1, ζ, 1, one_pos, hv', hc'⟩, ?_, ?_⟩
  · refine Subgroup.mem_center_iff.2 fun g => ?_
    have : t.eG.symm g * t.eG.symm z = t.eG.symm z * t.eG.symm g := Subtype.ext (Units.ext (by
      change (t.eG.symm g).1.val * (t.eG.symm z).1.val = (t.eG.symm z).1.val * (t.eG.symm g).1.val
      have e : (1 ⊗ₜ[d.K] algebraMap d.K A.B (ζ : d.K) : Ad d.K ⊗[d.K] A.B) = algebraMap d.K (Ad d.K) (ζ : d.K) ⊗ₜ[d.K] 1 := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rw [h2, e]
      exact (_root_.UnitarySimilitudeShimura.cen _ _).symm))
    simpa using congrArg t.eG this
  · refine Subgroup.mem_center_iff.2 fun g => ?_
    have : t.eΓ.symm g * t.eΓ.symm z' = t.eΓ.symm z' * t.eΓ.symm g := Subtype.ext (Units.ext (by
      change (t.eΓ.symm g).1.val * (t.eΓ.symm z').1.val = (t.eΓ.symm z').1.val * (t.eΓ.symm g).1.val
      rw [h3]
      exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm.eq))
    simpa using congrArg t.eΓ this
  · have hl : ConjugatesAwayFrom (A := A) (1 : H2 d s) (1 : A.B0ˣ).val (1 : d.Q.Dˣ).val := ConjugatesAwayFrom.one
    have := rel t (δ := t.eG.symm z) (g := t.eΓ.symm z') (z := ζ) (c := 1) hA hl one_ne_zero hv hv' hc hc'
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, inv_one, one_mul, mul_one] at this
    exact this.symm
end Cl
end HilbertGaloisRepresentation
namespace HilbertGaloisRepresentation
namespace Cl
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)
theorem exists_centralizer_equiv (hA : QuaternionJacquetLanglands.Alg) (hK : SimilitudeGroupFacts d) (hU : A.Uni) {w : Pl d.K} (hw : w ≠ s) (hw' : w ≠ conjPlace d.K s) {v : Over d.K w}
    {γ : H2 d s × A.LocalAlgebraUnits} {γ' : H2 d s × GLw s 2} (h : t.R v γ γ') {ζ : d.Kˣ} {z : H2 d s × A.LocalAlgebraUnits} {z' : H2 d s × GLw s 2}
    (hZ : t.Z ζ z z') : ∃ (η : H2 d s) (j : ↥(t.Δ ⊓ Subgroup.centralizer {γ}) ≃* ↥(t.Δ' ⊓ Subgroup.centralizer {γ'})),
      γ.1 = η * γ'.1 * η⁻¹ ∧ (∀ y, y.1.1 = η * (j y).1.1 * η⁻¹) ∧ ∀ y, y.1 = z → (j y).1 = z' := by
  obtain ⟨⟨δ0, hδ0, rfl⟩, hΔ, ⟨x, x', zz, h1, h2, ht, hn⟩, η, hη⟩ := h
  obtain ⟨g0, rfl⟩ := t.eΓ.surjective γ'
  rw [MulEquiv.symm_apply_apply] at h1 h2
  have h2' : g0.1.val = (zz : d.K) • mq x'.val := h2
  have hx := x_notin hδ0 h1
  have hx' := x'_notin hA hx ht hn
  have hl := conjugatesAwayFrom_of_conj t h1 h2' hη
  obtain ⟨j, hj⟩ := graph (t.Δ ⊓ Subgroup.centralizer {t.eG δ0}) (t.Δ' ⊓ Subgroup.centralizer {t.eΓ g0})
    (MonoidHom.fst _ _) ((MulAut.conj η).toMonoidHom.comp (MonoidHom.fst _ _))
    (fun a ha e => triv_G t hU hw hw' ha.1 e)
    (fun b hb e => triv_Γ t hA hK hw hw' hb.1 (by simpa using e))
    (fun a ha => by
      obtain ⟨y', h3, h4, h5⟩ := to_D t hA hK hU h1 h2' ht hn hx hl ha.1 (Subgroup.mem_centralizer_singleton_iff.1 ha.2)
      exact ⟨y', ⟨h3, Subgroup.mem_centralizer_singleton_iff.2 h4⟩, h5⟩)
    (fun b hb => by
      obtain ⟨y, h3, h4, h5⟩ := back_D t hA hK hU h1 h2' ht hn hx' hl hb.1 (Subgroup.mem_centralizer_singleton_iff.1 hb.2)
      exact ⟨y, ⟨h3, Subgroup.mem_centralizer_singleton_iff.2 h4⟩, h5⟩)
  refine ⟨η, j, hη, hj, fun y hy => ?_⟩
  obtain ⟨-, zΔ', zC', e⟩ := Z_data t hA hK hU hZ
  have c1 : η * z'.1 = z'.1 * η := by
    have := congrArg Prod.fst (Subgroup.mem_center_iff.1 zC' (η, 1))
    simpa using this
  have e1 : (j y).1.1 = z'.1 := by
    have e2 : η * (j y).1.1 * η⁻¹ = z'.1 := by
      have := hj y
      simp only [MonoidHom.coe_fst, MonoidHom.comp_apply] at this
      rw [e, ← hy]; exact this.symm
    rw [← mul_right_inj η, ← mul_left_inj η⁻¹, e2, c1, mul_inv_cancel_right]
  have : ((j y).1)⁻¹ * z' = 1 := triv_Γ t hA hK hw hw' (t.Δ'.mul_mem (t.Δ'.inv_mem (j y).2.1) zΔ') (by simp [e1])
  exact inv_mul_eq_one.1 this
end Cl
theorem mTor : QuaternionJacquetLanglands.Alg → MatchedCentralizerProperties := by
  intro hA d s A t w v _ hw hw' hK hU
  refine ⟨?_, fun γ γ' h => ⟨Cl.R_match t hA h, fun g hg => Cl.R_conj t hA hK h hg⟩, fun ζ z z' hZ => ?_⟩
  · rintro γ ⟨δ0, h0, rfl⟩ g hg
    obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.1 hg
    exact ⟨δ * δ0 * δ⁻¹, Cl.conj_mem_Eset hU v h0 hδ, by simp⟩
  · obtain ⟨a, b⟩ := Cl.Z_data t hA hK hU hZ
    exact ⟨a, b, fun γ γ' h => Cl.exists_centralizer_equiv t hA hK hU hw hw' h hZ⟩
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TorusElementConjugacy
variable {d : CMQuaternionData} {s : Pl d.K}

theorem val_component_eq_map_ev (u : Pl d.K) (g : FiniteAdelicGL2 d.K) : (SimpleTraceFormula.cp u g).val = g.val.map (DefiniteUnitaryGroup.ev u) := rfl
theorem mat_ext {X Y : Matrix (Fin 2) (Fin 2) (Ad d.K)} (h : ∀ u, X.map (DefiniteUnitaryGroup.ev u) = Y.map (DefiniteUnitaryGroup.ev u)) : X = Y :=
  Matrix.ext fun i j => FiniteAdeleRing.ext _ fun u => congrFun (congrFun (h u) i) j
theorem cp_map_conj_eq_cF {E : FiniteAdelicGL2 d.K} {M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {u w : Pl d.K} (h : conjPlace d.K w = u)
    (hE : (SimpleTraceFormula.cp w E).val = cF d w M) : (SimpleTraceFormula.cp u (GeneralLinearGroup.map d.C.c.toRingHom E)).val = cF d u M := by
  refine Matrix.ext fun i j => ?_
  have e1 := congrFun (congrFun hE i) j
  change d.C.c (E.val i j) u = (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (M i j)) u
  rw [c_apply d.C h, show (E.val i j) w = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (M i j) w from e1, ← c_apply d.C h, Cg.adelic_conj_adeleMap]
theorem th_at {E : FiniteAdelicGL2 d.K} {M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {a : d.Fˣ} {u : Pl d.K}
    (hE' : (SimpleTraceFormula.cp (conjPlace d.K u) E).val = cF d (conjPlace d.K u) M) (hE : (SimpleTraceFormula.cp u E).val = cF d u M)
    (hd : (cF d u M).det = fu d u a) :
    SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C E * GeneralLinearGroup.scalar _ (rationalUnitsToIdeles d a)) = SimpleTraceFormula.cp u E := by
  set m := GeneralLinearGroup.map d.C.c.toRingHom E with hm
  have hm1 : (SimpleTraceFormula.cp u m).val = cF d u M := cp_map_conj_eq_cF (cPl_cPl u) hE'
  have hθ : QuaternionJacquetLanglands.θ d.C E = GeneralLinearGroup.scalar _ (GeneralLinearGroup.det m)⁻¹ * m := rfl
  have hdet : (Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (GeneralLinearGroup.det m) : (Ew d.K u)ˣ).val = fu d u a := by
    have := AutomorphicRepresentationsGL.det_map' (AutomorphicRepresentationsGL.ev u) m
    rw [← hd, ← hm1]
    exact (congrArg Units.val this).symm
  have ha : (Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (rationalUnitsToIdeles d a) : (Ew d.K u)ˣ).val = fu d u a := rfl
  have hu : Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (rationalUnitsToIdeles d a) = Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (GeneralLinearGroup.det m) :=
    Units.ext (ha.trans hdet.symm)
  rw [hθ, map_mul, map_mul]
  change SimpleTraceFormula.cp u (RationalSimilitudes.sc _) * SimpleTraceFormula.cp u m * SimpleTraceFormula.cp u (RationalSimilitudes.sc _) = _
  rw [RationalSimilitudes.component_sc_eq_scalar, RationalSimilitudes.component_sc_eq_scalar, hu, map_inv, map_inv]
  have : SimpleTraceFormula.cp u m = SimpleTraceFormula.cp u E := Units.ext (hm1.trans hE.symm)
  rw [this, Cg.sc_comm, mul_inv_cancel_left]
theorem th_loc {E : FiniteAdelicGL2 d.K} {M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {a : d.Fˣ}
    (hE : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = cF d u M)
    (hd : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (cF d u M).det = fu d u a) (u : Pl d.K) (h1 : u ≠ s) (h2 : u ≠ conjPlace d.K s) :
    SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C E * GeneralLinearGroup.scalar _ (rationalUnitsToIdeles d a)) = SimpleTraceFormula.cp u E := by
  have n1 : conjPlace d.K u ≠ s := fun e => h2 (by rw [← e, cPl_cPl])
  have n2 : conjPlace d.K u ≠ conjPlace d.K s := fun e => h1 (by rw [← cPl_cPl u, e, cPl_cPl])
  exact th_at (hE _ n1 n2) (hE u h1 h2) (hd u h1 h2)
theorem patch (M M' : Matrix (Fin 2) (Fin 2) (Ad d.K))
    (h : ∀ u, u ≠ s → u ≠ conjPlace d.K s → M.map (DefiniteUnitaryGroup.ev u) * M'.map (DefiniteUnitaryGroup.ev u) = 1 ∧ M'.map (DefiniteUnitaryGroup.ev u) * M.map (DefiniteUnitaryGroup.ev u) = 1) :
    ∃ E : FiniteAdelicGL2 d.K, ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = M.map (DefiniteUnitaryGroup.ev u) := by
  set p : Ad d.K := (1 - PrescribedParities.eU s) * (1 - PrescribedParities.eU (conjPlace d.K s)) with hp
  have p1 : ∀ u, u ≠ s → u ≠ conjPlace d.K s → p u = 1 := fun u h1 h2 => by
    rw [hp, ad_mul]; change (1 - PrescribedParities.eU s u) * (1 - PrescribedParities.eU (conjPlace d.K s) u) = 1
    rw [PrescribedParities.idempotent_apply_of_ne _ h1, PrescribedParities.idempotent_apply_of_ne _ h2]; simp
  have p0 : ∀ u, u = s ∨ u = conjPlace d.K s → p u = 0 := fun u h => by
    rw [hp, ad_mul]; change (1 - PrescribedParities.eU s u) * (1 - PrescribedParities.eU (conjPlace d.K s) u) = 0
    rcases h with rfl | rfl
    · rw [PrescribedParities.idempotent_apply_self]; simp
    · rw [PrescribedParities.idempotent_apply_self]; simp
  have mp : ∀ (X : Matrix (Fin 2) (Fin 2) (Ad d.K)) u, (p • X + (1 - p) • 1).map (DefiniteUnitaryGroup.ev u) =
      (p u) • X.map (DefiniteUnitaryGroup.ev u) + (1 - p u) • 1 := fun X u => by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp; rfl
    · simp [hij]; exact Or.inl rfl
  have key : ∀ X Y : Matrix (Fin 2) (Fin 2) (Ad d.K), (∀ u, u ≠ s → u ≠ conjPlace d.K s → X.map (DefiniteUnitaryGroup.ev u) * Y.map (DefiniteUnitaryGroup.ev u) = 1) →
      (p • X + (1 - p) • 1) * (p • Y + (1 - p) • 1) = 1 := fun X Y hXY => mat_ext fun u => by
    have e : ((p • X + (1 - p) • 1) * (p • Y + (1 - p) • 1)).map (DefiniteUnitaryGroup.ev u) =
        (p • X + (1 - p) • 1).map (DefiniteUnitaryGroup.ev u) * (p • Y + (1 - p) • 1).map (DefiniteUnitaryGroup.ev u) :=
      Matrix.map_mul (f := (DefiniteUnitaryGroup.ev u).toRingHom)
    rw [e, mp, mp, Matrix.map_one _ (map_zero _) (map_one _)]
    by_cases h1 : u = s ∨ u = conjPlace d.K s
    · simp [p0 u h1]
    · push Not at h1
      simp [p1 u h1.1 h1.2, hXY u h1.1 h1.2]
  refine ⟨⟨p • M + (1 - p) • 1, p • M' + (1 - p) • 1, key _ _ fun u a b => (h u a b).1, key _ _ fun u a b => (h u a b).2⟩,
    fun u h1 h2 => ?_⟩
  rw [val_component_eq_map_ev]
  change (p • M + (1 - p) • 1).map (DefiniteUnitaryGroup.ev u) = _
  rw [mp, p1 u h1 h2]; simp
theorem get_ab (hN : TorusHassePrinciple) (hs : SplitE d.E₀ s) {X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {t n : d.F} (hT : HasTraceDetAway d s X t n)
    (hneg : ∀ φ, reF d φ (t ^ 2 - 4 * n) < 0) (hq : ¬ IsSquare (fu d s (t ^ 2 - 4 * n))) (a : d.Fˣ)
    (hpos : ∀ φ, 0 < reF d φ a) (κ : H2 d s) (E : FiniteAdelicGL2 d.K) (M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F))
    (hE : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = cF d u M)
    (hd : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (cF d u M).det = fu d u a)
    (hc : ∀ u, u ≠ s → u ≠ conjPlace d.K s → Commute (SimpleTraceFormula.cp u (κ.1.1⁻¹ * E)).val (cF d u X)) :
    ∃ (α β : d.K) (c : ℚ), 0 < c ∧ star α * β = star β * α ∧
      star α * α + algebraMap d.F d.K t * (star β * α) + algebraMap d.F d.K n * (star β * β) =
        c * algebraMap d.F d.K a := by
  refine hN d s X t n a (RationalSimilitudes.nu κ.1)⁻¹ (κ.1.1⁻¹ * E) hs hT hneg hq hpos fun u h1 h2 => ⟨hc u h1 h2, ?_⟩
  have S := RationalSimilitudes.S2_nu κ.1
  set N := RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion (RationalSimilitudes.nu κ.1)) with hN'
  set Aa := RationalSimilitudes.sc (rationalUnitsToIdeles d a) with hA'
  have S' : QuaternionJacquetLanglands.θ d.C κ.1.1 * N = κ.1.1 := S
  have hk : (QuaternionJacquetLanglands.θ d.C κ.1.1)⁻¹ = κ.1.1⁻¹ * N := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [show κ.1.1⁻¹ * N = N * κ.1.1⁻¹ from (RationalSimilitudes.sc_comm _ _).symm, ← mul_assoc, S', mul_inv_cancel]
  have e : QuaternionJacquetLanglands.θ d.C (κ.1.1⁻¹ * E) * GeneralLinearGroup.scalar _ (rationalUnitsToIdeles d a * Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom (RationalSimilitudes.nu κ.1)⁻¹) =
      κ.1.1⁻¹ * (QuaternionJacquetLanglands.θ d.C E * Aa) := by
    have e1 : GeneralLinearGroup.scalar (Fin 2) (rationalUnitsToIdeles d a * Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom (RationalSimilitudes.nu κ.1)⁻¹) = Aa * N⁻¹ := by
      rw [map_mul, map_inv, map_inv]
    rw [e1, map_mul, map_inv, hk]
    have e2 : N * (QuaternionJacquetLanglands.θ d.C E * (Aa * N⁻¹)) = QuaternionJacquetLanglands.θ d.C E * Aa := by
      rw [show N * (QuaternionJacquetLanglands.θ d.C E * (Aa * N⁻¹)) = (QuaternionJacquetLanglands.θ d.C E * (Aa * N⁻¹)) * N from RationalSimilitudes.sc_comm _ _]; simp [mul_assoc]
    simp only [mul_assoc, e2]
  rw [e, map_mul, map_mul (SimpleTraceFormula.cp u) _ E]; exact congrArg _ (th_loc hE hd u h1 h2)

section gen
variable {L : Type} [Field L] {B : Type} [Ring B] [Algebra L B]
def cj (h : Bˣ) : B ≃ₐ[L] B where
  toFun b := h * b * h⁻¹.val
  invFun b := h⁻¹.val * b * h
  left_inv b := by simp [mul_assoc]
  right_inv b := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  commutes' a := by simp [Algebra.commutes, mul_assoc]
theorem minpoly_conj_unit (h : Bˣ) (g : B) : minpoly L (h * g * h⁻¹.val) = minpoly L g := minpoly.algEquiv_eq (cj h) g
end gen
section dom
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
theorem no_two {t n : k} (h : w.valuation k n < w.valuation k t ^ 2) {u u₂ : (ClosureValuationRing v.P)ˣ}
    (e : (n : Qb) = t * ClosureValuationRing.toQ v.P u * (t * ClosureValuationRing.toQ v.P u₂)) : False := by
  have t0 : t ≠ 0 := by rintro rfl; simp at h
  have t0' : (t : Qb) ≠ 0 := by simpa using t0
  have ht : w.valuation k t ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 t0)
  have hl : w.valuation k (n / t ^ 2) < 1 := by
    rw [map_div₀, map_pow]; exact (div_lt_one₀ (zero_lt_iff.2 ht)).2 h
  obtain ⟨x, e1, e2, -⟩ := _root_.UnitarySimilitudeShimura.IntegralAtPlaceElements.exists_closureValuationRing_of_valuation_le_one v (n / t ^ 2) hl.le
  have e3 : x = (u * u₂ : (ClosureValuationRing v.P)ˣ).val := by
    apply _root_.UnitarySimilitudeShimura.IntegralAtPlaceElements.toQ_injective v
    rw [e1, Units.val_mul, map_mul]
    push_cast
    rw [e]; field_simp
  have := e2 hl
  rw [e3] at this
  exact (IsLocalRing.mem_maximalIdeal _).1 this (Units.isUnit _)
theorem root_uniq {t n : k} (h : w.valuation k n < w.valuation k t ^ 2) {l l₂ : Qb} {u u₂ : (ClosureValuationRing v.P)ˣ}
    (r : l ^ 2 - t * l + n = 0) (r₂ : l₂ ^ 2 - t * l₂ + n = 0) (e : l = t * ClosureValuationRing.toQ v.P u)
    (e₂ : l₂ = t * ClosureValuationRing.toQ v.P u₂) : l₂ = l := by
  by_contra hne
  have h1 : (l - l₂) * (l + l₂ - t) = 0 := by linear_combination r - r₂
  have h2 : l + l₂ - t = 0 := (mul_eq_zero.1 h1).resolve_left (fun h0 => hne (sub_eq_zero.1 h0).symm)
  refine no_two v h (u := u) (u₂ := u₂) ?_
  rw [← e, ← e₂]
  linear_combination r - l * h2
end dom
theorem exists_smul_eigenvector_of_discr_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} {μ : ℂ} {y y' : Fin 2 → ℂ} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (e : M *ᵥ y = μ • y) (e' : M *ᵥ y' = μ • y') (hn : M.trace ^ 2 ≠ 4 * M.det) : ∃ c : ℂ, c ≠ 0 ∧ y' = c • y := by
  have a0 := congrFun e 0
  have a1 := congrFun e 1
  have b0 := congrFun e' 0
  have b1 := congrFun e' 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
  by_cases D : y 0 * y' 1 - y 1 * y' 0 = 0
  · have fin : ∀ c : ℂ, y' 0 = c * y 0 → y' 1 = c * y 1 → ∃ c : ℂ, c ≠ 0 ∧ y' = c • y := fun c h0 h1 => by
      have e3 : y' = c • y := by ext i; fin_cases i <;> simp [h0, h1]
      exact ⟨c, fun c0 => hy' (by rw [e3, c0, zero_smul]), e3⟩
    by_cases y0 : y 0 = 0
    · have y1 : y 1 ≠ 0 := fun h => hy (by ext i; fin_cases i <;> simp [y0, h])
      exact fin (y' 1 / y 1) (by
        have : y 1 * y' 0 = 0 := by rw [y0] at D; linear_combination -D
        rw [y0, (mul_eq_zero.1 this).resolve_left y1]; simp) (by field_simp)
    · exact fin (y' 0 / y 0) (by field_simp) (by field_simp; linear_combination D)
  · exfalso; apply hn
    have m00 : M 0 0 = μ := mul_right_cancel₀ D (by linear_combination y' 1 * a0 - y 1 * b0)
    have m01 : M 0 1 = 0 := mul_right_cancel₀ D (by linear_combination y 0 * b0 - y' 0 * a0)
    have m10 : M 1 0 = 0 := mul_right_cancel₀ D (by linear_combination y' 1 * a1 - y 1 * b1)
    have m11 : M 1 1 = μ := mul_right_cancel₀ D (by linear_combination y 0 * b1 - y' 0 * a1)
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, m00, m01, m10, m11]; ring
end TorusElementConjugacy
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TorusElementConjugacy
variable {d : CMQuaternionData} {s : Pl d.K}
variable {A : InvolutiveAlgebraData d s} {w : Pl d.K} (v : Over d.K w)
abbrev p0 (A : InvolutiveAlgebraData d s) : d.K →+* ℂ := A.I.φ.comp (algebraMap d.K Qb)
theorem eig_pos {g g₂ h : A.Bˣ} {t n t₂ n₂ : d.K} {l l₂ : Qb} {u u₂ : (ClosureValuationRing v.P)ˣ} {y y₂ : Fin 2 → ℂ} {a : d.F}
    (hg : (g₂ : A.B) = h * g * h⁻¹.val) (m : minpoly d.K (g : A.B) = X ^ 2 - C t * X + C n)
    (m₂ : minpoly d.K (g₂ : A.B) = X ^ 2 - C t₂ * X + C n₂) (hv : w.valuation d.K n < w.valuation d.K t ^ 2)
    (r : aeval l (minpoly d.K (g : A.B)) = 0) (r₂ : aeval l₂ (minpoly d.K (g₂ : A.B)) = 0)
    (e : l = t * ClosureValuationRing.toQ v.P u) (e₂ : l₂ = t₂ * ClosureValuationRing.toQ v.P u₂)
    (ey : A.I.ψ g *ᵥ y = A.I.φ l • y) (ey₂ : A.I.ψ g₂ *ᵥ y₂ = A.I.φ l₂ • y₂)
    (f : 0 < (star y ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y)).re) (f₂ : 0 < (star y₂ ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y₂)).re)
    (hb : star (h : A.B) * A.C.b0 * h = algebraMap d.K A.B (algebraMap d.F d.K a) * A.C.b0)
    (hd : (A.I.ψ g₂).trace ^ 2 ≠ 4 * (A.I.ψ g₂).det) : 0 < reF d (p0 A) a := by
  have hm : (X ^ 2 - C t₂ * X + C n₂ : (d.K)[X]) = X ^ 2 - C t * X + C n := by
    rw [← m₂, ← m, hg]; exact minpoly_conj_unit h _
  have c0 := congrArg (fun p => Polynomial.coeff p 0) hm
  have c1 := congrArg (fun p => Polynomial.coeff p 1) hm
  simp [Polynomial.coeff_X, Polynomial.coeff_C] at c0 c1
  subst c0 c1
  rw [m] at r
  rw [m₂] at r₂
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] at r r₂
  have hl : l₂ = l := root_uniq v hv (u := u) (u₂ := u₂) (by simpa using r) (by simpa using r₂) e e₂
  subst hl
  have y0 : y ≠ 0 := fun h0 => by simp [h0] at f
  have y₂0 : y₂ ≠ 0 := fun h0 => by simp [h0] at f₂
  set E := A.I.ψ (h : A.B) with hE
  set E' := A.I.ψ h⁻¹.val with hE'
  have e1 : E' * E = 1 := by rw [hE, hE', ← map_mul, Units.inv_mul, map_one]
  have e2 : E * E' = 1 := by rw [hE, hE', ← map_mul, Units.mul_inv, map_one]
  have hM : A.I.ψ (g₂ : A.B) = E * A.I.ψ (g : A.B) * E' := by rw [hg, map_mul, map_mul]
  have ey' : A.I.ψ (g₂ : A.B) *ᵥ (E *ᵥ y) = A.I.φ l₂ • (E *ᵥ y) := by
    rw [hM, Matrix.mulVec_mulVec, mul_assoc, mul_assoc, e1, mul_one, ← Matrix.mulVec_mulVec, ey, Matrix.mulVec_smul]
  have Ey0 : E *ᵥ y ≠ 0 := fun h0 => y0 (by
    have := congrArg (E' *ᵥ ·) h0
    simp only [Matrix.mulVec_mulVec, e1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this)
  obtain ⟨c, c0, hc⟩ := exists_smul_eigenvector_of_discr_ne_zero y₂0 Ey0 ey₂ ey' hd
  have form : star (E *ᵥ y) ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ (E *ᵥ y)) =
      (p0 A (algebraMap d.F d.K a)) * (star y ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y)) := by
    have e3 : Eᴴ * A.I.ψ A.C.b0 * E = Matrix.scalar _ (p0 A (algebraMap d.F d.K a)) * A.I.ψ A.C.b0 := by
      rw [hE, ← A.I.arch.2, ← map_mul, ← map_mul, hb, map_mul, A.I.arch.1]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e3,
      ← Matrix.mulVec_mulVec, Cg.hs, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hc, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Ch.phi_F] at form
  have f3 := congrArg Complex.re form
  simp only [smul_eq_mul, Complex.re_ofReal_mul] at f3
  have f4 : (c * (star c * (star y₂ ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y₂)))).re = Complex.normSq c * (star y₂ ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y₂)).re := by
    rw [← mul_assoc, mul_comm c, show star c * c = (Complex.normSq c : ℂ) from Complex.normSq_eq_conj_mul_self.symm, Complex.re_ofReal_mul]
  have f5 : 0 < Complex.normSq c := Complex.normSq_pos.2 c0
  have f6 : 0 < reF d (p0 A) a * (star y ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y)).re := by
    rw [← f3, f4]; exact mul_pos f5 f₂
  exact (mul_pos_iff_of_pos_right f).1 f6
theorem trace_sq_ne_four_mul_det_of_discr_ne_zero (X : A.B0) (z : d.Kˣ) (hX : A.trd X ^ 2 - 4 * A.reducedNorm₂ X ≠ 0) :
    (A.I.ψ ((z : d.K) • A.i X)).trace ^ 2 ≠ 4 * (A.I.ψ ((z : d.K) • A.i X)).det := by
  obtain ⟨h1, h2⟩ := A.det (p0 A) A.I.ψ A.I.arch X
  have e : A.I.ψ ((z : d.K) • A.i X) = (p0 A z) • A.I.ψ (A.i X) := by
    rw [Algebra.smul_def, map_mul, A.I.arch.1, Cg.hs, Matrix.smul_mul, Matrix.one_mul]
  have hz : p0 A (z : d.K) ≠ 0 := (map_ne_zero_iff _ (p0 A).injective).2 z.ne_zero
  rw [e, Matrix.trace_smul, Matrix.det_smul, h1, h2, ← Ch.phi_F, ← Ch.phi_F, smul_eq_mul, Fintype.card_fin]
  intro h
  have h3 : p0 A (algebraMap d.F d.K (A.trd X ^ 2 - 4 * A.reducedNorm₂ X)) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination h
  exact hX ((map_eq_zero_iff _ (algebraMap d.F d.K).injective).1 ((map_eq_zero_iff _ (p0 A).injective).1 h3))
theorem wt {K R : Type} [Field K] [Ring R] [Algebra K R] (p : R) {t n a a' b b' r : K}
    (hp : (algebraMap K R t - p) * p = algebraMap K R n) (h1 : a' * b = b' * a)
    (h2 : a' * a + t * (b' * a) + n * (b' * b) = r) :
    (a' • (1 : R) + b' • (algebraMap K R t - p)) * (a • (1 : R) + b • p) = algebraMap K R r := by
  have e : (a' • (1 : R) + b' • (algebraMap K R t - p)) * (a • (1 : R) + b • p) =
      (a' * a) • (1 : R) + (a' * b) • p + (b' * a) • (algebraMap K R t - p) + (b' * b) • algebraMap K R n := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hp]
    module
  rw [e, h1, ← h2]
  simp only [Algebra.algebraMap_eq_smul_one]
  module
theorem sim_b {g : A.Bˣ} {c : ℚ} (h0 : c ≠ 0)
    (h : star (g : A.B) * A.C.b0 * g = algebraMap d.K A.B (c : d.K) * A.C.b0) :
    TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) (UnitaryTraceComparison.rationalToFiniteAdelicUnits g) (Cl.cu c h0) := by
  have e : (UnitaryTraceComparison.rationalToFiniteAdelicUnits g).val = 1 ⊗ₜ[d.K] (g : A.B) := rfl
  rw [TwistedShimuraCohomology.Sim, e, dagger_tmul₂, map_one, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h,
    one_mul, one_mul, Cl.val_cu_eq_algebraMap, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
theorem g1_B {x : A.B0} {e : A.B0ˣ} {g g₂ : A.Bˣ} {z α β : d.K} {c : ℚ} (hg : (g : A.B) = z • A.i x)
    (hg₂ : (g₂ : A.B) = A.i e * g * A.i e⁻¹.val) (c0 : 0 < c) (h1 : star α * β = star β * α)
    (h2 : star α * α + algebraMap d.F d.K (A.trd x) * (star β * α) + algebraMap d.F d.K (A.reducedNorm₂ x) * (star β * β) =
      c * algebraMap d.F d.K (A.reducedNorm₂ e)) :
    ∃ g₁ : A.Bˣ, star (g₁ : A.B) * A.C.b0 * g₁ = algebraMap d.K A.B ((c⁻¹ : ℚ) : d.K) * A.C.b0 ∧ g₂ = g₁ * g * g₁⁻¹ := by
  set p := A.i x with hp
  set T := algebraMap d.K A.B (algebraMap d.F d.K (A.trd x)) with hT
  have hT' : T = A.i (algebraMap d.F A.B0 (A.trd x)) := (A.i_alg _).symm
  have hcay : (T - p) * p = algebraMap d.K A.B (algebraMap d.F d.K (A.reducedNorm₂ x)) := by
    rw [hT', hp, ← map_sub, ← map_mul, Cl.cayley_trd_sub_mul_self_eq_nrd, A.i_alg]
  set τ : A.B := α • (1 : A.B) + β • p with hτ
  set W : A.B := star α • (1 : A.B) + star β • (T - p) with hW
  have hWτ := wt (K := d.K) p hcay h1 h2
  have hsb : star τ * (A.C.b0 : A.B) = A.C.b0 * W := by
    have := A.bar x
    rw [map_sub, ← hT', ← hp] at this
    simp only [hτ, hW, star_add, star_smul, star_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
  have a0 : A.reducedNorm₂ (e : A.B0) ≠ 0 := ((e.isUnit).map A.reducedNorm₂).ne_zero
  set a := algebraMap d.F d.K (A.reducedNorm₂ e) with ha
  have a0' : a ≠ 0 := (map_ne_zero_iff _ (algebraMap d.F d.K).injective).2 a0
  have ca0 : (c : d.K) * a ≠ 0 := mul_ne_zero (by exact_mod_cast c0.ne') a0'
  have hform : star τ * A.C.b0 * τ = algebraMap d.K A.B ((c : d.K) * a) * A.C.b0 := by
    rw [hsb, mul_assoc, hWτ, Algebra.commutes]
  have τ0 : τ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hform
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap d.K A.B).injective).2 ca0) A.C.b0.ne_zero hform.symm
  have hb : star (A.i e) * A.C.b0 * A.i e = algebraMap d.K A.B a * A.C.b0 := by
    have := Cl.star_b (A := A) e 1
    simpa using this
  have hcm : τ * g = g * τ := by
    rw [hg, hτ]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hcm' : τ⁻¹ * g * τ = g := by rw [mul_assoc, ← hcm, inv_mul_cancel_left₀ τ0]
  have cen : ∀ (r : d.K) (S b I : A.B), S * (algebraMap d.K A.B r * b) * I = algebraMap d.K A.B r * (S * b * I) :=
    fun r S b I => by rw [← mul_assoc S, ← Algebra.commutes]; simp only [mul_assoc]
  have hY : algebraMap d.K A.B ((c : d.K) * a) * (star τ⁻¹ * A.C.b0 * τ⁻¹) = A.C.b0 := by
    have st0 : star τ ≠ 0 := star_ne_zero.2 τ0
    rw [← cen, ← hform, star_inv₀, mul_assoc (star τ), ← mul_assoc (star τ)⁻¹, inv_mul_cancel₀ st0, one_mul, mul_assoc,
      mul_inv_cancel₀ τ0, mul_one]
  refine ⟨Units.map A.i.toMonoidHom e * (Units.mk0 τ τ0)⁻¹, ?_, Units.ext ?_⟩
  · have e1 : ((Units.map A.i.toMonoidHom e * (Units.mk0 τ τ0)⁻¹ : A.Bˣ) : A.B) = A.i e * τ⁻¹ := rfl
    have e2 : star (A.i e * τ⁻¹) * A.C.b0 * (A.i e * τ⁻¹) = star τ⁻¹ * (star (A.i e) * A.C.b0 * A.i e) * τ⁻¹ := by
      rw [star_mul]; simp only [mul_assoc]
    have e3 : ((c⁻¹ : ℚ) : d.K) * ((c : d.K) * a) = a := by
      have : (c : d.K) ≠ 0 := by exact_mod_cast c0.ne'
      push_cast; field_simp
    rw [e1, e2, hb, cen]
    conv_rhs => rw [← hY, ← mul_assoc, ← map_mul, e3]
  · have e1 : ∀ X : A.B, τ⁻¹ * ((g : A.B) * (τ * X)) = g * X := fun X => by rw [← mul_assoc, ← mul_assoc, hcm']
    rw [_root_.mul_inv_rev, inv_inv]
    change (g₂ : A.B) = (A.i e * τ⁻¹) * g * (τ * A.i e⁻¹.val)
    rw [hg₂]; simp only [mul_assoc, e1]

section Q
variable (hA : QuaternionJacquetLanglands.Alg)
include hA
theorem det_mq_eq_algebraMap_nrd (x : d.Q.D) : (Cl.mq x).det = algebraMap d.K (Ad d.K) (algebraMap d.F d.K (d.Q.reducedNorm₂ x)) := by
  rw [Cl.mq_eq_map_Ph, ← QuaternionJacquetLanglands.IdelicHilbertNinety.pa, ← Cl.q_det hA, RingHom.map_det]; rfl
theorem trace_mq_eq_algebraMap_trd (x : d.Q.D) : (Cl.mq x).trace = algebraMap d.K (Ad d.K) (algebraMap d.F d.K (d.Q.trd x)) := by
  rw [Cl.mq_eq_map_Ph, ← QuaternionJacquetLanglands.IdelicHilbertNinety.pa, ← Cl.q_tr hA, Matrix.trace_fin_two, Matrix.trace_fin_two]; simp
theorem det_cF_embedding_eq_nrd (x : d.Q.D) (u : Pl d.K) : (cF d u (d.Q.ι x)).det = fu d u (d.Q.reducedNorm₂ x) := by
  have e := congrArg (DefiniteUnitaryGroup.ev u) (det_mq_eq_algebraMap_nrd hA x)
  rw [AlgHom.commutes] at e
  exact (RingHom.map_det (DefiniteUnitaryGroup.ev u).toRingHom (Cl.mq x)).symm.trans e
theorem trace_cF_eq_trd (x : d.Q.D) (u : Pl d.K) : (cF d u (d.Q.ι x)).trace = fu d u (d.Q.trd x) := by
  have e := congrArg (DefiniteUnitaryGroup.ev u) (trace_mq_eq_algebraMap_trd hA x)
  rw [AlgHom.commutes, Matrix.trace_fin_two, map_add] at e
  rw [Matrix.trace_fin_two]; exact e
theorem cayley_quaternion_trd_sub_mul_self_eq_nrd (x : d.Q.D) : (algebraMap d.F _ (d.Q.trd x) - x) * x = algebraMap d.F _ (d.Q.reducedNorm₂ x) := by
  have h := ((hA d.F d.Q).2.1 x).2.2.1
  rw [Algebra.smul_def] at h
  calc _ = -(x * x - algebraMap d.F _ (d.Q.trd x) * x + algebraMap d.F _ (d.Q.reducedNorm₂ x)) + algebraMap d.F _ (d.Q.reducedNorm₂ x) := by
        rw [sub_mul]; abel
    _ = _ := by rw [h]; simp
theorem adjugate_mq (x : d.Q.D) : (Cl.mq x).adjugate = Cl.mq (algebraMap d.F _ (d.Q.trd x) - x) := by
  have e : Cl.mq x = (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K).mapMatrix (d.Q.ι x) := rfl
  rw [e, ← RingHom.map_adjugate, ((hA d.F d.Q).2.1 x).2.2.2.1]; rfl
end Q
theorem adj_lin {R : Type} [CommRing R] (a b : R) (M : Matrix (Fin 2) (Fin 2) R) :
    (a • (1 : Matrix (Fin 2) (Fin 2) R) + b • M).adjugate = a • 1 + b • M.adjugate := by
  simp only [Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem map_c_smul (z : d.K) (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : (z • M).map d.C.c = star z • M.map d.C.c := by
  refine Matrix.ext fun i j => ?_
  change d.C.c (z • M i j) = star z • d.C.c (M i j)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, d.C.ext]; rfl
theorem mq_map_conj (x : d.Q.D) : (Cl.mq x).map d.C.c = Cl.mq x :=
  Matrix.ext fun i j => Cg.adelic_conj_adeleMap d.C _
theorem map_c_one : (1 : Matrix (Fin 2) (Fin 2) (Ad d.K)).map d.C.c = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem th_of {g : FiniteAdelicGL2 d.K} {ν : (Ad d.K)ˣ} (h : (g.val.map d.C.c).adjugate * g.val = (ν : Ad d.K) • 1) :
    QuaternionJacquetLanglands.θ d.C g * GeneralLinearGroup.scalar _ ν = g := by
  set m := GeneralLinearGroup.map d.C.c.toRingHom g
  have hm : m.val = g.val.map d.C.c := rfl
  have hθ : QuaternionJacquetLanglands.θ d.C g = GeneralLinearGroup.scalar _ (GeneralLinearGroup.det m)⁻¹ * m := rfl
  have hD : ((GeneralLinearGroup.det m : (Ad d.K)ˣ) : Ad d.K) = m.val.det := rfl
  rw [hθ, Units.ext_iff]
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
  set D := GeneralLinearGroup.det m
  have hDi : ((D⁻¹ : (Ad d.K)ˣ) : Ad d.K) * m.val.det = 1 := by rw [← hD, Units.inv_mul]
  rw [Cg.hs, Cg.hs]
  have e : (ν : Ad d.K) • m.val = m.val.det • g.val := by
    have := congrArg (m.val * ·) h
    simp only [← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hm] at this
    rw [← hm] at this
    exact this.symm
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [smul_comm, e, smul_smul, hDi, one_smul]
theorem alg_mat (r : d.K) : algebraMap d.K (Matrix (Fin 2) (Fin 2) (Ad d.K)) r = algebraMap d.K (Ad d.K) r • 1 := by
  rw [algebraMap_smul, Algebra.algebraMap_eq_smul_one]
theorem g1_D (hA : QuaternionJacquetLanglands.Alg) {x : d.Q.D} (e : d.Q.Dˣ) {z α β : d.K} {c : ℚ} (c0 : 0 < c) (h1 : star α * β = star β * α)
    (h2 : star α * α + algebraMap d.F d.K (d.Q.trd x) * (star β * α) + algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (star β * β) =
      c * algebraMap d.F d.K (d.Q.reducedNorm₂ e)) :
    ∃ g₁ : G2 d, g₁ ∈ D2 d ∧ ∀ δ δ₂ : FiniteAdelicGL2 d.K, δ.val = z • Cl.mq x →
      δ₂.val = z • (Cl.mq e * Cl.mq x * Cl.mq e⁻¹.val) → δ₂ = g₁.1 * δ * g₁.1⁻¹ := by
  set p := Cl.mq x with hp
  set T := algebraMap d.K (Matrix (Fin 2) (Fin 2) (Ad d.K)) (algebraMap d.F d.K (d.Q.trd x)) with hT
  have hmq : ∀ a : d.F, Cl.mq (algebraMap d.F d.Q.D a) = algebraMap d.K (Matrix (Fin 2) (Fin 2) (Ad d.K)) (algebraMap d.F d.K a) :=
    fun a => by rw [Cl.mq_algebraMap, alg_mat]
  have hT' : T - p = Cl.mq (algebraMap d.F _ (d.Q.trd x) - x) := by rw [map_sub, hmq]
  have hcay : (T - p) * p = algebraMap d.K _ (algebraMap d.F d.K (d.Q.reducedNorm₂ x)) := by
    rw [hT', hp, ← map_mul, cayley_quaternion_trd_sub_mul_self_eq_nrd hA, hmq]
  set τ : Matrix (Fin 2) (Fin 2) (Ad d.K) := α • 1 + β • p with hτ
  set W : Matrix (Fin 2) (Fin 2) (Ad d.K) := star α • 1 + star β • (T - p) with hW
  have hWτ := wt (K := d.K) p hcay h1 h2
  have a0 : d.Q.reducedNorm₂ (e : d.Q.D) ≠ 0 := fun h0 => by
    have := Cl.q_mul hA (e : d.Q.D) e⁻¹.val
    rw [Units.mul_inv, Cl.q_one hA, h0, zero_mul] at this
    exact one_ne_zero this
  set a := algebraMap d.F d.K (d.Q.reducedNorm₂ e) with ha
  have a0' : a ≠ 0 := (map_ne_zero_iff _ (algebraMap d.F d.K).injective).2 a0
  set r := (c : d.K) * a with hr
  have r0 : r ≠ 0 := mul_ne_zero (by exact_mod_cast c0.ne') a0'
  have hinv : (r⁻¹ • W) * τ = 1 := by
    rw [smul_mul_assoc, hWτ, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ r0, one_smul]
  let τU : FiniteAdelicGL2 d.K := ⟨τ, r⁻¹ • W, mul_eq_one_comm.1 hinv, hinv⟩
  let E : FiniteAdelicGL2 d.K := Units.map Cl.mq.toMonoidHom e
  let aU : d.Fˣ := Units.mk0 _ a0
  have c0' : c ≠ 0 := c0.ne'
  set N := RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion (Cl.cu c c0')) with hN
  set Aa := RationalSimilitudes.sc (rationalUnitsToIdeles d aU) with hAa
  have hE : QuaternionJacquetLanglands.θ d.C E * Aa = E := RationalSimilitudes.ext_of_components fun u => th_at (M := d.Q.ι e) rfl rfl (det_cF_embedding_eq_nrd hA _ u)
  have hθτ : QuaternionJacquetLanglands.θ d.C τU * (Aa * N) = τU := by
    have e1 : τ.map d.C.c = star α • 1 + star β • p := by
      rw [hτ, Matrix.map_add _ (map_add _), map_c_smul, map_c_smul, map_c_one, hp, mq_map_conj]
    have e2 : (τ.map d.C.c).adjugate = W := by
      rw [e1, ← algebraMap_smul (Ad d.K) (star α), ← algebraMap_smul (Ad d.K) (star β), adj_lin, hp, adjugate_mq hA, ← hT',
        algebraMap_smul, algebraMap_smul]
    have e3 := th_of (g := τU) (ν := rationalUnitsToIdeles d aU * RationalSimilitudes.rationalIdeleInclusion (Cl.cu c c0')) (by
      change (τ.map d.C.c).adjugate * τ = _
      rw [e2, hWτ, alg_mat]
      congr 1
      change algebraMap d.K (Ad d.K) r = algebraMap d.K (Ad d.K) a * (((Cl.cu c c0' : (RationalFiniteAdeles d.K)ˣ) : RationalFiniteAdeles d.K) : Ad d.K)
      rw [Cl.val_cu_eq_algebraMap, hr, map_mul, mul_comm])
    rw [hAa, hN, ← map_mul]; exact e3
  have hcN : ∀ Y : FiniteAdelicGL2 d.K, N * Y = Y * N := fun Y => RationalSimilitudes.sc_comm _ Y
  have hcA : ∀ Y : FiniteAdelicGL2 d.K, Aa * Y = Y * Aa := fun Y => RationalSimilitudes.sc_comm _ Y
  have hθE : QuaternionJacquetLanglands.θ d.C E = E * Aa⁻¹ := eq_mul_inv_of_mul_eq hE
  have hθi : (QuaternionJacquetLanglands.θ d.C τU)⁻¹ = Aa * N * τU⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, hθτ, mul_inv_cancel]
  have hS : S2 d (E * τU⁻¹) (Cl.cu c c0')⁻¹ := by
    have e1 : GeneralLinearGroup.scalar (Fin 2) (Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom (Cl.cu c c0')⁻¹) = N⁻¹ := by
      rw [map_inv, map_inv]
    rw [S2, e1, map_mul, map_inv, hθE, hθi]
    have e2 : E * Aa⁻¹ * (Aa * N * τU⁻¹) * N⁻¹ = E * (N * τU⁻¹ * N⁻¹) := by group
    rw [e2, hcN, mul_inv_cancel_right]
  let g₁ : G2 d := ⟨E * τU⁻¹, RationalSimilitudes.mem_G2.2 ⟨_, hS⟩⟩
  refine ⟨g₁, Subgroup.subset_closure ?_, fun δ δ₂ hδ hδ₂ => ?_⟩
  · have hs : ∀ y : d.Q.D, Cl.mq y ∈ Submodule.span d.K (Set.range fun x : d.Q.D => (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)) :=
      fun y => Submodule.subset_span ⟨y, rfl⟩
    change Cl.mq e.val * (r⁻¹ • W) ∈ Submodule.span d.K (Set.range fun x : d.Q.D => (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K))
    rw [mul_smul_comm, hW, hT', mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← map_mul]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (hs _)) (Submodule.smul_mem _ _ (hs _)))
  · have hc : τU * δ = δ * τU := Units.ext (by
      change τ * δ.val = δ.val * τ
      rw [hδ, hτ]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module)
    have hd : δ₂ = E * δ * E⁻¹ := Units.ext (by
      change δ₂.val = Cl.mq e * δ.val * Cl.mq e⁻¹.val
      rw [hδ₂, hδ, mul_smul_comm, smul_mul_assoc])
    change δ₂ = E * τU⁻¹ * δ * (E * τU⁻¹)⁻¹
    rw [hd, _root_.mul_inv_rev, inv_inv]
    have e2 : E * τU⁻¹ * δ * (τU * E⁻¹) = E * (τU⁻¹ * (δ * τU)) * E⁻¹ := by group
    rw [e2, ← hc, inv_mul_cancel_left]
end TorusElementConjugacy
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TorusElementConjugacy
variable {d : CMQuaternionData} {s : Pl d.K}

variable {A : InvolutiveAlgebraData d s}
theorem exists_realPlace_realEmbedding_eq (φ : d.K →+* ℂ) : ∃ w : AutomorphicRepresentationsGL.RP d.F, ∀ m, reF d φ m = AutomorphicRepresentationsGL.reE w m := by
  set ψ : d.F →+* ℂ := φ.comp (algebraMap d.F d.K) with hψ
  have hre : ComplexEmbedding.IsReal ψ := IsTotallyReal.complexEmbedding_isReal ψ
  refine ⟨⟨InfinitePlace.mk ψ, InfinitePlace.isReal_mk_iff.2 hre⟩, fun m => ?_⟩
  have hE : ((AutomorphicRepresentationsGL.reE ⟨InfinitePlace.mk ψ, InfinitePlace.isReal_mk_iff.2 hre⟩ m : ℝ) : ℂ) = ψ m := by
    refine (InfinitePlace.embedding_of_isReal_apply (InfinitePlace.isReal_mk_iff.2 hre) _).trans ?_
    rcases InfinitePlace.embedding_mk_eq ψ with e | e
    · change (InfinitePlace.mk ψ).embedding _ = _; rw [e]
    · change (InfinitePlace.mk ψ).embedding _ = _; rw [e, ComplexEmbedding.isReal_iff.1 hre]
  rw [reF]; change (ψ m).re = _; rw [← hE, Complex.ofReal_re]
theorem sc_gen {V : Type} [AddCommGroup V] [Module d.K V] {m q : V} (hm : m ≠ 0) {z z₂ : d.Kˣ}
    (h : (z₂ : d.K) • m = (z : d.K) • q) (h' : star (z₂ : d.K) • m = star (z : d.K) • q) :
    ∃ a : d.Fˣ, (z₂ : d.K) = z * algebraMap d.F d.K a := by
  have sz : star (z : d.K) ≠ 0 := star_ne_zero.2 z.ne_zero
  have sz₂ : star (z₂ : d.K) ≠ 0 := star_ne_zero.2 z₂.ne_zero
  have e : (star (z : d.K) * z₂ - z * star (z₂ : d.K)) • m = 0 := by
    rw [sub_smul, mul_smul, mul_smul, h, h', smul_comm, sub_self]
  have e1 : star (z : d.K) * z₂ = z * star (z₂ : d.K) := sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hm)
  have e2 : star ((z₂ : d.K) / z) = (z₂ : d.K) / z := by
    rw [star_div₀]
    field_simp [z.ne_zero, sz]
    linear_combination -e1
  obtain ⟨a, ha⟩ := Ch.fixF e2
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at ha
    exact div_ne_zero z₂.ne_zero z.ne_zero ha
  refine ⟨Units.mk0 a ha0, ?_⟩
  change (z₂ : d.K) = z * algebraMap d.F d.K a
  rw [← ha]; field_simp [z.ne_zero]
theorem trd_smul_B0 (b : d.F) (x : A.B0) : A.trd (b • x) = b * A.trd x := by rw [map_smul, smul_eq_mul]
theorem nrd_smul_B0 (b : d.F) (x : A.B0) : A.reducedNorm₂ (b • x) = b ^ 2 * A.reducedNorm₂ x := by
  have := Cl.reducedNorm_add_smul_algebra (A := A) x 0 b
  simpa using this
theorem a_conj (x : A.B0) (y : A.B0ˣ) : A.trd (y * x * y⁻¹.val) = A.trd x ∧ A.reducedNorm₂ (y * x * y⁻¹.val) = A.reducedNorm₂ x := by
  have hn : A.reducedNorm₂ (y * x * y⁻¹.val) = A.reducedNorm₂ x := by
    rw [map_mul, map_mul, mul_comm (A.reducedNorm₂ y.val), mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  refine ⟨?_, hn⟩
  by_cases x0 : x = 0
  · simp [x0]
  set x₂ := (y : A.B0) * x * y⁻¹.val with hx
  have h0 : x₂ ≠ 0 := by
    rw [hx]; exact mul_ne_zero (mul_ne_zero y.ne_zero x0) (y⁻¹).ne_zero
  have e1 : algebraMap d.F A.B0 (A.trd x) - x₂ = y * (algebraMap d.F A.B0 (A.trd x) - x) * y⁻¹.val := by
    rw [hx, mul_sub, sub_mul, ← Algebra.commutes, mul_assoc (algebraMap d.F A.B0 (A.trd x)), Units.mul_inv, mul_one]
  have e2 : x₂ * (algebraMap d.F A.B0 (A.trd x) - x₂) = algebraMap d.F A.B0 (A.reducedNorm₂ x) := by
    rw [e1, hx]
    have : (y : A.B0) * x * y⁻¹.val * (y * (algebraMap d.F A.B0 (A.trd x) - x) * y⁻¹.val) =
        y * (x * (algebraMap d.F A.B0 (A.trd x) - x)) * y⁻¹.val := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [this, A.cay, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  have e3 := A.cay x₂
  rw [hn, ← e2] at e3
  have e4 := mul_left_cancel₀ h0 e3
  exact (algebraMap d.F A.B0).injective (sub_left_injective e4)
theorem trd_smul_quaternion_D (hA : QuaternionJacquetLanglands.Alg) (b : d.F) (x : d.Q.D) : d.Q.trd (b • x) = b * d.Q.trd x := by
  apply (algebraMap d.F (FiniteAdeles₄ d.F)).injective
  rw [← Cl.q_tr hA, map_smul, map_mul, ← Cl.q_tr hA, ← algebraMap_smul (FiniteAdeles₄ d.F) b, Matrix.trace_smul, smul_eq_mul]
theorem nrd_smul_quaternion_D (hA : QuaternionJacquetLanglands.Alg) (b : d.F) (x : d.Q.D) : d.Q.reducedNorm₂ (b • x) = b ^ 2 * d.Q.reducedNorm₂ x := by
  have := Cl.reducedNorm_add_smul_definite hA x 0 b
  simpa using this
variable {w : Pl d.K} {v : Over d.K w} {t : A.Tr}
theorem R_ex {γ : H2 d s × A.LocalAlgebraUnits} {γ' : H2 d s × GLw s 2} (R : t.R v γ γ') :
    ∃ (g : A.Bˣ) (tt n : d.K) (lam : Qb) (u : (ClosureValuationRing v.P)ˣ) (y : Fin 2 → ℂ) (x : A.B0ˣ) (x' : d.Q.Dˣ) (z : d.Kˣ)
      (η : H2 d s) (δ : A.G) (δ' : G2 d), γ = t.eG δ ∧ γ' = t.eΓ δ' ∧ δ.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g ∧ (g : A.B) = (z : d.K) • A.i x ∧
      minpoly d.K (g : A.B) = X ^ 2 - C tt * X + C n ∧ w.valuation d.K n < w.valuation d.K tt ^ 2 ∧
      aeval lam (minpoly d.K (g : A.B)) = 0 ∧ lam = tt * ClosureValuationRing.toQ v.P u ∧ A.I.ψ g *ᵥ y = A.I.φ lam • y ∧
      0 < (star y ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y)).re ∧ δ'.1.val = (z : d.K) • Cl.mq x'.val ∧ A.trd x = d.Q.trd x' ∧
      A.reducedNorm₂ x = d.Q.reducedNorm₂ x' ∧ γ.1 = η * γ'.1 * η⁻¹ := by
  obtain ⟨⟨δ, ⟨g, tt, n, lam, u, y, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩, -, ⟨x, x', z, e1, e2, e3, e4⟩, η, hη⟩ := R
  rw [MulEquiv.symm_apply_apply] at e1
  refine ⟨g, tt, n, lam, u, y, x, x', z, η, δ, t.eΓ.symm γ', rfl, by simp, h1.symm, ?_, h2, h3, h4, h5, h6, h7, e2, e3, e4, hη⟩
  apply Cl.inc_inj (A := A)
  change (1 ⊗ₜ[d.K] (g : A.B) : Ad d.K ⊗[d.K] A.B) = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x)
  rw [← e1, ← h1]; rfl
theorem fac (hA : QuaternionJacquetLanglands.Alg) {g : A.Bˣ} {tt n : d.K} {x : A.B0ˣ} {x' : d.Q.Dˣ} {z : d.K} (hg : (g : A.B) = z • A.i x)
    (m : minpoly d.K (g : A.B) = X ^ 2 - C tt * X + C n) (e3 : A.trd x = d.Q.trd x') (e4 : A.reducedNorm₂ x = d.Q.reducedNorm₂ x') :
    x.val ∉ (algebraMap d.F A.B0).range ∧ ¬ IsSquare (fu d s (A.trd x ^ 2 - 4 * A.reducedNorm₂ x)) ∧
      x'.val ∉ (algebraMap d.F d.Q.D).range ∧ ∀ φ, reF d φ (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0 := by
  have h1 : x.val ∉ (algebraMap d.F A.B0).range := by
    rintro ⟨b, hb⟩
    have e : (g : A.B) = algebraMap d.K A.B (z * algebraMap d.F d.K b) := by
      rw [hg, ← hb, A.i_alg, map_mul, Algebra.smul_def]
    have e5 := minpoly.eq_X_sub_C A.B (z * algebraMap d.F d.K b)
    rw [← e, m] at e5
    have := congrArg natDegree e5
    rw [show (X ^ 2 - C tt * X + C n : (d.K)[X]).natDegree = 2 by compute_degree!, natDegree_X_sub_C] at this
    omega
  have h2 := (A.sn x h1).2.1
  have h3 : x'.val ∉ (algebraMap d.F d.Q.D).range := by
    rintro ⟨b, hb⟩
    apply h2
    rw [e3, e4, ← hb, (Cl.q_alg hA b).1, (Cl.q_alg hA b).2]
    exact ⟨0, by rw [show (2 * b) ^ 2 - 4 * b ^ 2 = 0 by ring]; simp⟩
  refine ⟨h1, h2, h3, fun φ => ?_⟩
  obtain ⟨w, hw⟩ := exists_realPlace_realEmbedding_eq φ
  rw [hw, e3, e4]
  exact ((hA d.F d.Q).2.1 x').2.2.2.2.2.1 h3 w
theorem mq_map_smul (a : d.F) (x : d.Q.D) : Cl.mq (a • x) = algebraMap d.F d.K a • Cl.mq x := by
  rw [Algebra.smul_def, map_mul, Cl.mq_algebraMap, algebraMap_smul, Matrix.smul_mul, Matrix.one_mul]
theorem i_smul (a : d.F) (x : A.B0) : A.i (a • x) = algebraMap d.F d.K a • A.i x := by
  rw [Algebra.smul_def, map_mul, A.i_alg, ← Algebra.smul_def]
theorem sc_D {z z₂ z₀ : d.Kˣ} {p q y : d.Q.Dˣ}
    (h : ((z₂ : d.K) • Cl.mq p.val) * ((z₀ : d.K) • Cl.mq y.val) = ((z₀ : d.K) • Cl.mq y.val) * ((z : d.K) • Cl.mq q.val)) :
    ∃ a : d.Fˣ, (z₂ : d.K) = z * algebraMap d.F d.K a ∧ (a : d.F) • p.val = y * q * y⁻¹.val := by
  have e : (z₂ : d.K) • Cl.mq (p.val * y.val) = (z : d.K) • Cl.mq (y.val * q.val) := by
    simp only [smul_mul_assoc, mul_smul_comm, map_mul] at h ⊢
    rw [smul_comm (z : d.K) (z₀ : d.K)] at h
    exact smul_right_injective _ z₀.ne_zero h
  have e' : star (z₂ : d.K) • Cl.mq (p.val * y.val) = star (z : d.K) • Cl.mq (y.val * q.val) := by
    have := congrArg (fun M => M.map d.C.c) e
    simpa only [map_c_smul, mq_map_conj] using this
  have hm : Cl.mq (p.val * y.val) ≠ 0 := (map_ne_zero_iff _ Cl.mq_injective).2 (mul_ne_zero p.ne_zero y.ne_zero)
  obtain ⟨a, ha⟩ := sc_gen hm e e'
  refine ⟨a, ha, ?_⟩
  rw [ha, mul_smul] at e
  have e1 := Cl.mq_injective ((mq_map_smul _ _).trans (smul_right_injective _ z.ne_zero e))
  rw [← e1, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]
theorem sc_B {z z₂ z₀ : d.Kˣ} {p q y : A.B0ˣ}
    (h : ((z₂ : d.K) • A.i p.val) * ((z₀ : d.K) • A.i y.val) = ((z₀ : d.K) • A.i y.val) * ((z : d.K) • A.i q.val)) :
    ∃ a : d.Fˣ, (z₂ : d.K) = z * algebraMap d.F d.K a ∧ (a : d.F) • p.val = y * q * y⁻¹.val := by
  have e : (z₂ : d.K) • A.i (p.val * y.val) = (z : d.K) • A.i (y.val * q.val) := by
    simp only [smul_mul_assoc, mul_smul_comm, map_mul] at h ⊢
    rw [smul_comm (z : d.K) (z₀ : d.K)] at h
    exact smul_right_injective _ z₀.ne_zero h
  have e' : star (z₂ : d.K) • A.i (p.val * y.val) = star (z : d.K) • A.i (y.val * q.val) := by
    have := congrArg (Ch.cA A) e
    simpa only [Ch.cA_smul_eq_star_smul, Ch.cA_i_eq_self] using this
  have hm : A.i (p.val * y.val) ≠ 0 := (map_ne_zero_iff _ Cl.a_inj).2 (mul_ne_zero p.ne_zero y.ne_zero)
  obtain ⟨a, ha⟩ := sc_gen hm e e'
  refine ⟨a, ha, ?_⟩
  rw [ha, mul_smul] at e
  have e1 := Cl.a_inj ((i_smul _ _).trans (smul_right_injective _ z.ne_zero e))
  rw [← e1, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]
theorem comm_u {u : Pl d.K} {Kk E Y Y₂ : GLw u 2} {ζ : Ew d.K u} {P : Matrix (Fin 2) (Fin 2) (Ew d.K u)}
    (h1 : Y₂ = Kk * Y * Kk⁻¹) (h2 : Y₂ * E = E * Y) (hY : Y.val = ζ • P) (hζ : ζ ≠ 0) : Commute (Kk⁻¹ * E).val P := by
  have e : (Kk⁻¹ * E) * Y = Y * (Kk⁻¹ * E) := by
    rw [mul_assoc, ← h2, h1]; group
  have e' := congrArg Units.val e
  simp only [Units.val_mul (Kk⁻¹ * E) Y, Units.val_mul Y (Kk⁻¹ * E), hY] at e'
  rw [Matrix.mul_smul, Matrix.smul_mul] at e'
  exact smul_right_injective _ hζ e'
end TorusElementConjugacy
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TorusElementConjugacy
variable {d : CMQuaternionData} {s : Pl d.K}

variable {A : InvolutiveAlgebraData d s} {w : Pl d.K} {v : Over d.K w} {t : A.Tr}
theorem psi_z {u : Pl d.K} (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) (z : d.K) (x : A.B0) :
    A.ψ u hu hu' (1 ⊗ₜ[d.K] (z • A.i x)) = algebraMap d.K (Ew d.K u) z • cF d u (A.ι x) := by
  have e : (1 : Ew d.K u) ⊗ₜ[d.K] (z • A.i x) = algebraMap d.K (Ew d.K u) z • ((1 : Ew d.K u) ⊗ₜ[d.K] A.i x) := by
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
  rw [e, map_smul, (A.ι_loc u hu hu' x).1]
theorem ne_s {z : d.Kˣ} {u : Pl d.K} : algebraMap d.K (Ew d.K u) (z : d.K) ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap d.K (Ew d.K u)).injective).2 z.ne_zero
theorem tot_B {g g₂ : A.Bˣ} {e₀ : A.B0ˣ} {tt n tt₂ n₂ : d.K} {l l₂ : Qb} {u u₂ : (ClosureValuationRing v.P)ˣ} {y y₂ : Fin 2 → ℂ}
    (hg : (g₂ : A.B) = A.i e₀ * g * A.i e₀⁻¹.val) (m : minpoly d.K (g : A.B) = X ^ 2 - C tt * X + C n)
    (m₂ : minpoly d.K (g₂ : A.B) = X ^ 2 - C tt₂ * X + C n₂) (hv : w.valuation d.K n < w.valuation d.K tt ^ 2)
    (r : aeval l (minpoly d.K (g : A.B)) = 0) (r₂ : aeval l₂ (minpoly d.K (g₂ : A.B)) = 0)
    (e : l = tt * ClosureValuationRing.toQ v.P u) (e₂ : l₂ = tt₂ * ClosureValuationRing.toQ v.P u₂)
    (ey : A.I.ψ g *ᵥ y = A.I.φ l • y) (ey₂ : A.I.ψ g₂ *ᵥ y₂ = A.I.φ l₂ • y₂)
    (f : 0 < (star y ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y)).re) (f₂ : 0 < (star y₂ ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y₂)).re)
    (hd : (A.I.ψ g₂).trace ^ 2 ≠ 4 * (A.I.ψ g₂).det) (φ : d.K →+* ℂ) : 0 < reF d φ (A.reducedNorm₂ e₀) := by
  have hb : star (A.i e₀) * A.C.b0 * A.i e₀ = algebraMap d.K A.B (algebraMap d.F d.K (A.reducedNorm₂ e₀)) * A.C.b0 := by
    have := Cl.star_b (A := A) e₀ 1
    simpa using this
  by_cases c : InfinitePlace.mk φ = InfinitePlace.mk (p0 A)
  · rw [Ch.realEmbedding_eq_of_infinitePlace_eq c]
    exact eig_pos v (g := g) (g₂ := g₂) (h := Units.map A.i.toMonoidHom e₀) hg m m₂ hv r r₂ e e₂ ey ey₂ f f₂ hb hd
  · exact A.reducedNormPos φ c _ e₀.ne_zero
theorem exE (e₀ : A.B0ˣ) : ∃ E : FiniteAdelicGL2 d.K, ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = cF d u (A.ι e₀) :=
  patch (s := s) ((A.ι e₀).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)) ((A.ι e₀⁻¹.val).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)) fun u h1 h2 => by
    change cF d u (A.ι e₀) * cF d u (A.ι e₀⁻¹.val) = 1 ∧ cF d u (A.ι e₀⁻¹.val) * cF d u (A.ι e₀) = 1
    rw [← (A.ι_loc u h1 h2 _).1, ← (A.ι_loc u h1 h2 _).1, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← map_mul, Units.mul_inv, Units.inv_mul, map_one, mul_one]
    exact ⟨map_one _, map_one _⟩
theorem comm_B {δ δ₂ : A.G} {g g₂ : A.Bˣ} {x : A.B0} {e₀ : A.B0ˣ} {z : d.Kˣ} (hδ : δ.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g)
    (hδ₂ : δ₂.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g₂) (hg : (g : A.B) = (z : d.K) • A.i x) (hgg : (g₂ : A.B) = A.i e₀ * g * A.i e₀⁻¹.val)
    {κ : H2 d s} (hκ : (t.eG δ₂).1 = κ * (t.eG δ).1 * κ⁻¹) {E : FiniteAdelicGL2 d.K}
    (hE : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = cF d u (A.ι e₀)) (u : Pl d.K) (h1 : u ≠ s) (h2 : u ≠ conjPlace d.K s) :
    Commute (SimpleTraceFormula.cp u (κ.1.1⁻¹ * E)).val (cF d u (A.ι x)) := by
  have hv₁ : δ.1.val = 1 ⊗ₜ[d.K] (g : A.B) := by rw [hδ]; rfl
  have hv₂' : δ₂.1.val = 1 ⊗ₜ[d.K] (g₂ : A.B) := by rw [hδ₂]; rfl
  rw [map_mul, map_inv]
  refine comm_u (Kk := p2 d u κ.1) (Y := p2 d u (t.eG δ).1.1) (Y₂ := p2 d u (t.eG δ₂).1.1)
    (ζ := algebraMap d.K (Ew d.K u) z) ?_ ?_ ?_ ne_s
  · rw [hκ]; simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
  · refine Units.ext ?_
    change (p2 d u (t.eG δ₂).1.1).val * (SimpleTraceFormula.cp u E).val = (SimpleTraceFormula.cp u E).val * (p2 d u (t.eG δ).1.1).val
    rw [Cl.p2_eG_val_of_rational t δ₂ hv₂' u h1 h2, Cl.p2_eG_val_of_rational t δ hv₁ u h1 h2, hE u h1 h2]
    change _ * cF d u (A.ι e₀) = cF d u (A.ι e₀) * _
    rw [← (A.ι_loc u h1 h2 _).1, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hgg, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one, mul_one]
  · rw [Cl.p2_eG_val_of_rational t δ (hv₁.trans (by rw [hg])) u h1 h2, psi_z]
theorem fin_B {δ δ₂ : A.G} {g g₂ g₁ : A.Bˣ} {c : ℚ} (c0 : 0 < c) (hδ : δ.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g) (hδ₂ : δ₂.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g₂)
    (hS : star (g₁ : A.B) * A.C.b0 * g₁ = algebraMap d.K A.B ((c⁻¹ : ℚ) : d.K) * A.C.b0) (hcj : g₂ = g₁ * g * g₁⁻¹) :
    ∃ γ ∈ t.Δ, t.eG δ₂ = γ * t.eG δ * γ⁻¹ := by
  have ci : (c⁻¹ : ℚ) ≠ 0 := inv_ne_zero c0.ne'
  let δ₁ : A.G := ⟨UnitaryTraceComparison.rationalToFiniteAdelicUnits g₁, Cl.cu _ ci, sim_b ci hS⟩
  refine ⟨t.eG δ₁, Subgroup.mem_map.2 ⟨δ₁, Subgroup.mem_subgroupOf.2 ⟨g₁, rfl⟩, rfl⟩, ?_⟩
  rw [← map_mul, ← map_inv, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  change δ₂.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g₁ * δ.1 * (UnitaryTraceComparison.rationalToFiniteAdelicUnits g₁)⁻¹
  rw [hδ, hδ₂, hcj, map_mul, map_mul, map_inv]
theorem exists_rational_conj_of_adelic_conj (hN : TorusHassePrinciple) (hs : SplitE d.E₀ s) {δ δ₂ : A.G} {g g₂ : A.Bˣ} {x : A.B0ˣ} {e₀ : A.B0ˣ} {z : d.Kˣ}
    (hδ : δ.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g) (hδ₂ : δ₂.1 = UnitaryTraceComparison.rationalToFiniteAdelicUnits g₂) (hg : (g : A.B) = (z : d.K) • A.i x)
    (hgg : (g₂ : A.B) = A.i e₀ * g * A.i e₀⁻¹.val) (tot : ∀ φ, 0 < reF d φ (A.reducedNorm₂ e₀))
    (hq : ¬ IsSquare (fu d s (A.trd x ^ 2 - 4 * A.reducedNorm₂ x))) (hneg : ∀ φ, reF d φ (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0)
    {κ : H2 d s} (hκ : (t.eG δ₂).1 = κ * (t.eG δ).1 * κ⁻¹) : ∃ γ ∈ t.Δ, t.eG δ₂ = γ * t.eG δ * γ⁻¹ := by
  have a0 : A.reducedNorm₂ (e₀ : A.B0) ≠ 0 := ((e₀.isUnit).map A.reducedNorm₂).ne_zero
  obtain ⟨E, hE⟩ := exE e₀
  obtain ⟨α, β, c, c0, h1, h2⟩ := get_ab hN hs (X := A.ι x) (t := A.trd x) (n := A.reducedNorm₂ x)
    (fun u h1 h2 => ⟨(A.ι_loc u h1 h2 x).2.1, (A.ι_loc u h1 h2 x).2.2⟩) hneg hq (Units.mk0 _ a0) tot κ E (A.ι e₀) hE
    (fun u h1 h2 => (A.ι_loc u h1 h2 _).2.2) (comm_B hδ hδ₂ hg hgg hκ hE)
  obtain ⟨g₁, hS, hcj⟩ := g1_B hg hgg c0 h1 h2
  exact fin_B c0 hδ hδ₂ hS hcj
theorem back (hA : QuaternionJacquetLanglands.Alg) (hN : TorusHassePrinciple) (hs : SplitE d.E₀ s) (hK : SimilitudeGroupFacts d) {γ γ₂ : H2 d s × A.LocalAlgebraUnits}
    {γ' γ₂' : H2 d s × GLw s 2} (R : t.R v γ γ') (R₂ : t.R v γ₂ γ₂') (g' : H2 d s × GLw s 2) (hg' : g' ∈ t.Δ')
    (hc' : γ₂' = g' * γ' * g'⁻¹) : ∃ g ∈ t.Δ, γ₂ = g * γ * g⁻¹ := by
  obtain ⟨g, tt, n, lam, u, y, x, x', z, η, δ, δ', rfl, hγ', hδ, hg, m, hv, r, e, ey, f, hδ', e3, e4, hη⟩ := R_ex R
  obtain ⟨g₂, tt₂, n₂, lam₂, u₂, y₂, x₂, x₂', z₂, η₂, δ₂, δ₂', rfl, hγ₂', hδ₂, hg₂, m₂, hv₂, r₂, e₂, ey₂, f₂, hδ₂', e3₂, e4₂, hη₂⟩ := R_ex R₂
  obtain ⟨hx, hq, hx', hneg⟩ := fac hA hg m e3 e4
  obtain ⟨y₀, z₀, c₀, -, hG, -⟩ := (Cl.mem_Δ' t hK g').1 hg'
  have hcG : δ₂' * t.eΓ.symm g' = t.eΓ.symm g' * δ' := by
    apply t.eΓ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, ← hγ₂', ← hγ', hc']; group
  have hm := congrArg (fun q : G2 d => q.1.val) hcG
  simp only [Subgroup.coe_mul, Units.val_mul, hδ', hδ₂', hG] at hm
  obtain ⟨a, hza, hax⟩ := sc_D (z := z) (z₂ := z₂) (z₀ := z₀) (p := x₂') (q := x') (y := y₀) hm
  have T1 : A.trd ((a : d.F) • x₂.val) = A.trd x := by
    rw [trd_smul_B0, e3₂, ← trd_smul_quaternion_D hA, hax, (Cl.q_conj hA _ _).1, e3]
  have N1 : A.reducedNorm₂ ((a : d.F) • x₂.val) = A.reducedNorm₂ x := by
    rw [nrd_smul_B0, e4₂, ← nrd_smul_quaternion_D hA, hax, (Cl.q_conj hA _ _).2, e4]
  obtain ⟨e₀, he⟩ := (A.sn x hx).2.2 _ T1 N1
  have hgX : (g₂ : A.B) = (z : d.K) • A.i ((a : d.F) • x₂.val) := by rw [hg₂, hza, mul_smul, i_smul]
  have hgg : (g₂ : A.B) = A.i e₀ * g * A.i e₀⁻¹.val := by
    rw [hgX, he, hg, map_mul, map_mul, mul_smul_comm, smul_mul_assoc]
  have disc : A.trd x ^ 2 - 4 * A.reducedNorm₂ x ≠ 0 := fun h0 => hq (by rw [h0, map_zero]; exact ⟨0, by simp⟩)
  have hd : (A.I.ψ g₂).trace ^ 2 ≠ 4 * (A.I.ψ g₂).det := by
    rw [hgX]; exact trace_sq_ne_four_mul_det_of_discr_ne_zero _ z (by rw [T1, N1]; exact disc)
  have hκ : (t.eG δ₂).1 = (η₂ * g'.1 * η⁻¹) * (t.eG δ).1 * (η₂ * g'.1 * η⁻¹)⁻¹ := by
    rw [hη₂, hη, hc']; simp only [Prod.fst_mul, Prod.fst_inv]; group
  exact exists_rational_conj_of_adelic_conj hN hs hδ hδ₂ hg hgg (tot_B hgg m m₂ hv r r₂ e e₂ ey ey₂ f f₂ hd) hq hneg hκ
theorem comm_D {δ' δ₂' : G2 d} {x' : d.Q.D} {e₀ : d.Q.Dˣ} {z : d.Kˣ} (hδ' : δ'.1.val = (z : d.K) • Cl.mq x')
    (hδ₂' : δ₂'.1.val = (z : d.K) • (Cl.mq e₀.val * Cl.mq x' * Cl.mq e₀⁻¹.val)) {κ : H2 d s}
    (hκ : (t.eΓ δ₂').1 = κ * (t.eΓ δ').1 * κ⁻¹) (u : Pl d.K) (h1 : u ≠ s) (h2 : u ≠ conjPlace d.K s) :
    Commute (SimpleTraceFormula.cp u (κ.1.1⁻¹ * Units.map Cl.mq.toMonoidHom e₀)).val (cF d u (d.Q.ι x')) := by
  have e : ∀ P Q : Matrix (Fin 2) (Fin 2) (Ad d.K), (P * Q).map (DefiniteUnitaryGroup.ev u) = P.map (DefiniteUnitaryGroup.ev u) * Q.map (DefiniteUnitaryGroup.ev u) :=
    fun P Q => Matrix.map_mul (f := (DefiniteUnitaryGroup.ev u).toRingHom)
  have G : δ₂'.1.val * Cl.mq e₀.val = Cl.mq e₀.val * δ'.1.val := by
    rw [hδ', hδ₂', smul_mul_assoc, mul_smul_comm, mul_assoc _ (Cl.mq e₀⁻¹.val),
      show Cl.mq e₀⁻¹.val * Cl.mq e₀.val = 1 by rw [← map_mul, Units.inv_mul, map_one], mul_one]
  rw [map_mul, map_inv]
  refine comm_u (Kk := p2 d u κ.1) (Y := p2 d u (t.eΓ δ').1.1) (Y₂ := p2 d u (t.eΓ δ₂').1.1)
    (ζ := algebraMap d.K (Ew d.K u) z) ?_ ?_ ?_ ne_s
  · rw [hκ]; simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
  · refine Units.ext ?_
    change (p2 d u (t.eΓ δ₂').1.1).val * (Cl.mq e₀.val).map (DefiniteUnitaryGroup.ev u) = (Cl.mq e₀.val).map (DefiniteUnitaryGroup.ev u) * (p2 d u (t.eΓ δ').1.1).val
    rw [Cl.eΓ_u t δ₂' u h1 h2, Cl.eΓ_u t δ' u h1 h2, ← e, ← e, G]
  · rw [Cl.eΓ_u t δ' u h1 h2, hδ']
    refine Matrix.ext fun i j => ?_
    change DefiniteUnitaryGroup.ev u ((z : d.K) • Cl.mq x' i j) = algebraMap d.K (Ew d.K u) z * _
    rw [map_smul, Algebra.smul_def]; rfl
theorem rational_conj_of_adelic_conj (hA : QuaternionJacquetLanglands.Alg) (hN : TorusHassePrinciple) (hs : SplitE d.E₀ s) {δ' δ₂' : G2 d} {x' e₀ : d.Q.Dˣ} {z : d.Kˣ}
    (hδ' : δ'.1.val = (z : d.K) • Cl.mq x'.val)
    (hδ₂' : δ₂'.1.val = (z : d.K) • (Cl.mq e₀.val * Cl.mq x'.val * Cl.mq e₀⁻¹.val))
    (hq : ¬ IsSquare (fu d s (d.Q.trd x' ^ 2 - 4 * d.Q.reducedNorm₂ x'))) (hneg : ∀ φ, reF d φ (d.Q.trd x' ^ 2 - 4 * d.Q.reducedNorm₂ x') < 0)
    {κ : H2 d s} (hκ : (t.eΓ δ₂').1 = κ * (t.eΓ δ').1 * κ⁻¹) : ∃ γ ∈ t.Δ', t.eΓ δ₂' = γ * t.eΓ δ' * γ⁻¹ := by
  have a0 : d.Q.reducedNorm₂ (e₀ : d.Q.D) ≠ 0 := fun h0 => by
    have := Cl.q_mul hA (e₀ : d.Q.D) e₀⁻¹.val
    rw [Units.mul_inv, Cl.q_one hA, h0, zero_mul] at this
    exact one_ne_zero this
  have tot : ∀ φ, 0 < reF d φ (d.Q.reducedNorm₂ e₀) := fun φ => by
    obtain ⟨w, hw⟩ := exists_realPlace_realEmbedding_eq φ
    rw [hw]; exact RationalSimilitudes.reducedNorm_pos_at_real_place hA e₀ w
  obtain ⟨α, β, c, c0, h1, h2⟩ := get_ab hN hs (X := d.Q.ι x') (t := d.Q.trd x') (n := d.Q.reducedNorm₂ x')
    (fun u _ _ => ⟨trace_cF_eq_trd hA _ u, det_cF_embedding_eq_nrd hA _ u⟩) hneg hq (Units.mk0 _ a0) tot κ (Units.map Cl.mq.toMonoidHom e₀) (d.Q.ι e₀)
    (fun _ _ _ => rfl) (fun u _ _ => det_cF_embedding_eq_nrd hA _ u) (comm_D hδ' hδ₂' hκ)
  obtain ⟨g₁, hm, hc⟩ := g1_D hA (x := x'.val) (z := z) e₀ c0 h1 h2
  refine ⟨t.eΓ g₁, Subgroup.mem_map.2 ⟨g₁, hm, rfl⟩, ?_⟩
  rw [← map_mul, ← map_inv, ← map_mul]
  congr 1
  exact Subtype.ext (hc _ _ hδ' hδ₂')
theorem conj_of_related_conj (hA : QuaternionJacquetLanglands.Alg) (hN : TorusHassePrinciple) (hs : SplitE d.E₀ s) (hU : A.Uni) {γ γ₂ : H2 d s × A.LocalAlgebraUnits}
    {γ' γ₂' : H2 d s × GLw s 2} (R : t.R v γ γ') (R₂ : t.R v γ₂ γ₂') (g' : H2 d s × A.LocalAlgebraUnits) (hg' : g' ∈ t.Δ)
    (hc' : γ₂ = g' * γ * g'⁻¹) : ∃ g ∈ t.Δ', γ₂' = g * γ' * g⁻¹ := by
  obtain ⟨g, tt, n, lam, u, y, x, x', z, η, δ, δ', hγ, rfl, hδ, hg, m, hv, r, e, ey, f, hδ', e3, e4, hη⟩ := R_ex R
  obtain ⟨g₂, tt₂, n₂, lam₂, u₂, y₂, x₂, x₂', z₂, η₂, δ₂, δ₂', hγ₂, rfl, hδ₂, hg₂, m₂, hv₂, r₂, e₂, ey₂, f₂, hδ₂', e3₂, e4₂, hη₂⟩ := R_ex R₂
  obtain ⟨hx, hq, hx', hneg⟩ := fac hA hg m e3 e4
  obtain ⟨y₀, z₀, c₀, -, hG, -⟩ := (Cl.mem_Δ t hU g').1 hg'
  have hcG : δ₂ * t.eG.symm g' = t.eG.symm g' * δ := by
    apply t.eG.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, ← hγ₂, ← hγ, hc']; group
  have hm0 := congrArg (fun q : A.G => q.1.val) hcG
  simp only [Subgroup.coe_mul, Units.val_mul, hδ, hδ₂, hG] at hm0
  have hm : ((z₂ : d.K) • A.i x₂.val) * ((z₀ : d.K) • A.i y₀.val) = ((z₀ : d.K) • A.i y₀.val) * ((z : d.K) • A.i x.val) := by
    rw [← hg, ← hg₂]
    apply Cl.inc_inj (A := A)
    have e1 : ∀ b : A.Bˣ, (UnitaryTraceComparison.rationalToFiniteAdelicUnits b).val = 1 ⊗ₜ[d.K] (b : A.B) := fun _ => rfl
    rw [e1, e1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hm0
    exact hm0
  obtain ⟨a, hza, hax⟩ := sc_B (z := z) (z₂ := z₂) (z₀ := z₀) (p := x₂) (q := x) (y := y₀) hm
  have T1 : d.Q.trd ((a : d.F) • x₂'.val) = d.Q.trd x' := by
    rw [trd_smul_quaternion_D hA, ← e3₂, ← trd_smul_B0, hax, (a_conj _ _).1, e3]
  have N1 : d.Q.reducedNorm₂ ((a : d.F) • x₂'.val) = d.Q.reducedNorm₂ x' := by
    rw [nrd_smul_quaternion_D hA, ← e4₂, ← nrd_smul_B0, hax, (a_conj _ _).2, e4]
  obtain ⟨e₀, he⟩ := ((hA d.F d.Q).2.2.2.2.2 x' hx').2 _ T1 N1
  have hδ₂v : δ₂'.1.val = (z : d.K) • (Cl.mq e₀.val * Cl.mq x'.val * Cl.mq e₀⁻¹.val) := by
    rw [hδ₂', hza, mul_smul, ← mq_map_smul, he, map_mul, map_mul]
  have hκ : (t.eΓ δ₂').1 = (η₂⁻¹ * g'.1 * η) * (t.eΓ δ').1 * (η₂⁻¹ * g'.1 * η)⁻¹ := by
    have a1 : (t.eΓ δ₂').1 = η₂⁻¹ * γ₂.1 * η₂ := by rw [hη₂]; group
    rw [a1, hc']; simp only [Prod.fst_mul, Prod.fst_inv]; rw [hη]; group
  rw [e3, e4] at hq hneg
  exact rational_conj_of_adelic_conj hA hN hs hδ' hδ₂v hq hneg hκ
end TorusElementConjugacy
theorem mIff (hA : QuaternionJacquetLanglands.Alg) (hN : TorusHassePrinciple) (_ : MatchedCentralizerProperties) : MatchedConjugateIffConjugate := by
  intro d s A t w v hs _ _ hK hU γ γ' γ₂ γ₂' R R₂
  exact ⟨fun ⟨g, hg, hc⟩ => TorusElementConjugacy.conj_of_related_conj hA hN hs hU R R₂ g hg hc, fun ⟨g, hg, hc⟩ => TorusElementConjugacy.back hA hN hs hK R R₂ g hg hc⟩
end HilbertGaloisRepresentation
end
end
