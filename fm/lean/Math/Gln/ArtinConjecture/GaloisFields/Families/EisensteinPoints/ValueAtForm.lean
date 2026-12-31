import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringPointIntegrality
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8E_7c
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

section poly
variable {R : Type} [CommRing R]

theorem esymm_cons_succ (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.prod_cons,
    Multiset.sum_map_mul_left]

theorem esymm_zero' (s : Multiset R) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem esymm_nil_succ (k : ℕ) : (0 : Multiset R).esymm (k + 1) = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_right]

theorem esymm_map_hom {S : Type} [CommRing S] (φ : R →+* S) (s : Multiset R) (k : ℕ) :
    (s.map φ).esymm k = φ (s.esymm k) := by
  induction s using Multiset.induction generalizing k with
  | empty => cases k <;> simp [esymm_zero', esymm_nil_succ]
  | cons a s ih =>
    cases k with
    | zero => simp [esymm_zero']
    | succ k => rw [Multiset.map_cons, esymm_cons_succ, esymm_cons_succ, ih, ih, map_add, map_mul]

theorem coeff_prod_one_sub (s : Multiset R) (i : ℕ) :
    ((s.map fun z => 1 - C z * X).prod).coeff i = (-1) ^ i * s.esymm i := by
  induction s using Multiset.induction generalizing i with
  | empty => cases i <;> simp [esymm_zero', esymm_nil_succ, Polynomial.coeff_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul]
    cases i with
    | zero => simp [ih, esymm_zero']
    | succ k => rw [coeff_X_mul, ih, ih, esymm_cons_succ]; ring

end poly

section hn
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem map_unitZpow {R S : Type} [CommRing R] [Field S] (f : R →+* S) (x : R) (hx : IsUnit x) (e : ℤ) :
    f (ringZPow x e) = f x ^ e := by
  unfold ringZPow
  split_ifs with h
  · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg h]
  · have hinv : f (Ring.inverse x) = (f x)⁻¹ := by
      rw [Ring.inverse_of_isUnit hx]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    rw [map_pow, hinv, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem T_zero (w0 : PlaceOutsideLevel D n) : T D c n w0 0 = 1 := by
  simp [T]

theorem exp_cancel (b i : ℕ) (hi0 : 0 < i) (hiN : i ≤ 2 * b + 1) :
    (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * b : ℕ) : ℤ)) + ((i * (2 * b + 1 - i) / 2 : ℕ) : ℤ) = 0 := by
  obtain ⟨A, hA⟩ := Nat.even_mul_pred_self i
  have hM : Even (i * (2 * b + 1 - i)) := by
    rcases Nat.even_or_odd i with h | h
    · exact h.mul_right _
    · apply Even.mul_left
      rcases h with ⟨t, ht⟩
      exact ⟨b - t, by omega⟩
  obtain ⟨M, hM⟩ := hM
  rw [hA, hM, show A + A = 2 * A by ring, show M + M = 2 * M by ring, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num)]
  have h1 : ((i : ℤ) * ((i : ℤ) - 1)) = 2 * A := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hA
    push_cast [Nat.cast_sub (show 1 ≤ i by omega)] at this; linarith
  have h2 : ((i : ℤ) * ((2 * b + 1 : ℤ) - i)) = 2 * M := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hM
    push_cast [Nat.cast_sub hiN] at this; linarith
  push_cast
  nlinarith

end hn

section hn2
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem coeff_heckePolynomial_eq_ite_lt (w0 : PlaceOutsideLevel D n) (i : ℕ) : (LevelHeckePolynomial D c n w0).coeff i =
    if i < D.N + 1 then (-1) ^ i * ringZPow ((Ideal.absNorm w0.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n)
      (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) * T D c n w0 i else 0 := by
  rw [LevelHeckePolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem esymm_big (a : Multiset ℂ) (i : ℕ) (h : a.card < i) : a.esymm i = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem map_heckePolynomial_of_satake (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (w0 : PlaceOutsideLevel D n) (a : Multiset ℂ) (ha : a.card = D.N)
    (hq : IsUnit ((Ideal.absNorm w0.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n))
    (hT : ∀ i, 0 < i → i ≤ D.N → f (T D c n w0 i) =
      B.iC.symm ((Real.sqrt (RamanujanSelberg.q w0.1) : ℂ) ^ (i * (D.N - i)) * a.esymm i)) :
    (LevelHeckePolynomial D c n w0).map f = hp B a := by
  ext i
  have hmap : a.map (fun z => 1 - C (B.iC.symm z) * X) = (a.map B.iC.symm).map (fun z => 1 - C z * X) := by
    rw [Multiset.map_map]; rfl
  rw [Polynomial.coeff_map, coeff_heckePolynomial_eq_ite_lt, hp, hmap, coeff_prod_one_sub,
    show a.map B.iC.symm = a.map B.iC.symm.toRingHom from rfl, esymm_map_hom B.iC.symm.toRingHom]
  have hN : D.N = 2 * B.b + 1 := B.hp
  split_ifs with hi
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [T_zero, ringZPow, esymm_zero']
    · have hiN : i ≤ D.N := by omega
      rw [map_mul, map_mul, map_unitZpow f _ hq, hT i hpos hiN, map_pow, map_neg, map_one]
      have hqf : f ((Ideal.absNorm w0.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) = ((Ideal.absNorm w0.1.asIdeal : ℕ) : Ql B.p) :=
        map_natCast f _
      have hq0 : ((Ideal.absNorm w0.1.asIdeal : ℕ) : Ql B.p) ≠ 0 := by
        rw [← hqf]; exact (hq.map f).ne_zero
      obtain ⟨M, hM⟩ : Even (i * (D.N - i)) := by
        rcases Nat.even_or_odd i with h | h
        · exact h.mul_right _
        · apply Even.mul_left
          rcases h with ⟨t, ht⟩
          exact ⟨B.b - t, by omega⟩
      have hsq : (Real.sqrt (RamanujanSelberg.q w0.1) : ℂ) ^ (i * (D.N - i)) = ((Ideal.absNorm w0.1.asIdeal : ℕ) : ℂ) ^ M := by
        rw [hM, ← two_mul, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by unfold RamanujanSelberg.q; positivity)]
        unfold RamanujanSelberg.q; push_cast; rfl
      rw [map_mul, hsq, map_pow]
      simp only [hqf, map_natCast]
      have he := exp_cancel B.b i hpos (by omega)
      rw [← hN] at he
      have hMe : i * (D.N - i) / 2 = M := by omega
      rw [hMe] at he
      rw [← zpow_natCast (((Ideal.absNorm w0.1.asIdeal : ℕ) : Ql B.p)) M]
      calc _ = (-1) ^ i * ((((Ideal.absNorm w0.1.asIdeal : ℕ) : Ql B.p) ^ ((((i * (i - 1) / 2 : ℕ) : ℤ) -
              ((i * B.b : ℕ) : ℤ))) * (((Ideal.absNorm w0.1.asIdeal : ℕ) : Ql B.p)) ^ (M : ℤ)) *
              B.iC.symm (a.esymm i)) := by ring
        _ = _ := by rw [← zpow_add₀ hq0, he, zpow_zero, one_mul]; rfl
  · rw [esymm_big a i (by omega)]; simp

end hn2

section places
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem fin_nat (K : Fld) [NumberField K] (M : ℕ) (hM : M ≠ 0) :
    {w : RamanujanSelberg.Pl K | ((M : ℕ) : 𝓞 K) ∈ w.asIdeal}.Finite := by
  have hI : Ideal.span {((M : ℕ) : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hM
  refine (Ideal.finite_factors hI).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_span_singleton]; exact hw

theorem eventually_natCast_notMem_of_injective (K : Fld) [NumberField K] (w : ℕ → RamanujanSelberg.Pl K) (hw : Function.Injective w) (M : ℕ) (hM : M ≠ 0) :
    ∀ᶠ m in atTop, ((M : ℕ) : 𝓞 K) ∉ (w m).asIdeal := by
  have ht : Tendsto w atTop cofinite := by rw [← Nat.cofinite_eq_atTop]; exact hw.tendsto_cofinite
  exact ht.eventually (fin_nat K M hM).compl_mem_cofinite

theorem natCast_mem_of_liesOver {F K : Fld} (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (h : PlaceLiesAbove w v) (M : ℕ) (hM : ((M : ℕ) : 𝓞 F) ∈ v.asIdeal) :
    ((M : ℕ) : 𝓞 K) ∈ w.asIdeal := by
  obtain ⟨P, -, hw, hv⟩ := h
  rw [← hv, Ideal.under, Ideal.mem_comap, map_natCast] at hM
  rw [← hw, Ideal.under, Ideal.mem_comap, map_natCast]; exact hM

theorem finite_bad_places_union (D : Datum B) (n : ℕ) : ((↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F))).Finite := by
  refine (D.S0.finite_toSet).union ?_
  unfold Datum.AuxiliaryPlaceSet₂
  split_ifs
  · exact Set.finite_empty
  · exact Set.finite_range _

def BadPlacesNormProduct (D : Datum B) (n : ℕ) : ℕ := B.p * ∏ v ∈ (finite_bad_places_union D n).toFinset, Ideal.absNorm v.asIdeal

theorem Mz_ne_zero₂ (D : Datum B) (n : ℕ) : BadPlacesNormProduct D n ≠ 0 := by
  unfold BadPlacesNormProduct
  refine mul_ne_zero (Nat.Prime.ne_zero (Fact.out)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro v _
  rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot

theorem not_bad_of_badPlacesNormProduct_notMem (D : Datum B) (n : ℕ) (w0 : RamanujanSelberg.Pl D.K) (h : ((BadPlacesNormProduct D n : ℕ) : 𝓞 D.K) ∉ w0.asIdeal) :
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w0 ∧ ((B.p : ℕ) : 𝓞 D.K) ∉ w0.asIdeal := by
  refine ⟨?_, fun hp => h ?_⟩
  · rintro ⟨v, hv, hov⟩
    apply h
    apply natCast_mem_of_liesOver v w0 hov
    have hd : Ideal.absNorm v.asIdeal ∣ BadPlacesNormProduct D n :=
      Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ((finite_bad_places_union D n).mem_toFinset.2 hv)) _
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · unfold BadPlacesNormProduct; rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hp

theorem unit_q [CanP] (hO : CoefficientRingProperties) (w0 : RamanujanSelberg.Pl D.K) (hpr : (Ideal.absNorm w0.asIdeal).Prime)
    (hp : ((B.p : ℕ) : 𝓞 D.K) ∉ w0.asIdeal) : IsUnit ((Ideal.absNorm w0.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) := by
  set l := Ideal.absNorm w0.asIdeal with hl
  have hne : l ≠ B.p := by
    intro he; apply hp; rw [← he]; exact Ideal.absNorm_mem _
  have hcop : B.p.Coprime l := (Nat.coprime_primes (Fact.out) hpr).2 (Ne.symm hne)
  have hnorm : ‖((l : ℕ) : Ql B.p)‖ = 1 := by
    have : ((l : ℕ) : Ql B.p) = (((l : ℕ) : ℚ_[B.p]) : PadicAlgCl B.p) := (map_natCast _ _).symm
    rw [this, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]; exact hcop
  obtain ⟨⟨_, _, -, -, hunit, -⟩, -⟩ := hO B c
  have hO' : IsUnit ((l : ℕ) : c.O) := (hunit _).2 (by simpa using hnorm)
  have := hO'.map ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp
    ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).comp (algebraMap c.O (WeightIwasawaAlgebra D c))))
  simpa using this

end places

section eof
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem map_eisensteinInvariant {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (H : R[X]) :
    f (Eof N H) = Eof N (H.map f) := by
  unfold Eof
  have := congrArg (fun φ => φ (Classical.epsilon (IsEisensteinPolynomial N)))
    (MvPolynomial.comp_aeval (R := ℤ) (fun i => H.coeff i) f.toIntAlgHom)
  simpa [Polynomial.coeff_map] using this

theorem eisensteinInvariant_prod_one_sub (hE : ExistsEisensteinPolynomial) {R : Type} [CommRing R] {N : ℕ} (α : Fin N → R) :
    Eof N (∏ j, (1 - C (α j) * X) : R[X]) = ProperSubsetEulerProduct α := by
  unfold Eof
  exact Classical.epsilon_spec (hE N) R α

theorem pi_val [CanP] (hO : CoefficientRingProperties) (hE : ExistsEisensteinPolynomial) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (hF : IsForm n χ φ) (hEv : EvF n χ φ f) (hsph : ArtinGalois.Aut.Sph φ) (w0 : RamanujanSelberg.Pl D.K)
    (hMz : ((BadPlacesNormProduct D n : ℕ) : 𝓞 D.K) ∉ w0.asIdeal) (hpr : (Ideal.absNorm w0.asIdeal).Prime) (a : Multiset ℂ)
    (hsat : RamanujanSelberg.Sat w0 φ a) (α : Fin D.N → Ql B.p) (hα : hp B a = ∏ j, (1 - C (α j) * X)) :
    f (ArtinGalois.Fam.F8E_7c.aE D c n w0) = ProperSubsetEulerProduct α := by
  obtain ⟨hin, hp0⟩ := not_bad_of_badPlacesNormProduct_notMem D n w0 hMz
  have hR : HasSatakeParameters₂ w0 φ a := ⟨φ, Submodule.subset_span ⟨hsph, hF.1, Filter.Eventually.of_forall fun _ _ h => h⟩,
    hF.1.ne, hsat⟩
  unfold ArtinGalois.Fam.F8E_7c.aE
  rw [dif_pos hin, map_eisensteinInvariant, map_heckePolynomial_of_satake f ⟨w0, hin⟩ a hsat.1 (unit_q hO w0 hpr hp0)
    (fun i hi hiN => hEv.2 ⟨w0, hin⟩ i a hi hiN hR), hα, eisensteinInvariant_prod_one_sub hE]

end eof
end ArtinGaloisProofs.F8E_7c
