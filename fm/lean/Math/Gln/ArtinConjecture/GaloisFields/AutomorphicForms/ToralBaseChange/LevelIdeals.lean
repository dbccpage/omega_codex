import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CongruenceSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
open DworkFamily.St (Fld Qb Ql Zb)
open ArtinGalois.Fam
open LocalCorrespondence (WD LF Ext)
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

theorem finite_places_over₅ {A C : Fld} [NumberField A] [NumberField C] (h : A ≤ C) (v : RamanujanSelberg.Pl A) :
    {w : RamanujanSelberg.Pl C | PlaceLiesAbove w v}.Finite := by
  let _ : Algebra A C := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hI : Ideal.map (algebraMap (𝓞 A) (𝓞 C)) v.asIdeal ≠ 0 := fun x =>
    v.ne_bot ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 A) (𝓞 C))).1 x)
  refine (Ideal.finite_factors hI).subset fun w hw => ?_
  refine Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 ?_)
  rw [← show w.under (𝓞 A) = v from under_of_over₂ h hw]
  rfl

theorem pow_small {A C : Fld} [NumberField A] [NumberField C] (h : A ≤ C) {v : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl C} (ho : PlaceLiesAbove w v)
    {x : 𝓞 A} {m : ℕ} (hx : x ∈ v.asIdeal ^ m) :
    Valued.v (algebraMap C (w.adicCompletion C) (IntermediateField.inclusion h (x : A))) ≤ WithZero.exp (-(m : ℤ)) := by
  let _ : Algebra A C := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have h1 : algebraMap (𝓞 A) (𝓞 C) x ∈ w.asIdeal ^ m := by
    have h2 := Ideal.mem_map_of_mem (algebraMap (𝓞 A) (𝓞 C)) hx
    rw [Ideal.map_pow] at h2
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 ?_) m h2
    rw [← show w.under (𝓞 A) = v from under_of_over₂ h ho]
    exact le_refl _
  have e : (IntermediateField.inclusion h (x : A)) = algebraMap (𝓞 C) C (algebraMap (𝓞 A) (𝓞 C) x) := rfl
  rw [e]
  show Valued.v ((algebraMap (𝓞 C) C (algebraMap (𝓞 A) (𝓞 C) x) : C) : w.adicCompletion C) ≤ _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact h1

theorem exp_small {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) : ∃ k : ℕ, WithZero.exp (-(k : ℤ)) ≤ x := by
  refine ⟨(-WithZero.log x).toNat, ?_⟩
  conv_rhs => rw [← WithZero.exp_log hx]
  rw [WithZero.exp_le_exp]; omega

theorem P_over_p {B : Base} (D : Datum B) {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv with h
  · obtain ⟨w, ⟨P, -, hwP, hvP⟩, -, ⟨Q, -, hwQ, hvQ⟩⟩ := hv
    have h0 : (B.p : Zb) ∈ Q := by
      have := D.hvv
      rw [← hvQ] at this
      simpa [Ideal.under] using this
    have h1 : (B.p : 𝓞 D.kF) ∈ w.asIdeal := by
      rw [← hwQ]; simpa [Ideal.under] using h0
    rw [← hwP] at h1
    rw [← hvP]
    simpa [Ideal.under] using h1
  · exact absurd hv (Set.notMem_empty _)

def lvl {B : Base} (D : Datum B) (S : Finset (RamanujanSelberg.Pl D.F)) (m : ℕ) : Ideal (𝓞 D.F) :=
  ∏ v ∈ S.filter (fun v => v ∉ D.P), v.asIdeal ^ m

theorem lvl_ne {B : Base} (D : Datum B) (S : Finset (RamanujanSelberg.Pl D.F)) (m : ℕ) : lvl D S m ≠ ⊥ :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero m v.ne_bot

theorem lvl_supp {B : Base} (D : Datum B) (S : Finset (RamanujanSelberg.Pl D.F)) (m : ℕ) {u : RamanujanSelberg.Pl D.F}
    (h : lvl D S m ≤ u.asIdeal) : u ∈ S ∧ u ∉ D.P := by
  obtain ⟨v, hv, hle⟩ := (u.isPrime.prod_le).1 h
  obtain ⟨hvS, hvP⟩ := Finset.mem_filter.1 hv
  have e : v.asIdeal ≤ u.asIdeal := u.isPrime.le_of_pow_le hle
  have : v = u := HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top e)
  exact this ▸ ⟨hvS, hvP⟩

theorem lvl_mem {B : Base} {D : Datum B} {S : Finset (RamanujanSelberg.Pl D.F)} {m : ℕ} {x : 𝓞 D.F} (hx : x ∈ lvl D S m)
    {v : RamanujanSelberg.Pl D.F} (hv : v ∈ S) (hvP : v ∉ D.P) : x ∈ v.asIdeal ^ m :=
  (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hv, hvP⟩))) hx

def withLevel {B : Base} (D : Datum B) (J : Ideal (𝓞 D.F)) (hJ : J ≠ ⊥) : Datum B := { D with nn := J, hnn := hJ }

def upper {B : Base} (D : Datum B) (K' : Fld) [NumberField K'] (hK : D.K ≤ K') (S : Finset (RamanujanSelberg.Pl D.F))
    (hS : D.S0 ⊆ S) (J : Ideal (𝓞 D.F)) (hJ : J ≠ ⊥) : Datum B where
  F := D.F
  K := K'
  hEK := D.hEK.trans hK
  hFK := D.hFK.trans hK
  hEF := D.hEF
  kk := D.kk
  hkk := D.hkk
  vv := D.vv
  hvv := D.hvv
  usesPlaceSet := D.usesPlaceSet
  S0 := S
  hS0 v hv := hS (D.hS0 v hv)
  nn := J
  hnn := hJ
  r := 0
  q i := i.elim0
  hq x := x.1.elim0
  qS i := i.elim0
  qt i := i.elim0
  hqt i := i.elim0
  q_splitsCompletely i := i.elim0
  qnorm i := i.elim0
  unif i := i.elim0
  hunif i := i.elim0
  lg i := i.elim0
  hlg i := i.elim0

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
