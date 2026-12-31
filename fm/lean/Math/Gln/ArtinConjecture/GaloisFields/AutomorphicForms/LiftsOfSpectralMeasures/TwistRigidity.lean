import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.MeasureTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.LogarithmicGrowth
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem coprime_of_not_dvd (v : RamanujanSelberg.Pl k) (N : ℕ) (h : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 k)}) :
    Nat.Coprime (Ideal.absNorm v.asIdeal) N := by
  by_contra hg
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  have hp1 : p ∣ Ideal.absNorm v.asIdeal := hpd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ N := hpd.trans (Nat.gcd_dvd_right _ _)
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 k ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hcard : Ideal.absNorm v.asIdeal = Nat.card (𝓞 k ⧸ v.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hne : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  haveI : Finite (𝓞 k ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hcard ▸ hne)
  letI : Fintype (𝓞 k ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨n, hc, hcn⟩ := FiniteField.card (𝓞 k ⧸ v.asIdeal) (ringChar (𝓞 k ⧸ v.asIdeal))
  rw [hcard, Nat.card_eq_fintype_card, hcn] at hp1
  have hpc : p = ringChar (𝓞 k ⧸ v.asIdeal) := (Nat.prime_dvd_prime_iff_eq hp hc).1 (hp.dvd_of_dvd_pow hp1)
  have h0 : ((p : ℕ) : 𝓞 k ⧸ v.asIdeal) = 0 := by rw [hpc]; exact ringChar.Nat.cast_ringChar
  obtain ⟨c, hc'⟩ := hp2
  have hN : ((N : 𝓞 k) : 𝓞 k ⧸ v.asIdeal) = 0 := by
    rw [map_natCast, hc', Nat.cast_mul, h0, zero_mul]
  apply h
  rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.Quotient.eq_zero_iff_mem.1 hN

theorem log_rigid (c0 : ℝ) (H : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∃ z : ℤ, c0 * Real.log (RamanujanSelberg.q v) = z) : c0 = 0 := by
  by_contra hc
  haveI : Infinite (RamanujanSelberg.Pl k) := ArtinGaloisProofs.e_e51.infinite_places₄ k
  obtain ⟨v1, z1, hz1⟩ := H.exists
  set N : ℕ := Ideal.absNorm v1.asIdeal with hNdef
  have hq1 : (1 : ℝ) < N := ArtinGaloisProofs.e_orth.q_one v1
  have hN0 : (N : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (by intro h0; rw [h0] at hq1; norm_num at hq1)
  have hB : {v : RamanujanSelberg.Pl k | v.asIdeal ∣ Ideal.span {(N : 𝓞 k)}}.Finite :=
    Ideal.finite_factors (by rw [_root_.Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hN0)
  obtain ⟨v2, ⟨z2, hz2⟩, hv2⟩ := (H.and hB.eventually_cofinite_notMem).exists
  set M : ℕ := Ideal.absNorm v2.asIdeal with hMdef
  have hq2 : (1 : ℝ) < M := ArtinGaloisProofs.e_orth.q_one v2
  have hcop : Nat.Coprime M N := coprime_of_not_dvd v2 N hv2
  have e1 : RamanujanSelberg.q v1 = (N : ℝ) := rfl
  have e2 : RamanujanSelberg.q v2 = (M : ℝ) := rfl
  rw [e1] at hz1; rw [e2] at hz2
  have hl1 : 0 < Real.log N := Real.log_pos hq1
  have hl2 : 0 < Real.log M := Real.log_pos hq2
  have hz1' : z1 ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hz1; exact (mul_ne_zero hc hl1.ne') hz1
  have hz2' : z2 ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hz2; exact (mul_ne_zero hc hl2.ne') hz2
  have key : (z2 : ℝ) * Real.log N = z1 * Real.log M := by rw [← hz1, ← hz2]; ring
  have key2 : (z2.natAbs : ℝ) * Real.log N = z1.natAbs * Real.log M := by
    have := congrArg abs key
    rw [abs_mul, abs_mul, abs_of_pos hl1, abs_of_pos hl2] at this
    simpa [Nat.cast_natAbs] using this
  have hpow : ((N ^ z2.natAbs : ℕ) : ℝ) = ((M ^ z1.natAbs : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < N := by linarith
    have h2 : (0 : ℝ) < M := by linarith
    push_cast
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos h1 _)) (Set.mem_Ioi.2 (pow_pos h2 _)) ?_
    rw [Real.log_pow, Real.log_pow, key2]
  have hpow' : N ^ z2.natAbs = M ^ z1.natAbs := by exact_mod_cast hpow
  have hc2 : Nat.Coprime (N ^ z2.natAbs) (N ^ z2.natAbs) := by
    conv_rhs => rw [hpow']
    exact (hcop.symm.pow _ _)
  rw [Nat.coprime_self] at hc2
  rcases pow_eq_one_iff.1 hc2 with h | h
  · rw [h] at hq1; norm_num at hq1
  · exact hz2' (Int.natAbs_eq_zero.1 h)

theorem tw_rigid (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (t t' : ℝ)
    (H : ∀ᶠ v in cofinite, ∀ j : ℕ, 0 < j → cuspFormDatum f v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I * j) =
      cuspFormDatum f v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t' : ℂ) * I * j)) : t = t' := by
  have hn : (0 : ℝ) < f.n := by exact_mod_cast f.pos
  suffices h : (t - t') * f.n / (2 * Real.pi) = 0 by
    have : (t - t') * f.n = 0 := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp at h; linarith [h]
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  refine log_rigid (k := k) _ ?_
  filter_upwards [H, hf] with v hv hsp
  obtain ⟨a, ha⟩ := hsp
  have hs : sat f.φ v = a := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha
  have h0 : (0 : ℂ) ∉ a := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha
  have hcard : a.card = f.n := ha.1
  have hq1 : (1 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.e_orth.q_one v
  have hq0 : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by
    have : (RamanujanSelberg.q v : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  set c : ℂ := ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) with hcdef
  set c' : ℂ := ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t' : ℂ) * I) with hc'def
  have hpow : ∀ (s : ℝ) (j : ℕ), ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I * j) = (((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I)) ^ j :=
    fun s j => by rw [show (s : ℂ) * I * j = j * ((s : ℂ) * I) by ring, Complex.cpow_nat_mul]
  have hc0 : ∀ s : ℝ, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I) ≠ 0 := fun s => by
    rw [Complex.cpow_def_of_ne_zero hq0]; exact Complex.exp_ne_zero _
  have hmap : ∀ (s : ℝ) (j : ℕ), ps (a.map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I))) j =
      ps a j * (((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I)) ^ j := fun s j => by
    unfold ps; rw [Multiset.map_map]
    simp only [Function.comp_def, mul_pow]
    exact Multiset.sum_map_mul_right
  have nz : ∀ s : ℝ, (0 : ℂ) ∉ a.map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I)) := fun s h => by
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h
    rcases mul_eq_zero.1 hz0 with h1 | h1
    · exact h0 (h1 ▸ hz)
    · exact hc0 s h1
  have heq : a.map (· * c) = a.map (· * c') := by
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (nz t) (nz t') fun j hj => ?_
    have := hv j hj
    unfold ArtinGalois.Pair.cuspFormDatum at this
    rw [hs, hpow, hpow] at this
    rw [hmap, hmap]; exact this
  have hprod := congrArg Multiset.prod heq
  rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const', Multiset.map_const',
    Multiset.prod_replicate, Multiset.prod_replicate, hcard, Multiset.map_id'] at hprod
  have hpa : a.prod ≠ 0 := Multiset.prod_ne_zero h0
  have hcn : c ^ f.n = c' ^ f.n := mul_left_cancel₀ hpa hprod
  rw [hcdef, hc'def, Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at hcn
  obtain ⟨z, hz⟩ := hcn
  refine ⟨z, ?_⟩
  have hlog : Complex.log ((RamanujanSelberg.q v : ℝ) : ℂ) = (Real.log (RamanujanSelberg.q v) : ℂ) := (Complex.ofReal_log (by linarith)).symm
  rw [hlog] at hz
  have him := congrArg Complex.im hz
  simp at him
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  linarith [him]

end ArtinGaloisProofs.SpectralLiftPlaceIndependence
