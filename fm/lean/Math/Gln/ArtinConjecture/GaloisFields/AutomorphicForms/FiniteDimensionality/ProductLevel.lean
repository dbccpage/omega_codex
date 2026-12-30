import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteDimensionality.FiniteIndexLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolutionOpenLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassExistence
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Classical Matrix Topology
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ArtinGaloisProofs.x2fin
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem norm_p (w : Pl E) {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    (SymplecticTransfer.qv w)⁻¹ ^ Module.finrank ℚ E ≤ ‖(p : Fv E w)‖ := by
  have p0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h1 := NumberField.HeightOneSpectrum.embedding_mul_absNorm E w p0
  have hN : Ideal.absNorm (Ideal.span {(p : 𝓞 E)}) = p ^ Module.finrank ℚ E := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have h2 : Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 E)})) ≤ p ^ Module.finrank ℚ E := by
    refine Nat.le_of_dvd (pow_pos hp.pos _) ?_
    rw [← hN]
    refine map_dvd _ ?_
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization (I := Ideal.span {(p : 𝓞 E)}) (by simpa using hp.ne_zero)]
    exact finprod_mem_dvd _ (Ideal.hasFiniteMulSupport (by simpa using hp.ne_zero))
  have h3 : p ≤ Ideal.absNorm w.asIdeal := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hw)
    rw [hN] at this
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 this
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [hi] at h1 ⊢
    exact Nat.le_self_pow (by rintro rfl; simp at h1) p
  have e : NumberField.FinitePlace.embedding w (algebraMap (𝓞 E) E (p : 𝓞 E)) = (p : Fv E w) := by simp
  rw [e] at h1
  have h4 : ((Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 E)})) : ℕ) : ℝ) ≤ SymplecticTransfer.qv w ^ Module.finrank ℚ E := by
    unfold SymplecticTransfer.qv
    exact_mod_cast h2.trans (Nat.pow_le_pow_left h3 _)
  have q0 : 0 < SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast hp.pos.trans_le h3
  rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos q0 _), ← h1]
  exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

theorem exists_place_above_two : ∃ w : Pl E, ((2 : ℕ) : 𝓞 E) ∈ w.asIdeal := by
  have hN : Ideal.absNorm (Ideal.span {((2 : ℕ) : 𝓞 E)}) = 2 ^ Module.finrank ℚ E := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have : Ideal.span {((2 : ℕ) : 𝓞 E)} ≠ ⊤ := fun h => by
    rw [h, Ideal.absNorm_top] at hN
    exact absurd hN (Nat.one_lt_pow Module.finrank_pos.ne' Nat.one_lt_two).ne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ this
  have hm := hle (Ideal.mem_span_singleton_self _)
  exact ⟨⟨M, hM.isPrime, fun h => by rw [h] at hm; exact two_ne_zero (by simpa using hm)⟩, hm⟩

theorem exists_neat_product_level_le (m : ℕ) (J : ∀ w : Pl E, Subgroup (GL (Fin m) (Fv E w))) (hJ : IsLev J) :
    ∃ J' : ∀ w : Pl E, Subgroup (GL (Fin m) (Fv E w)), IsLev J' ∧ prodGL J' ≤ prodGL J ∧
      ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ E m) (prodGL J') ∧ IntegralDuality.IsGeneralLinearLevel (prodGL J') := by
  obtain ⟨w0, hw0⟩ := exists_place_above_two (E := E)
  let M : ℕ := 2 * Module.finrank ℚ E
  let J' : ∀ w : Pl E, Subgroup (GL (Fin m) (Fv E w)) := fun w => if w = w0 then J w ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m M else J w
  have hle : ∀ w, J' w ≤ J w := fun w => by
    show (if w = w0 then _ else _) ≤ _
    split_ifs
    · exact inf_le_left
    · exact le_rfl
  have hLev : IsLev J' := by
    refine ⟨fun w => ⟨?_, (hle w).trans (hJ.1 w).2⟩, ((Set.finite_singleton w0).union hJ.2).subset fun w hw => ?_⟩
    · simp only [J']
      split_ifs
      · exact (hJ.1 w).1.inter ((UnitaryTraceFormula.os0 E w m).2.2.2.2.2.1 _).1
      · exact (hJ.1 w).1
    · by_cases h : w = w0
      · exact Or.inl h
      · right
        show J w ≠ _
        intro e
        exact hw (by show (if w = w0 then _ else _) = _; rw [if_neg h, e])
  refine ⟨J', hLev, fun g hg => ?_, ?_, fun g hg => ?_, J', hLev, le_rfl⟩
  · exact Subgroup.mem_iInf.2 fun w => hle w (Subgroup.mem_iInf.1 hg w)
  · intro g γ h hf
    have h1 : localComponentGL w0 (g⁻¹ * rationalToAdelicGL₅ E m γ * g) ∈ J' w0 := Subgroup.mem_iInf.1 h w0
    have h1' : localComponentGL w0 (g⁻¹ * rationalToAdelicGL₅ E m γ * g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w0 m M := by
      simp only [J', if_pos] at h1
      exact h1.2
    have h2 := ((((UnitaryTraceFormula.os0 E w0 m).2.2.2.2.2.1 _).2.2.1 _).1 h1').2
    have q1 : 1 ≤ SymplecticTransfer.qv w0 := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w0).le
    have h3 := IntegralDuality.congruenceTorsionFree_holds₂ E (Fin m) w0 2 _ Nat.prime_two hw0 (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
      rw [norm_pow]
      show _ ^ (2 * Module.finrank ℚ E) ≤ _
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (norm_p w0 Nat.prime_two hw0) 2)))
      ((localComponentGL w0).isOfFinOrder (by
        have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicGL₅ E m).isOfFinOrder hf)
        simpa using this))
    have h4 : localComponentGL w0 (rationalToAdelicGL₅ E m γ) = 1 := by
      rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
      exact mul_eq_right.1 h3.symm
    refine Units.ext (Matrix.ext fun i j => (algebraMap E (Fv E w0)).injective ?_)
    have := congrArg (fun x : GL (Fin m) (Fv E w0) => x.val i j) h4
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp [Matrix.one_apply]
  · exact Subgroup.mem_iInf.2 fun w => (hLev.1 w).2 (Subgroup.mem_iInf.1 hg w)

theorem finitelySpanned_cohomology_productLevel {l : ArtinGalois.RCt.WeightWithModels E (n + 1)} [LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [LG (AutomorphicCohomology.GfN E n)] (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) {T : Type}
    [CommRing T] [Algebra ℂ T] {L : Level ℂ (GLa E (n + 1))} (a : L.Act T) (hχ : L.χ = 1) (S : Finset (Pl E))
    (hS : ArtinGalois.RCt.IsLevelOutsideGL L S) {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E (n + 1) →* Matrix δ δ ℂ) (k : ℕ) :
    Spn T (AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep W) (rationalToAdelicGL₅ E (n + 1)) k) := by
  obtain ⟨J1, h1, hK, -⟩ := hS.prod
  obtain ⟨J', h', hle, hnt, hLG⟩ := exists_neat_product_level_le (n + 1) J1 h1
  have := u.d.hS.lgF
  have hc : IsCompact (L.K : Set (GLa E (n + 1))) := hK ▸ ArtinGaloisProofs.cohn.J0_compact u.d.hS (J := J1) h1
  have ho : IsOpen (prodGL J' : Set (GLa E (n + 1))) := ArtinGaloisProofs.cohn.J0_open u.d.hS (J := J') h'
  have : CompactSpace L.K := isCompact_iff_compactSpace.1 hc
  have : Finite (L.K ⧸ (Level.triv ℂ (prodGL J')).K.subgroupOf L.K) :=
    Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (L.K ⧸ (Level.triv ℂ (prodGL J')).K.subgroupOf L.K)
  have g0 := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.geoGL' E (n + 1) _ n.succ_pos hLG hnt
  refine finitelySpanned_of_smaller_level L (Level.triv ℂ (prodGL J')) a (AutomorphicCohomology.matRep W) (rationalToAdelicGL₅ E (n + 1)) hχ rfl (hK ▸ hle) k ?_
  exact ((IntegralDuality.finTop_holds ℂ _ _ _ _ _ _ (Level.triv ℂ (prodGL J')).scalarHeckeAction (AutomorphicCohomology.matRep W) _ _ _ g0 rfl k).2.2
    (IntegralDuality.cohV.2 ℂ) inferInstance inferInstance).1

end ArtinGaloisProofs.x2fin
