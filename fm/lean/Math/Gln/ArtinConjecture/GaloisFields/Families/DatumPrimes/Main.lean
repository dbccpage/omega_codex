import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.NormCongruence
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.AllLayers
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Kf LieOverSamePlace TotReal Ground)
open ArtinGalois.Fam (Base Datum Lies PlaceLiesAbove DatumOf)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat

lemma transport {d1 : I1} {d2 : I2 d1} (B : Base) {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} (hE : B.E = d2.E) (hj : B.jp = d3.j) (F' : Fld) (v : RamanujanSelberg.Pl F') (vv : RamanujanSelberg.Pl d7.kk) :
    (∃ w : RamanujanSelberg.Pl (B.E ⊔ F' : Fld), PlaceLiesAbove w v ∧ (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ ArtinGalois.Fam.Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧
      PlaceLiesAbove w vv) →
    ∃ w : RamanujanSelberg.Pl (d2.E ⊔ F' : Fld), PlaceLiesAbove w v ∧ (∃ e : RamanujanSelberg.Pl d2.E, PlaceLiesAbove w e ∧ ArtinGalois.Fam.Ind (d3.j.comp (algebraMap d2.E Qb)) e) ∧
      PlaceLiesAbove w vv := by
  obtain ⟨b, p, hp, h7, κ, hκ, iC, jp, E, dE, spl⟩ := B
  dsimp only at hE hj ⊢
  subst hE
  rintro ⟨w, h1, ⟨e, he1, he2⟩, h3⟩
  exact ⟨w, h1, ⟨e, he1, hj ▸ he2⟩, h3⟩

set_option maxHeartbeats 800000 in
theorem main (hFld : ArtinGalois.Fam.F0K_dat.FieldDisjointnessProperties) (hOut : ArtinGalois.Fam.F0K_dat.ExistsPlaceAbovePOutside) (hTors : ArtinGalois.Fam.F0K_dat.CongruenceSubgroupTorsionFree₂)
    (hNorm : ArtinGalois.Fam.F0K_dat.PlaceNormIsPower) (B : Base) (d1 : I1) (d2 : I2 d1) (d3 : I3 B.p d1 d2) (d4 : I4 d3)
    (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (d11 : ReflectionTowerDatum d10)
    (hcl : d11.Claims) (hE : B.E = d2.E) (hj : B.jp = d3.j) (F' : Fld) (hG : Ground d9.F d10.Ω F') :
    ∃ D : Datum B, D.F = F' ∧ DatumOf d11 D := by
  set p := B.p with hpdef
  have hF9 := finiteDimensional_F d9
  have hFfd : FiniteDimensional ℚ F' := fd_ground hG
  let nF : NumberField F' := { to_charZero := inferInstance, to_finiteDimensional := hFfd }
  have hle : d9.F ≤ F' := ArtinGaloisProofs.F0_join.ground_le hG
  have hΩ : F' ≤ d10.Ω := ArtinGaloisProofs.F0_join.le_of_ground d10.hΩ.1 hG
  have htr : TotReal F' := fun c hc x hx => d10.hΩ.2.2.1 c hc x (hΩ hx)
  obtain ⟨hEF, hkk, hstab⟩ := hFld p d1 d2 d3 d4 d5 d6 d7 d8 d9 F' htr hle
  have hKfd := fd_Kf d7 F'
  let nK : NumberField (Kf d7 F') := { to_charZero := inferInstance, to_finiteDimensional := hKfd }
  have hkkfd := finiteDimensional_kk d7
  let nkk : NumberField d7.kk := { to_charZero := inferInstance, to_finiteDimensional := hkkfd }
  have hEFfd : FiniteDimensional ℚ (B.E ⊔ F' : Fld) := inferInstance
  let nEF : NumberField (B.E ⊔ F' : Fld) := { to_charZero := inferInstance, to_finiteDimensional := hEFfd }
  let vv : RamanujanSelberg.Pl d7.kk := placeOf d7.kk d7.fv d7.hfv.1.1
  have hvvL : Lies d7.fv vv := ⟨d7.hfv.1.1, rfl⟩
  obtain ⟨v', hpv', hnot⟩ := hOut p d1 d2 d3 d4 d5 d6 d7 F' hFfd hkk vv hvvL
  have hv'max : v'.asIdeal.IsMaximal := v'.isMaximal
  obtain ⟨P', hP'max, hP'⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v'.asIdeal (by
    intro x hx
    have h0 : algebraMap (𝓞 F') Zb x = 0 := hx
    have : x = 0 := by
      apply NumberField.RingOfIntegers.ext
      have := congrArg (fun y : Zb => (y : Qb)) h0
      rw [CharactersWithLocalConditions.coe_alg] at this
      exact Subtype.ext (by simpa using this)
    rw [this]; exact zero_mem _)
  let w : RamanujanSelberg.Pl (Kf d7 F') := placeOf (Kf d7 F') P' hP'max
  have hOv : PlaceLiesAbove w v' := ⟨P', hP'max, rfl, hP'⟩
  have hvp0 : Valued.v ((p : ℕ) : w.adicCompletion (Kf d7 F')) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_natCast (algebraMap (Kf d7 F') (w.adicCompletion (Kf d7 F')))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hvp1 : Valued.v ((p : ℕ) : w.adicCompletion (Kf d7 F')) ≤ 1 :=
    (mem_adicCompletionIntegers (𝓞 (Kf d7 F')) (Kf d7 F') w).1 (natCast_mem _ p)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, WithZero.exp z = Valued.v ((p : ℕ) : w.adicCompletion (Kf d7 F')) :=
    ⟨_, WithZero.exp_log hvp0⟩
  have hz0 : z ≤ 0 := by
    rw [← WithZero.exp_le_exp, hz, WithZero.exp_zero]; exact hvp1
  have hN : WithZero.exp (-(((-2 * z).toNat : ℕ) : ℤ)) ≤ Valued.v ((p : ℕ) : w.adicCompletion (Kf d7 F')) ^ 2 := by
    rw [← hz, pow_two, ← WithZero.exp_add]
    exact WithZero.exp_le_exp.2 (by omega)
  set N := (-2 * z).toNat with hNdef
  have hfin := finite_over F' p (Fact.out : p.Prime).ne_zero
  obtain ⟨r, rep, gi, hgi, hform, hinj, hUF⟩ := exists_primes d9.F F' hle d11.gs d11.q
    (fun g hg n => (d11.frob g hg n).1) d11.dist
  have hmax : ∀ i n, (rep i n).IsMaximal := fun i n => by
    obtain ⟨m, -, σ, -, e⟩ := hform i n
    have := (d11.frob _ (hgi i) m).1
    rw [e]; exact smul_max _ _
  have hoff : ∀ i n, (p : Zb) ∉ rep i n := fun i n => by
    obtain ⟨m, -, σ, -, e⟩ := hform i n
    rw [e]; exact natCast_not_mem_smul _ _ _ (d11.frob _ (hgi i) m).2.1
  let q : Fin r → ℕ → RamanujanSelberg.Pl F' := fun i n => placeOf F' (rep i n) (hmax i n)
  have hnorm : ∀ i n, (Ideal.absNorm (q i n).asIdeal : ZMod (p ^ n)) = 1 := fun i n => by
    obtain ⟨m, hm, σ, hσ, e⟩ := hform i n
    apply hNorm d9.F F' hle (rep i n) (hmax i n)
    rw [e, residueNorm_smul hσ]; exact zmod_one_of_le hm (hcl _ (hgi i) m).2.1
  have htr' : IsTotallyReal F' := ArtinGaloisProofs.b1_b21.totReal_iff' F' htr
  let D : Datum B := {
    F := F'
    K := Kf d7 F'
    nF := nF
    nK := nK
    trF := htr'
    hEK := hE ▸ E_le_Kf d7 F'
    hFK := F_le_Kf d7 F'
    hEF := hE ▸ hEF
    kk := d7.kk
    hkk := hE ▸ hkk
    vv := vv
    hvv := by
      show ((p : ℕ) : 𝓞 d7.kk) ∈ d7.fv.under (𝓞 d7.kk)
      rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact d7.hfv.1.2
    usesPlaceSet := true
    S0 := hfin.toFinset
    hS0 := fun v hv => hfin.mem_toFinset.2 hv
    nn := v'.asIdeal ^ N
    hnn := by
      rw [← Ideal.zero_eq_bot]; exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v'.ne_bot)
    r := r
    q := q
    hq := by
      intro x y e
      obtain ⟨h1, h2⟩ := hinj x.1 x.2 y.1 y.2 (congrArg (fun v : RamanujanSelberg.Pl F' => v.asIdeal) e)
      exact Prod.ext h1 h2
    qS := by
      intro i n hmem
      have := hfin.mem_toFinset.1 hmem
      simp only [Set.mem_ofPred_eq] at this
      change ((p : ℕ) : 𝓞 F') ∈ (rep i n).under (𝓞 F') at this
      rw [Ideal.under, Ideal.mem_comap, map_natCast] at this
      exact hoff i n this
    qt := fun i n => placeOf (B.E ⊔ F') (rep i n) (hmax i n)
    hqt := fun i n => ⟨rep i n, hmax i n, rfl, rfl⟩
    q_splitsCompletely := by
      intro i n P hP hPu
      obtain ⟨m, -, σ, hσ, e⟩ := hform i n
      have := (d11.frob _ (hgi i) m).1
      exact spl_of hle (Kf_le d9 F') hstab (d11.q (gi i) m) (hcl _ (hgi i) m).1 σ hσ P hP
        (hPu.trans (congrArg (Ideal.under (𝓞 F')) e))
    qnorm := hnorm
    unif := fun i n => Classical.choose (exists_unif F' (q i n))
    hunif := fun i n => Classical.choose_spec (exists_unif F' (q i n))
    lg := fun i n => Classical.choose (exists_surjective_log_residueField_units F' (q i n) _ (hnorm i n))
    hlg := fun i n => Classical.choose_spec (exists_surjective_log_residueField_units F' (q i n) _ (hnorm i n)) }
  refine ⟨D, rfl, ?_⟩
  refine ⟨hG, rfl, rfl, hvvL, rfl, fun v => hfin.mem_toFinset, ?_, ?_, gi, hgi, ?_⟩
  · intro v hv
    have hle' : v'.asIdeal ≤ v.asIdeal := Ideal.IsPrime.le_of_pow_le hv
    have : v' = v := place_ext (hv'max.eq_of_le v.isPrime.ne_top hle')
    subst this
    refine ⟨hfin.mem_toFinset.2 hpv', ?_⟩
    unfold ArtinGalois.Fam.Datum.P
    rw [if_pos rfl]
    exact fun h => hnot (transport B hE hj F' v' vv h)
  · refine ⟨w, ⟨v', ⟨hfin.mem_toFinset.2 hpv', ?_⟩, hOv⟩, hTors B D w v' N hOv hpv' hN rfl⟩
    unfold ArtinGalois.Fam.Datum.P
    rw [if_pos rfl]
    exact fun h => hnot (transport B hE hj F' v' vv h)
  · refine hUF.mono fun n hn => ⟨fun i P hP => hn.1 i P hP.1 hP.2, fun g' hg' σ hσ => ?_⟩
    obtain ⟨i, hi, he⟩ := hn.2 g' hg' σ hσ
    have := (d11.frob g' hg' n).1
    exact ⟨i, hi, smul_max _ _, he⟩

end ArtinGaloisProofs.F0K_dat
