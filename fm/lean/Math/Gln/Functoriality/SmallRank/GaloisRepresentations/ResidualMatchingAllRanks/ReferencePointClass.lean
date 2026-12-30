import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Polarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.PolarisationOverFiniteField
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ProjectivelyRationalMatrices

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.ReferencePointClass
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem dwork_goursat_class {N n u p l f : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (hP : IsDworkParameterAnyRank N n u) (hf : 0 < f) (hnp : n < p)
    (GR : BigMonodromyGoursatFq Fp Fl (p ^ f)) (Y : GL (Fin n) (kl p)) (hrat : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val)))
    (hsl : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)) :
    ∀ (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)),
      (∀ h, Ap.ρ h = Y⁻¹ * Fp.rhob (Θ.g h) * Y) → (∀ h, Al.ρ h = 1⁻¹ * Fl.rhob (Θ.g h) * 1) → GoursatRationalStructure (p ^ f) Ap Al := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := hP.np.pos
  have n2 : 2 ≤ n := hP.np.one_lt
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ pp.pos
  have hdv : ¬ p ∣ n := fun h => by have := Nat.le_of_dvd n0 h; omega
  intro Ap Al hAp hAl
  have rat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Ap.ρ h) := by
    intro h hh
    obtain ⟨μ, hμ⟩ := hrat _ (Θ.in0 h hh)
    refine ⟨μ, ?_⟩
    rw [hAp h]
    simpa [Units.val_mul, Matrix.coe_units_inv] using hμ
  have big : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 →
      ∃ k, S.σ k = 1 ∧ C.inn (Ap.ρ k).val = C.inn A.val := by
    intro A hA hd
    obtain ⟨g, hg, hi⟩ := hsl A hA hd
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_⟩
    have h1 : C.inn (Fp.rhob (Θ.g k)).val = C.inn (Y * A * Y⁻¹).val := by
      simpa [Units.val_mul, Matrix.coe_units_inv] using hi
    have h2 := D.innerAut_conj_congr Y _ _ h1
    rw [hAp k, h2]
    congr 2
    group
  have one : (1 : G) ∈ Gal L := (Gal L).one_mem
  refine ⟨rat, ?_, ?_, ?_⟩
  · intro h hout
    have key := C.projective_normaliser_SL p (kl p) n f (Ap.J h) hf n2 hdv ?_
    · simpa [IsProjRational] using key
    intro A hA hd
    let B : GL (Fin n) (kl p) := ⟨(A⁻¹).valᵀ, A.valᵀ, by
      rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
    have hBf : C.Fix (p ^ f) B.val := fun i j => fix_inv A hA j i
    have hBd : B.val.det = 1 := by
      have h1 : (A⁻¹).val.det * A.val.det = 1 := by
        rw [← Matrix.det_mul]; simp
      show ((A⁻¹).valᵀ).det = 1
      rw [Matrix.det_transpose]
      rwa [hd, mul_one] at h1
    obtain ⟨k, hk, hi⟩ := big B hBf hBd
    obtain ⟨c', hc⟩ := ((C.scale₃ n (kl p) (Ap.ρ k) B 1 1 n0).1 hi)
    have hinv : ((Ap.ρ k)⁻¹).val = ((c'⁻¹ : (kl p)ˣ) : kl p) • A.valᵀ := by
      apply D.inv_val_of
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have : B.val * A.valᵀ = 1 := B.val_inv ▸ rfl
      rw [this]; simp
    have hkin : S.σ k ∈ Gal L := hk ▸ one
    have hcin : S.σ (h * k * h⁻¹) ∈ Gal L := by
      simp [map_mul, map_inv, hk, one]
    obtain ⟨μ, hμ⟩ := rat _ hcin
    rw [Ap.pol h k hout hkin, hinv, Matrix.transpose_smul, Matrix.transpose_transpose] at hμ
    refine ⟨μ * Ap.lam k * c'⁻¹, ?_⟩
    convert hμ using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_mul, mul_assoc]
  · rintro M ⟨μ, hμ, e, ep, en⟩
    have hdet0 : ((μ : kl p) • M.val).det ≠ 0 := by
      rw [Matrix.det_smul]
      have : M.val.det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        exact this.ne_zero
      exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) this
    have e0 : e ≠ 0 := fun h0 => hdet0 (by rw [← en, h0, zero_pow n0.ne'])
    let eu : (kl p)ˣ := Units.mk0 e e0
    obtain ⟨A, hAv⟩ := D.gl_smul (eu⁻¹ * μ) M
    have hAe : A.val = ((eu⁻¹ : (kl p)ˣ) : kl p) • ((μ : kl p) • M.val) := by
      rw [hAv, smul_smul]; simp
    have hAf : C.Fix (p ^ f) A.val := by
      rw [hAe]
      exact Fr.fix_smul hμ (by simp [eu, ep])
    have hAd : A.val.det = 1 := by
      rw [hAe, Matrix.det_smul, ← en, Fintype.card_fin]
      simp [eu, e0]
    obtain ⟨k, hk, hi⟩ := big A hAf hAd
    refine ⟨k, hk, ?_⟩
    rw [Ap.adi k (hk ▸ one), hi]
    exact D.innerAut_units_smul A M _ hAv
  · intro k₁ k₂ h₁ h₂
    obtain ⟨g, hg, e₁, e₂⟩ := GR.goursat_joint_surjective _ _ (Θ.geo k₁ h₁) (Θ.geo k₂ h₂)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_, ?_⟩
    · apply DFunLike.coe_injective
      rw [Ap.adi k (hk ▸ one), Ap.adi k₁ (h₁ ▸ one), hAp, hAp]
      exact D.innerAut_conj_congr Y _ _ e₁
    · apply DFunLike.coe_injective
      rw [Al.adi k (hk ▸ one), Al.adi k₂ (h₂ ▸ one), hAl, hAl]
      exact D.innerAut_conj_congr 1 _ _ e₂


open DworkFamily.R.I in
theorem reference_point_class_of_rational {N n p f : ℕ} [Fact p.Prime] {L : Fld} {S : Sg (kp L)} {c : Qb} {R : Qb → Qb → Rep n (Ol p)}
    {om : G →* (kl p)ˣ} (A B : PolarisedRepWithAdjoint S L n (kl p)) {ρb : Rep n (kl p)} (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (s : G)
    (hN : 0 < N) (hc : c ≠ 0) (hf : 0 < f) (hn : Odd n) (hp : p ≠ 2) (cm : CM (kp L) L) (tf : IsTransportedFamily A N c R om)
    (tg : IsTargetRep B ρb om) (hJA : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (A.J h))
    (hJB : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (B.J h)) (hs : EllipticTateModule.IsComplexConjugation₄ s) (hn0 : 0 < n) (hdv : n ∣ p ^ f - 1) (hrat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (A.ρ h))
    (cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (A.J h) = cv p f (A.ρ k) * cv p f (B.J h)) :
    ConjugateByGeometricDetClass f A B p0 {s} := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  by_cases hex : ∃ g0, MemPlaceDecompositionGroup p0 g0 ∧ S.σ g0 = s
  swap
  · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f), ⟨1, map_one _, by rw [rho_one, detClass_one hn0 hdv]⟩, fun g hg hσ => (hex ⟨g, hg, hσ⟩).elim⟩
  obtain ⟨g0, hg0, hσ0⟩ := hex
  obtain ⟨φ, hφ⟩ := id hs
  have hconj : GreenbergWilesCohomology.Conj s := ⟨φ, fun x => by rw [hφ]; rfl⟩
  have hout : S.σ g0 ∉ Gal L := hσ0 ▸ cm.cx s hconj
  have hs2 : s * s = 1 := AlgEquiv.ext fun z => φ.injective (by
    show φ (s (s z)) = φ z
    rw [hφ, hφ, star_star])
  have hσ2 : S.σ (g0 * g0) = 1 := by rw [map_mul, hσ0, hs2]
  have h2 : (2 : kl p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : kl p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (kl p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  have sA := sym_J A hout (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul hg0 hg0) hσ2) h2 hn
  have sB := sym_J B hout (targetRep_adjoint_eq_one tg hσ2) h2 hn
  obtain ⟨μA, hFA⟩ := hJA g0 hout
  obtain ⟨μB, hFB⟩ := hJB g0 hout
  have dA := unit_det (A.J g0)
  have dB := unit_det (B.J g0)
  have dsm : ∀ (μ : (kl p)ˣ) (J : Mat n (kl p)), IsUnit J.det → ((μ : kl p) • J).det ≠ 0 := by
    intro μ J hJ
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) hJ.ne_zero
  obtain ⟨Y, ν, hY, hdet, hν, hνq, hYJ⟩ := C.sym p (kl p) n f ((μB : kl p) • (B.J g0).val) ((μA : kl p) • (A.J g0).val)
    hp hf hn hFB hFA (by rw [Matrix.transpose_smul, sB])
    (by rw [Matrix.transpose_smul, sA]) (dsm _ _ dB) (dsm _ _ dA)
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hdet
  have cls : ∃ k, S.σ k = 1 ∧ cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) = cv p f (A.ρ k) := by
    obtain ⟨k, hk, hck⟩ := cJ g0 hout
    set m := (p ^ f - 1) / n
    have cZ : cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) = Y.det ^ m :=
      cv_eq_det_pow_of_fix hn0 hdv (M := Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) hY
    have cA := detClass_eq_det_pow hn0 hdv hFA
    have cB := detClass_eq_det_pow hn0 hdv hFB
    have ed := congrArg Matrix.det hYJ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_smul ((μA : kl p) • (A.J g0).val) ν, Fintype.card_fin] at ed
    have hνn : (ν ^ n) ^ m = 1 := by
      rw [← pow_mul, Nat.mul_div_cancel' hdv]; exact pow_q1 hν hνq (Fact.out : p.Prime).pos
    have hB0 : cv p f (B.J g0) ≠ 0 := by rw [cB]; exact pow_ne_zero _ (det_smul_ne μB)
    have e1 : cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) ^ 2 * cv p f (B.J g0) =
        cv p f (A.J g0) := by
      rw [cZ, cA, cB]
      calc (Y.det ^ m) ^ 2 * (((μB : kl p) • (B.J g0).val).det) ^ m
          = (Y.det * ((μB : kl p) • (B.J g0).val).det * Y.det) ^ m := by ring
        _ = _ := by rw [ed, mul_pow, hνn, one_mul]
    rw [hck] at e1
    have sq := mul_right_cancel₀ hB0 e1
    obtain ⟨r, hr⟩ := hn
    have hpn := cv_pow_eq_one hn0 hdv (M := Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) (μ := 1) (by simpa using hY)
    refine ⟨k ^ (r + 1), by rw [map_pow, hk, one_pow], ?_⟩
    rw [cv_rho_pow hn0 hdv A hrat hk, ← sq, ← pow_mul]
    have e2 : 2 * (r + 1) = n + 1 := by omega
    rw [e2, pow_succ, hpn, one_mul]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet, hY, cls, fun g hg hσ => ?_⟩
  have hσ' : S.σ (g0⁻¹ * g) = 1 := by rw [map_mul, map_inv, hσ0, hσ, inv_mul_cancel]
  rw [ad_eq A (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul (st_inv hg0) hg) hσ'), ad_eq B (targetRep_adjoint_eq_one tg hσ'),
    A.adjoint_eq_outer g0 hout, B.adjoint_eq_outer g0 hout]
  have eZ : (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet).val = Y := rfl
  rw [eZ]
  funext M
  simp only [Function.comp]
  rw [innerAut_outerAut Y _ hYu M]
  have hu : IsUnit (Y * (B.J g0).val * Yᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hYu.mul dB).mul hYu
  have e1 : C.out (Y * (B.J g0).val * Yᵀ) = C.out (A.J g0).val := by
    rw [← out_smul _ hu μB.ne_zero]
    have : (μB : kl p) • (Y * (B.J g0).val * Yᵀ) = ν • (μA : kl p) • (A.J g0).val := by
      rw [← hYJ]; simp
    rw [this, smul_smul, out_smul _ dA (mul_ne_zero hν μA.ne_zero)]
  rw [e1]
theorem transported_family_commutant_scalar {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) {q : ℕ} (auxiliary_condition : BigMonodromyGoursatFq Fp Fl q) (Y0 : GL (Fin n) (kl p))
    (Ap0 : PolarisedRepWithAdjoint S L n (kl p)) (hAp0 : ∀ h, Ap0.ρ h = Y0⁻¹ * Fp.rhob (Θ.g h) * Y0) :
    ∀ M : Mat n (kl p), (∀ g, S.σ g ∈ Gal L → M * (Ap0.ρ g).val = (Ap0.ρ g).val * M) →
      ∃ a : kl p, M = a • 1 := by
  intro M hM
  have hYi : Y0⁻¹.val * Y0.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hYi' : Y0.val * Y0⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨a, ha⟩ := auxiliary_condition.irreducible_mod_p (Y0.val * M * Y0⁻¹.val) fun g hg => by
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    have e := hM k (by rw [hk]; exact (Gal L).one_mem)
    rw [hAp0 k] at e
    simp only [Units.val_mul] at e
    calc Y0.val * M * Y0⁻¹.val * (Fp.rhob (Θ.g k)).val
        = Y0.val * (M * (Y0⁻¹.val * (Fp.rhob (Θ.g k)).val * Y0.val)) * Y0⁻¹.val := by
          simp only [Matrix.mul_assoc, hYi', Matrix.mul_one]
      _ = Y0.val * ((Y0⁻¹.val * (Fp.rhob (Θ.g k)).val * Y0.val) * M) * Y0⁻¹.val := by rw [e]
      _ = (Fp.rhob (Θ.g k)).val * (Y0.val * M * Y0⁻¹.val) := by
          simp only [← Matrix.mul_assoc, hYi', Matrix.one_mul]
  refine ⟨a, ?_⟩
  calc M = Y0⁻¹.val * (Y0.val * M * Y0⁻¹.val) * Y0.val := by
        simp only [← Matrix.mul_assoc, hYi, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hYi, Matrix.mul_one]
    _ = a • 1 := by rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hYi]
end DworkFamily.ResidualMatchingAllRanks.ReferencePointClass
