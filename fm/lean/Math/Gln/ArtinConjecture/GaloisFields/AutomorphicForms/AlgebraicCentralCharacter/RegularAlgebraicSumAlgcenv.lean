import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SystemsAreIsobaric
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology (TS principalLevel₂ IsSph ActsAsSphericalHeckeOperator heckeEigensystemOfHom)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SystemAlgebraicCentralCharacter
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.l1a
variable {B : Base} (D : Datum B)

theorem wit (hP : ArtinGalois.RCt.ParDAll) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.RCt.IsWt wt σ)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ) (hLev : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hcard : ∀ w ∉ S, (A w).card = D.N)
    (hGE : ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) :
    ∃ Bi : AutomorphicTensorProduct.Isob D.K, (∀ π ∈ Bi, (π.f.twAbs (((D.N : ℂ) - π.rk) / 2)).IsRegularAlgebraic) ∧
      ∀ w ∉ S, AutomorphicTensorProduct.SphI Bi w ∧ AutomorphicTensorProduct.satI Bi w = A w := by
  obtain ⟨⟨hmem, -⟩, hSf, hKO, hoc, -⟩ := hLev
  let S0 : Finset (RamanujanSelberg.Pl D.K) := hSf.toFinset
  have hS0 : ∀ v, v ∉ S0 ↔ v ∉ S := fun v => by simp [S0]
  have hJ : ∀ v ∉ S0, Uw v = SymplecticTransfer.IntegralGLSubgroup v (Fin D.N) := fun v hv => (hKO v ((hS0 v).1 hv)).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  have hU : ∀ g, g ∈ U ↔ g ∈ prodGL Uw := fun g => by
    rw [hmem, mem_prod]
    refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨h, hh, e⟩
    rwa [show localComponentGL w g = h from Units.ext e.symm]
  have hU' : U = prodGL Uw := SetLike.ext hU
  obtain ⟨m, hm, hle, hfin⟩ := exists_principal_sublevel Uw S0 hJ (fun w => (hoc w).1) (fun w => (hoc w).2)
  obtain ⟨a, ha⟩ := act_ex (N := D.N) m S0 hm
  obtain ⟨δ, _, _, W, e, hW, he⟩ := alg_of σ hσ
  let c : {v : RamanujanSelberg.Pl D.K // v ∉ S0} × Fin D.N → ℂ := fun p => ev D p.1.1 (p.2.val + 1) (A p.1.1)
  let θ : TS S0 D.N →ₐ[ℂ] ℂ := MvPolynomial.aeval c
  by_cases hI : ArtinGalois.RCt.IsIsobaricSystem D.N 1 S0 (heckeEigensystemOfHom θ)
  · obtain ⟨Bi, -, hrk, hra, hB⟩ := hI
    refine ⟨Bi, hra, fun w hw => ?_⟩
    obtain ⟨hs, hev⟩ := hB w ((hS0 w).2 hw)
    refine ⟨hs, eq_esymm ((card_satake_eq_rank Bi hs).trans hrk) (hcard w hw) fun k hk => ?_⟩
    have h1 := hev k hk
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    rw [ev_eq, AutomorphicCohomology.heckeEigensystemOfHom, dif_pos ⟨(hS0 w).2 hw, k1, k2⟩] at h1
    simp only [θ, MvPolynomial.aeval_X, c, Nat.sub_add_cancel k1] at h1
    unfold ArtinGalois.CohomologicalHeckeSystems.ev at h1
    refine (mul_left_cancel₀ (pow_ne_zero _ ?_) h1).symm
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (SymplecticTransfer.residueCard_pos₃ w))
  · exfalso
    obtain ⟨E, hEi, hEc, hEφ⟩ := emb D σ W e he U (principalLevel₂ D.N m) a rfl (hle.trans hU'.ge) (hU' ▸ hfin) i
    have hN : 0 < D.N := by show 0 < B.p; exact B.fp.out.pos
    obtain ⟨t, ht, hk⟩ := (hP D.K D.N hN).1 ∅ S0 m a δ W θ i hm ha hW hI
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGE
    refine hx0 (hEi ?_)
    rw [map_zero]
    let J : Ideal (TS S0 D.N) := Ideal.torsionOf (TS S0 D.N) _ (E x)
    have hX : ∀ p, MvPolynomial.X p - algebraMap ℂ (TS S0 D.N) (c p) ∈ J.radical := fun p => by
      have hv : p.1.1 ∉ S := (hS0 _).1 p.1.2
      let d := dbl ℂ (localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin D.N)) (UnitaryTraceFormula.tk p.1.1 D.N (p.2.val + 1))
      have hd : d ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke := by
        rw [hU']; exact (place Uw p.1.1 (hJ _ p.1.2) _ (p.2.val + 1)).1
      let t0 : FiniteAdelicGL₁₁ D := localToAdelicGL p.1.1 (UnitaryTraceFormula.tk p.1.1 D.N (p.2.val + 1))
      have hsum : ∀ (f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) g, ArithmeticGroupCohomology.transl V d f.1 g =
          ∑ᶠ h ∈ MulAction.orbit U (t0 : FiniteAdelicGL₁₁ D ⧸ U), f.1 (g * Quotient.out h) := fun f g =>
        sum_doubleCoset_eq_sum_orbit Uw p.1.1 (hJ _ p.1.2) _ (orb_fin _ _ (heckeElement_offDiag_eq_zero _ _)) U hU f.1 f.2 g
      have inv : ∀ f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U, ∀ u ∈ U, ∀ g, ArithmeticGroupCohomology.transl V d f.1 (g * u) = ArithmeticGroupCohomology.transl V d f.1 g := fun f u hu g => by
        have h1 : f.1 ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).sub V := fun k g' => by simpa [ArithmeticGroupCohomology.Level.triv] using f.2 k.1 k.2 g'
        have h2 := (ArithmeticGroupCohomology.Level.triv ℂ U).transl_mem hd h1 ⟨u, hu⟩ g
        simpa [ArithmeticGroupCohomology.Level.triv] using h2
      let L0 : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U →ₗ[ℂ] LevelInvariantFunctions₂ D (R := ℂ) (M := V) U :=
        ((ArithmeticGroupCohomology.transl V d).comp (LevelInvariantFunctions₂ D U).subtype).codRestrict _ fun f => inv f
      let φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ) := Rep.ofHom ⟨L0, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
        show ArithmeticGroupCohomology.transl V d (fun y => σ γ (f.1 ((iK D γ)⁻¹ * y))) g = σ γ (ArithmeticGroupCohomology.transl V d f.1 ((iK D γ)⁻¹ * g))
        rw [transl_lin]
        congr 1
        exact ArithmeticGroupCohomology.transl_left V d f.1 _ g)⟩
      have hHk : IsDoubleCosetHeckeOperator₃ D U σ t0 φ := fun f g => hsum f g
      simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at hx
      have hxp := hx p.1.1 hv ⟨p.2.val + 1, by omega⟩ (SymplecticTransfer.unif p.1.1) (unif_isUniformizer D _) t0 (loc_is D _ _) φ hHk
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rw [← Nat.sub_add_cancel hab, pow_add, Module.End.mul_apply, hy, map_zero])).1 hxp
      refine ⟨n, ?_⟩
      have key : ∀ f g, (φ.hom f).1 g = ArithmeticGroupCohomology.transl V (a.op (MvPolynomial.X p)) f.1 g := fun f g => by
        have hf : f.1 ∈ (principalLevel₂ D.N m).sub V := fun k g' => by
          show f.1 (g' * k.1) = (1 : ℂ) • f.1 g'
          rw [one_smul]; exact f.2 k.1 (hU'.ge (hle k.2)) g'
        exact (congrFun (ArithmeticGroupCohomology.Level.Act.congr V (ha p) hf) g).symm
      have step : ∀ y, E ((CohomologyEndomorphism₂ D U σ φ i - c p • 1) y) = (MvPolynomial.X p - algebraMap ℂ (TS S0 D.N) (c p)) • E y := fun y => by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, hEc, hEφ φ _ key, sub_smul]
        rfl
      have pw : ∀ k y, E (((CohomologyEndomorphism₂ D U σ φ i - c p • 1) ^ k) y) = (MvPolynomial.X p - algebraMap ℂ (TS S0 D.N) (c p)) ^ k • E y := by
        intro k
        induction k with
        | zero => intro y; simp
        | succ k ih => intro y; rw [pow_succ, pow_succ, Module.End.mul_apply, ih, step, mul_smul]
      refine (Ideal.mem_torsionOf_iff _ _).2 ?_
      rw [← pw]
      rw [show ((CohomologyEndomorphism₂ D U σ φ i - c p • 1) ^ n) x = 0 from hn, map_zero]
    have hker : RingHom.ker θ ≤ J.radical := ker_le c _ hX
    have htJ : t ∈ J := hk (E x)
    have top : J.radical = ⊤ := by
      have hmax : (RingHom.ker θ).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective θ fun z => ⟨algebraMap ℂ _ z, θ.commutes z⟩
      exact hmax.out.2 _ (lt_of_le_not_ge hker fun h => ht (h (Ideal.le_radical htJ)))
    rw [Ideal.radical_eq_top] at top
    have h1 : (1 : TS S0 D.N) ∈ J := by rw [top]; trivial
    exact (one_smul _ _).symm.trans h1

end ArtinGaloisProofs.SystemAlgebraicCentralCharacter
