import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.LevelConjugation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.HeckeCosets
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.Core
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.Existence
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology (TS principalLevel₂ IsSph ActsAsSphericalHeckeOperator heckeEigensystemOfHom matRep coefficientCohomology coefficientModule standardParabolic)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.RegularWeightCohomologyOccurrence
open ArtinGalois.ZCoh
variable (D : NumberFieldOddRank)

theorem coh_top' {T : Type} [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ (FiniteAdelicGL₁₂ D)} (a : L.Act T) {δ : Type} [Fintype δ]
    [DecidableEq δ] (W : GL (Fin D.N) D.K →* Matrix δ δ ℂ) (k : ℕ) :
    Nonempty (coefficientCohomology a (matRep (W.comp (standardParabolic D.K D.N ∅).subtype)) ((iK D).comp (standardParabolic D.K D.N ∅).subtype) k ≃ₗ[T]
      coefficientCohomology a (matRep W) (iK D) k) := by
  have ht : standardParabolic D.K D.N ∅ = ⊤ := by simp [AutomorphicCohomology.standardParabolic]
  exact AutomorphicCohomology.cohIso_holds.1 T _ _ ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv) (coefficientModule a _ _) (coefficientModule a _ _)
    (LinearEquiv.refl T _) (fun γ x => rfl) k

theorem exists_generalizedEigenspace_ne_bot₂ [IsTotallyComplex D.K] (hA2i : ArtinGalois.RCt.A2i) (hSE : ArtinGalois.CuspidalCohomologyInputs.SphEx') (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hwt : ArtinGalois.RCt.IsWt wt σ) (U : Subgroup (FiniteAdelicGL₁₂ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hLev : Lev D U Uw S) (hKO : ∀ w, Uw w ≤ RamanujanSelberg.KO w D.N)
    (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) (hPiW : Pi.Wt wt) (y : ∀ w : RamanujanSelberg.Pl D.K, (Pi.loc w).Y) (hy0 : ∀ w, y w ≠ 0)
    (hyf : ∀ w, ∀ z ∈ Uw w, (Pi.loc w).π z (y w) = y w)
    (hye : ∀ w ∉ S, ∀ j : ℕ, 1 ≤ j → j ≤ D.N →
      (Pi.loc w).π.asAlgebraHom (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (UnitaryTraceFormula.tk w D.N j)) (y w) = ev D w j (A w) • y w) :
    ∃ i, GeneralisedEigenspace D U σ S A i ≠ ⊥ := by
  obtain ⟨⟨hmem, -⟩, hSf, hKOo, hoc, -⟩ := hLev
  let S0 : Finset (RamanujanSelberg.Pl D.K) := hSf.toFinset
  have hS0 : ∀ v, v ∉ S0 ↔ v ∉ S := fun v => by simp [S0]
  have hJ : ∀ v ∉ S0, Uw v = SymplecticTransfer.IntegralGLSubgroup v (Fin D.N) := fun v hv => (hKOo v ((hS0 v).1 hv)).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  have hU : ∀ g, g ∈ U ↔ g ∈ prodGL Uw := fun g => by
    rw [hmem, ArtinGaloisProofs.l1a.mem_prod]
    refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨h, hh, e⟩
    rwa [show localComponentGL w g = h from Units.ext e.symm]
  have hU' : U = prodGL Uw := SetLike.ext hU
  have hIL : ArithmeticGroupCohomology.IsLev Uw := ⟨fun w => ⟨(hoc w).1, (hKO w).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le⟩, hSf.subset fun w hw => by
    by_contra hwS
    exact hw ((hKOo w hwS).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL)⟩
  let L : ArithmeticGroupCohomology.Level ℂ (FiniteAdelicGL₁₂ D) := ArithmeticGroupCohomology.Level.triv ℂ U
  have hLG : ArtinGalois.RCt.IsLevelOutsideGL L S0 := ⟨⟨Uw, hIL, hU', hJ⟩, ⟨Uw, hIL, hJ, fun x _ => rfl⟩⟩
  obtain ⟨⟨a, ha⟩, -⟩ := hSE D.K D.N L S0 hLG
  have hN : 0 < D.N := D.odd.pos
  obtain ⟨k, x, -, -, hx0, hE⟩ := hA2i D.K D.N wt V σ L S0 _ a hN hwt hLG Pi y hPiW (fun w => ⟨hy0 w, fun z hz => by
    have hz' : z ∈ Uw w := by
      have := ArtinGaloisProofs.l1a.mem_prod.1 ((hU _).1 hz) w
      rwa [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc] at this
    rw [hyf w z hz']
    simp [L, ArithmeticGroupCohomology.Level.triv]⟩)
  obtain ⟨δ, _, _, W, e, -, he⟩ := ArtinGaloisProofs.l1a.alg_of σ hwt
  obtain ⟨E, ⟨hEi, hEs⟩, hEc, hEφ⟩ := embB D σ W e he U L a rfl rfl k
  obtain ⟨F1⟩ := coh_top' D a W k
  obtain ⟨F2⟩ := AutomorphicCohomology.TranslationOperatorMap.coh_tr AutomorphicCohomology.cohIso_holds a σ (matRep W) (iK D) e he k
  let F := F1.trans F2.symm
  obtain ⟨y0, hy0E⟩ := hEs (F.symm x)
  have fmem : ∀ f : LevelFunctions₂ D (R := ℂ) (M := V) U, f.1 ∈ L.sub V := fun f k g' => by
    show f.1 (g' * k.1) = (1 : ℂ) • f.1 g'
    rw [one_smul]; exact f.2 k.1 k.2 g'
  have hmem : y0 ∈ GeneralisedEigenspace D U σ S A k := by
    simp only [GeneralisedEigenspace, Submodule.mem_iInf]
    intro w hw j ϖ hϖ t ht φ hφ
    refine Submodule.mem_iSup_of_mem 1 ?_
    rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    have hw0 : w ∉ S0 := (hS0 w).2 hw
    have hUw : Uw w = RamanujanSelberg.KO w D.N := hKOo w hw
    obtain ⟨t', ht', hx'⟩ : ∃ t' : TS S0 D.N, (∀ f g, (φ.hom f).1 g = ArithmeticGroupCohomology.transl V (a.op t') f.1 g) ∧
        t' • x = algebraMap ℂ (TS S0 D.N) (ev D w j (A w)) • x := by
      by_cases hj : (j : ℕ) = 0
      · have ht1 : t = 1 := ArtinGaloisProofs.l1a.gl_ext fun w' => by
          rw [map_one]
          refine Units.ext (Matrix.ext fun a b => ?_)
          have e := ht a b w'
          rw [show (localComponentGL w' t).val a b = comp D t w' a b from rfl, e]
          by_cases hab : a = b <;> simp [hab, hj]
        refine ⟨1, fun f g => ?_, ?_⟩
        · rw [hφ f g, ht1]
          have horb : MulAction.orbit U ((1 : FiniteAdelicGL₁₂ D) : FiniteAdelicGL₁₂ D ⧸ U) = {((1 : FiniteAdelicGL₁₂ D) : FiniteAdelicGL₁₂ D ⧸ U)} := by
            ext c
            simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨u, rfl⟩
              show ((u.1 * 1 : FiniteAdelicGL₁₂ D) : FiniteAdelicGL₁₂ D ⧸ U) = _
              exact QuotientGroup.eq.2 (by simp)
            · rintro rfl
              exact ⟨1, one_smul _ _⟩
          rw [horb, finsum_mem_singleton]
          have hout : f.1 (g * Quotient.out ((1 : FiniteAdelicGL₁₂ D) : FiniteAdelicGL₁₂ D ⧸ U)) = f.1 g := by
            obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (1 : FiniteAdelicGL₁₂ D)
            rw [hu, one_mul]
            exact f.2 _ u.2 g
          rw [hout, ArithmeticGroupCohomology.Level.Act.congr V (y := 1) (by have := a.alg 1; rwa [map_one, map_one] at this) (fmem f)]
          simp
        · rw [one_smul, hj]
          simp [ArtinGalois.ZCoh.ev, Multiset.esymm, Multiset.powersetCard_zero_left]
      · have hj1 : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.2 hj
        have hjN : (j : ℕ) ≤ D.N := Nat.lt_succ_iff.1 j.2
        let p : {v : RamanujanSelberg.Pl D.K // v ∉ S0} × Fin D.N := (⟨w, hw0⟩, ⟨(j : ℕ) - 1, by omega⟩)
        have hp : a.op (MvPolynomial.X p) - dbl ℂ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (UnitaryTraceFormula.tk w D.N j) ∈ L.ideal := by
          have h0 := ha p
          have hjj : (j : ℕ) - 1 + 1 = j := Nat.sub_add_cancel hj1
          unfold AutomorphicCohomology.ActsAsSphericalHeckeOperator at h0
          simpa only [p, hjj] using h0
        have hfin := ArtinGaloisProofs.l1a.orb_fin w (UnitaryTraceFormula.tk w D.N j) (ArtinGaloisProofs.l1a.heckeElement_offDiag_eq_zero w j)
        refine ⟨MvPolynomial.X p, fun f g => ?_, ?_⟩
        · rw [hφ f g, coset_eq D U Uw hU w hUw j ϖ hϖ t ht,
            ← ArtinGaloisProofs.l1a.sum_doubleCoset_eq_sum_orbit Uw w (hJ w hw0) _ hfin U hU f.1 (fun u hu g => f.2 u hu g) g]
          exact (congrFun (ArithmeticGroupCohomology.Level.Act.congr V hp (fmem f)) g).symm
        · exact hE (MvPolynomial.X p) w (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (UnitaryTraceFormula.tk w D.N j)) _
            (by rw [dbl_map D w _ hfin]; exact hp) (hye w hw j hj1 hjN)
    apply hEi
    rw [hEφ φ t' ht', hEc, hy0E, ← LinearEquiv.map_smul, hx', LinearEquiv.map_smul]
  refine ⟨k, fun hbot => hx0 ?_⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have : F.symm x = 0 := by rw [← hy0E, hmem, map_zero]
  simpa using this


end ArtinGaloisProofs.RegularWeightCohomologyOccurrence
