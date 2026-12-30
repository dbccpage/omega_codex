import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.TwistHalfExponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.FrameEquivariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.EntriesTwistedCuspSpace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.LevelInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.WeakClosedness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator Topology
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.HarmonicModuleAction LocallySymmetricDeRham.NearUniformOrthogonality
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open ArtinGaloisProofs.CochainLevelInvariance

theorem harmonicOfCochain_holds : ArtinGalois.HarmonicFormComparison.HarmonicOfCochain := by
  unfold ArtinGalois.HarmonicFormComparison.HarmonicOfCochain
  intro B D j wt V _ _ σ ρi U Uw S f A hn M ι ev Yf tw i hr hP ω hω
  obtain ⟨hH, -, ha, hι, hEv, hY, hTw, hd, hrep⟩ := hP
  obtain ⟨hP3, hwt, hE, hLev, -, -, hSat, -⟩ := hH
  obtain ⟨⟨⟨-, -, -, -, -, -, hArch, -⟩, -⟩, -⟩ := hP3
  obtain ⟨s, hs0⟩ := hTw
  have hs : ∀ x, tw x = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x := hs0
  rcases isEmpty_or_nonempty (ArtinGalois.ArchimedeanStandardDatum.δN M.l) with hemp | hne
  · exact ⟨0, Submodule.zero_mem _, funext fun x => funext fun p => isEmptyElim p.2⟩
  obtain ⟨b⟩ := hne
  have hse : s = M.l.ex / 2 := s_eq M hwt hE hLev ha hι hEv hY b s hs hd
  have hse' : (s : ℂ) = (M.l.ex : ℂ) / 2 := by rw [hse]; push_cast; ring
  let c : ArtinGalois.HarmonicCochainModel.Frm' M := TfQ M ι ev Yf tw i (ω : Alt D V i)
  have hmem := fun p => hse' ▸ entry_mem (ev := ev) (Yf := Yf) hι f hn hSat s hs (ω : Alt D V i) hω.2.1 p
  choose v hvZ hv using fun p => repr_of_mem (M := M) (fun x => c x p) (hmem p)
  have hCo : v ∈ M.u.w.RelativeLieCochains M.u.d.g.π1 := (mem_Co M.u.w).2 fun k hk => funext fun p => by
    have h2 := repr_sum Finset.univ (fun q => (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k)) ⊗ₖ M.u.w.W k) p q)
      fun q => repr_rho (hv q) (M.u.d.g.j1 k)
    rw [matrixTensorOperator_apply]
    refine repr_inj (f := fun x => c x p) ?_ (hv p)
    have e : (fun x => c x p) = fun y => ∑ q, (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k)) ⊗ₖ M.u.w.W k) p q *
        c (M.u.d.g.e (M.u.d.g.e.symm y * M.u.d.g.j1 k)) q := funext fun y => by
      show c y p = _
      rw [show c y p = _ from (congrFun (TfQ_maximalCompact_equivariant hwt hE hι ha hEv hY s hs ω k hk y) p).symm]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      exact congrArg (fun z => c z q) (LocallySymmetricDeRham.NearUniformOrthogonality.e_j1 (g := M.u.d.g) y k).symm
    rw [e]
    exact h2
  have hlev : ∀ (u : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) x, c (x * (1, u.1)) = c x := fun u x => by
    funext p
    show (if h : p.1.card = i then _ else 0) = if h : p.1.card = i then _ else 0
    split_ifs with h
    · congr 1
      · rw [hs, hs, twistFactor_mul₂, hse]
        exact mul_right_eq_self₀.2 (.inl (twistFactor_level u _))
      · rw [map_mul, ω.2.2.2.1 _ _ (lev_U hLev hι u) _ (ι x) (lev_inf hι u.1)]
    · rfl
  have hfix : ∀ (u : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) p, M.u.d.g.π.ρ (M.u.d.g.j2 u.1) (v p) = v p := fun u p => by
    refine repr_inj (repr_rho (hv p) (M.u.d.g.j2 u.1)) ?_
    have e : (fun y => c (M.u.d.g.e (M.u.d.g.e.symm y * M.u.d.g.j2 u.1)) p) = fun y => c y p := funext fun y => by
      refine (congrArg (fun z => c z p) (LocallySymmetricDeRham.NearUniformOrthogonality.e_j2 (g := M.u.d.g) y u.1)).trans ?_
      exact (congrArg (fun z => c z p) (show (y.1, y.2 * u.1) = y * (1, u.1) from Prod.ext (mul_one y.1).symm rfl)).trans (congrFun (hlev u y) p)
    rw [e]; exact hv p
  obtain ⟨-, J, hJo, -, hJ, -⟩ := (ArtinGaloisProofs.cohn.lev_facts M.u M.L M.S0 M.hLev).1
  have hSm : ∀ p, v p ∈ LocalHarmonicAnalysis.OpenFixedVectors M.u.d.g.π M.u.d.g.j2 := fun p =>
    Filter.mem_of_superset (hJo.mem_nhds J.one_mem) fun h hh => hfix ⟨h, hJ hh⟩ p
  obtain ⟨Zs, y0, hcor, hy0, hy0Z⟩ := hArch AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds D.K M.n M.l M.u M.Pi M.hPi
  have hZ : Zs = M.Zs := hcor.2.trans M.cor.2.symm
  subst hZ
  have hirr := (M.u.spectralCorrespondence₂.irr _ _ M.cor).1
  obtain ⟨y, hy⟩ := (M.u.harm.closed _ hirr ⟨y0, hy0, hy0Z⟩ v hCo fun p => ⟨hvZ p, hSm p⟩).1
  have hc : ∀ x p, c x p = hr y x p := fun x p => by
    obtain ⟨φ, e1, h1⟩ := hv p
    obtain ⟨φ', e2, h2⟩ := hrep.rep y p
    have e : φ = φ' := EisensteinContinuation.N.hilbertEmbedding_injective _ (M.u.d.g.hD) (e1.trans ((congrFun hy p).symm.trans e2.symm))
    have a1 := h1 (M.u.d.g.e.symm x)
    have a2 := h2 (M.u.d.g.e.symm x)
    rw [ContinuousMulEquiv.apply_symm_apply] at a1 a2
    simp only [] at a1 a2
    rw [← a1, e, a2]
  refine ⟨y, ⟨⟨?_, ?_⟩, ?_⟩, funext fun x => funext fun p => hc x p⟩
  · show ∀ p ∈ Set.univ, M.u.i y p ∈ M.Zs
    exact fun p _ => (congrFun hy p).symm ▸ hvZ p
  · simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
    intro p hp
    show M.u.i y p = 0
    rw [congrFun hy p]
    refine repr_inj (hv p) ?_
    have e : (fun x => c x p) = fun _ => 0 := funext fun x => dif_neg hp
    rw [e]; exact repr_zero
  · simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
    intro k
    rw [LinearMap.sub_apply, lev_chi, one_smul, LinearMap.id_apply, sub_eq_zero]
    refine M.u.harm.inj (funext fun p => ?_)
    rw [M.u.harm.eqv, congrFun hy p]
    exact hfix k p

end ArtinGalois.HarmonicFormComparison
