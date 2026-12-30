import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainDecomposition.AdelicModelRestriction
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ArtinGaloisProofs.IsotypicCochainTensor
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem good {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {n : ℕ} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : Good σ.π :=
  ⟨⟨(ArtinGaloisProofs.FlathLocalFixedLines.irred σ).1, (ArtinGaloisProofs.FlathLocalFixedLines.irred σ).2⟩,
    fun T hT => LocalHarmonicAnalysis.schur_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w σ.π σ.smooth (ArtinGaloisProofs.FlathLocalFixedLines.irred σ)) (ArtinGaloisProofs.FlathLocalFixedLines.irred σ) T hT⟩

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)

theorem isotypic (i : ℕ) (hex : M.l.ex = 0) (w : RamanujanSelberg.Pl D.K) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}
    (E : σ.V ≃ₗ[ℂ] (M.Pi.loc w).Y) (hE : ∀ g a, E (σ.π g a) = (M.Pi.loc w).π (cG M.hN _ g) (E a)) :
    Iso (σ := σ.V) σ.π (show Representation ℂ (GL (Fin D.N) (w.adicCompletion D.K)) (PP M i) from (invariantSubspaceRep M i).comp (jj M w)) := by
  intro z _
  let Y : Submodule ℂ (PP M i) :=
    ⨆ f : Intertwiners₃ σ.π ((invariantSubspaceRep M i).comp (jj M w)), LinearMap.range f.1
  show z ∈ Y
  have hY : ∀ x, ∀ y ∈ Y, invariantSubspaceRep M i x y ∈ Y := fun x y hy => by
    refine (iSup_le (a := Y.comap (invariantSubspaceRep M i x)) fun f => ?_) hy
    rintro _ ⟨a, rfl⟩
    obtain ⟨g, r, rfl, -, hr, -⟩ := decomp M x w
    show invariantSubspaceRep M i (jj M w g * r) (f.1 a) ∈ Y
    have hc := comm_triv M hr
    let f' : Intertwiners₃ σ.π ((invariantSubspaceRep M i).comp (jj M w)) := ⟨(invariantSubspaceRep M i r).comp f.1, fun h b => by
      show invariantSubspaceRep M i r (f.1 (σ.π h b)) = invariantSubspaceRep M i (jj M w h) (invariantSubspaceRep M i r (f.1 b))
      rw [show f.1 (σ.π h b) = invariantSubspaceRep M i (jj M w h) (f.1 b) from f.2 h b, ← Module.End.mul_apply, ← map_mul, (hc h).eq, map_mul]
      rfl⟩
    refine Submodule.mem_iSup_of_mem f' ⟨σ.π g a, ?_⟩
    rw [map_mul]
    exact f'.2 g a
  have hcor := M.cor
  simp only [hex, zero_div, Complex.ofReal_zero, AutomorphicRepresentationsGL.twAbs_zero] at hcor
  have key : PP M i ≤ Y.map (PP M i).subtype := by
    refine (UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂.span (UnitaryBaseChange.UnitaryDescentAscent.ss M.u.groupStructure₃ M.u.harm.hm) (fun x y hy => action_mem_invariantSubspace M i x hy)).trans (iSup_le fun N => ?_)
    obtain ⟨N, hN, hNP⟩ := N
    show N ≤ _
    obtain ⟨j, j0, jN, je⟩ := M.u.spectralCorrespondence₂.loc _ _ hcor N hN
      ⟨1, fun y hy => ⟨(hNP hy).1, fun h => h, fun x => rfl⟩⟩ w
    let f : Intertwiners₃ σ.π ((invariantSubspaceRep M i).comp (jj M w)) := ⟨(j.comp E.toLinearMap).codRestrict (PP M i) fun a => hNP (jN _), fun g a => by
      refine Subtype.ext ?_
      show j (E (σ.π g a)) = M.u.M.π (jj M w g) (j (E a))
      rw [hE]
      have := je (jj M w g) (fun u hu => component_localEmbedding_of_ne M hu g) (E a)
      rw [show SimpleTraceFormula.cp w (UnitaryTraceFormula.e0 D.K (M.n + 1) (jj M w g)) = cG M.hN _ g from component_localEmbedding_self M w g] at this
      exact this⟩
    have hinv : ∀ x, ∀ y ∈ N ⊓ Y.map (PP M i).subtype, M.u.M.π x y ∈ N ⊓ Y.map (PP M i).subtype := by
      rintro x _ ⟨hy, y, hy', rfl⟩
      exact ⟨hN.2.1 x _ hy, invariantSubspaceRep M i x y, hY x y hy', rfl⟩
    rcases hN.2.2 (N ⊓ Y.map (PP M i).subtype) inf_le_left hinv with e | e
    · refine absurd (LinearMap.ext fun a => ?_) j0
      have : j a ∈ N ⊓ Y.map (PP M i).subtype :=
        ⟨jN a, f.1 (E.symm a), Submodule.mem_iSup_of_mem f ⟨_, rfl⟩, by
          show j (E (E.symm a)) = j a
          rw [E.apply_symm_apply]⟩
      rw [e] at this
      exact (Submodule.mem_bot ℂ).1 this
    · exact inf_eq_left.1 e
  obtain ⟨y, hy, e⟩ := key z.2
  exact Subtype.ext e ▸ hy

def LevelOperatorsMinusOne (i : ℕ) : Set (Module.End ℂ (PP M i)) :=
  {c | ∃ k, InLev M k ∧ (∀ w ∈ S, cc M k w = 1) ∧ c = invariantSubspaceRep M i k - 1}

theorem fix_all (i : ℕ) (hS : S.Finite) {y : PP M i} (hU : ∀ w ∈ S, ∀ u ∈ Uw w, invariantSubspaceRep M i (jj M w u) y = y)
    (hC : ∀ c ∈ LevelOperatorsMinusOne M i, c y = 0) : ∀ x, InLev M x → invariantSubspaceRep M i x y = y := by
  suffices ∀ T : Finset (RamanujanSelberg.Pl D.K), (∀ w ∈ T, w ∈ S) → ∀ x, InLev M x → (∀ w ∈ S, w ∉ T → cc M x w = 1) → invariantSubspaceRep M i x y = y from
    fun x hx => this hS.toFinset (fun w hw => hS.mem_toFinset.1 hw) x hx fun w hw h => absurd (hS.mem_toFinset.2 hw) h
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ x hx h
    have := hC _ ⟨x, hx, fun w hw => h w hw (by simp), rfl⟩
    rwa [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
  | insert w T hw ih =>
    intro hT x hx h
    obtain ⟨g, r, rfl, hg, hr, hru⟩ := decomp M x w
    obtain ⟨u, hu, e⟩ := hx w
    rw [← hg] at e
    obtain rfl := cG_inj M.hN _ e
    have hrL : InLev M r := fun v => by
      by_cases h' : v = w
      · subst h'; rw [hr]; exact one_mem _
      · rw [hru v h']; exact hx v
    have hr' : invariantSubspaceRep M i r y = y := ih (fun v hv => hT v (Finset.mem_insert_of_mem hv)) r hrL fun v hv hvT => by
      by_cases h' : v = w
      · subst h'; exact hr
      · rw [hru v h']; exact h v hv (by simp [h', hvT])
    rw [map_mul, Module.End.mul_apply, hr']
    exact hU w (hT w (Finset.mem_insert_self _ _)) u hu

end ArtinGaloisProofs.IsotypicCochainTensor

namespace ArtinGalois.Fam
open ArtinGaloisProofs.IsotypicCochainTensor
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem c3d_holds : ArtinGalois.Fam.C3d := by
  unfold ArtinGalois.Fam.C3d
  intro hP B D U Uw S A M f hn hS hex hLev hsph hsat i
  have hfin : ∀ w (t : GL (Fin D.N) (w.adicCompletion D.K)),
      (MulAction.orbit (Uw w) (t : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w)).Finite := fun w t =>
    ArtinGaloisProofs.LocalIrreducibility.orb_fin (x := LocalCorrespondence.lf w) (Uw w) (hLev.2.2.2.1 w).1 (hLev.2.2.2.1 w).2 _
  refine ⟨fun w _ t y hy => X3_inv M i w t (hfin w t) hy, fun σw hσ => ?_⟩
  have hAsat : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w f.φ (A w) := by
    filter_upwards [hS.eventually_cofinite_notMem] with w hw
    exact hsat w hw
  have hPi : ∀ᶠ w in cofinite, RamanujanSelberg.satR M.Pi w = A w := by
    filter_upwards [hS.eventually_cofinite_notMem, hAsat] with w hw h
    exact pi_sat D M w (fun h' => hw (M.hS0 ▸ Finset.mem_coe.2 h')) (h.1.trans (hn.trans M.hN))
  have htr := fun w => transport M.hN f hn A hAsat M.Pi hPi (σw w) (hσ w)
  choose E hE using htr
  let X : Submodule ℂ (PP M i) := (X3 M i).comap (PP M i).subtype
  let ρ : ∀ w : hS.toFinset, Representation ℂ (GL (Fin D.N) (w.1.adicCompletion D.K)) (PP M i) :=
    fun w => (invariantSubspaceRep M i).comp (jj M w.1)
  obtain ⟨M', i1, i2, e, he⟩ := main (ι := hS.toFinset) (G := fun w => GL (Fin D.N) (w.1.adicCompletion D.K))
    (σ := fun w => (σw w.1).V) (π := fun w => (σw w.1).π) (V := PP M i) (ρ := ρ) (C := LevelOperatorsMinusOne M i)
    (U := fun w => Uw w.1) (fun w => good (σw w.1)) (fun w => isotypic M i hex w.1 (E w.1) (hE w.1))
    (fun a b hab g h => by
      have hc : Commute (jj M a.1 g) (jj M b.1 h) :=
        comm_triv M (component_localEmbedding_of_ne M (fun e => hab (Subtype.ext e.symm)) g) h
      exact hc.map (invariantSubspaceRep M i))
    (by
      rintro c ⟨k, -, hk, rfl⟩ w g
      exact ((comm_triv M (hk w.1 (hS.mem_toFinset.1 w.2)) g).map (invariantSubspaceRep M i)).sub_left (Commute.one_left _))
    (fun w => ArtinGalois.CohomologicalHeckeSystems.Fix (σw w.1) (Uw w.1)) (fun w x => ArtinGaloisProofs.FlathLocalFixedLines.mem_fix (σw w.1) (Uw w.1) x) X
    (fun y => by
      show (y : M.u.M.Y) ∈ X3 M i ↔ _
      rw [mem_X3]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨fun w u hu => Subtype.ext (h _ (inLev_jj_of_mem_localLevel M hu)), ?_⟩
        rintro c ⟨k, hk, -, rfl⟩
        rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
        exact Subtype.ext (h k hk)
      · rintro ⟨h1, h2⟩
        refine ⟨y.2, fun x hx => ?_⟩
        exact congrArg Subtype.val (fix_all M i hS (fun w hw u hu => h1 ⟨w, hS.mem_toFinset.2 hw⟩ u hu) h2 x hx))
  have hle : X3 M i ≤ PP M i := fun y hy => ((mem_X3 M i y).1 hy).1
  refine ⟨M', i1, i2, (Submodule.comapSubtypeEquivOfLe hle).symm.trans e, fun w t T hT y y' hy' => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  refine (he w (orbSum (Uw w.1) t) T (fun x => ?_) ((Submodule.comapSubtypeEquivOfLe hle).symm y)
    ((Submodule.comapSubtypeEquivOfLe hle).symm y') ?_).trans (by congr!)
  · rw [orb_apply _ _ _ (hfin w.1 t)]
    exact (hT x).trans (finsum_mem_eq_finite_toFinset_sum _ (hfin w.1 t))
  · refine Subtype.ext ?_
    rw [orb_apply _ _ _ (hfin w.1 t), Submodule.coe_sum]
    show (y' : M.u.M.Y) = _
    rw [hy', asAlgebraHom_heckeElement_apply M w.1 t (hfin w.1 t) fun u hu => ((mem_X3 M i _).1 y.2).2 _ (inLev_jj_of_mem_localLevel M hu)]
    rfl

end ArtinGalois.Fam
