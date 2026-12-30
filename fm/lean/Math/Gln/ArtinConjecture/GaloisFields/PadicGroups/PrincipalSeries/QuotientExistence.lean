import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.LanglandsQuotient
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.SupportLocalLanglands
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.FullInduced
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesQuotient
open ArtinGalois.PrincipalSeriesJacquet

theorem dim_one {y : WeilDeligneTheory.Pt} {φ : WeilDeligneTheory.Par y} (h : SymmetricPowerDeduction.Loc.parameterDim φ = 1) : ∃ z, φ = {z} := by
  obtain ⟨z, hz⟩ : ∃ z, z ∈ φ := by
    by_contra hc
    simp only [not_exists] at hc
    rw [Multiset.eq_zero_of_forall_notMem hc] at h
    simp [SymmetricPowerDeduction.Loc.parameterDim] at h
  obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem hz
  refine ⟨z, ?_⟩
  have hz1 : SymmetricPowerDeduction.Loc.parameterDim ({z} : WeilDeligneTheory.Par y) ≠ 0 := fun h0 =>
    Multiset.singleton_ne_zero z (SolubleTowers.SmallParameters.par_zero h0)
  have e : SymmetricPowerDeduction.Loc.parameterDim (z ::ₘ ψ) = SymmetricPowerDeduction.Loc.parameterDim ({z} : WeilDeligneTheory.Par y) + SymmetricPowerDeduction.Loc.parameterDim ψ := by
    simp [SymmetricPowerDeduction.Loc.parameterDim]
  have hψ : SymmetricPowerDeduction.Loc.parameterDim ψ = 0 := by omega
  rw [SolubleTowers.SmallParameters.par_zero hψ]
  rfl

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {x : LocalCorrespondence.LF}

theorem par_pts (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (M : LocalCorrespondence.LocalFieldModel x) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (U : Fin n → LocalCorrespondence.WD x 1)
    (hS : LocalCorrespondence.WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) : ∃ z : Fin n → (WeilDeligneTheory.locOf M.pt).Irr × ℝ,
      (∀ k, M.par (U k) = {z k}) ∧
      SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' M.pt _ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) = Finset.univ.val.map z := by
  have Z := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have hm := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists Z a ε r hL x M).2.2
  have hss : M.par (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) = SymmetricPowerDeduction.Loc.sup (M.par (r x n σ)) := by
    have e0 : SymmetricPowerDeduction.Loc.sup (M.par (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) = M.par (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) :=
      ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.sup_N0 (M.fl (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) rfl
    rw [← e0]
    refine (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 ?_
    exact ((((WeilDeligneDictionary.flat x M).2 n).1 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))).2.2.1).trans
      ((((WeilDeligneDictionary.flat x M).2 n).1 (r x n σ)).2.2.1).symm
  have hS' : LocalCorrespondence.WD.IsSum U (fun _ : Fin n => (((0 : ℝ)) : ℂ)) (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) := by
    rw [show (fun _ : Fin n => ((0 : ℝ) : ℂ)) = 0 from funext fun _ => Complex.ofReal_zero]
    exact hS
  have hp := (WeilDeligneDictionary.Fin1.pSum x M (Fin n) (fun _ => 1) U (fun _ => (0 : ℝ)) n _).1 hS'
  choose z hz using fun k => dim_one ((((WeilDeligneDictionary.flat x M).2 1).1 (U k)).2.1)
  refine ⟨z, hz, ?_⟩
  rw [← hm, ← hss, hp]
  simp only [SymmetricPowerDeduction.Loc.shift_zero, hz]
  exact AutomorphicComparison.sum_sing z

theorem dim_eq_one_of_langlandsQuotient (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (M : LocalCorrespondence.LocalFieldModel x) {n : ℕ} (hn : 0 < n) (σ : LocalCorrespondence.Irr x n)
    (U : Fin n → LocalCorrespondence.WD x 1) (hS : LocalCorrespondence.WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) {L : List (LocalHarmonicAnalysis.LinkedSegments.Cl M.pt)}
    (cuspCondition₂ : ∀ c ∈ L, LocalHarmonicAnalysis.LinkedSegments.Cu c) (ql : LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂ (LocalHarmonicAnalysis.LinkedSegments.cl (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) L) :
    ∀ b ∈ L, LocalHarmonicAnalysis.LinkedSegments.dm b = 1 := by
  intro b hb
  have Z := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have gp : (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Good := M.tp.good (LocalCorrespondence.GenericIrreducibleCharacters.good σ)
  obtain ⟨z, hz, hsup⟩ := par_pts hL M σ U hS
  have hsupp := (LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂.sq ql).supp_eq_of_subquotient_supercuspidal cuspCondition₂
  have hsum := SolubleTowers.SmallParameters.sum_R Z gp hn
  obtain ⟨c, ec⟩ := LocalLanglandsCorrespondence.exp.core Z (cuspCondition₂ b hb)
  have mem : ((c, 0), LocalHarmonicAnalysis.GeometricLemma.nx b) ∈ Finset.univ.val.map z := by
    rw [← hsup, ← hsum, hsupp]
    refine Multiset.mem_of_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem SolubleTowers.SmallParameters.R (by simpa using hb))) ?_
    rw [SolubleTowers.SmallParameters.R, ec]
    exact Multiset.mem_singleton_self _
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 mem
  have P := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf (AutomorphicRepresentationsGL.Lc.isRec (LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) M.pt)
  obtain ⟨-, gb, hdm⟩ := SolubleTowers.SmallParameters.good_of (LocalHarmonicAnalysis.LinkedSegments.Cu.pos (cuspCondition₂ b hb))
  have h1 := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dim_reciprocity_eq_card P gb
  rw [ec, Fintype.card_fin, ← hdm, ← hk] at h1
  have h2 := (((WeilDeligneDictionary.flat x M).2 1).1 (U k)).2.1
  rw [hz k] at h2
  rw [← h1]
  exact h2

theorem quo_exists (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {n : ℕ} (hn : 0 < n) (σ : LocalCorrespondence.Irr x n) (U : Fin n → LocalCorrespondence.WD x 1)
    (hS : LocalCorrespondence.WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) :
    ∃ (C : Fin n → (x.Kˣ →* ℂˣ)) (T : (GL (Fin n) x.K → ℂ) →ₗ[ℂ] σ.V),
      T '' (PS C : Set (GL (Fin n) x.K → ℂ)) = Set.univ ∧ ∀ g, ∀ f ∈ PS C, T (rr g f) = σ.π g (T f) := by
  obtain ⟨M⟩ : Nonempty (LocalCorrespondence.LocalFieldModel x) := LocalCorrespondence.Fin0.modelNonempty_holds x
  have gp : (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Good := M.tp.good (LocalCorrespondence.GenericIrreducibleCharacters.good σ)
  have hn0 : 0 < LocalHarmonicAnalysis.LinkedSegments.dm (LocalHarmonicAnalysis.LinkedSegments.cl (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) := by
    rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gp, Fintype.card_fin]; exact hn
  obtain ⟨L, cuspCondition₂, ql⟩ := BaseChangeAndInduction.exists_cuspidal_multiset_of_dim_pos hn0
  have h1 := dim_eq_one_of_langlandsQuotient hL M hn σ U hS cuspCondition₂ ql
  have hlen : L.length = n := by
    have := (LocalHarmonicAnalysis.LinkedSegments.ClassProductRelation.dim ql).1
    rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gp, Fintype.card_fin, List.map_congr_left h1] at this
    simpa using this.symm
  choose! χ hχc hχ using fun b (hb : b ∈ L) => BaseChangeAndInduction.exists_charClass_of_dim_eq_one (h1 b hb)
  subst hlen
  let c : Fin L.length → BaseChangeAndInduction.Chr M.pt := fun j => χ L[j]
  let C : Fin L.length → (x.Kˣ →* ℂˣ) := fun j => (c j).comp (Units.map M.c.symm.toRingHom.toMonoidHom)
  have hC : ∀ j, (C j).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M) = c j := fun j => MonoidHom.ext fun u => by
    have : Units.map M.c.symm.toRingHom.toMonoidHom (LocalCorrespondence.LocalLanglandsTwistDual.cu M u) = u := Units.ext (by simp [LocalCorrespondence.LocalLanglandsTwistDual.cu])
    simp only [MonoidHom.comp_apply, C, this]
  have hc : ∀ j, Continuous (c j) := fun j => hχc _ (List.getElem_mem _)
  have hL' : List.ofFn (fun j => BaseChangeAndInduction.ch (c j)) = L :=
    List.ext_getElem (by simp) fun i h1 h2 => by
      simp only [List.getElem_ofFn, c]
      exact hχ _ (List.getElem_mem _)
  have hc' : ∀ j, Continuous ((C j).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) := fun j => by rw [hC]; exact hc j
  have d : LocalHarmonicAnalysis.LinkedSegments.Dat (AutomorphicRepresentationsGL.borel L.length) (ArtinGaloisProofs.FullInducedIsomorphism.modelTorusCharacters M C) L := by
    refine ⟨fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.blk_cl (fun j => (C j).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) i).symm
      (BaseChangeAndInduction.good_chr (hc' i)), Eq.trans (congrArg List.ofFn (funext fun i =>
        ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.blk_cl (fun j => (C j).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) i)) ?_⟩
    show (List.ofFn fun i : Fin L.length => BaseChangeAndInduction.ch ((C i).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M))) = L
    exact Eq.trans (congrArg List.ofFn (funext fun j => congrArg BaseChangeAndInduction.ch (hC j))) hL'
  obtain ⟨T0, hT0, hE⟩ := isQuotient_induced_of_langlandsQuotient gp d ql
  let Φ : (GL (Fin L.length) x.K → ℂ) →ₗ[ℂ]
      (AutomorphicComparison.GLv (Fin L.length) M.pt.v → ⨂[ℂ] i, (ArtinGaloisProofs.FullInducedIsomorphism.modelTorusCharacters M C i).Y) :=
    { toFun := fun f g => f (AutomorphicRepresentationsGL.Ld.gm M.c g) • ArtinGaloisProofs.FullInducedIsomorphism.base M C,
      map_add' := fun f f' => funext fun g => add_smul _ _ _,
      map_smul' := fun a f => funext fun g => mul_smul _ _ _ }
  have hΦ : ∀ f (hf : f ∈ PS C), Φ f = (ArtinGaloisProofs.FullInducedIsomorphism.toInd M C ⟨f, hf⟩).1 := fun f hf => rfl
  let T : (GL (Fin L.length) x.K → ℂ) →ₗ[ℂ] σ.V := T0 ∘ₗ Φ
  have hT : ∀ f, T f = T0 (Φ f) := fun f => rfl
  refine ⟨C, T, Set.eq_univ_of_forall fun y => ?_, fun g f hf => ?_⟩
  · obtain ⟨F, hF, rfl⟩ : y ∈ (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel L.length) (ArtinGaloisProofs.FullInducedIsomorphism.modelTorusCharacters M C) 0).map T0 := by
      rw [hT0]; trivial
    obtain ⟨f, hf⟩ := ArtinGaloisProofs.FullInducedIsomorphism.toInd_surj M C ⟨F, hF⟩
    refine ⟨f.1, f.2, ?_⟩
    rw [hT, hΦ f.1 f.2, hf]
  · obtain ⟨g', rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
    have hmem : Φ f ∈ AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel L.length) (ArtinGaloisProofs.FullInducedIsomorphism.modelTorusCharacters M C) 0 := by
      rw [hΦ f hf]; exact Subtype.prop _
    have h := hE g' (Φ f) hmem
    have hrt : Φ (rr (AutomorphicRepresentationsGL.Ld.gm M.c g') f) = SymplecticTransfer.rt g' (Φ f) := funext fun y => by
      show (rr (AutomorphicRepresentationsGL.Ld.gm M.c g') f) (AutomorphicRepresentationsGL.Ld.gm M.c y) • ArtinGaloisProofs.FullInducedIsomorphism.base M C =
        f (AutomorphicRepresentationsGL.Ld.gm M.c (y * g')) • ArtinGaloisProofs.FullInducedIsomorphism.base M C
      rw [map_mul (AutomorphicRepresentationsGL.Ld.gm M.c)]
      rfl
    rw [hT, hT, hrt, h]
    rfl

end ArtinGaloisProofs.PrincipalSeriesQuotient
