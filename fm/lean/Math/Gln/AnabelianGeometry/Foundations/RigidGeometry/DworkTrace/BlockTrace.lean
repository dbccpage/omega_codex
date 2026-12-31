import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.PsiAdditive
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.FiltrationDecomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.IteratedFiltration
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.BlockTrace
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.LinearMap
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration

noncomputable section

namespace PadicSections
namespace G
namespace BlkA5

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT Classical

theorem main {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
    {Fs : Finset k} {Fb : Polynomial (Polynomial k)} {I : Type} [Fintype I]
    (hP : I → MvPolynomial (Fin 3) k) (hf : Facts om q Fs Fb) (κ : ℕ) (w : List (I → Fin q))
    (D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q)
    (hc : ∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) =
      algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r))
    (hy : D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ q)
    (hD : D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs))
    (hQ2 : 2 ≤ q) (hn1 : 1 ≤ w.length)
    (hmon : (LevelPolynomialLift om q κ Fs Fb).Monic) (hdeg : (LevelPolynomialLift om q κ Fs Fb).natDegree = Fb.natDegree)
    (hl : LinearIndependent (A0k om q κ Fs)
      (fun l : Fin Fb.natDegree => (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ))))
    (hsp : Submodule.span (A0k om q κ Fs) (Set.range
      (fun l : Fin Fb.natDegree => (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ)))) = ⊤)
    (hsih : ∀ i, (LevelFrobeniusLiftData om hf κ).si (hk om q κ Fs Fb (hP i) ^ (q ^ (κ - 1))) =
      (hk om q κ Fs Fb (hP i) ^ (q ^ (κ - 1))) ^ q)
    (Cc : ℕ) (hC : ∀ N, ∀ x ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N,
      PsiSemilinearData.psi D0 x ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) (N / q + Cc)) :
    ∃ M : Fin Fb.natDegree → Fin Fb.natDegree → A0k om q κ Fs,
      (∀ l : Fin Fb.natDegree, bw hP hf κ w * levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ) =
        ∑ j, AdjoinRoot.of _ (M j l) * (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (j : ℕ))) ∧
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∃ φ : Fin Fb.natDegree → Module.End (WittLevelRing om q κ) (A0k om q κ Fs),
        (∀ l c, φ l c = (PsiSemilinearData.psi D0)^[w.length] (M l l * c)) ∧
      ∃ hφ : ∀ l, ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N, φ l c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N,
      ∀ hst : ∀ x ∈ LevelAlgebraFiltration om q κ Fs Fb N, (GeoOf om hP hf).toModel.ModelWordOperator κ w x ∈ LevelAlgebraFiltration om q κ Fs Fb N,
        LinearMap.trace (WittLevelRing om q κ) (LevelAlgebraFiltration om q κ Fs Fb N) (((GeoOf om hP hf).toModel.ModelWordOperator κ w).restrict hst) =
          ∑ l, LinearMap.trace (WittLevelRing om q κ) (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N) ((φ l).restrict (hφ l)) := by
  let B : Module.Basis (Fin Fb.natDegree) (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb) := Module.Basis.mk hl hsp.ge
  have hB : ∀ j, B j = (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (j : ℕ)) := fun j =>
    Module.Basis.mk_apply hl hsp.ge j
  let M : Fin Fb.natDegree → Fin Fb.natDegree → A0k om q κ Fs := fun j l =>
    B.repr (bw hP hf κ w * levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ)) j
  have hM : ∀ l : Fin Fb.natDegree, bw hP hf κ w * levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ) =
      ∑ j, AdjoinRoot.of _ (M j l) * (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (j : ℕ)) := by
    intro l
    conv_lhs => rw [← B.sum_repr (bw hP hf κ w * levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB, Algebra.smul_def]
    rfl
  refine ⟨M, hM, ?_⟩
  choose a ha using fun jl : Fin Fb.natDegree × Fin Fb.natDegree =>
    FiltrationMulBasic.exists_mem_filtration_FN (R := WittLevelRing om q κ) (Y := TeichmullerLiftedPoints om q κ Fs) (M jl.1 jl.2)
  have hMa : ∀ j l, M j l ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) (Finset.univ.sup a) := fun j l =>
    FiltrationMulBasic.fn_mono' (Finset.le_sup (f := a) (Finset.mem_univ (j, l))) (ha (j, l))
  let φ : Fin Fb.natDegree → Fin Fb.natDegree → Module.End (WittLevelRing om q κ) (A0k om q κ Fs) :=
    fun j l => PsiLinearMap.psiL D0 hc ^ w.length * LinearMap.mulLeft (WittLevelRing om q κ) (M j l)
  have hφa : ∀ j l c, φ j l c = (PsiSemilinearData.psi D0)^[w.length] (M j l * c) := fun j l c => by
    simp only [φ, Module.End.mul_apply, LinearMap.mulLeft_apply, Module.End.pow_apply]
    rfl
  have hstab : ∀ N, Finset.univ.sup a + 2 * Cc ≤ N → ∀ j l,
      ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N, φ j l c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N := by
    intro N hN j l c hc'
    rw [hφa]
    refine BlkA4.psi_iterate_mem_filtration D0 hQ2 Cc _ hC N hN _ hn1 _ ?_
    have := FiltrationMulBasic.fn_mul (hMa j l) hc'
    rwa [add_comm] at this
  refine ⟨Finset.univ.sup a + 2 * Cc, fun N hN =>
    ⟨fun l => φ l l, fun l c => hφa l l c, fun l => hstab N hN l l, fun hst => ?_⟩⟩
  let m0 : Module.Basis (Fin Fb.natDegree) (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb) :=
    (AdjoinRoot.powerBasis' hmon).basis.reindex (finCongr hdeg)
  have hm0 : ∀ l, m0 l = levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ) := fun l => by
    simp only [m0, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      finCongr_symm, finCongr_apply, Fin.val_cast]
    rfl
  have hFm := BlkA3.filtration_decomposition_eq om κ N m0 hm0
  let Φ : Module.End (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) := (GeoOf om hP hf).toModel.ModelWordOperator κ w
  have hTw : ∀ x : LevelAdjoinRootRing om q κ Fs Fb, Φ x =
      (PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ))^[w.length] (bw hP hf κ w * x) := fun x =>
    BlkA1.tw_psi (GeoOf om hP hf) κ hsih (fun d a => rfl) w x
  have hblk : ∀ (c : A0k om q κ Fs) l, Φ (c • m0 l) =
      ∑ j, φ j l c • m0 j := by
    intro c l
    rw [hTw, hm0, Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_left_comm, hM l, Finset.mul_sum,
      BlkA1.iter_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hm0, Algebra.smul_def, AdjoinRoot.algebraMap_eq, hφa, ← mul_assoc,
      mul_comm (AdjoinRoot.of _ c), ← map_mul, mul_comm (AdjoinRoot.of _ (M j l * c)),
      BlkA1.iter_semi, BlkA3.iter_of om hf κ D0 hc hy hD]
    exact mul_comm _ _
  have hF : ∀ x ∈ ⨆ l, (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N).map
      ((LinearMap.toSpanSingleton (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb) (m0 l)).restrictScalars (WittLevelRing om q κ)),
      Φ x ∈ ⨆ l, (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N).map
      ((LinearMap.toSpanSingleton (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb) (m0 l)).restrictScalars (WittLevelRing om q κ)) := by
    rw [← hFm]
    exact hst
  have htr := PadicSections.G.PsiBlockTrace.trblk_holds (WittLevelRing om q κ) (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb) Fb.natDegree m0
    (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N) φ Φ (hstab N hN) hblk hF
    (fun l => hstab N hN l l)
  exact (BlkA1.tr_congr Φ _ _ hFm hst hF).trans htr

end BlkA5
end G
end PadicSections
