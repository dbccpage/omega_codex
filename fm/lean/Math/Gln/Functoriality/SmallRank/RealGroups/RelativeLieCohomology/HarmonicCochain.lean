import Gln.Functoriality.SmallRank.Adeles.StrongApproximation.TotallyComplexField
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.FlathDecompositionLemmas LocalHarmonicAnalysis SimpleTraceFormula
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] [Unique δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {Z : Submodule ℂ g.π.E} (hZ : g.π.IrrSub Z) {X : SymplecticTransfer.URep G}
  {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem transfer (h : IsHarm g w s₀ M i I) (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) (T0 : T ≠ 0) {x : Finset ι → SmoothVectors₄ S (ur X)} (x0 : x ≠ 0)
    (cs : trivialCoefficientCochain x ∈ SmoothInvariantCochains (ur X) w) (d1 : dd (ur X) w (trivialCoefficientCochain x) = 0) (d2 : ds (ur X) w (trivialCoefficientCochain x) = 0) :
    ∃ y, y ≠ 0 ∧ (∀ p, i y p ∈ Z) ∧ ∀ P, i y (P, default) = lf hZ T (x P).1 := by
  have hT : ∀ a u, lf hZ T (X.ρ a u) = g.π1.ρ a (lf hZ T u) := fun a u => lf_mem_HomG hZ T a u
  have ca : ∀ P, (CasimirOnSmoothVectors S (ur X) (x P)) = (w.cas : ℂ) • x P := fun P => by
    have k := kuga_formula_casimir w cs
    rw [d1, d2, map_zero, map_zero, add_zero] at k
    have := congrFun (sub_eq_zero.1 k.symm) (P, default)
    rw [PP_apply₂] at this
    exact this.symm
  have hc : (fun p => lf hZ T ((trivialCoefficientCochain x : Finset ι × δ → SmoothVectors₄ S (ur X)) p).1) ∈ w.RelativeLieCochains g.π1 := lf_comp_mem_chevalleyEilenbergAlgebra hZ T cs
  obtain ⟨y, hy⟩ := (h.range _).2 ⟨hc, fun p => ⟨(lift_eventually_fixed hZ T).mono fun _ e => e _, Sw.intertwiner_mem_smoothVectors hT (x p.1).2, by
    have := Sw.T_Cas (S := S) (σ := g.π1) (T := lf hZ T) hT (x p.1)
    rw [Cas_coe, ca p.1] at this
    refine this.trans ?_
    simp only [Submodule.coe_smul, map_smul]
    rfl⟩⟩
  have ev : ∀ p, i y p = lf hZ T (x p.1).1 := fun p => congrFun hy p
  refine ⟨y, fun e => x0 ?_, fun p => by rw [ev]; exact lift_apply_mem hZ T _, fun P => ev _⟩
  have hm : lf hZ T ∈ BoundedIntertwiners X g.π g.j1 := lf_mem_HomG hZ T
  have l0 : lf hZ T ≠ 0 := fun e => T0 (Subtype.ext (ContinuousLinearMap.ext fun u => Subtype.ext (DFunLike.congr_fun e u)))
  refine funext fun P => Subtype.ext (inj_of hm l0 ?_)
  rw [← ev (P, default), e, map_zero]
  rfl
theorem exJ (lg : HasCompactOpenSubgroupBasis Gf) (hZ : g.π.IrrSub Z) : ∃ (X : SymplecticTransfer.URep G) (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2), T ≠ 0 := by
  obtain ⟨X, hX⟩ := (unitaryFlathProperty_holds (H := g.H) G Gf g.j1 g.j2 (fl g lg) hZ.irreducibleSubrep g.μ (compactApproximateIdentity_irrSub g.compactApproximateIdentity₂ hZ)).1
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 hX
  exact ⟨X, ⟨T, hT⟩, fun e => T0 (congrArg Subtype.val e)⟩
theorem isArchComponent_of_ne_zero {hZ : g.π.IrrSub Z} {X : SymplecticTransfer.URep G} {T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2} (T0 : T ≠ 0) : IsArchComponent g X Z :=
  ⟨lf hZ T, lf_mem_HomG hZ T, fun e => T0 (Subtype.ext (ContinuousLinearMap.ext fun u => Subtype.ext (DFunLike.congr_fun e u))), lift_apply_mem hZ T⟩
theorem contr_of {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (v : ι → ℝ) {x : Finset ι → V} (h : ∑ k, (v k : ℂ) • ff V k x = 0) (P : Finset ι) : ∑ Q, LocallySymmetricDeRham.contr v P Q • L (x Q) = 0 := by
  have e := congrArg L (congrFun h P)
  simp only [Finset.sum_apply, Pi.smul_apply, mE_apply, map_sum, map_smul, Pi.zero_apply, map_zero, Finset.smul_sum, smul_smul] at e
  rw [Finset.sum_comm] at e
  rw [← e]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp only [LocallySymmetricDeRham.contr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul]
theorem sum_contr_smul_eq_zero_of_sum_ff_eq_zero {hZ : g.π.IrrSub Z} {T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2} {x : Finset ι → SmoothVectors₄ S (ur X)} {y : M.Y}
    (yv : ∀ P, i y (P, default) = lf hZ T (x P).1) (v : ι → ℝ) (h : ∑ k, (v k : ℂ) • ff _ k x = 0) (P : Finset ι) :
    ∑ Q, LocallySymmetricDeRham.contr v P Q • i y (Q, default) = 0 := by
  simp only [yv]
  exact contr_of ((lf hZ T).toLinearMap ∘ₗ (SmoothVectors₄ S (ur X)).subtype) v h P
theorem deg_of {hZ : g.π.IrrSub Z} {T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2} {x : Finset ι → SmoothVectors₄ S (ur X)} {y : M.Y}
    (yv : ∀ P, i y (P, default) = lf hZ T (x P).1) {P : Finset ι} (h : x P = 0) : i y (P, default) = 0 := by
  rw [yv, h]
  simp
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator NumberField
open NumberField
open AutomorphicRepresentationsGL (Cusp CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.FlathDecompositionLemmas LocalHarmonicAnalysis SimpleTraceFormula
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)] (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) [DecidableEq (CP E)]
theorem gl_of {Pi : Cusp E (Fin (1 + 1))} (hw : ModularityOverCMFields.W0 Pi) (cor : u.d.cor (u.d.Zs Pi) Pi) {X : SymplecticTransfer.URep (LocallySymmetricDeRham.GiTwo E)}
    (o : IsArchComponent u.d.g X (u.d.Zs Pi)) (w : CP E) : GelfandInvariantsVanish (SmoothVectorActionAtPlace u.S u.top (ur X) w) := by
  obtain ⟨Q, z, z0, q, P, -⟩ := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.fam u.d cuspidalModelComparison_holds LocalHarmonicAnalysis.locAll.2.1 Pi cor.1 X o (w : (UnitaryTraceFormula.A0 E 1).I)
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 q
  have e : UnitaryBaseChange.CuspidalSubspaceClosure.swp ((UnitaryTraceFormula.A0 E 1).φ w) (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) w) (Pi.parC (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) w)) = Pi.parC w := by
    have : ∀ w' : CP E, w' = w → UnitaryBaseChange.CuspidalSubspaceClosure.swp (AutomorphicRepresentationsGL.coE w) w' (Pi.parC w') = Pi.parC w := by rintro _ rfl; exact if_pos rfl
    exact this _ (HeckeWeightCentralChar.infinitePlaceMap_apply_eq_self w)
  rw [e, hw.2.1 w] at P
  exact Gl_of u.S u.top hT (exp_placeLieElement_eq_singleGL u w) T0 z0 P
theorem tt_eq_zero_and_offDiagonal_eq_zero (j : Fin (Fintype.card (CP E))) (w : CP E) : Tw.tt ((u.z.Z j).1 w) = 0 ∧ (u.z.Z j).1 w 0 1 = 0 ∧ (u.z.Z j).1 w 1 0 = 0 :=
  scal_M _ fun t => by
    have m : u.S.ex (u.z.Z j) t ∈ u.z.CentralFlowSubgroup := Subgroup.subset_closure ⟨j, t, rfl⟩
    obtain ⟨s, -, e⟩ := (u.zc _).1 m w
    refine ⟨s, ?_⟩
    have h1 := ExpStabiliserFixed.ex_at u (u.z.Z j) t w
    have h2 := u.r (u.S.ex (u.z.Z j) t) w
    exact h1.symm.trans (h2.trans e)
theorem sum_Y (z : u.ι → ℝ) (w : CP E) : ∑ k ∈ Finset.univ.filter (u.pl · = w), ((z k : ℂ)) • (u.S.Y k).1 w = LocallySymmetricDeRham.noncompactCombination u.S z w := by
  rw [ExteriorAdjointBlocks.vecY_apply₂, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : u.pl k = w
  · rw [if_pos e, Complex.coe_smul]
  · rw [if_neg e, u.plY k w (fun f => e f.symm), smul_zero]
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator NumberField
open NumberField
open AutomorphicRepresentationsGL (Cusp CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.FlathDecompositionLemmas LocalHarmonicAnalysis SimpleTraceFormula
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)] (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) [DecidableEq (CP E)]
theorem Ph_eq_zero_of_scalar {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : Tw V) (Z : M2) (h : Tw.tt Z = 0 ∧ Z 0 1 = 0 ∧ Z 1 0 = 0) : T.LoweringPolynomialOperator Z = 0 := by
  simp [Tw.LoweringPolynomialOperator, h.1, h.2.1, h.2.2]
theorem Ph_sum_smul_eq_zero {π : UnitaryContinuousRep (LocallySymmetricDeRham.GiTwo E)} (gl : ∀ w, GelfandInvariantsVanish (SmoothVectorActionAtPlace u.S u.top π w)) (j : Fin (Fintype.card (CP E))) (w : CP E) :
    (TT u.S u.top π gl w).LoweringPolynomialOperator (∑ k ∈ Finset.univ.filter (u.pl · = w), ((u.z.z j k : ℝ) : ℂ) • (u.S.Y k).1 w) = 0 := by
  rw [sum_Y u (u.z.z j) w, ← u.z.hZ j]
  exact Ph_eq_zero_of_scalar _ _ (tt_eq_zero_and_offDiagonal_eq_zero u j w)
set_option maxHeartbeats 1600000 in
theorem main_u {Pi : Cusp E (Fin (1 + 1))} (hw : ModularityOverCMFields.W0 Pi) : ∃ y k, y ≠ 0 ∧ (∀ p, u.i y p ∈ u.d.Zs Pi) ∧
    (∀ P : Finset u.ι, P.card ≠ k → u.i y (P, default) = 0) ∧ ∀ j P, ∑ Q, contr (u.z.z j) P Q • u.i y (Q, default) = 0 := by
  have cor : u.d.cor (u.d.Zs Pi) Pi := ⟨ArchimedeanCentralAction.archTriv E Pi hw, rfl⟩
  have hZ := (u.glTwoCompatibility.irr _ _ cor).1
  obtain ⟨X, T, T0⟩ := exJ u.glTwoFiniteAdelicGroupProperty hZ
  have o := isArchComponent_of_ne_zero T0
  have gl := gl_of u hw cor o
  obtain ⟨Ti, hTi, Ti0, TZ⟩ := o
  have nf := fun w v hv => noFix u hZ hTi Ti0 TZ w v hv
  have hK : ∀ w (Xm : M2), Xmᴴ = -Xm → ∀ t, u.S.ex (pg u.S u.top w Xm) t ∈ u.S.K := fun w Xm h t => ex_K u _ (fun i => by
    show (sg w Xm i)ᴴ = -sg w Xm i
    by_cases e : i = w
    · subst e; simpa [sg] using h
    · simp [sg, e]) t
  have := u.d.g.hG
  obtain ⟨v', v0', hgd⟩ := exists_ne_zero_forall_spinOne (S := u.S) (hg := u.top) (π := ur X) (gl := gl) hK nf (ex_Kf u.S X u.d.g.μG)
  obtain ⟨x, x0, xd, c1, c2, kk, hzz⟩ := ex_coch (S := u.S) (π := ur X) (pl := u.pl) (plucker₂ := u.plucker₂) u.top u.lie u.plY u.plX gl v0' hgd
  have sk : ∀ (Z : u.S.g) (y : u.κ → ℝ), Z.1 = ∑ a, y a • (u.S.X a).1 → ∀ t, u.S.ex Z t ∈ u.S.K := fun Z y e t =>
    ex_K u Z (fun i => ((u.lie.skew _).1 ⟨y, e⟩).2 i) t
  have cs := trivialCoefficientCochain_mem_Cs u.w u.w1 sk kk
  have d1 := dd_til_eq_zero u.w u.w1 c1
  have d2 := ds_til_eq_zero u.w u.w1 c2
  have t0 := transfer (g := u.d.g) (S := u.S) (w := u.w) (Z := u.d.Zs Pi) (X := X) (i := u.i) hZ u.harm T T0 x0 cs d1 d2
  refine Exists.elim t0 fun y hy => ?_
  have yv := hy.2.2
  refine ⟨y, Fintype.card (CP E), hy.1, hy.2.1, fun P h => ?_, fun j P => ?_⟩
  · exact deg_of yv (xd P h)
  · exact sum_contr_smul_eq_zero_of_sum_ff_eq_zero yv (u.z.z j) (hzz (fun k => (u.z.z j k : ℂ)) fun w => Ph_sum_smul_eq_zero u gl j w) P
end CommutingSl2Cochains
theorem archCoch_holds : ArchimedeanCentralAction.ArchCoch := by
  intro _ _ _ E _ _ _ _ u Pi hw
  classical
  exact CommutingSl2Cochains.main_u u hw
end LocallySymmetricDeRham
end
end
