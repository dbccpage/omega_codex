import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.InfiniteComponent
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CuspidalSubspaceClosure
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap SimpleTraceFormula UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : UnitaryBaseChange.Arc (E := E) 𝔅 (2 * n + 1)} {Z : UnitaryBaseChange.Fr E n 𝔅} (d : UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂ A Z)
theorem isArchComponent_congr_ueq {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group Gf] [TopologicalSpace Gf]
    [MeasurableSpace Gf] [LG Gf] {g : Glob G Gf} {X X' : URep G} {Y} (q : UEq X X') (h : IsArchComponent g X' Y) : IsArchComponent g X Y := by
  obtain ⟨e, he⟩ := q
  obtain ⟨T, m, T0, z⟩ := h
  refine ⟨T ∘L e.toContinuousLinearEquiv.toContinuousLinearMap, fun a u => ?_, fun c => T0 (ContinuousLinearMap.ext fun u => ?_),
    fun u => z _⟩
  · show T (e (X.ρ a u)) = _
    rw [he, m a]
    rfl
  · obtain ⟨v, rfl⟩ := e.surjective u
    exact DFunLike.congr_fun c v
include d in
theorem lGrp_finiteAdelicUnits : HasCompactOpenSubgroupBasis (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅) := fun U hU => by
  have hc : Continuous d.q.e.symm := d.q.e.symm.continuous
  have h1 : (d.q.e.symm ⁻¹' U) ∈ 𝓝 (1 : GL (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨J, Jo, Jc, JU⟩ := LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles _ h1
  refine ⟨J.comap d.q.e.toMulEquiv.toMonoidHom, Jo.preimage d.q.e.continuous, ?_, fun x hx => ?_⟩
  · have : ((J.comap d.q.e.toMulEquiv.toMonoidHom : Subgroup _) : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) = d.q.e.symm '' (J : Set _) := by
      ext x
      constructor
      · intro hx
        exact ⟨d.q.e x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        show d.q.e (d.q.e.symm y) ∈ J
        simpa using hy
    rw [this]
    exact Jc.image hc
  · have := JU (show d.q.e x ∈ (J : Set _) from hx)
    simpa using this
theorem lc_of {Pi : Cusp E (Fin (2 * n + 1))} {X : URep A.ArchimedeanGLProduct} (o : IsArchComponent d.g X (d.Zs Pi)) {j : A.I}
    {Y : URep (GL (Fin (2 * n + 1)) ℂ)} (y : BoundedIntertwiners Y (ur X) (UnitaryBaseChange.singleTerm₂ j) ≠ ⊥) :
    ∃ T ∈ BoundedIntertwiners Y d.g.π ((jC (wI A j)).comp (UnitaryBaseChange.MatrixLatticeDatum.sw A j)), T ≠ 0 ∧ ∀ u, T u ∈ d.Zs Pi := by
  obtain ⟨T₀, h₀, T0, hz⟩ := o
  obtain ⟨T₁, h₁, T1⟩ := (Submodule.ne_bot_iff _).1 y
  have inj : Function.Injective T₀ := by
    rcases X.irr (LinearMap.ker T₀.toLinearMap) (ContinuousLinearMap.isClosed_ker T₀) (fun g x hx => by
      have hx' : T₀ x = 0 := hx
      show T₀ (X.ρ g x) = 0
      rw [h₀ g x, hx', map_zero]) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (ContinuousLinearMap.ext fun u => (show T₀ u = 0 from (e ▸ Submodule.mem_top : u ∈ LinearMap.ker T₀.toLinearMap))) T0
  have hS : T₀ ∘L T₁ ∈ BoundedIntertwiners Y d.g.π ((show _ →* GA E (Fin (2 * n + 1)) from d.g.j1).comp (UnitaryBaseChange.singleTerm₂ j)) := fun g u => by
    show T₀ (T₁ (Y.ρ g u)) = _
    rw [h₁ g u]
    exact h₀ _ _
  refine ⟨_, tw1 d j hS, fun e => T1 (ContinuousLinearMap.ext fun u => inj ?_), fun u => hz _⟩
  have e1 : T₀ (T₁ (Y.ρ (d.q.gi j) (Y.ρ (d.q.gi j)⁻¹ u))) = 0 := DFunLike.congr_fun e (Y.ρ (d.q.gi j)⁻¹ u)
  have e2 : Y.ρ (d.q.gi j) (Y.ρ (d.q.gi j)⁻¹ u) = u := by
    rw [← (ur Y).mul]; simp
  rw [e2] at e1
  rw [e1]
  exact (map_zero T₀).symm
end UnitaryBaseChange.CuspidalSubspaceClosure
namespace UnitaryBaseChange.MatrixLatticeDatum
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap SimpleTraceFormula UnitaryBaseChange.CuspidalSubspaceClosure
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : UnitaryBaseChange.Arc (E := E) 𝔅 (2 * n + 1)} {Z : UnitaryBaseChange.Fr E n 𝔅} (d : UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂ A Z)
theorem clSame : ClSame d := fun hB ARC H2 W5 Pi Pi' a t t' wt wt' X o => by
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have := d.lgH
  have := d.lgF
  have B := hB E (2 * n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos
  have hZ' : d.g.π.IrrSub (d.Zs Pi') := (B.2.2.1 _).2 ⟨Pi', t', rfl⟩
  obtain ⟨X', o'⟩ := UnitaryBaseChange.FlathDecompositionLemmas.exX d.g (lGrp_finiteAdelicUnits d) hZ'
  choose Q z z0 q p1 p2 using fam d hB I Pi t X o
  choose Q' z' z0' q' p1' p2' using fam d hB I Pi' t' X' o'
  have u : ∀ j, UEq (Q j) (Q' j) := fun j => by
    have h := lc_of d o (q j)
    have h' := lc_of d o' (q' j)
    have κ : UnitaryBaseChange.MatrixLatticeDatum.sw A j (N := 2 * n + 1) = MonoidHom.id _ ∨ UnitaryBaseChange.MatrixLatticeDatum.sw A j (N := 2 * n + 1) = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) := by
      unfold UnitaryBaseChange.MatrixLatticeDatum.sw
      split_ifs
      · exact .inl rfl
      · exact .inr rfl
    exact W5 ARC H2 E (2 * n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos inferInstance (Q j) (Q' j) Pi Pi'
      (wI A j) (UnitaryBaseChange.MatrixLatticeDatum.sw A j) a t t' (B.2.1 Pi t) (B.2.1 Pi' t') κ wt wt' h h'
  have e := unitaryEquiv_of_forall_factor_hom_ne_bot (MonoidHom.id A.ArchimedeanGLProduct) Function.surjective_id Q X X' (fun j => q j) fun j => hom_ne_bot_of_unitaryEquiv (u j) (q' j)
  exact isArchComponent_congr_ueq e o'
end UnitaryBaseChange.MatrixLatticeDatum
