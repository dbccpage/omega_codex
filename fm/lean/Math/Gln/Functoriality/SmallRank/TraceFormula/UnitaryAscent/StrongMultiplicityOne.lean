import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalTypes
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace UQ
section sat
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {N : ℕ}
theorem spherical_of_iso₂ {ρ ρ' : Rp (GLv (Fin N) v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (s : ρ.Sph) : ρ'.Sph := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, y0, hy⟩ := s
  exact ⟨e y, fun c => y0 (by simpa using c), fun k hk => by rw [← he, hy k hk]⟩
theorem subQ_of_iso {X : Type} [AddCommGroup X] [Module ℂ X] {H : Type} [Group H] {P : Submodule ℂ (H → X)} {ρ ρ' : Rp H}
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (s : AutomorphicComparison.IsSubquotientRep P ρ) : AutomorphicComparison.IsSubquotientRep P ρ' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨A, hA, hr, T, hT, hq⟩ := s
  refine ⟨A, hA, hr, e.toLinearMap ∘ₗ T, ?_, fun g f hf => ?_⟩
  · rw [Submodule.map_comp, hT, Submodule.map_top, LinearEquiv.range]
  · simp [hq g f hf, he]
theorem heckeM_of_iso {ρ ρ' : Rp (GLv (Fin N) v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {α} (a : AutomorphicRepresentationsGL.HeckeM ρ α) : AutomorphicRepresentationsGL.HeckeM ρ' α := by
  obtain ⟨s, z, q, hz⟩ := a
  exact ⟨spherical_of_iso₂ h s, z, subQ_of_iso h q, hz⟩
theorem repIso_symm₆ {H : Type} [Group H] {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g y => by rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]⟩
theorem repIso_trans₅ {H : Type} [Group H] {ρ ρ' ρ'' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h' : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ'') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g y => by simp [he, he']⟩
end sat
section smo
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ}
theorem sat_eq_of_iso {v : Pl k} {ρ ρ' : Rp (GLv (Fin N) v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicTensorProduct.sat ρ = AutomorphicTensorProduct.sat ρ' := by
  have : (fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α ∧ t = AutomorphicRepresentationsGL.ms α) = fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM ρ' α ∧ t = AutomorphicRepresentationsGL.ms α := by
    funext t
    exact propext ⟨fun ⟨α, a, b⟩ => ⟨α, heckeM_of_iso h a, b⟩, fun ⟨α, a, b⟩ => ⟨α, heckeM_of_iso (repIso_symm₆ h) a, b⟩⟩
  unfold AutomorphicTensorProduct.sat
  rw [this]
theorem strong_multiplicity_one₂ (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hN : 0 < N) {P P' : Cusp k (Fin N)} (u : P.Unitary) (u' : P'.Unitary)
    (h : ∀ᶠ w in cofinite, AutomorphicRepresentationsGL.IsIsomorphicRep (P.loc w) (P'.loc w) ∨ ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc w) α ∧ AutomorphicRepresentationsGL.HeckeM (P'.loc w) α) : P = P' := by
  have := hS k {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} (by simpa [AutomorphicTensorProduct.Unit] using u) (by simpa [AutomorphicTensorProduct.Unit] using u') ?_
  · exact eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 this))).2
  filter_upwards [h] with w hw
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  rcases hw with e | ⟨α, a, b⟩
  · exact sat_eq_of_iso e
  · rw [AutomorphicTensorProduct.sat_of_hecke a, AutomorphicTensorProduct.sat_of_hecke b]
theorem strong_multiplicity_one_of_satake_orderings (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hN : 0 < N) {P P' : Cusp k (Fin N)} (u : P.Unitary) (u' : P'.Unitary)
    (h : ∀ᶠ w in cofinite, AutomorphicRepresentationsGL.IsIsomorphicRep (P.loc w) (P'.loc w) ∨ ∃ β : Fin N → ℂ, (∀ α, AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms β → AutomorphicRepresentationsGL.HeckeM (P.loc w) α) ∧
      ∀ α, AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms β → AutomorphicRepresentationsGL.HeckeM (P'.loc w) α) : P = P' :=
  strong_multiplicity_one₂ hS hN u u' (h.mono fun w hw => hw.imp id fun ⟨β, a, b⟩ => ⟨β, a β rfl, b β rfl⟩)
end smo
section jl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
theorem irrD_of_iso_matrixRepOnFin {D : Type} [Ring D] [TopologicalSpace D] {d : ℕ} {r : Dˣ →* Mat d ℂ} {ρ : Rp Dˣ} (s : SymplecticTransfer.Smooth ρ.π)
    (i : SymplecticTransfer.Irred ρ.π) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (matrixRepOnFin r)) : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r := by
  obtain ⟨e, act⟩ : ∃ e : ρ.Y ≃ₗ[ℂ] (Fin d → ℂ), ∀ g y, e (ρ.π g y) = r g *ᵥ e y := by
    obtain ⟨e, he⟩ := h
    exact ⟨e, fun g y => (he g y).trans rfl⟩
  refine ⟨?_, ?_, fun V hV => ?_⟩
  · have : {g : Dˣ | r g = 1} = ⋂ a : Fin d, {g | ρ.π g (e.symm (Pi.single a 1)) = e.symm (Pi.single a 1)} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro c a
        apply e.injective
        rw [act, c, Matrix.one_mulVec]
      · intro c
        ext a b
        have := congrArg e (c b)
        rw [act, LinearEquiv.apply_symm_apply] at this
        have := congrFun this a
        simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [this]
    exact isOpen_iInter_of_finite fun a => s _
  · by_contra c
    have d0 : d = 0 := by omega
    subst d0
    have := i.1
    obtain ⟨a, b, ab⟩ := this
    exact ab (e.injective (Subsingleton.elim _ _))
  · rcases i.2 (V.comap e.toLinearMap) (fun g y hy => by
      show e (ρ.π g y) ∈ V
      rw [act]; exact hV g _ hy) with c | c
    · refine .inl (eq_bot_iff.2 fun x hx => ?_)
      have : e.symm x ∈ V.comap e.toLinearMap := by simpa using hx
      rw [c, Submodule.mem_bot] at this
      simpa using this
    · refine .inr (eq_top_iff.2 fun x _ => ?_)
      have : e.symm x ∈ V.comap e.toLinearMap := by rw [c]; trivial
      have t : e (e.symm x) ∈ V := this
      rwa [LinearEquiv.apply_symm_apply] at t
theorem trace_eq_of_matRp_iso {G : Type} [Group G] {d d' : ℕ} {r : G →* Mat d ℂ} {r' : G →* Mat d' ℂ} (h : AutomorphicRepresentationsGL.IsIsomorphicRep (matrixRepOnFin r) (matrixRepOnFin r'))
    (g : G) : (r g).trace = (r' g).trace := by
  obtain ⟨e, h1⟩ : ∃ e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d' → ℂ), ∀ y, e (r g *ᵥ y) = r' g *ᵥ e y := by
    obtain ⟨e, he⟩ := h
    exact ⟨e, he g⟩
  have a1 : LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' (r g)) = (r g).trace := Matrix.trace_toLin'_eq _
  have a2 : LinearMap.trace ℂ (Fin d' → ℂ) (Matrix.toLin' (r' g)) = (r' g).trace := Matrix.trace_toLin'_eq _
  rw [← a1, ← a2, ← LinearMap.trace_conj' (Matrix.toLin' (r g)) e]
  congr 1
  refine LinearMap.ext fun y => ?_
  have h2 := h1 (e.symm y)
  rw [LinearEquiv.apply_symm_apply] at h2
  simpa [LinearEquiv.conj_apply] using h2
theorem matRp_iso_of_trace_eq {G : Type} [Group G] {d d' : ℕ} {r : G →* Mat d ℂ} {r' : G →* Mat d' ℂ} (h : WeilDeligneTheory.Irred r) (h' : WeilDeligneTheory.Irred r')
    (e : ∀ g, (r g).trace = (r' g).trace) : AutomorphicRepresentationsGL.IsIsomorphicRep (matrixRepOnFin r) (matrixRepOnFin r') := by
  obtain ⟨hd, X, hX⟩ := TameTaylorWilesSystems.GlobalTypeForms.iso_of_tr h h' e
  subst hd
  refine ⟨Matrix.toLinearEquiv' X.val (Units.invertible X), fun g y => ?_⟩
  have y' : ∀ y : Fin d' → ℂ, X.val *ᵥ (r g *ᵥ y) = r' g *ᵥ (X.val *ᵥ y) := fun y => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX g]
  exact y' y
theorem exists_jacquetLanglands_matrix_rep (J : SimpleTraceFormula.LocalJacquetLanglandsTransfer) {w : Pl E} (hw : w ∈ Z.SB) (hc : Algebra.IsCentral (Fv E w) (LocalisedAlgebra 𝔅 w))
    (hd : Module.finrank (Fv E w) (LocalisedAlgebra 𝔅 w) = (2 * n + 1) ^ 2) {σ : Rp (GLv (Fin (2 * n + 1)) w)} (s : AutomorphicRepresentationsGL.SC σ) :
    ∃ (d : ℕ) (r : (LocalisedAlgebra 𝔅 w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧ SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ ∧
    (∀ σ' : Rp (GLv (Fin (2 * n + 1)) w), AutomorphicRepresentationsGL.SC σ' → SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') ∧
    ∀ (d' : ℕ) (r' : (LocalisedAlgebra 𝔅 w)ˣ →* Mat d' ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r' → SimpleTraceFormula.JLs (v := w) (fun g => (r' g).trace) σ → ∀ g, (r' g).trace = (r g).trace := by
  have : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  obtain ⟨d, r, a, b, -, c, e⟩ := J E w (2 * n + 1) (LocalisedAlgebra 𝔅 w) (by omega) (Z.div w hw) hc hd σ s
  exact ⟨d, r, a, b, c, e⟩
theorem jacquetLanglandsSupercuspidal_unique_right (J : SimpleTraceFormula.LocalJacquetLanglandsTransfer) {w : Pl E} (hw : w ∈ Z.SB) (hc : Algebra.IsCentral (Fv E w) (LocalisedAlgebra 𝔅 w))
    (hd : Module.finrank (Fv E w) (LocalisedAlgebra 𝔅 w) = (2 * n + 1) ^ 2) {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} {σ σ' : Rp (GLv (Fin (2 * n + 1)) w)}
    (s : SymplecticTransfer.Smooth ρ.π) (i : SymplecticTransfer.Irred ρ.π) (h : IsJacquetLanglandsSupercuspidal (n := n) ρ σ) (h' : IsJacquetLanglandsSupercuspidal (n := n) ρ σ') : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ' := by
  obtain ⟨sc, d1, r1, e1, j1⟩ := h
  obtain ⟨sc', d2, r2, e2, j2⟩ := h'
  obtain ⟨d, r, -, -, u, t⟩ := exists_jacquetLanglands_matrix_rep Z J hw hc hd sc
  have a := t d1 r1 (irrD_of_iso_matrixRepOnFin s i e1) j1
  have b := trace_eq_of_matRp_iso (repIso_trans₅ (repIso_symm₆ e1) e2)
  refine u σ' sc' ?_
  have : (fun g : (LocalisedAlgebra 𝔅 w)ˣ => (r g).trace) = fun g => (r2 g).trace := funext fun g => ((a g).symm.trans (b g))
  rw [this]; exact j2
theorem jacquetLanglandsSupercuspidal_unique_left (J : SimpleTraceFormula.LocalJacquetLanglandsTransfer) {w : Pl E} (hw : w ∈ Z.SB) (hc : Algebra.IsCentral (Fv E w) (LocalisedAlgebra 𝔅 w))
    (hd : Module.finrank (Fv E w) (LocalisedAlgebra 𝔅 w) = (2 * n + 1) ^ 2) {ρ ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ} {σ : Rp (GLv (Fin (2 * n + 1)) w)}
    (s : SymplecticTransfer.Smooth ρ.π) (i : SymplecticTransfer.Irred ρ.π) (s' : SymplecticTransfer.Smooth ρ'.π) (i' : SymplecticTransfer.Irred ρ'.π) (h : IsJacquetLanglandsSupercuspidal (n := n) ρ σ)
    (h' : IsJacquetLanglandsSupercuspidal (n := n) ρ' σ) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨sc, d1, r1, e1, j1⟩ := h
  obtain ⟨-, d2, r2, e2, j2⟩ := h'
  obtain ⟨d, r, -, -, u, t⟩ := exists_jacquetLanglands_matrix_rep Z J hw hc hd sc
  have q1 := irrD_of_iso_matrixRepOnFin s i e1
  have q2 := irrD_of_iso_matrixRepOnFin s' i' e2
  have a := t d1 r1 q1 j1
  have b := t d2 r2 q2 j2
  exact repIso_trans₅ (repIso_trans₅ e1 (matRp_iso_of_trace_eq q1.2 q2.2 fun g => (a g).trans (b g).symm)) (repIso_symm₆ e2)
end jl
end UQ
end UnitaryBaseChange
