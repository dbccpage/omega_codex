import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Statements
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.ConjugateRepresentation
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AutomorphicRepresentationsGL (GA Cusp rationalToAdelicGL₄ adelicOuterInvolution cjG)
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumTwistedDual
section irr
variable {H : Type} [Group H] [TopologicalSpace H] {π : UnitaryContinuousRep H}
theorem irr_map {V} (hV : π.IrrSub V) (I : π.E ≃ₗᵢ[ℂ] π.E) (θ : H ≃ₜ* H) (h : ∀ g v, I (π.ρ (θ g) v) = π.ρ g (I v)) :
    π.IrrSub (V.map I.toLinearEquiv.toLinearMap) := by
  have m : ∀ (W : Submodule ℂ π.E) x, x ∈ W.map I.toLinearEquiv.toLinearMap ↔ I.symm x ∈ W := fun W x =>
    ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx => ⟨_, hx, I.apply_symm_apply x⟩⟩
  refine ⟨⟨?_, ?_⟩, fun e => hV.2.1 (eq_bot_iff.2 fun x hx => ?_), fun W le ci => ?_⟩
  · rw [show ((V.map I.toLinearEquiv.toLinearMap : Submodule ℂ π.E) : Set π.E) = I.symm ⁻¹' V from Set.ext (m V)]
    exact hV.1.1.preimage I.symm.continuous
  · rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, hV.1.2 (θ g) y hy, h g y⟩
  · have : I x = 0 := (Submodule.mem_bot ℂ).1 (e.le ⟨x, hx, rfl⟩)
    simpa using this
  · rcases hV.2.2 (W.comap I.toLinearEquiv.toLinearMap) (fun x hx => by simpa using (m V _).1 (le hx))
      ⟨ci.1.preimage I.continuous, fun g x hx => by
        obtain ⟨g, rfl⟩ := θ.surjective g
        show I _ ∈ W
        rw [h]; exact ci.2 g _ hx⟩ with e | e
    · refine .inl (eq_bot_iff.2 fun x hx => ?_)
      have : I.symm x ∈ W.comap I.toLinearEquiv.toLinearMap := by simpa using hx
      rw [e] at this
      simpa using this
    · refine .inr (le_antisymm le ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact (e.ge hy :)
end irr
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cuspConj_val (π : Cusp K (Fin n)) (σ : K ≃+* K) : (π.cj σ).1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) :=
  (AutomorphicRepresentationsGL.isConj_iff σ).1 (π.isConj_cusp_conj σ)
theorem cuspConj_cuspConj (π : Cusp K (Fin n)) (σ : K ≃+* K) (h : ∀ a, σ (σ a) = a) : (π.cj σ).cj σ = π := by
  refine Subtype.ext ?_
  have e : ∀ x : GA K (Fin n), cjG σ (cjG σ x) = x := fun x => by
    have := SimpleTraceFormula.GeometricComparison.galoisConj_galoisConj σ σ x
    rw [show σ.trans σ = RingEquiv.refl K from RingEquiv.ext h, SimpleTraceFormula.GeometricComparison.galoisConj_refl] at this
    exact this
  rw [cuspConj_val, cuspConj_val, ← Submodule.map_comp, ← LinearMap.funLeft_comp,
    show (cjG σ ∘ cjG σ : GA K (Fin n) → _) = id from funext e]
  exact Submodule.map_id _
theorem centralTrivial_cuspConj {c : ℝ} {π : Cusp K (Fin n)} (h : Triv c π) (σ : K ≃+* K) : Triv c (π.cj σ) := h.imp fun s a => ⟨by
  rw [cuspConj_val]; rintro _ ⟨φ, b, rfl⟩ t g
  show φ (cjG σ _) = _ * φ (cjG σ g)
  rw [AutomorphicRepresentationsGL.adelicTransport_mul, AutomorphicRepresentationsGL.adelicTransport_adelicScalar, AutomorphicRepresentationsGL.ideleTransport_archIdele, a.1 φ b], a.2⟩
theorem triv_dual {c : ℝ} {π : Cusp K (Fin n)} (h : Triv c π) : Triv c π.dual := by
  obtain ⟨s, a, b⟩ := h
  refine ⟨-s, π.cen_dual a, ?_⟩
  rw [neg_mul, Complex.exp_neg, b, inv_one]
variable {c : ℝ} [LG (GA K (Fin n))] [Countable (Gam K n c)] {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ]
  {D : Set (GA K (Fin n))} (hD : IsFundamentalDomain (Gam K n c) D μ)
theorem map_fwd {θ I} (hI : IsCompositionOperator (AdelicUnipotentRadicals K n) hD θ I) {V V' : Submodule ℂ (GA K (Fin n) → ℂ)}
    (hV' : ClosedInv (Gam K n c) (AdelicUnipotentRadicals K n) μ D V') (h : ∀ φ ∈ V, φ ∘ θ ∈ V') :
    (fwd (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) V).map I.toLinearEquiv.toLinearMap ≤ fwd (cuspidalL2Space_closed_invariant hD) V' := by
  have : fwd (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) V ≤ (fwd (cuspidalL2Space_closed_invariant hD) V').comap I.toLinearEquiv.toLinearMap :=
    Submodule.topologicalClosure_minimal _ (by
      rintro _ ⟨φ, hφ, rfl⟩
      have m : φ.1 ∘ θ ∈ V' := h _ hφ
      show I (jH (cuspidalL2Space_closed_invariant hD) φ) ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) V'
      rw [hI.fn φ ⟨_, hV'.1 m⟩ rfl]
      exact Submodule.le_topologicalClosure _ ⟨_, m, rfl⟩)
      ((Submodule.isClosed_topologicalClosure _).preimage I.continuous)
  exact Submodule.map_le_iff_le_comap.2 this
theorem th_iff (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) {θ : GA K (Fin n) ≃ₜ* GA K (Fin n)} (σ : K ≃+* K)
    (r : Matrix.GeneralLinearGroup (Fin n) K)
    (hθ : ∀ x, θ x = rationalToAdelicGL₄ K _ r * adelicOuterInvolution (cjG σ x) * (rationalToAdelicGL₄ K _ r)⁻¹) {I} (hI : IsCompositionOperator (AdelicUnipotentRadicals K n) hD θ I)
    {π : Cusp K (Fin n)} (hT : Triv c π) :
    (∀ z ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) π.1, I z ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) π.1) ↔ π.dual.cj σ = π := by
  obtain ⟨r1, -, r3, r4, -⟩ := b K n c μ D hD hn hc
  have tP := centralTrivial_cuspConj (triv_dual hT) σ
  have cr := (r1 π.1).2 ⟨π, rfl, hT⟩
  have crP := (r1 (π.dual.cj σ).1).2 ⟨_, rfl, tP⟩
  have h : ∀ φ ∈ π.1, φ ∘ θ ∈ (π.dual.cj σ).1 := fun φ hφ => by
    rw [cuspConj_val, Cusp.dual_val]
    refine ⟨_, ⟨rt (rationalToAdelicGL₄ K _ r)⁻¹ φ, cr.1.2.1 _ _ hφ, rfl⟩, funext fun x => ?_⟩
    show φ (adelicOuterInvolution (cjG σ x) * (rationalToAdelicGL₄ K _ r)⁻¹) = φ (θ x)
    rw [hθ, mul_assoc]
    exact ((cr.1.1 hφ).2.1 _ (Subgroup.mem_sup_left ⟨r, rfl⟩) _).symm
  have iπ := (r3 _).2 ⟨π, hT, rfl⟩
  have iP := (r3 _).2 ⟨_, tP, rfl⟩
  have im := map_fwd hD hI crP.1 h
  have iI := irr_map iπ I θ hI.int
  have eq := (iP.2.2 _ im iI.1).resolve_left iI.2.1
  constructor
  · intro st
    have e2 := (iπ.2.2 _ (by rintro _ ⟨z, hz, rfl⟩; exact st z hz) iI.1).resolve_left iI.2.1
    exact r4 _ _ tP hT (eq.symm.trans e2)
  · intro e z hz
    have : I z ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) (π.dual.cj σ).1 := im ⟨z, hz, rfl⟩
    rwa [e] at this
end gen
end UnitaryBaseChange.LatticeDatumTwistedDual
namespace UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (d : LatticeDatumChoices₂ A Z)
theorem clTriv : ClTriv (E := E) (n := n) := fun Pi _ h =>
  ⟨0, UnitaryBaseChange.ConjugateCoefficientVector.centralExponent_zero_of_isConjugateSelfDual h, by simp⟩
theorem clTh : ClTh d := fun b I₀ hI Pi hT => by
  have := d.hS.lgA; have := d.cnt; have := d.uh
  refine (LatticeDatumTwistedDual.th_iff (d.hD d.μ) b (Nat.succ_pos _) LatticeDatumChoices₂.two_pos (sg E) _ (fun x => twistingAut_apply d.q x) hI hT).trans ?_
  refine ⟨fun e => ?_, fun e => ?_⟩
  · show Pi.cj (sg E) = Pi.dual
    rw [← LatticeDatumTwistedDual.cuspConj_cuspConj Pi.dual (sg E) (fun a => IsCMField.complexConj_apply_apply _ a), e]
  · have e' : Pi.cj (sg E) = Pi.dual := e
    rw [← e']
    exact LatticeDatumTwistedDual.cuspConj_cuspConj Pi (sg E) (fun a => IsCMField.complexConj_apply_apply _ a)
end UnitaryBaseChange.MatrixLatticeDatum
