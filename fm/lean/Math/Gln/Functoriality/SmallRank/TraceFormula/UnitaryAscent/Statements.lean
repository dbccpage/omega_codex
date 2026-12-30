import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split LocalOddUnitary chosenPlaceAbove₂)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
def LocalComponentsIsomorphismInvariant : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅]
    [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅),
  (∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) (w : Pl E) (ρ ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ), IsSplitLocalComponent₂ M N w ρ → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → IsSplitLocalComponent₂ M N w ρ') ∧
  (∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (N : Submodule ℂ M.Y) (w : Pl E) (ρ ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ), IsUnitsLocalComponent M N w ρ → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → IsUnitsLocalComponent M N w ρ') ∧
  (∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) (v : V E) (hv : ¬ Split v) (σ σ' : Rp (LocalOddUnitary n v)), IsInertLocalComponent Z M N hv σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ' → IsInertLocalComponent Z M N hv σ') ∧
  (∀ (w : Pl E) (ρ ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ) (σ : Rp (GLv (Fin (2 * n + 1)) w)), IsJacquetLanglandsSupercuspidal (n := n) ρ σ → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → IsJacquetLanglandsSupercuspidal (n := n) ρ' σ) ∧
  (∀ (w : Pl E) (hw : w ∉ Z.SB) (σ σ' : Rp (GLv (Fin (2 * n + 1)) w)), AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull hw σ) (Z.pull hw σ') ↔ AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') ∧
  (∀ (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (2 * n + 1))) (w : Pl E) (σ σ' : Rp (GLv (Fin (2 * n + 1)) w)), Pi.IsLoc w σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ' →
    Pi.IsLoc w σ') ∧
  (∀ {H : Type} [Group H] (ρ ρ' ρ'' : Rp H), AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ'' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'') ∧
  (∀ {H : Type} [Group H] (ρ ρ' : Rp H), AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ)
def DirectedPigeonhole : Prop := ∀ (α β : Type) [Preorder α] [IsDirected α (· ≤ ·)] [Nonempty α] (f : α → β) (s : Set β),
  s.Finite → (∀ a, f a ∈ s) → ∃ b ∈ s, ∀ a, ∃ a', a ≤ a' ∧ f a' = b
def JacquetExponentBound : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (i : ℕ), 1 ≤ i → i ≤ n →
  ∀ (ρ : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v).1)) (θ : ℝ) (lam c : ℂ), UnitaryLift.HasJacquetExponentsBoundedBy ρ θ →
  UnitaryLift.IsJacquetModuleEigenvalue ρ (SymplecticTransfer.unipotentRadicalGL (μ3 n i 1 1) _) (SymplecticTransfer.tμ _ _ (μ3 n i 1 1)) (c * (SymplecticTransfer.δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) : ℂ) ^ 2) →
  SymplecticTransfer.δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) = UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) ^ 2 → 0 < UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) →
  ‖c‖ = (‖lam‖ / UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) ^ 2) ^ 2 →
  ‖lam‖ ≤ UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) * SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 ^ (i * θ)
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
def ExistsTypeProjector : Prop := Soft → AdelicMatchingOfLocalMatching → InertPointwiseMatching → InertHeckeMultiplicativity → SimpleTraceFormula.SupercuspidalCoefficients → AllF fun E _ _ _ n 𝔅 _ _ _ _ _ _ Z =>
  ∀ (W : UnitaryTraceComparison.Half E) (u : Pl E) (c : Finset (Pl E)) (MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (MH : Rp (FiniteAdelicUnits₃ E 𝔅)), IsSmoothAdmissibleUnitarisable MG → IsSmoothAdmissibleUnitarisable MH →
  u ∈ W.W → ∀ hu : u ∉ Z.SB, ∀ L : FrameLevel₂ Z, L.Jw u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu) →
  (∀ v, ¬ Split v → ∃ t, Kind (L.Jv v) t) →
  ∀ (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ), u ∉ S → c ⊆ S →
  (∀ w ∈ S, w ∈ W.W ∧ (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π) →
  (∀ w ∈ c, ∃ (hw : w ∉ Z.SB) (σ : Rp (GLv (Fin (2 * n + 1)) w)), AutomorphicRepresentationsGL.SC σ ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Z.pull hw σ)) →
  ∀ a : Fin (2 * n + 1) → ℤ, StrictAnti a → ∃ τ : LevelTestFunction L W, okT u c L τ ∧
    (∀ μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ g : FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ w, w ≠ u → w ≠ cP u → prW w g.1 = 1) →
      Z.gl hu (prW u g.1) = SymplecticTransfer.tμ _ u a → ∀ N, IsIrreducibleSubrepresentation MG N → ∀ y ∈ N ⊓ fx MG L.U, SimpleTraceFormula.opR μ MG τ.f₀ y =
        if ∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w) then (μ.real L.U : ℂ) • hk MG L.U g y else 0) ∧
    ∀ μ : Measure (FiniteAdelicUnits₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ x : FiniteAdelicUnits₃ E 𝔅, (∀ w, w ≠ u → prW w x = 1) →
      Z.gl hu (prW u x) = SymplecticTransfer.tμ _ u a → ∀ N, IsIrreducibleSubrepresentation MH N → ∀ y ∈ N ⊓ fx MH L.J, SimpleTraceFormula.opR μ MH τ.φ₀ y =
        if ∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w) then (μ.real L.J : ℂ) • hk MH L.J x y else 0
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange

theorem ida : TwistedTraceIdentity := by
  intro hC hAM hLM hS E _ _ n 𝔅 _ _ _ _ _ A Z l hU hn hL c MG MH I ε hε hc hG hH
  refine ⟨hc, fun W u _ => ?_⟩
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have hp : (∏ i, ((2 * n + 1).choose (A.p i) : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.cast_ne_zero.2 (Nat.choose_pos (by
      unfold Arc.p
      exact (Finset.card_filter_le _ _).trans (by simp))).ne'
  have hI : 0 < Fintype.card A.I := by
    have : Nonempty (InfinitePlace E) := inferInstance
    obtain ⟨w⟩ := this
    obtain ⟨i, -⟩ := A.bij.2 w
    exact Fintype.card_pos_iff.2 ⟨i⟩
  refine ⟨hG.1, hH.1, div_ne_zero (mul_ne_zero hε0 (pow_ne_zero _ two_ne_zero)) hp, hH.2.2.1, hH.2.1,
    fun μ h => (hG.2 μ h).1, fun μ h => (hH.2.2.2 μ h).1, ?_⟩
  intro μG μH hμG hμH L τ hok
  obtain ⟨hRG, hG'⟩ := hG.2 μG hμG
  obtain ⟨hRH, hH'⟩ := hH.2.2.2 μH hμH
  rw [hG' W u L τ hok, hH' W u L τ hok]
  obtain ⟨ho, hcpt, hlev, hlf, hlφ, -, -, hmt⟩ := hAM hLM hS E n 𝔅 A Z hU hn L W τ
  have hK := hC E 𝔅 (2 * n + 1) A (by omega) (odd_two_mul_add_one n) hU hL μH μG hμH hRH hμG hRG L.J τ.f τ.φ l.χ
    ho hcpt hlev hlf.1 hlf.2 hlφ.1 hlφ.2 (fun γ hγ hh => hmt γ hγ.1.separable hγ.2.1 hh)
  have e1 : μG.real {g : FiniteAdelicUnitaryGroup₃ E 𝔅 | g.1 ∈ L.J} = μG.real (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := rfl
  have e2 : (2 : ℂ) ^ ((2 * n + 1) * Fintype.card A.I) = 2 * 2 ^ ((2 * n + 1) * Fintype.card A.I - 1) := by
    rw [← pow_succ']; congr 1
    have : 0 < (2 * n + 1) * Fintype.card A.I := Nat.mul_pos (by omega) hI
    omega
  rw [e1] at hK
  rw [e2]
  field_simp
  linear_combination (ε ^ 2) * hK + (∏ i, ((2 * n + 1).choose (A.p i) : ℂ)) * μG.real (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) *
    A.TwistedGeometricSum μH l.χ τ.φ * hε

end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
def ExistsFormWithTypes : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅]
  [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (l : AlgebraicWeight A)
  (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)), UnitaryLift.Unr E → 1 ≤ n → (∀ i p, A.sg i p = 1) →
  IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M → ∀ (T : Finset (Pl E)) (w₀ : Pl E) (d : Pl E → ℕ) (r : ∀ w, (LocalisedAlgebra 𝔅 w)ˣ →* Mat (d w) ℂ),
  (∀ w ∈ T, cP w ≠ w ∧ cP w ∉ T) → cP w₀ ≠ w₀ → w₀ ∉ T → cP w₀ ∉ T →
  (∀ w ∈ T, 0 < d w ∧ IsOpen {g | r w g = 1}) →
  ∃ N, IsIrreducibleSubrepresentation M N ∧ IsSphericalAtNonsplitPlaces Z M N ∧ ∀ w ∈ T, ∃ ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ, IsSplitLocalComponent₂ M N w ρ ∧
    ∃ t : (Fin (d w) → ℂ) →ₗ[ℂ] ρ.Y, t ≠ 0 ∧ ∀ k ∈ Z.K w, ∀ y, t (r w k *ᵥ y) = ρ.π k (t y)
end UnitaryBaseChange
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnitaryBaseChange.FlathDecompositionLemmas
theorem pack {Gf : Type} [Group Gf] (M : AutomorphicComparison.Rp Gf) {J : Type} [AddCommGroup J] [Module ℂ J]
    (R : Representation ℂ Gf J) (hR : SymplecticTransfer.Irred R) {m : ℕ} (hm : 0 < m) (Φ : Fin m → J →ₗ[ℂ] M.Y)
    (eq : ∀ j x T, Φ j (R x T) = M.π x (Φ j T)) (ind : ∀ T : Fin m → J, ∑ j, Φ j (T j) = 0 → T = 0)
    (k₀ : J →ₗ[ℂ] J) (kk : ∀ T, k₀ (k₀ T) = T) (θf : Gf → Gf) (kx : ∀ x T, k₀ (R x T) = R (θf x) (k₀ T))
    (I : Module.End ℂ M.Y) (s : Matrix (Fin m) (Fin m) ℂ) (hI : ∀ j T, I (Φ j T) = ∑ j', s j' j • Φ j' (k₀ T)) :
    ∃ (N : Submodule ℂ M.Y) (k : Module.End ℂ M.Y) (e : Fin m → M.Y →ₗ[ℂ] M.Y), IsIrreducibleSubrepresentation M N ∧
      (∀ y ∈ N, k y ∈ N ∧ k (k y) = y ∧ ∀ x, k (M.π x y) = M.π (θf x) (k y)) ∧
      (∀ j x, ∀ y ∈ N, e j (M.π x y) = M.π x (e j y)) ∧
      (∀ y : Fin m → M.Y, (∀ j, y j ∈ N) → ∑ j, e j (y j) = 0 → y = 0) ∧
      (∀ j, ∀ y ∈ N, I (e j y) = ∑ j', s j' j • e j' (k y)) ∧ ⨆ j, N.map (e j) = ⨆ j, LinearMap.range (Φ j) := by
  let j0 : Fin m := ⟨0, hm⟩
  have inj : Function.Injective (Φ j0) := (injective_iff_map_eq_zero _).2 fun T e => by
    have := ind (Pi.single j0 T) (by
      rw [Finset.sum_eq_single j0 (fun b _ hb => by simp [hb]) (by simp)]; simpa using e)
    simpa using congrFun this j0
  obtain ⟨L, hL⟩ := (Φ j0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have hLy : ∀ T, L (Φ j0 T) = T := fun T => LinearMap.congr_fun hL T
  have := hR.1
  refine ⟨LinearMap.range (Φ j0), Φ j0 ∘ₗ k₀ ∘ₗ L, fun j => Φ j ∘ₗ L, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨T, T0⟩ := exists_ne (0 : J)
    exact (Submodule.ne_bot_iff _).2 ⟨_, ⟨T, rfl⟩, fun e => T0 (inj (e.trans (map_zero _).symm))⟩
  · rintro g _ ⟨T, rfl⟩; exact ⟨R g T, eq _ _ _⟩
  · intro N' le inv
    rcases hR.2 (N'.comap (Φ j0)) (fun h T hT => by
      show Φ j0 _ ∈ N'; rw [eq]; exact inv _ _ hT) with e | e
    · refine .inl (eq_bot_iff.2 fun y hy => ?_)
      obtain ⟨T, rfl⟩ := le hy
      have : T ∈ N'.comap (Φ j0) := hy
      rw [e] at this
      simp [(Submodule.mem_bot ℂ).1 this]
    · refine .inr (le_antisymm le ?_)
      rintro _ ⟨T, rfl⟩
      exact (show T ∈ N'.comap (Φ j0) by rw [e]; trivial)
  · rintro _ ⟨T, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_, fun x => ?_⟩
    · simp [hLy, kk]
    · simp only [LinearMap.comp_apply, ← eq, hLy, kx]
  · rintro j x _ ⟨T, rfl⟩
    simp only [LinearMap.comp_apply, ← eq, hLy]
  · intro y hy e
    choose T hT using hy
    have := ind T (by
      simpa only [LinearMap.comp_apply, ← hT, hLy] using e)
    exact funext fun j => by rw [← hT, this]; simp
  · rintro j _ ⟨T, rfl⟩
    simp only [LinearMap.comp_apply, hLy, hI]
  · refine le_antisymm (iSup_mono fun j => ?_) (iSup_mono fun j => ?_)
    · rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩; exact ⟨L (Φ j0 T), rfl⟩
    · rintro _ ⟨T, rfl⟩; exact ⟨Φ j0 T, ⟨T, rfl⟩, by simp [hLy]⟩
def lif {W Y C : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup C] [Module ℂ C]
    (i : Y →ₗ[ℂ] C) (inj : Function.Injective i) (A : W →ₗ[ℂ] C) (h : ∀ x, A x ∈ LinearMap.range i) : W →ₗ[ℂ] Y :=
  (LinearEquiv.ofInjective i inj).symm.toLinearMap ∘ₗ A.codRestrict _ h
theorem apply_lif_eq {W Y C : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup C] [Module ℂ C]
    (i : Y →ₗ[ℂ] C) (inj : Function.Injective i) (A : W →ₗ[ℂ] C) (h : ∀ x, A x ∈ LinearMap.range i) (x) :
    i (lif i inj A h x) = A x := by
  have := (LinearEquiv.ofInjective i inj).apply_symm_apply (A.codRestrict _ h x)
  exact congrArg Subtype.val this
end UnitaryBaseChange.FlathDecompositionLemmas
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnitaryBaseChange.FlathDecompositionLemmas
section
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {π : UnitaryContinuousRep H} {V : Submodule ℂ π.E}
  (hV : π.IrrSub V) {X : URep G1}
def lf (T : JSp X (ur hV.irreducibleSubrep) j1 j2) : X.E →L[ℂ] π.E := V.subtypeL ∘L T.1
theorem lf_mem_HomG (T : JSp X (ur hV.irreducibleSubrep) j1 j2) : lf hV T ∈ BoundedIntertwiners X π j1 := fun g u => congrArg Subtype.val (T.2.1 g u)
theorem lift_apply_mem (T : JSp X (ur hV.irreducibleSubrep) j1 j2) (u) : lf hV T u ∈ V := (T.1 u).2
theorem lift_eventually_fixed (T : JSp X (ur hV.irreducibleSubrep) j1 j2) : ∀ᶠ h in 𝓝 (1 : G2), ∀ u, π.ρ (j2 h) (lf hV T u) = lf hV T u :=
  T.2.2.mono fun _ e u => congrArg Subtype.val (e u)
theorem lift_add₂ (T T' : JSp X (ur hV.irreducibleSubrep) j1 j2) : lf hV (T + T') = lf hV T + lf hV T' := rfl
theorem lift_smul₂ (c : ℂ) (T : JSp X (ur hV.irreducibleSubrep) j1 j2) : lf hV (c • T) = c • lf hV T := rfl
def dn (j : X.E →L[ℂ] π.E) (h : j ∈ JSp X π j1 j2) (hv : ∀ u, j u ∈ V) : JSp X (ur hV.irreducibleSubrep) j1 j2 :=
  ⟨j.codRestrict V hv, fun g u => Subtype.ext (h.1 g u), h.2.mono fun _ e u => Subtype.ext (e u)⟩
theorem lf_dn_eq_self (j : X.E →L[ℂ] π.E) (h) (hv) : lf hV (dn hV j h hv : JSp X (ur hV.irreducibleSubrep) j1 j2) = j := rfl
variable [MeasurableSpace H] [OpensMeasurableSpace H] in
theorem pk [IsTopologicalGroup H] (f : Fl j1 j2) {μ : Measure H} [IsFiniteMeasureOnCompacts μ] (ca : CompactApproximateIdentity π μ) {T}
    (hT : T ∈ BoundedIntertwiners X π j1) (T0 : T ≠ 0) (TV : ∀ u, T u ∈ V) : ∃ ip, FlathSmoothTensorDecomposition f.toGen2 (ur hV.irreducibleSubrep) X ip := by
  let up : JSp X (ur hV.irreducibleSubrep) j1 j2 →ₗ[ℂ] JSp X π j1 j2 :=
    { toFun := fun j => ⟨lf hV j, lf_mem_HomG hV j, lift_eventually_fixed hV j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have adm : SymplecticTransfer.Admis (UnitaryMultiplicityRepresentation f.toGen2 X (ur hV.irreducibleSubrep)) := ⟨smooth_JRep _ _ _, fun J Jo => by
    obtain ⟨W, fd, hW⟩ := (admissible_JRep f ca X).2 J Jo
    refine ⟨W.comap up, @FiniteDimensional.of_injective _ _ _ _ _ _ _ _ (up.restrict (q := W) fun _ h => h)
      (fun a b e => ?_) fd,
      fun j hj => hW _ fun k hk => Subtype.ext (ContinuousLinearMap.ext fun u =>
        congrArg (fun t : JSp X (ur hV.irreducibleSubrep) j1 j2 => (t.1 u).1) (hj k hk))⟩
    exact Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun u => Subtype.ext
      (congrArg (fun t : W => t.1.1 u) e)))⟩
  exact flath_of f.toGen2 f.lg hV.irreducibleSubrep X (JSp_ne_bot_of_HomG_ne_bot f.toGen2 f.lg ((Submodule.ne_bot_iff _).2
    ⟨T.codRestrict V TV, fun g u => Subtype.ext (hT g u), fun e => T0 (ContinuousLinearMap.ext fun u =>
      congrArg (fun t : X.E →L[ℂ] V => (t u).1) e)⟩)) adm
variable {f : Gen2 j1 j2} {ip} (P : FlathSmoothTensorDecomposition f (ur hV.irreducibleSubrep) X ip)
include P
theorem adjoint_lift_lift (T T' : JSp X (ur hV.irreducibleSubrep) j1 j2) (u) : adjoint (lf hV T) (lf hV T' u) = ip T T' • u :=
  ext_inner_left ℂ fun u' => by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    exact P.inner_eq T T' u' u
theorem eq_zero_of_lf_eq_zero {T : JSp X (ur hV.irreducibleSubrep) j1 j2} (h : T ≠ 0) {u} (e : lf hV T u = 0) : u = 0 := by
  have := adjoint_lift_lift hV P T T u
  rw [e, map_zero] at this
  have c : ip T T ≠ 0 := fun z => by
    have := P.pd.1 T h
    rw [z] at this; simp at this
  exact (smul_eq_zero.1 this.symm).resolve_left c
theorem expand {Q : Type} [Finite Q] (lg : HasCompactOpenSubgroupBasis G2) (c : Q → π.E) (hc : ∀ p, c p ∈ V) (hs : ∀ p, c p ∈ OpenFixedVectors π j2) :
    ∃ (m : ℕ) (e : Fin m → JSp X (ur hV.irreducibleSubrep) j1 j2), ∀ p, ∑ a, lf hV (e a) (adjoint (lf hV (e a)) (c p)) = c p := by
  have := hV.irreducibleSubrep.cpl
  have ad : ∀ (j : X.E →L[ℂ] hV.irreducibleSubrep.E) (x : hV.irreducibleSubrep.E), adjoint (V.subtypeL ∘L j) x.1 = adjoint j x := fun j x =>
    ext_inner_left ℂ fun u => by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; rfl
  obtain ⟨J, Jo, -, hJ⟩ := lg _ (eventually_all.2 hs)
  obtain ⟨m, e, -, h1, -, h2⟩ := P.basis J Jo
  refine ⟨m, e, fun p => ?_⟩
  have := congrArg V.subtype (h2 ⟨c p, hc p⟩ fun k hk => Subtype.ext (hJ hk p))
  rw [map_sum] at this
  exact .trans (Finset.sum_congr rfl fun b _ => congrArg _ (ad (e b).1 ⟨c p, hc p⟩)) this
theorem exists_nonzero_intertwiner_of_occurs (lg : HasCompactOpenSubgroupBasis G2) {X' : URep G1} {T} (hT : T ∈ BoundedIntertwiners X' π j1) (T0 : T ≠ 0) (TV : ∀ u, T u ∈ V) :
    ∃ R : X'.E →L[ℂ] X.E, R ≠ 0 ∧ ∀ a u, R (X'.ρ a u) = X.ρ a (R u) := by
  obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 (JSp_ne_bot_of_HomG_ne_bot f lg (π := ur hV.irreducibleSubrep) (E := X') ((Submodule.ne_bot_iff _).2
    ⟨T.codRestrict V TV, fun g u => Subtype.ext (hT g u), fun e => T0 (ContinuousLinearMap.ext fun u =>
      congrArg (fun t : X'.E →L[ℂ] V => (t u).1) e)⟩))
  obtain ⟨u, hu⟩ : ∃ u, S u ≠ 0 := by
    by_contra! h; exact S0 (ContinuousLinearMap.ext h)
  let S' : JSp X' (ur hV.irreducibleSubrep) j1 j2 := ⟨S, hS⟩
  obtain ⟨m, e, he⟩ := expand hV P lg (fun _ : Unit => lf hV S' u) (fun _ => lift_apply_mem hV S' u)
    fun _ => (lift_eventually_fixed hV S').mono fun _ h => h u
  have x0 : lf hV S' u ≠ 0 := fun z => hu (Subtype.ext z)
  obtain ⟨a, ha⟩ : ∃ a, adjoint (lf hV (e a)) (lf hV S' u) ≠ 0 := by
    by_contra! h
    exact x0 (by simpa [h] using (he ()).symm)
  refine ⟨adjoint (lf hV (e a)) ∘L lf hV S', fun z => ha (by simpa using DFunLike.congr_fun z u), fun g v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, lf_mem_HomG hV S' g v]
  exact adj_tw _ _ _ (lf_mem_HomG hV (e a) g) _
end
theorem equiv_of_nonzero_intertwiner {G : Type} [Group G] [TopologicalSpace G] {X X' : URep G} {R : X'.E →L[ℂ] X.E} (R0 : R ≠ 0)
    (hR : ∀ a u, R (X'.ρ a u) = X.ρ a (R u)) : UEq X' X := by
  obtain ⟨c, -, hc⟩ := hom_inner (A := X') (π := ur X) (j := MonoidHom.id G) (T := R) (T' := R) hR hR
  obtain ⟨u, hu⟩ : ∃ u, R u ≠ 0 := by
    by_contra! h; exact R0 (ContinuousLinearMap.ext h)
  have hn : ∀ v, (‖R v‖ ^ 2 : ℝ) = c.re * ‖v‖ ^ 2 := fun v => by
    have := congrArg Complex.re (hc v v)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    simpa [← Complex.ofReal_pow] using this
  have c0 : 0 < c.re := by
    have := hn u
    have a1 : 0 < ‖R u‖ ^ 2 := by positivity
    have a2 : 0 ≤ ‖u‖ ^ 2 := by positivity
    by_contra! h
    nlinarith
  set t := Real.sqrt c.re
  have t0 : 0 < t := Real.sqrt_pos.2 c0
  have tt : t * t = c.re := Real.mul_self_sqrt c0.le
  let r : X'.E →ₗᵢ[ℂ] X.E := ⟨((t⁻¹ : ℝ) : ℂ) • R.toLinearMap, fun v => by
    show ‖((t⁻¹ : ℝ) : ℂ) • R v‖ = ‖v‖
    rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg t0.le]
    have : ‖R v‖ = t * ‖v‖ := by
      rw [← abs_of_nonneg (norm_nonneg (R v)), ← abs_of_nonneg (mul_nonneg t0.le (norm_nonneg v)), ← sq_eq_sq_iff_abs_eq_abs,
        hn, mul_pow, sq t, tt]
    rw [this, inv_mul_cancel_left₀ t0.ne']⟩
  have rr : ∀ a v, r (X'.ρ a v) = X.ρ a (r v) := fun a v => by
    show ((t⁻¹ : ℝ) : ℂ) • R _ = X.ρ a (((t⁻¹ : ℝ) : ℂ) • R v)
    rw [hR, map_smul]
  have := X'.nontriv
  have sj : Function.Surjective r := by
    rcases X.irr (LinearMap.range r.toLinearMap) (by rw [LinearMap.coe_range]; exact r.isometry.isClosedEmbedding.isClosed_range) (by
      rintro g _ ⟨v, rfl⟩; exact ⟨X'.ρ g v, rr g v⟩) with e | e
    · obtain ⟨v, hv⟩ := exists_ne (0 : X'.E)
      have : r v ∈ LinearMap.range r.toLinearMap := ⟨v, rfl⟩
      rw [e] at this
      exact (hv (r.injective (((Submodule.mem_bot ℂ).1 this).trans (map_zero _).symm))).elim
    · exact fun y => (show y ∈ LinearMap.range r.toLinearMap by rw [e]; trivial)
  exact ⟨LinearIsometryEquiv.ofSurjective r sj, rr⟩
theorem twist {G : Type} [Group G] [TopologicalSpace G] {X : URep G} (θ : G → G) (θθ : ∀ a, θ (θ a) = a)
    {R : X.E →L[ℂ] X.E} (R0 : R ≠ 0) (hR : ∀ a u, R (X.ρ (θ a) u) = X.ρ a (R u))
    (inj : ∀ u, R u = 0 → u = 0) :
    ∃ J : X.E →L[ℂ] X.E, (∀ u, J (J u) = u) ∧ ∀ a u, J (X.ρ (θ a) u) = X.ρ a (J u) := by
  obtain ⟨l, hl⟩ := WhittakerFunctionals.schur_op X (R ∘L R) fun g x => by
    show R (R _) = X.ρ g (R (R x))
    have h1 := hR (θ g) x
    rw [θθ] at h1
    rw [h1, ← hR g (R x)]
  obtain ⟨u, hu⟩ : ∃ u, R u ≠ 0 := by
    by_contra! h; exact R0 (ContinuousLinearMap.ext h)
  have l0 : l ≠ 0 := fun z => hu (inj _ (by simpa [z] using hl u))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq l⁻¹ (n := 2) (by norm_num)
  refine ⟨a • R, fun v => ?_, fun g v => ?_⟩
  · have : R (R v) = l • v := hl v
    simp only [ContinuousLinearMap.smul_apply, map_smul, this, smul_smul]
    rw [show a * (a * l) = a ^ 2 * l by ring, ha, inv_mul_cancel₀ l0, one_smul]
  · simp only [ContinuousLinearMap.smul_apply, map_smul, hR]
end UnitaryBaseChange.FlathDecompositionLemmas
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open scoped Kronecker
open Matrix
namespace UnitaryBaseChange.FlathDecompositionLemmas
theorem matrixTensorOperator_comp {J E E' : Type} [Fintype J] [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    (T : E →ₗ[ℂ] E') {M : E →ₗ[ℂ] E} {M' : E' →ₗ[ℂ] E'} (h : ∀ v, T (M v) = M' (T v)) (B : Matrix J J ℂ) (c : J → E) :
    matrixTensorOperator B M' (fun p => T (c p)) = fun p => T (matrixTensorOperator B M c p) := funext fun p => by
  simp only [UnitaryBaseChange.SmoothVectorEstimates.matrixTensorOperator_apply, map_sum, map_smul, h]
section
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
  {π π' : UnitaryContinuousRep G}
theorem co_map (T : π.E →ₗ[ℂ] π'.E) (h : ∀ x v, T (π.ρ x v) = π'.ρ x (T v)) {c} (hc : c ∈ w.RelativeLieCochains π) :
    (fun p => T (c p)) ∈ w.RelativeLieCochains π' := (UnitaryBaseChange.SmoothVectorEstimates.mem_Co w).2 fun k hk => by
  rw [matrixTensorOperator_comp T (M := UnitaryBaseChange.SmoothVectorEstimates.rE π k) (M' := UnitaryBaseChange.SmoothVectorEstimates.rE π' k) (fun v => h k v), (UnitaryBaseChange.SmoothVectorEstimates.mem_Co w).1 hc k hk]
variable (T : π.E →L[ℂ] π'.E) (h : ∀ x v, T (π.ρ x v) = π'.ρ x (T v))
include h
theorem smoothVector_map {v} (hv : S.SmV π v) : S.SmV π' (T v) := fun x => by
  obtain ⟨F, hF, e⟩ := hv x
  exact ⟨fun a => T (F a), (T.restrictScalars ℝ).contDiff.comp hF, e.mono fun y ey => by rw [← h, ey]⟩
theorem DL_map_intertwiner {v} (hv : v ∈ UnitaryBaseChange.SmoothVectorEstimates.SmoothVectors₄ S π) (Z) : S.DL π' Z (T v) = T (S.DL π Z v) := by
  have := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (UnitaryBaseChange.SmoothVectorEstimates.hD0 hv Z)
  refine HasDerivAt.deriv (this.congr_of_eventuallyEq (.of_forall fun t => ?_))
  exact (h _ v).symm
theorem casimir_eigenvector_map_intertwiner {v} (hv : v ∈ UnitaryBaseChange.SmoothVectorEstimates.SmoothVectors₄ S π) {c : ℂ}
    (e : ∑ j, S.DL π (S.Y j) (S.DL π (S.Y j) v) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) v) = c • v) :
    ∑ j, S.DL π' (S.Y j) (S.DL π' (S.Y j) (T v)) - ∑ a, S.DL π' (S.X a) (S.DL π' (S.X a) (T v)) = c • T v := by
  simp only [DL_map_intertwiner T h hv, DL_map_intertwiner T h (UnitaryBaseChange.SmoothVectorEstimates.DL_mem_smooth hv _)]
  rw [← map_smul, ← e, map_sub, map_sum, map_sum]
end
end UnitaryBaseChange.FlathDecompositionLemmas
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open EisensteinContinuation.N
namespace UnitaryBaseChange.FlathDecompositionLemmas
section
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
theorem e_j1 (a) : g.e (g.j1 a) = (a, 1) := g.e.apply_symm_apply (a, 1)
theorem e_j2 (a) : g.e (g.j2 a) = (1, a) := g.e.apply_symm_apply (1, a)
theorem j1_cont : Continuous g.j1 := g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem j2_cont : Continuous g.j2 := g.e.symm.continuous.comp (continuous_const.prodMk continuous_id)
theorem j12 (x : g.H) : x = g.j1 (g.e x).1 * g.j2 (g.e x).2 := g.e.injective (by simp [e_j1, e_j2])
theorem j_comm (a b) : g.j1 a * g.j2 b = g.j2 b * g.j1 a := g.e.injective (by simp [e_j1, e_j2])
theorem fl (lg : HasCompactOpenSubgroupBasis Gf) : Fl g.j1 g.j2 :=
  { c1 := j1_cont g, c2 := j2_cont g, comm := j_comm g, surj := fun h => ⟨_, _, j12 g h⟩, lg := lg
    nb := fun J Jo => mem_of_superset (((Jo.preimage continuous_snd).preimage g.e.continuous).mem_nhds
      (by simp [J.one_mem])) fun h hh => ⟨_, _, hh, j12 g h⟩ }
theorem I_sq {I₀} (hI : IsCompositionOperator g.𝒩 g.hD g.θ I₀) (v) : I₀ (I₀ v) = v := by
  refine (denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := g.𝒩) g.hD)).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [hI.fn f ⟨_, SimpleTraceFormula.SimpleTraceFormulaKernel.memθ g.hD g.aut f.2⟩ rfl, hI.fn _ f (funext fun x => by simp [g.θθ])]
variable {s₀ : G} {θf : Gf → Gf} (hT : g.Th S s₀ θf)
include hT
theorem θf_one : θf 1 = 1 := by
  have := (hT.1 1).symm
  simpa using congrArg Prod.snd this
theorem θ_j1 (b) : g.θ (g.j1 b) = g.j1 (s₀ * S.θ b * s₀⁻¹) := g.e.injective (by
  rw [hT.1, e_j1, e_j1]; simp [θf_one g hT])
theorem θ_j2 (b) : g.θ (g.j2 b) = g.j2 (θf b) := g.e.injective (by
  rw [hT.1, e_j2, e_j2]; simp)
theorem θf_θf (b) : θf (θf b) = b := by
  have := g.θθ (g.j2 b)
  rw [θ_j2 g hT, θ_j2 g hT] at this
  simpa [e_j2] using congrArg (fun x => (g.e x).2) this
theorem θf_cont : Continuous θf := by
  have : θf = fun b => (g.e (g.θ (g.j2 b))).2 := funext fun b => by rw [θ_j2 g hT, e_j2]
  rw [this]
  exact continuous_snd.comp (g.e.continuous.comp (g.θ.continuous.comp (j2_cont g)))
def M0 (I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E) (s₀ : G) : g.π.E →L[ℂ] g.π.E :=
  I₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L (g.π.ρ (g.j1 s₀)).toContinuousLinearEquiv.toContinuousLinearMap
omit hT in
theorem M0_ap (I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E) (s₀ : G) (v) : M0 g I₀ s₀ v = I₀ (g.π.ρ (g.j1 s₀) v) := rfl
variable {I₀} (hI : IsCompositionOperator g.𝒩 g.hD g.θ I₀)
include hI
theorem I_tw (x v) : I₀ (g.π.ρ x v) = g.π.ρ (g.θ x) (I₀ v) := by
  have := hI.int (g.θ x) v
  rwa [g.θθ] at this
theorem M0_alt (v) : M0 g I₀ s₀ v = g.π.ρ (g.j1 s₀) (I₀ v) := by
  rw [M0_ap, I_tw g hT hI, θ_j1 g hT, S.θK _ hT.2.1]; simp
theorem M_j1 (a v) : M0 g I₀ s₀ (g.π.ρ (g.j1 a) v) = g.π.ρ (g.j1 (S.θ a)) (M0 g I₀ s₀ v) := by
  have s2 := hT.2.2
  have si : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_left s2
  rw [M0_ap, ← g.π.mul, ← map_mul, I_tw g hT hI, θ_j1 g hT, M0_alt g hT hI, ← g.π.mul, ← map_mul, map_mul S.θ, S.θK _ hT.2.1]
  congr 3
  rw [si, ← mul_assoc, s2, one_mul]
theorem M_j2 (b v) : M0 g I₀ s₀ (g.π.ρ (g.j2 b) v) = g.π.ρ (g.j2 (θf b)) (M0 g I₀ s₀ v) := by
  rw [M0_ap, ← g.π.mul, j_comm, g.π.mul, I_tw g hT hI, θ_j2 g hT]; rfl
theorem M_sq (v) : M0 g I₀ s₀ (M0 g I₀ s₀ v) = v := by
  rw [M0_ap, M0_alt g hT hI, ← g.π.mul, ← map_mul, hT.2.2, map_one, g.π.one, I_sq g hI]
end
end UnitaryBaseChange.FlathDecompositionLemmas
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnitaryBaseChange.FlathDecompositionLemmas
theorem compactApproximateIdentity_irrSub {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [SecondCountableTopology H] {μ : Measure H} [IsFiniteMeasureOnCompacts μ] {π : UnitaryContinuousRep H} (ca : CompactApproximateIdentity π μ) {V}
    (hV : π.IrrSub V) : CompactApproximateIdentity (ur hV.irreducibleSubrep) μ := fun U hU => by
  obtain ⟨α, c, cs, sp, nn, one, K⟩ := ca U hU
  refine ⟨α, c, cs, sp, nn, one, ?_⟩
  have := hV.irreducibleSubrep.cpl
  have ic : Integrable (fun x => (α x : ℂ)) μ := (Complex.continuous_ofReal.comp c).integrable_of_hasCompactSupport
    (cs.comp_left (g := Complex.ofReal) rfl)
  have key : ∀ v : V, ((∫ x, (α x : ℂ) • (ur hV.irreducibleSubrep).ρ x v ∂μ : V) : π.E) = ∫ x, (α x : ℂ) • π.ρ x v.1 ∂μ := fun v => by
    have := V.subtypeL.integral_comp_comm ((ur hV.irreducibleSubrep).op_int ic v)
    exact this.symm
  have h1 := K.comp_clm V.subtypeL
  have hm : ∀ v : V, ((fun v : π.E => ∫ x, (α x : ℂ) • π.ρ x v ∂μ) ∘ V.subtypeL) v ∈ V := fun v => by
    show (∫ x, (α x : ℂ) • π.ρ x v.1 ∂μ) ∈ V
    rw [← key]; exact Subtype.coe_prop _
  have h2 := h1.codRestrict (V := V) hm hV.1.1
  rw [show (fun v : (ur hV.irreducibleSubrep).E => ∫ x, (α x : ℂ) • (ur hV.irreducibleSubrep).ρ x v ∂μ) = Set.codRestrict ((fun v : π.E => ∫ x, (α x : ℂ) • π.ρ x v ∂μ) ∘ V.subtypeL) V hm by
    funext v; apply Subtype.ext; exact key v]
  exact h2
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (g : Glob G Gf)
  {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
theorem mem_part {Y : Type} [AddCommGroup Y] [Module ℂ Y] {i : Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {Z y} :
    y ∈ part g i Z ↔ ∀ p, i y p ∈ Z := by simp [part, Submodule.mem_pi]
theorem exX (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) : ∃ X, IsArchComponent g X Z := by
  obtain ⟨X, hX⟩ := (unitaryFlathProperty_holds (H := g.H) G Gf g.j1 g.j2 (fl g lg) hZ.irreducibleSubrep g.μ (compactApproximateIdentity_irrSub g.compactApproximateIdentity₂ hZ)).1
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 hX
  let T' : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2 := ⟨T, hT⟩
  refine ⟨X, lf hZ T', lf_mem_HomG hZ T', fun e => T0 (ContinuousLinearMap.ext fun u => Subtype.ext ?_), lift_apply_mem hZ T'⟩
  exact DFunLike.congr_fun e u
theorem pk' (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (h : IsArchComponent g X Z) :
    ∃ ip, FlathSmoothTensorDecomposition (fl g lg).toGen2 (ur hZ.irreducibleSubrep) X ip := by
  obtain ⟨T, hT, T0, TZ⟩ := h
  exact pk hZ (fl g lg) g.compactApproximateIdentity₂ hT T0 TZ
theorem isArchComponent_unique (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X X'} (h : IsArchComponent g X Z) (h' : IsArchComponent g X' Z) : UEq X X' := by
  obtain ⟨ip, P⟩ := pk' g lg hZ h'
  obtain ⟨T, hT, T0, TZ⟩ := h
  obtain ⟨R, R0, hR⟩ := exists_nonzero_intertwiner_of_occurs hZ P lg hT T0 TZ
  exact equiv_of_nonzero_intertwiner R0 hR
variable {g w} {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
  (h : IsHarm g w s₀ M i I)
include h
theorem h_co (y) : i y ∈ w.RelativeLieCochains g.π1 := ((h.range _).1 ⟨y, rfl⟩).1
theorem harmonic_cochain_mem_smooth (y p) : i y p ∈ OpenFixedVectors g.π g.j2 := (((h.range _).1 ⟨y, rfl⟩).2 p).1
theorem nz_span {y₀ : M.Y} (y0 : y₀ ≠ 0) : ∃ Z, g.π.IrrSub Z ∧ (∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) ∧
    ∃ p, ∃ z ∈ Z, ⟪i y₀ p, z⟫_ℂ ≠ 0 := by
  by_contra! hc
  let W : Submodule ℂ M.Y :=
    { carrier := {y | ∀ p, ⟪i y₀ p, i y p⟫_ℂ = 0}
      zero_mem' := fun p => by simp
      add_mem' := fun {a b} ha hb p => by simp [inner_add_right, ha p, hb p]
      smul_mem' := fun c a ha p => by simp [inner_smul_right, ha p] }
  have : (⨆ Z ∈ {Z | g.π.IrrSub Z}, (Submodule.pi Set.univ fun _ => Z).comap i) ≤ W := iSup₂_le fun Z hZ y hy p => by
    have hy' : ∀ p, i y p ∈ Z := (mem_part g).1 hy
    by_cases y0' : y = 0
    · simp [y0']
    · exact hc Z hZ ⟨y, y0', hy'⟩ p _ (hy' p)
  rw [h.span] at this
  have e := this (Submodule.mem_top (x := y₀))
  refine y0 (h.inj (funext fun p => ?_))
  simpa using e p
theorem cl2 {N} (hN : IsIrreducibleSubrepresentation M N) : ∃ Z, g.π.IrrSub Z ∧ ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Z ∧ (e y = 0 → y = 0) ∧
    ∀ x, e (M.π x y) = M.π x (e y) := by
  obtain ⟨y₀, m0, y0⟩ := (Submodule.ne_bot_iff _).1 hN.1
  obtain ⟨Z, hZ, hy, p₀, z, zZ, hz⟩ := nz_span h y0
  have := hZ.1.1.completeSpace_coe
  let P := Z.starProjection
  have Pρ : ∀ x v, P (g.π.ρ x v) = g.π.ρ x (P v) := fun x v => hZ.1.proj x v
  have PZ : ∀ v, P v ∈ Z := fun v => Submodule.starProjection_apply_mem _ _
  let A : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E) := (P.toLinearMap.compLeft _) ∘ₗ i
  have Ap : ∀ y p, A y p = P (i y p) := fun _ _ => rfl
  have mem : ∀ y, A y ∈ LinearMap.range i := fun y => (h.closed Z hZ hy _ (co_map w (π := g.π1) (π' := g.π1) P.toLinearMap
    (fun x v => Pρ _ v) (h_co h y)) fun p => ⟨PZ _, (harmonic_cochain_mem_smooth h y p).mono fun k e => by
      show g.π.ρ _ (P _) = P _
      rw [← Pρ]
      exact congrArg P e⟩).1
  let e := lif i h.inj A mem
  have ie : ∀ y, i (e y) = A y := apply_lif_eq i h.inj A mem
  have eq : ∀ x y, e (M.π x y) = M.π x (e y) := fun x y => h.inj (funext fun p => by
    rw [ie, Ap, h.eqv, h.eqv, ie, Ap, Pρ])
  have e0 : e y₀ ≠ 0 := fun z0 => hz (by
    have : P (i y₀ p₀) = 0 := by rw [← Ap, ← ie, z0]; simp
    rw [← Submodule.starProjection_eq_self_iff.2 zZ, ← Submodule.inner_starProjection_left_eq_right, this, inner_zero_left])
  rcases hN.2.2 (N ⊓ LinearMap.ker e) inf_le_left (fun x y hy => ⟨hN.2.1 x y hy.1, by
    have : e y = 0 := hy.2
    simp [LinearMap.mem_ker, eq, this]⟩) with b | b
  · refine ⟨Z, hZ, e, fun y hy => ⟨(mem_part g).2 fun p => ?_, fun z0 => ?_, fun x => eq x y⟩⟩
    · rw [ie]; exact PZ _
    · have : y ∈ N ⊓ LinearMap.ker e := ⟨hy, z0⟩
      rw [b] at this; exact (Submodule.mem_bot ℂ).1 this
  · exact (e0 (by
      have : y₀ ∈ N ⊓ LinearMap.ker e := by rw [b]; exact m0
      exact this.2)).elim
end
end UnitaryBaseChange.FlathDecompositionLemmas
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open scoped Kronecker
open Matrix
namespace UnitaryBaseChange.FlathDecompositionLemmas
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {Z : Submodule ℂ g.π.E} (hZ : g.π.IrrSub Z) {X : URep G}
theorem lf_comp_mem_chevalleyEilenbergAlgebra (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) {c} (hc : c ∈ w.RelativeLieCochains (ur X)) :
    (fun p => lf hZ T (c p)) ∈ w.RelativeLieCochains g.π1 :=
  co_map w (π := ur X) (π' := g.π1) (lf hZ T).toLinearMap (fun x v => lf_mem_HomG hZ T x v) hc
theorem adj_co (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) {c} (hc : c ∈ w.RelativeLieCochains g.π1) :
    (fun p => adjoint (lf hZ T) (c p)) ∈ w.RelativeLieCochains (ur X) :=
  co_map w (π := g.π1) (π' := ur X) (adjoint (lf hZ T)).toLinearMap (fun x v => adj_tw _ _ _ (lf_mem_HomG hZ T x) v) hc
variable {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
  (h : IsHarm g w s₀ M i I)
include h
theorem lf_comp_mem_range (hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) {c} (hc : c ∈ w.RelativeLieCochains (ur X)) :
    (fun p => lf hZ T (c p)) ∈ LinearMap.range i :=
  (h.closed Z hZ hy _ (lf_comp_mem_chevalleyEilenbergAlgebra hZ T hc) fun p => ⟨lift_apply_mem hZ T _, (lift_eventually_fixed hZ T).mono fun _ e => e _⟩).1
variable (lg : HasCompactOpenSubgroupBasis Gf) {ip} (P : FlathSmoothTensorDecomposition (fl g lg).toGen2 (ur hZ.irreducibleSubrep) X ip)
include P
theorem decomp {y : M.Y} (y0 : y ≠ 0) (hy : ∀ p, i y p ∈ Z) :
    ∃ T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2, (fun p => adjoint (lf hZ T) (i y p)) ≠ 0 := by
  obtain ⟨m, e, he⟩ := expand hZ P lg (i y) hy (harmonic_cochain_mem_smooth h y)
  by_contra! hc
  refine y0 (h.inj (funext fun p => ?_))
  rw [map_zero, ← he p]
  refine Finset.sum_eq_zero fun a _ => ?_
  have := congrFun (hc (e a)) p
  simp only [Pi.zero_apply] at this
  rw [this, map_zero]
omit P in
theorem transport {Z' : Submodule ℂ g.π.E} (hZ' : g.π.IrrSub Z') {y : M.Y} 
    {T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2} {T' : JSp X (ur hZ'.irreducibleSubrep) g.j1 g.j2} {ip'}
    (P' : FlathSmoothTensorDecomposition (fl g lg).toGen2 (ur hZ'.irreducibleSubrep) X ip') (T0 : T' ≠ 0) (ne : (fun p => adjoint (lf hZ T) (i y p)) ≠ 0) :
    ∃ y', y' ≠ 0 ∧ ∀ p, i y' p ∈ Z' := by
  let B : g.π.E →L[ℂ] g.π.E := lf hZ' T' ∘L adjoint (lf hZ T)
  have hB : ∀ x v, B (g.π1.ρ x v) = g.π1.ρ x (B v) := fun x v => by
    show lf hZ' T' (adjoint (lf hZ T) (g.π.ρ (g.j1 x) v)) = g.π.ρ (g.j1 x) (lf hZ' T' _)
    rw [adj_tw _ _ _ (lf_mem_HomG hZ T x) v, ← lf_mem_HomG hZ' T' x]; rfl
  obtain ⟨co, en⟩ := (h.range _).1 ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := (h.range fun p => B (i y p)).2 ⟨co_map w (π := g.π1) (π' := g.π1) B.toLinearMap hB co, fun p => ⟨
    (lift_eventually_fixed hZ' T').mono fun _ e => e _, smoothVector_map (S := S) (π := g.π1) (π' := g.π1) B hB (en p).2.1, casimir_eigenvector_map_intertwiner (S := S) (π := g.π1) (π' := g.π1) B hB (en p).2.1 (en p).2.2⟩⟩
  refine ⟨y', fun z => ne (funext fun p => ?_), fun p => ?_⟩
  · refine eq_zero_of_lf_eq_zero hZ' P' T0 ?_
    have := congrFun hy' p
    rw [z, map_zero] at this
    exact this.symm
  · rw [hy']; exact lift_apply_mem hZ' T' _
omit P in
theorem co_fd (hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) (P : FlathSmoothTensorDecomposition (fl g lg).toGen2 (ur hZ.irreducibleSubrep) X ip)
    {T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2} (T0 : T ≠ 0) : FiniteDimensional ℂ (w.RelativeLieCochains (ur X)) := by
  let B : w.RelativeLieCochains (ur X) →ₗ[ℂ] (Finset ι × δ → g.π.E) := ((lf hZ T).toLinearMap.compLeft _) ∘ₗ (w.RelativeLieCochains (ur X)).subtype
  have mem : ∀ c, B c ∈ LinearMap.range i := fun c => lf_comp_mem_range hZ h hy T c.2
  let L := lif i h.inj B mem
  have iL : ∀ c, i (L c) = B c := apply_lif_eq i h.inj B mem
  obtain ⟨J, Jo, -, hJ⟩ := lg _ (lift_eventually_fixed hZ T)
  obtain ⟨W, fd, hW⟩ := h.hm.2.1.2 J Jo
  have mW : ∀ c, L c ∈ W := fun c => hW _ fun k hk => h.inj (funext fun p => by
    rw [h.eqv, iL]; exact hJ hk _)
  refine FiniteDimensional.of_injective (L.codRestrict W mW) ((injective_iff_map_eq_zero _).2 fun c e => ?_)
  have e1 : L c = 0 := congrArg Subtype.val e
  have e2 : B c = 0 := by rw [← iL, e1, map_zero]
  exact Subtype.ext (funext fun p => eq_zero_of_lf_eq_zero hZ P T0 (congrFun e2 p))
end
end UnitaryBaseChange.FlathDecompositionLemmas
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open scoped Kronecker
open Matrix
namespace UnitaryBaseChange.FlathDecompositionLemmas
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {Z : Submodule ℂ g.π.E} (hZ : g.π.IrrSub Z) {X : URep G}
  {s₀ : G} {θf : Gf → Gf} (hT : g.Th S s₀ θf) {I₀} (hI : IsCompositionOperator g.𝒩 g.hD g.θ I₀) (st : ∀ z ∈ Z, I₀ z ∈ Z)
include hZ hT hI st
theorem M_mem {z} (hz : z ∈ Z) : M0 g I₀ s₀ z ∈ Z := st _ (hZ.1.2 _ _ hz)
theorem exJ (lg : HasCompactOpenSubgroupBasis Gf) (o : IsArchComponent g X Z) :
    ∃ J : X.E →L[ℂ] X.E, (∀ u, J (J u) = u) ∧ ∀ a u, J (X.ρ (S.θ a) u) = X.ρ a (J u) := by
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  obtain ⟨T, hT', T0, TZ⟩ := o
  let Xθ : URep G := unitaryPullback X S.θ.toMonoidHom S.θ_cont S.θ.surjective
  have Mi : ∀ v, M0 g I₀ s₀ v = 0 → v = 0 := fun v e => by
    rw [← M_sq g hT hI v, e, map_zero]
  let T₁ : Xθ.E →L[ℂ] g.π.E := M0 g I₀ s₀ ∘L T
  have h1 : T₁ ∈ BoundedIntertwiners Xθ g.π g.j1 := fun a u => by
    show M0 g I₀ s₀ (T (X.ρ (S.θ a) u)) = g.π.ρ _ (M0 g I₀ s₀ (T u))
    rw [hT' (S.θ a) u, M_j1 g hT hI, S.θθ]
  obtain ⟨u, hu⟩ : ∃ u, T u ≠ 0 := by
    by_contra! c; exact T0 (ContinuousLinearMap.ext c)
  obtain ⟨R, R0, hR⟩ := exists_nonzero_intertwiner_of_occurs hZ P lg h1 (fun e => hu (Mi _ (DFunLike.congr_fun e u)))
    fun u => M_mem hZ hT hI st (TZ u)
  refine twist S.θ S.θθ R0 hR fun v e => ?_
  obtain ⟨c, -, hc⟩ := hom_inner (A := Xθ) (π := ur X) (j := MonoidHom.id G) (T := R) (T' := R) hR hR
  obtain ⟨u', hu'⟩ : ∃ u, R u ≠ 0 := by
    by_contra! c; exact R0 (ContinuousLinearMap.ext c)
  have c0 : c ≠ 0 := fun z => hu' (by
    have := hc u' u'
    rw [z, zero_mul] at this
    exact inner_self_eq_zero (𝕜 := ℂ).1 this)
  have := hc v v
  rw [e, inner_zero_left] at this
  exact inner_self_eq_zero (𝕜 := ℂ).1 ((mul_eq_zero.1 this.symm).resolve_left c0)
variable {J : X.E →L[ℂ] X.E} (JJ : ∀ u, J (J u) = u) (Jθ : ∀ a u, J (X.ρ (S.θ a) u) = X.ρ a (J u))
def kz (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) : X.E →L[ℂ] g.π.E := M0 g I₀ s₀ ∘L lf hZ T ∘L J
omit hT hI st in
theorem kz_apply (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) (u) : kz (I₀ := I₀) (s₀ := s₀) (J := J) hZ T u = M0 g I₀ s₀ (lf hZ T (J u)) := rfl
include JJ Jθ
theorem intertwinerImage_mem (T : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2) : kz (I₀ := I₀) (s₀ := s₀) (J := J) hZ T ∈ JSp X g.π g.j1 g.j2 := by
  refine ⟨fun a u => ?_, ?_⟩
  · have e : J (X.ρ a u) = X.ρ (S.θ a) (J u) := by
      have := Jθ (S.θ a) u
      rwa [S.θθ] at this
    rw [kz_apply, kz_apply, e, lf_mem_HomG hZ T, M_j1 g hT hI, S.θθ]
  · have c := (θf_cont g hT).tendsto' 1 1 (θf_one g hT)
    filter_upwards [c.eventually (lift_eventually_fixed hZ T)] with k hk u
    have := M_j2 g hT hI (θf k) (lf hZ T (J u))
    rw [θf_θf g hT, hk] at this
    exact this.symm
def k0 : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2 →ₗ[ℂ] JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2 where
  toFun T := dn hZ _ (intertwinerImage_mem hZ hT hI st JJ Jθ T) fun u => M_mem hZ hT hI st (lift_apply_mem hZ T _)
  map_add' T T' := Subtype.ext (ContinuousLinearMap.ext fun u => Subtype.ext (by
    show M0 g I₀ s₀ (lf hZ (T + T') (J u)) = M0 g I₀ s₀ (lf hZ T (J u)) + M0 g I₀ s₀ (lf hZ T' (J u))
    rw [lift_add₂, ContinuousLinearMap.add_apply, map_add]))
  map_smul' c T := Subtype.ext (ContinuousLinearMap.ext fun u => Subtype.ext (by
    show M0 g I₀ s₀ (lf hZ (c • T) (J u)) = c • M0 g I₀ s₀ (lf hZ T (J u))
    rw [lift_smul₂, ContinuousLinearMap.smul_apply, map_smul]))
theorem lf_k0_eq_M0 (T u) : lf hZ (k0 hZ hT hI st JJ Jθ T) u = M0 g I₀ s₀ (lf hZ T (J u)) := rfl
theorem k0_k0 (T) : k0 hZ hT hI st JJ Jθ (k0 hZ hT hI st JJ Jθ T) = T :=
  Subtype.ext (ContinuousLinearMap.ext fun u => Subtype.ext (by
    show lf hZ (k0 hZ hT hI st JJ Jθ (k0 hZ hT hI st JJ Jθ T)) u = lf hZ T u
    rw [lf_k0_eq_M0, lf_k0_eq_M0, JJ, M_sq g hT hI]))
theorem k0_R (lg : HasCompactOpenSubgroupBasis Gf) (x T) : k0 hZ hT hI st JJ Jθ (UnitaryMultiplicityRepresentation (fl g lg).toGen2 X (ur hZ.irreducibleSubrep) x T) =
    UnitaryMultiplicityRepresentation (fl g lg).toGen2 X (ur hZ.irreducibleSubrep) (θf x) (k0 hZ hT hI st JJ Jθ T) :=
  Subtype.ext (ContinuousLinearMap.ext fun u => Subtype.ext (by
    show M0 g I₀ s₀ (g.π.ρ (g.j2 x) (lf hZ T (J u))) = g.π.ρ (g.j2 (θf x)) (M0 g I₀ s₀ (lf hZ T (J u)))
    rw [M_j2 g hT hI]))
end
end UnitaryBaseChange.FlathDecompositionLemmas
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open scoped Kronecker
open Matrix
namespace UnitaryBaseChange.FlathDecompositionLemmas
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {Z : Submodule ℂ g.π.E} (hZ : g.π.IrrSub Z) {X : URep G}
theorem sθ_eq' {E : Type} [AddCommGroup E] [Module ℂ E] (M : E →ₗ[ℂ] E) : w.sθ M = matrixTensorOperator (UnitaryBaseChange.SmoothVectorEstimates.sC S ⊗ₖ w.I) M := rfl
theorem sC_sq : UnitaryBaseChange.SmoothVectorEstimates.sC S * UnitaryBaseChange.SmoothVectorEstimates.sC S = 1 := by
  have e : (-1 * (S.s : ℂ)) * (-1 * (S.s : ℂ)) = 1 := by
    rcases S.hs with h | h <;> simp [h]
  rw [UnitaryBaseChange.SmoothVectorEstimates.sC_eq, UnitaryBaseChange.Lam_smul_one, exteriorParityMatrix, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext P
  rw [← mul_pow, ← mul_pow, e, one_pow]
theorem sθ_sq (II : w.I * w.I = 1) {J : X.E →L[ℂ] X.E} (JJ : ∀ u, J (J u) = u) (c) :
    w.sθ J.toLinearMap (w.sθ J.toLinearMap c) = c := by
  rw [sθ_eq', UnitaryBaseChange.SmoothVectorEstimates.matrixTensorOperator_mul_apply, ← mul_kronecker_mul, sC_sq, II, show J.toLinearMap * J.toLinearMap = 1 from LinearMap.ext JJ]
  simp [UnitaryBaseChange.SmoothVectorEstimates.matrixTensorOperator_one₂]
variable {s₀ : G} {θf : Gf → Gf} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem cl3 (h : IsHarm g w s₀ M i I) (lg : HasCompactOpenSubgroupBasis Gf) (hT : g.Th S s₀ θf)
    (st : ∀ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ → ∀ z ∈ Z, I₀ z ∈ Z) {ip} (P : FlathSmoothTensorDecomposition (fl g lg).toGen2 (ur hZ.irreducibleSubrep) X ip)
    (hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) {J : X.E →L[ℂ] X.E} (JJ : ∀ u, J (J u) = u)
    (Jθ : ∀ a u, J (X.ρ (S.θ a) u) = X.ρ a (J u)) {m : ℕ} (hm : 0 < m) (b : Module.Basis (Fin m) ℂ (w.RelativeLieCochains (ur X)))
    (s : Matrix (Fin m) (Fin m) ℂ) (hs : ∀ j, w.sθ J.toLinearMap (b j).1 = ∑ j', s j' j • (b j').1) :
    ∃ (N : Submodule ℂ M.Y) (k : Module.End ℂ M.Y) (e : Fin m → M.Y →ₗ[ℂ] M.Y), IsIrreducibleSubrepresentation M N ∧
        (∀ y ∈ N, k y ∈ N ∧ k (k y) = y ∧ ∀ x, k (M.π x y) = M.π (θf x) (k y)) ∧
        (∀ j x, ∀ y ∈ N, e j (M.π x y) = M.π x (e j y)) ∧
        (∀ y : Fin m → M.Y, (∀ j, y j ∈ N) → ∑ j, e j (y j) = 0 → y = 0) ∧
        (∀ j, ∀ y ∈ N, I (e j y) = ∑ j', s j' j • e j' (k y)) ∧ part g i Z = ⨆ j, N.map (e j) := by
  obtain ⟨I₀, hI, act⟩ := h.act
  have stz := st I₀ hI
  let k₀ := k0 hZ hT hI stz JJ Jθ
  let B : Fin m → JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2 →ₗ[ℂ] (Finset ι × δ → g.π.E) := fun j =>
    { toFun := fun T p => lf hZ T ((b j).1 p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have mem : ∀ j T, B j T ∈ LinearMap.range i := fun j T => lf_comp_mem_range hZ h hy T (b j).2
  let Φ := fun j => lif i h.inj (B j) (mem j)
  have iΦ : ∀ j T, i (Φ j T) = B j T := fun j => apply_lif_eq i h.inj (B j) (mem j)
  have eq : ∀ j x T, Φ j (UnitaryMultiplicityRepresentation (fl g lg).toGen2 X (ur hZ.irreducibleSubrep) x T) = M.π x (Φ j T) := fun j x T =>
    h.inj (funext fun p => by rw [iΦ, h.eqv, iΦ]; rfl)
  have ind : ∀ T : Fin m → JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2, ∑ j, Φ j (T j) = 0 → T = 0 := fun T e => by
    have e1 : ∀ p, ∑ j, lf hZ (T j) ((b j).1 p) = 0 := fun p => by
      have := congrFun (congrArg i e) p
      simp only [map_sum, iΦ, Finset.sum_apply, map_zero] at this
      exact this
    have e2 : ∀ T' j, ip T' (T j) = 0 := fun T' => by
      refine Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext (funext fun p => ?_))
      have := congrArg (adjoint (lf hZ T')) (e1 p)
      simp only [map_sum, adjoint_lift_lift hZ P, map_zero] at this
      simpa using this
    funext j
    by_contra c
    have := P.pd.1 (T j) c
    rw [e2] at this
    simp at this
  have key : ∀ T c, w.sθ (M0 g I₀ s₀).toLinearMap (fun p => lf hZ T (c p)) =
      fun p => lf hZ (k₀ T) (w.sθ J.toLinearMap c p) := fun T c => funext fun p => by
    rw [sθ_eq', sθ_eq']
    simp only [UnitaryBaseChange.SmoothVectorEstimates.matrixTensorOperator_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    show M0 g I₀ s₀ (lf hZ T (c q)) = lf hZ (k₀ T) (J (c q))
    rw [lf_k0_eq_M0, JJ]
  have hI' : ∀ j T, I (Φ j T) = ∑ j', s j' j • Φ j' (k₀ T) := fun j T => h.inj (funext fun p => by
    have a1 := act (Φ j T)
    rw [iΦ] at a1
    rw [a1]
    refine (congrFun (key T (b j).1) p).trans ?_
    rw [hs, map_sum]
    simp only [map_smul, iΦ, Finset.sum_apply, Pi.smul_apply, map_sum]
    rfl)
  obtain ⟨N, k, e, r1, r2, r3, r4, r5, r6⟩ := pack M _ P.irr hm Φ eq ind k₀ (k0_k0 hZ hT hI stz JJ Jθ) θf
    (k0_R hZ hT hI stz JJ Jθ lg) I s hI'
  refine ⟨N, k, e, r1, r2, r3, r4, r5, ?_⟩
  rw [r6]
  refine le_antisymm (fun y hy' => ?_) (iSup_le fun j => ?_)
  · have hy2 := (mem_part g).1 hy'
    obtain ⟨n, e', he⟩ := expand hZ P lg (i y) hy2 (harmonic_cochain_mem_smooth h y)
    let d : Fin n → w.RelativeLieCochains (ur X) := fun a => ⟨_, adj_co hZ (e' a) (h_co h y)⟩
    have hd : ∀ a p, adjoint (lf hZ (e' a)) (i y p) = ∑ j, b.repr (d a) j • (b j).1 p := fun a p => by
      have := congrArg (fun t : w.RelativeLieCochains (ur X) => t.1 p) (b.sum_repr (d a))
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at this
      exact this.symm
    have : y = ∑ j, Φ j (∑ a, b.repr (d a) j • e' a) := h.inj (funext fun p => by
      rw [map_sum, Finset.sum_apply]
      simp only [iΦ, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_comm, ← he p]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd, map_sum]
      simp only [map_smul]
      rfl)
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨_, rfl⟩
  · rintro _ ⟨T, rfl⟩
    exact (mem_part g).2 fun p => by rw [iΦ]; exact lift_apply_mem hZ T _
end
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (g : Glob G Gf)
  {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
theorem flaAt : FlathDecompositionAt g w := by
  intro lg II s₀ θf hT M i I h
  refine ⟨fun Z hZ => ?_, fun N hN => cl2 h hN, fun X => ?_⟩
  · obtain ⟨X, o⟩ := exX g lg hZ
    exact ⟨X, o, fun X' o' => isArchComponent_unique g lg hZ o o'⟩
  by_cases hQ : ∃ Z₀, g.π.IrrSub Z₀ ∧ IsArchComponent g X Z₀ ∧ (∀ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ → ∀ z ∈ Z₀, I₀ z ∈ Z₀) ∧
      ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z₀
  swap
  · refine ⟨0, 1, by simp, fun e => absurd e (lt_irrefl _), fun Z hZ o st => ⟨fun _ => ?_, fun e => absurd e (lt_irrefl _)⟩⟩
    by_contra c
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 c
    exact hQ ⟨Z, hZ, o, st, y, y0, (mem_part g).1 hy⟩
  obtain ⟨Z₀, hZ₀, o₀, st₀, hy₀⟩ := hQ
  obtain ⟨ip₀, P₀⟩ := pk' g lg hZ₀ o₀
  have := P₀.irr.1
  obtain ⟨T₀, T00⟩ := exists_ne (0 : JSp X (ur hZ₀.irreducibleSubrep) g.j1 g.j2)
  have fd := co_fd hZ₀ h lg hy₀ P₀ T00
  obtain ⟨y, y0, hy⟩ := hy₀
  obtain ⟨Tn, ne⟩ := decomp hZ₀ h lg P₀ y0 hy
  have nt : Nontrivial (w.RelativeLieCochains (ur X)) := Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2
    ⟨_, adj_co hZ₀ Tn (h_co h y), ne⟩)
  obtain ⟨I₀, hI, -⟩ := h.act
  obtain ⟨J, JJ, Jθ⟩ := exJ hZ₀ hT hI (st₀ I₀ hI) lg o₀
  have Jh : ∀ x v, J ((ur X).ρ x v) = (ur X).ρ (S.θ x) (J v) := fun x v => by
    have := Jθ (S.θ x) v
    rwa [S.θθ] at this
  have mem : ∀ c ∈ w.RelativeLieCochains (ur X), w.sθ J.toLinearMap c ∈ w.RelativeLieCochains (ur X) := UnitaryBaseChange.SmoothVectorEstimates.sθ_mem w (π := ur X) (M := J) Jh
  let F : Module.End ℂ (w.RelativeLieCochains (ur X)) := (w.sθ J.toLinearMap).restrict mem
  let b := Module.finBasis ℂ (w.RelativeLieCochains (ur X))
  have FF : F * F = 1 := LinearMap.ext fun c => Subtype.ext (sθ_sq II JJ c.1)
  have hs : ∀ j, w.sθ J.toLinearMap (b j).1 = ∑ j', LinearMap.toMatrix b b F j' j • (b j').1 := fun j => by
    have := congrArg Subtype.val (b.sum_repr (F (b j)))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    simp only [LinearMap.toMatrix_apply]
    exact this.symm
  have m0 : 0 < Module.finrank ℂ (w.RelativeLieCochains (ur X)) := Module.finrank_pos
  refine ⟨Module.finrank ℂ (w.RelativeLieCochains (ur X)), LinearMap.toMatrix b b F, by rw [← LinearMap.toMatrix_mul, FF, LinearMap.toMatrix_one],
    fun _ => ⟨fd, rfl⟩, fun Z hZ o st => ⟨fun e => absurd e m0.ne', fun _ => ?_⟩⟩
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  have := P.irr.1
  obtain ⟨T', T0⟩ := exists_ne (0 : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2)
  exact cl3 hZ h lg hT st P (transport hZ₀ h lg hZ P T0 ne) JJ Jθ m0 b _ hs
end
end UnitaryBaseChange.FlathDecompositionLemmas
namespace UnitaryBaseChange
theorem fla : FiniteLevelHarmonicStatement := fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g S w => FlathDecompositionLemmas.flaAt g w
end UnitaryBaseChange
end
end
