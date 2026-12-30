import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.LocalDecomposition
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (AutomorphyLiftingStatement.Pl k)} {F : Frame N B C S}

abbrev M0 (κ : Type) [Fintype κ] [DecidableEq κ] : Rp (FiniteAdelicUnitaryGroup₄ B C) := ⟨FiniteAdelicUnitaryGroup₄ B C → κ → ℂ, act UnitaryBaseChange.t1⟩

abbrev RightTranslationRepresentation₃ {κ : Type} [Fintype κ] [DecidableEq κ] (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ))
    (h : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π) : Rp (FiniteAdelicUnitaryGroup₄ B C) := UnitaryBaseChange.GenEigenspaceDimension.subrepOfInvariant (M0 κ) π h

theorem irred_of {G : Type} [Group G] [TopologicalSpace G] {R : Rp G} (h : UnitaryBaseChange.IsIrreducibleSubrepresentation R ⊤) : SymplecticTransfer.Irred R.π := by
  obtain ⟨y, -, y0⟩ := (Submodule.ne_bot_iff _).1 h.1
  exact ⟨⟨⟨y, 0, y0⟩⟩, fun W hW => h.2.2 W le_top hW⟩

theorem finiteDimensional_rightTranslation {A : UnitaryTraceComparison.Arch N (E := k) B} (l : UnitaryBaseChange.HighestWeightDatum A) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)}
    (hc : UnitaryBaseChange.ConstA l π) (J : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hJ : IsOpen (J : Set (FiniteAdelicUnitaryGroup₄ B C))) (hB : 0 < Module.finrank k B) :
    FiniteDimensional ℂ (UnitaryBaseChange.fx (RightTranslationRepresentation₃ π hc.2.2.1) J) := by
  have := TameTaylorWilesSystems.UnitaryFormsExistence.finiteDimensional_fixedAlgebraicForms (C := C) l J hJ hB
  let φ : UnitaryBaseChange.fx (RightTranslationRepresentation₃ π hc.2.2.1) J →ₗ[ℂ] TameTaylorWilesSystems.UnitaryFormsExistence.FixedAlgebraicForms C l J :=
    { toFun := fun y => ⟨y.1.1, hc.1 y.1.2, fun u hu => congrArg Subtype.val (mem_fx_iff₂.1 y.2 u hu)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective φ fun a b e => ?_
  have := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext this)

theorem map_mem_integralGL_iff₂ {w : AutomorphyLiftingStatement.Pl k} (hw : w ∉ S) (x : (LocalAlgebraAt B w)ˣ) :
    Units.map (F.ψ w hw).toRingEquiv.toRingHom.toMonoidHom x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ↔
      (x : LocalAlgebraAt B w) ∈ F.O w ∧ ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w := by
  have nv : ∀ y : Ew k w, ‖y‖ ≤ 1 ↔ Valued.v y ≤ 1 := fun y =>
    Valued.toNormedField.norm_le_one_iff.trans (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _)
  have hO : ∀ z : LocalAlgebraAt B w, z ∈ F.O w ↔ ∀ i j, Valued.v (F.ψ w hw z i j) ≤ 1 := fun z => by
    rw [← SetLike.mem_coe, F.O_spl w hw]; rfl
  rw [SymplecticTransfer.mem_integralGLSubgroup, hO, hO]
  simp only [SymplecticTransfer.IsIntegralMatrix₃, nv]
  rfl

theorem plc_of_split_place (H : FrameFacts F) {w : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k w ≠ w) {Γ : Type} [Group Γ]
    (e : Γ ≃* (LocalAlgebraAt B w)ˣ) (T₁ : Finset (AutomorphyLiftingStatement.Pl k)) (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ)
    (hcT : AutomorphyLiftingStatement.conjPlace k w ∉ T₁) (Jv : Subgroup Γ)
    (hiff : ∀ s, s ∈ Jv ↔ (((e s : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w ∧ (((e s)⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w) ∧
      (w ∈ T₁ → e s ∈ Q w)) :
    IsLocalProductDecomposition (Jof F T₁ Q) Jv ((io H w hc).comp e.toMonoidHom) (e.symm.toMonoidHom.comp (prG C w)) := by
  have s := placeInclusion_spec H w hc
  refine ⟨fun a => ?_, fun a c hc' => ?_, fun a ha => ?_, fun g hg => ?_⟩
  · simp [s.2.1]
  · have h1 : prG C w c = 1 := by simpa using hc'
    have h2 := c_one H h1
    refine H.comm fun u => ?_
    by_cases hu : Cov w u
    · right; rcases hu with rfl | rfl
      · exact h1
      · exact h2
    · left
      have := sup_io_prG H w hc (io H w hc (e a)) u
      rw [if_neg hu] at this
      simpa [s.2.1] using this
  · obtain ⟨h1, h2⟩ := (hiff a).1 ha
    refine (mem_Jof H).2 ⟨fun u => (H.mem_K _).1 ((s.2.2 _).2 h1) u, fun u hu => ?_⟩
    by_cases e' : u = w
    · subst e'
      simpa [s.2.1] using h2 hu
    · have hcu : ¬ Cov w u := fun c => c.elim e' fun c' => hcT (c' ▸ hu)
      have := sup_io_prG H w hc (io H w hc (e a)) u
      rw [if_neg hcu] at this
      simp only [s.2.1] at this
      show prG C u (io H w hc (e a)) ∈ Q u
      rw [this]; exact one_mem _
  · obtain ⟨a1, a2⟩ := (mem_Jof H).1 hg
    have b1 := ((mem_Jof H).1 (inv_mem hg)).1 w
    refine (hiff _).2 ⟨⟨?_, ?_⟩, fun hw => ?_⟩
    · simpa using a1 w
    · simpa using b1
    · simpa using a2 w hw

theorem sup_gen (H : FrameFacts F) {w : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k w ≠ w) {Γ : Type} [Group Γ]
    (e : Γ ≃* (LocalAlgebraAt B w)ˣ) :
    Sup w (fun g => ((io H w hc).comp e.toMonoidHom) ((e.symm.toMonoidHom.comp (prG C w)) g)) := by
  have := sup_io_prG H w hc
  simpa using this

def eψ (F : Frame N B C S) {w : AutomorphyLiftingStatement.Pl k} (hw : w ∉ S) : AutomorphicComparison.GLv (Fin N) w ≃* (LocalAlgebraAt B w)ˣ :=
  Units.mapEquiv (F.ψ w hw).symm.toRingEquiv.toMulEquiv

theorem iw_io_eq_self (H : FrameFacts F) {w : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k w ≠ w) (hw : w ∉ S) (a : AutomorphicComparison.GLv (Fin N) w) :
    splitPlaceProjection C (F.ψ w hw) (io H w hc (eψ F hw a)) = a := by
  ext : 1
  simp [splitPlaceProjection, (placeInclusion_spec H w hc).2.1, eψ]

def Lgl (H : FrameFacts F) {w : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k w ≠ w) (hw : w ∉ S) (T₁ : Finset (AutomorphyLiftingStatement.Pl k))
    (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ) (hcT : AutomorphyLiftingStatement.conjPlace k w ∉ T₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)) (hinv : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π)
    (σ : Rp (AutomorphicComparison.GLv (Fin N) w)) (hσ : Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ) (Jv : Subgroup (AutomorphicComparison.GLv (Fin N) w))
    (hiff : ∀ s, s ∈ Jv ↔ (((eψ F hw s : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w ∧
      (((eψ F hw s)⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w) ∧ (w ∈ T₁ → eψ F hw s ∈ Q w))
    (sch : IsSchurIrreducible σ) (fd : FiniteDimensional ℂ (UnitaryBaseChange.fx σ Jv)) : LocalComponentDatum (RightTranslationRepresentation₃ π hinv) (Jof F T₁ Q) where
  Γ := AutomorphicComparison.GLv (Fin N) w
  σ := σ
  i := (io H w hc).comp (eψ F hw).toMonoidHom
  p := (eψ F hw).symm.toMonoidHom.comp (prG C w)
  Jv := Jv
  placeCondition₂ := plc_of_split_place H hc (eψ F hw) T₁ Q hcT Jv hiff
  sch := sch
  fd := fd
  j := (hσ.2.choose).codRestrict π hσ.2.choose_spec.2.1
  hj := fun a y => Subtype.ext (by
    have mem : io H w hc (eψ F hw a) ∈ LocalUnitarySubgroup₂ B C w := (placeInclusion_spec H w hc).1 ▸ ⟨_, rfl⟩
    have := hσ.2.choose_spec.2.2 _ mem y
    rw [iw_io_eq_self H hc hw] at this
    exact this)
  j0 := fun e => hσ.2.choose_spec.1 (LinearMap.ext fun y => by
    simpa using congrArg Subtype.val (LinearMap.congr_fun e y))

theorem Lgl_e (H : FrameFacts F) {w : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k w ≠ w) (hw : w ∉ S) (T₁ : Finset (AutomorphyLiftingStatement.Pl k))
    (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ) (hcT : AutomorphyLiftingStatement.conjPlace k w ∉ T₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)) (hinv : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π)
    (σ : Rp (AutomorphicComparison.GLv (Fin N) w)) (hσ : Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ) (Jv : Subgroup (AutomorphicComparison.GLv (Fin N) w))
    (hiff) (sch) (fd) : Sup w (Lgl H hc hw T₁ Q hcT π hinv σ hσ Jv hiff sch fd).e :=
  sup_gen H hc (eψ F hw)

theorem mem_integralGL_iff_mem_order {w : AutomorphyLiftingStatement.Pl k} (hw : w ∉ S) (s : AutomorphicComparison.GLv (Fin N) w) : s ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ↔
    (((eψ F hw s : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w ∧ (((eψ F hw s)⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w) := by
  rw [← map_mem_integralGL_iff₂ hw]
  have : Units.map (F.ψ w hw).toRingEquiv.toRingHom.toMonoidHom (eψ F hw s) = s := by ext : 1; simp [eψ]
  rw [this]

end glob
end ArtinGaloisProofs.UnitaryFormDimension
