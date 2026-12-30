import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.SphericalForm
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.LocalComponent
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
open scoped Classical DefiniteUnitaryGroup UnitaryBaseChange Topology Matrix
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.CuspidalIsomorphismTransfer
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (conjPlace)

theorem repIso_refl₃ {H : Type} [Group H] (ρ : Rp H) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ := ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

theorem repIso_symm_of_repIso {H : Type} [Group H] {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g y => ?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]

theorem repIso_trans₇ {H : Type} [Group H] {ρ ρ' ρ'' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h' : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ'') :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g y => by simp [he, he']⟩

theorem sph_iso {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ρ ρ' : Rp (GLv (Fin n) v)}
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (hs : ρ.Sph) : ρ'.Sph := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, y0, hy⟩ := hs
  exact ⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩

theorem sat_iso {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {v : Pl k} {n : ℕ} {ρ ρ' : Rp (GLv (Fin n) v)}
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicTensorProduct.sat ρ = AutomorphicTensorProduct.sat ρ' := by
  have e : (fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α ∧ t = AutomorphicRepresentationsGL.ms α) = (fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM ρ' α ∧ t = AutomorphicRepresentationsGL.ms α) := by
    funext t
    exact propext ⟨fun ⟨α, a, b⟩ => ⟨α, UnitarySimilitudeShimura.HeckePolynomialTransfer.hecke_iso h a, b⟩,
      fun ⟨α, a, b⟩ => ⟨α, UnitarySimilitudeShimura.HeckePolynomialTransfer.hecke_iso (repIso_symm_of_repIso h) a, b⟩⟩
  unfold AutomorphicTensorProduct.sat
  rw [e]

theorem isLoc_of_loc {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} {e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n} (he : RamanujanSelberg.IsAdelicModelComparison e)
    {φ : RamanujanSelberg.G k n → ℂ} {Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)} (hrel : ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ Pi) {v : RamanujanSelberg.Pl k}
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ) : Pi.IsLoc v (ArtinGalois.GL.localGeneralLinearRep σ) := by
  obtain ⟨hsph, T, T0, hT, hTc⟩ := h
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB k n e he
  have hinv : ∀ g, e.symm (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) = RamanujanSelberg.finitePlaceEmbedding v g := fun g => by
    rw [← hjF v g]; exact e.symm_apply_apply _
  refine ⟨⟨σ.smooth, irred_of _ σ.irr⟩, (LinearMap.funLeft ℂ ℂ e.symm) ∘ₗ T, ?_, fun y => ?_, fun g y => ?_⟩
  · intro h0
    apply T0
    ext y x
    have := congrFun (LinearMap.congr_fun h0 y) (e x)
    change T y (e.symm (e x)) = 0 at this
    rw [e.symm_apply_apply] at this
    exact this
  · have hm : T y ∈ ArtinGalois.Aut.SatakeSpan φ := by
      by_cases h0 : T y = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨hsph, (hTc y h0).1, (hTc y h0).2⟩
    exact hrel.1 _ hm
  · funext x
    show T (σ.π g y) (e.symm x) = T y (e.symm (x * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g))
    rw [map_mul, hinv]
    exact hT g y (e.symm x)

theorem fin_icc (b : ℕ) : ((Finset.univ : Finset (Fin (2 * b + 1))).val.map fun i => (i.val : ℤ) - b) =
    (Finset.Icc (-(b : ℤ)) b).val := by
  have inj : Function.Injective (fun i : Fin (2 * b + 1) => (i.val : ℤ) - b) := by
    intro i j h; ext; simp only at h; omega
  have e := Finset.map_val ⟨_, inj⟩ (Finset.univ : Finset (Fin (2 * b + 1)))
  refine e.symm.trans ?_
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩; have := i.2; omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(x + b).toNat, by omega⟩, by simp only; omega⟩

theorem inf_step {K : Type} [Field K] [NumberField K] {n b κ : ℕ} (hn : n = 2 * b + 1) {Pi : AutomorphicRepresentationsGL.Cusp K (Fin n)}
    {a : (K →+* ℂ) → Fin n → ℤ} (hW : Pi.Wt a) (ha : ∀ τ j, a τ j = ((κ : ℤ) - 1) * ((b : ℤ) - j.val))
    (τ : K →+* ℂ) : Pi.inf τ = (ArtinGalois.Data.stepWeights b κ).map fun x : ℤ => (x : ℂ) := by
  subst hn
  rw [(hW τ).2, ArtinGalois.Data.stepWeights, ← fin_icc b, Multiset.map_map, Multiset.map_map]
  congr 1
  funext i
  simp only [Function.comp, ha, AutomorphicRepresentationsGL.rhoB]
  push_cast
  ring

theorem nodup_map_intCast_stepWeights (b κ : ℕ) (hκ : 0 < κ) : ((ArtinGalois.Data.stepWeights b κ).map fun x : ℤ => (x : ℂ)).Nodup := by
  unfold ArtinGalois.Data.stepWeights
  rw [Multiset.map_map]
  refine (Finset.Icc (-(b : ℤ)) b).nodup.map fun x y h => ?_
  simp only [Function.comp] at h
  have h' : ((x * κ : ℤ) : ℂ) = ((y * κ : ℤ) : ℂ) := h
  have := Int.cast_injective h'
  exact mul_right_cancel₀ (by exact_mod_cast hκ.ne') (Int.cast_injective h')

theorem exists_int_add_half_of_mem_stepWeights {b κ : ℕ} {z : ℂ} (hz : z ∈ (ArtinGalois.Data.stepWeights b κ).map fun x : ℤ => (x : ℂ)) :
    ∃ m : ℤ, z = m + (((2 * b + 1 : ℕ) : ℂ) - 1) / 2 := by
  unfold ArtinGalois.Data.stepWeights at hz
  rw [Multiset.map_map] at hz
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hz
  refine ⟨x * κ - b, ?_⟩
  simp only [Function.comp]
  push_cast
  ring

section comp
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ splitPlaceProjection)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)} {A : UnitaryTraceComparison.Arch N (E := k) B}

theorem comp_uniq (hD : DefiniteUnitaryGroup.Datum B N C S) (hN : 1 < N) (F : DefiniteUnitaryGroup.Frame N B C S) (l : UnitaryBaseChange.HighestWeightDatum A)
    {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (hπ : UnitaryBaseChange.ConstA l π) {w : Pl k} (hw : w ∉ S) (hc : conjPlace k w ≠ w)
    {σ₁ σ₂ : Rp (GLv (Fin N) w)} (h₁ : DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ₁) (h₂ : DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ₂) :
    AutomorphicRepresentationsGL.IsIsomorphicRep σ₁ σ₂ := by
  have FF := DefiniteUnitaryGroup.tFacts N k B C S F
  haveI := FF.top
  haveI := FF.t2
  have occ := UnitaryBaseChange.LocA.occ (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.AlgebraicFormsRep FF.top l) _ (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.irrS_Mr_comap_of_constA FF.top l hπ)
    (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.spl_w F hw hc) (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.hm_Mr_of_frame (by omega) hD F FF.top l)
  have toOcc : ∀ σ, DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ → UnitaryBaseChange.LocA.OccursAlong (ArtinGalois.DC.jw F w hw) (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.AlgebraicFormsRep FF.top l)
      (π.comap (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype) σ := by
    rintro σ ⟨⟨hs, hi⟩, φ, φ0, h1, h2⟩
    refine ⟨hs, hi, LinearMap.codRestrict _ φ (fun y => hπ.1 (h1 y)), ?_, fun y => h1 y, fun a y => ?_⟩
    · intro h
      apply φ0
      ext y : 1
      exact congrArg Subtype.val (LinearMap.congr_fun h y)
    · apply Subtype.ext
      show φ (σ.π a y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw a) (φ y)
      have := h2 _ (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.splitPlaceEmbedding_mem F hw hc a) y
      rw [ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.splitPlaceEmbedding_leftInverse F hw hc] at this
      exact this
  exact occ.2 σ₁ σ₂ (toOcc σ₁ h₁) (toOcc σ₂ h₂)
end comp
end ArtinGaloisProofs.CuspidalIsomorphismTransfer
