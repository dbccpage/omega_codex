import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.GradedReduction
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ChangeOfRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Zeta

variable {A R M N P : Type} [CommRing A] [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading P] {𝔟 : Ideal A} {φ : A →+* R} {W Y : ArtinAllFields.CyclicPatchedModules.Cx A}

def kerIn {Z Z' : ArtinAllFields.CyclicPatchedModules.Cx A} (f : Z ⟶ Z') : ArtinAllFields.EF.BlockStep₂.kernelComplex₃ f ⟶ Z := ⟨fun _ => ModuleCat.ofHom (Submodule.subtype _), fun _ _ _ => rfl⟩

theorem kerι_app {𝒞 : Type*} [Category 𝒞] {Φ Ψ : 𝒞 ⥤ ArtinAllFields.CyclicPatchedModules.Cx A} (f : Φ ⟶ Ψ) (V : 𝒞) : (ArtinAllFields.EF.BlockStep₂.kerι f).app V = kerIn (f.app V) := rfl

theorem red_ker (hφ : ∀ b ∈ 𝔟, φ b = 0) (aW : FrameConstruction.Red M 𝔟 φ W) (aY : FrameConstruction.Red N 𝔟 φ Y) (π : W ⟶ Y) (g : M →ₗ[R] N)
    (hg : FrameConstruction.Rep aW aY 0 (ArtinAllFields.CyclicPatchedModules.mat π) g) (hs : ArtinAllFields.CyclicPatchedModules.IsSplit (kerIn π) π) (hP : IsDifferentialGraded R P) (j : P →ₗ[R] M) (hj : IsHom 0 j)
    (ij : Function.Injective j) (rj : LinearMap.range j = LinearMap.ker g) :
    ∃ b : FrameConstruction.Red P 𝔟 φ (ArtinAllFields.EF.BlockStep₂.kernelComplex₃ π), FrameConstruction.Rep b aW 0 (ArtinAllFields.CyclicPatchedModules.mat (kerIn π)) j := by
  obtain ⟨-, hsp⟩ := hs
  choose r s hr hs' _ using hsp
  have hker : ∀ i (x : LinearMap.ker (π.f i).hom), aW.ρ i x.1 ∈ LinearMap.range j := fun i x => by
    rw [rj, LinearMap.mem_ker, ← FrameConstruction.Rep.mat_iff.1 hg i x.1, x.2, map_zero]
  let e := LinearEquiv.ofInjective j ij
  have je : ∀ y, j (e.symm y) = y.1 := fun y => by
    have h1 := congrArg Subtype.val (e.apply_symm_apply y)
    rwa [LinearEquiv.ofInjective_apply] at h1
  let ρ : ∀ i, (ArtinAllFields.EF.BlockStep₂.kernelComplex₃ π).X i →ₛₗ[φ] P := fun i =>
    e.symm.toLinearMap.comp (((aW.ρ i).comp (LinearMap.ker (π.f i).hom).subtype).codRestrict (LinearMap.range j) (hker i))
  have key : ∀ i (x : LinearMap.ker (π.f i).hom), j (ρ i x) = aW.ρ i x.1 := fun i x => je _
  have refl : ∀ n y, j y ∈ DifferentialGrading.X n → y ∈ DifferentialGrading.X n := fun n y h => by
    have h1 := hj.deg.map_part hP aW.dg n y
    rw [add_zero, aW.dg.part_self h] at h1
    rw [← ij h1]; exact hP.part_mem n y
  have small : ∀ i z, z ∈ 𝔟 • (⊤ : Submodule A (Y.X i)) → aW.ρ i ((s i).hom z) = 0 := fun i z hz => by
    refine Submodule.smul_induction_on hz (fun b hb n _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul, LinearMap.map_smulₛₗ, hφ b hb, zero_smul]
    · rw [map_add, map_add, hx, hy, add_zero]
  refine ⟨⟨ρ, hP, aW.fg, fun i => ?_, fun i x => ?_, fun i y hy => ?_, fun i x hx => ?_, fun i k hik x => ?_⟩,
    FrameConstruction.Rep.mat_iff.2 fun i x => (key i x).symm⟩
  · have := aW.proj i
    refine Module.Projective.of_split ((kerIn π).f i).hom (r i).hom ?_
    have h1 := congrArg ModuleCat.Hom.hom (hr i)
    simpa using h1
  · exact refl _ _ ((key i x).symm ▸ aW.mem i x.1)
  · have jy : j y ∈ DifferentialGrading.X (-i) := by simpa using hj.deg hy
    obtain ⟨w, hw⟩ := aW.surj i (j y) jy
    have gw : aY.ρ i ((π.f i).hom w) = 0 := by
      rw [FrameConstruction.Rep.mat_iff.1 hg i w, hw, ← LinearMap.mem_ker, ← rj]; exact ⟨y, rfl⟩
    have sp : ∀ z, (π.f i).hom ((s i).hom z) = z := fun z => by
      have h1 := congrArg (fun f => ModuleCat.Hom.hom f z) (hs' i)
      simpa using h1
    have mk : (π.f i).hom (w - (s i).hom ((π.f i).hom w)) = 0 := by rw [map_sub, sp, sub_self]
    refine ⟨⟨w - (s i).hom ((π.f i).hom w), mk⟩, ij ?_⟩
    rw [key]
    change aW.ρ i (w - (s i).hom ((π.f i).hom w)) = j y
    rw [map_sub, small i _ (aY.ker i _ gw), sub_zero, hw]
  · have h0 : aW.ρ i x.1 = 0 := (key i x).symm.trans (by rw [hx, map_zero])
    have hx1 := aW.ker i x.1 h0
    have hrx : (r i).hom x.1 = x := by
      have h1 := congrArg (fun f => ModuleCat.Hom.hom f x) (hr i)
      rw [ModuleCat.hom_comp, ModuleCat.hom_id] at h1
      exact h1
    have rs : ∀ z ∈ 𝔟 • (⊤ : Submodule A (W.X i)), (r i).hom z ∈ 𝔟 • (⊤ : Submodule A ((ArtinAllFields.EF.BlockStep₂.kernelComplex₃ π).X i)) := fun z hz => by
      refine Submodule.smul_induction_on hz (fun b hb n _ => ?_) (fun x y hx hy => ?_)
      · rw [map_smul]; exact Submodule.smul_mem_smul hb trivial
      · rw [map_add]; exact add_mem hx hy
    rw [← hrx]; exact rs _ hx1
  · have key' : ∀ i (x : (ArtinAllFields.EF.BlockStep₂.kernelComplex₃ π).X i), j (ρ i x) = aW.ρ i (((kerIn π).f i).hom x) := key
    apply ij
    rw [key', map_zsmul, ← hj.comm, key']
    exact aW.dif i k hik _

section
open ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

theorem endIn_ker (H : Hyp n R X S) (ok : H.Ok 1) :
    IsHom 0 (FrameConstruction.endIn H 1 false) ∧ Function.Injective (FrameConstruction.endIn H 1 false) ∧
      LinearMap.range (FrameConstruction.endIn H 1 false) = LinearMap.ker (inc (H.high 1 .univ) (H.high 1 {true})) := by
  obtain ⟨a, b, c⟩ := ok.exact_end false
  exact ⟨a, b, (LinearMap.exact_iff.1 c).symm⟩

theorem isDifferentialGraded_edge (H : Hyp n R X S) : IsDifferentialGraded R (H.edge 1 false).Ch := X.valid_rel.isDifferentialGraded₂

theorem red_edge {A : Type} [CommRing A] {𝔟 : Ideal A} {φ : A →+* R} {W Y : ArtinAllFields.CyclicPatchedModules.Cx A} (hφ : ∀ b ∈ 𝔟, φ b = 0) (H : Hyp n R X S) (ok : H.Ok 1)
    (aW : FrameConstruction.Red (H.high 1 .univ).Ch 𝔟 φ W) (aY : FrameConstruction.Red (H.high 1 {true}).Ch 𝔟 φ Y) (π : W ⟶ Y)
    (hp : FrameConstruction.Rep aW aY 0 (ArtinAllFields.CyclicPatchedModules.mat π) (inc (H.high 1 .univ) (H.high 1 {true}))) (hs : ArtinAllFields.CyclicPatchedModules.IsSplit (kerIn π) π) :
    ∃ b : FrameConstruction.Red (H.edge 1 false).Ch 𝔟 φ (ArtinAllFields.EF.BlockStep₂.kernelComplex₃ π), FrameConstruction.Rep b aW 0 (ArtinAllFields.CyclicPatchedModules.mat (kerIn π)) (FrameConstruction.endIn H 1 false) := by
  obtain ⟨a, b, c⟩ := endIn_ker H ok
  exact red_ker hφ aW aY π _ hp hs (isDifferentialGraded_edge H) _ a b c
end

end ArtinAllFieldsProofs.StageKoszulMapReduction
