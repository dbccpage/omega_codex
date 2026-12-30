import Gln.ArtinConjecture.GaloisFields.Statements.Periods.FlickerGlobalIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.PolarisedParameters
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalComponentExistence
open ArtinGalois.FieldTowers

theorem mem_form {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] (Tw : Tower2 k) (n : ℕ)
    (hN : Tw.N = 2 * n + 1) {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) :
    ∃ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.IsFormOfMember τ φ ∧ ArtinGalois.Aut.Sph φ := by
  obtain ⟨t, ht, -⟩ := τ
  obtain ⟨e, F, t0, ht0, rfl⟩ := i
  have hF : t ∈ Tw.Floor e := ht.1
  obtain ⟨f, hf⟩ := hF
  obtain ⟨m, pos, φ, cusp⟩ := f
  have hm : m = 2 * n + 1 := hf.1.1.trans hN
  subst hm
  refine ⟨φ, ⟨cusp, hf⟩, ?_⟩
  unfold ArtinGalois.Aut.Sph
  rw [Filter.eventually_cofinite]
  refine (Tw.S.finite_toSet).subset fun w hw => ?_
  by_contra hS
  exact hw ⟨t ⟨w, hS⟩, hf.2.2.1 ⟨w, hS⟩⟩

theorem comp_ex (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] (Tw : Tower2 k)
    (n : ℕ) (hN : Tw.N = 2 * n + 1) {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (w : RamanujanSelberg.Pl k) :
    ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)),
      ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc w φ σ₁ ∧ σ₁.IsDual σ₂ := by
  obtain ⟨φ, hM, hS⟩ := mem_form Tw n hN τ
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  obtain ⟨cusp, hcm⟩ := hM
  have h := hT.compF a ε r hL (k) ⟨2 * n + 1, Nat.succ_pos _, φ, cusp⟩ hS
  obtain ⟨σ, hσ, -⟩ := (h.1 w).1
  obtain ⟨B, hB, hinv⟩ := ArtinGaloisProofs.SplitTateLocalConstantDuality.transposeInverseTwist_isDual σ
  exact ⟨φ, σ, ArtinGaloisProofs.SplitTateLocalConstantDuality.transposeInverseTwist σ, ⟨cusp, hcm⟩, hσ, ⟨B.flip, fun h0 => hB (by ext a b; exact LinearMap.congr_fun (LinearMap.congr_fun h0 b) a),
    fun g a b => hinv g b a⟩⟩

end ArtinGaloisProofs.LocalComponentExistence
