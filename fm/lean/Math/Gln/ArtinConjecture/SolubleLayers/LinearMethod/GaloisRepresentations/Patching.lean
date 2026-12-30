import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Polarisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Trace
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

theorem PreRep.Descends.patching {M : PreRep X} {θ ρ} (hM : M.Descends θ ρ) (h : Laws θ) {w : Place p} (hw : w ∈ D.R) {τ φ : D.GK}
    (hq : Marked.IsOver ⟨w, τ, φ⟩ D.K) :
    (M.ρ φ).charpolyRev = (X.Hplus ⟨w, τ, φ⟩ * X.Hminus ⟨w, τ, φ⟩).map (algebraMap X.Λ M.A) ∧
    ∀ e : Polynomial X.Λ, (X.Hplus ⟨w, τ, φ⟩).reverse ∣ e → (X.Hminus ⟨w, τ, φ⟩).reverse ∣ 1 - e →
      M.ρ τ = 1 + (algebraMap X.Λ M.A (X.δ ⟨w, τ, φ⟩) - 1) • aeval (M.ρ φ) (e.map (algebraMap X.Λ M.A)) := by
  have tr (g) : (M.ρ g).trace = algebraMap X.Λ M.A (ρ.trace g) := by rw [← Det.trace_of, ← hM.map_eq, Det.trace_map]
  have frob (w) (hw : w ∉ D.R) (hg : D.Good w) (hd : w.IsDeep D.K) (φ : D.GK) (hφ : w.IsFrob D.K φ) : ρ.poly φ = X.H w :=
    map_injective _ M.injective (congr(($hM.map_eq).poly φ).trans (hM.frob h hw hg hd hφ))
  exact Patch.patching h hM.isDet (fun b => (hM.genericKuriharaRelation b).tie_of_genericKuriharaRelation ((h.H_eq b).symm ▸ hM.isDet)) hM.irr
    (hM.isDet.trace_axis h.toHeckeLaws (fun g => M.injective (by rw [← tr, ← tr, hM.trace_conjugate_eq_trace_inv h])) frob) frob M.injective tr hw hq

end ArtinSoluble.L.Rep
