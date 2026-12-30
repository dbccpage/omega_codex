import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Frobenius.Main
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]
variable {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ)
include P

theorem Split.charpolyRev_frob (hX : HeckeLaws X) (M : Y.Lift) (hk : ∀ b, Kills (θ true b)) {w : Place p} (hw : w ∉ D.R) (hg : D.Good w)
    (hd : w.IsDeep D.K) {φ : D.GK} (hφ : w.IsFrob D.K φ) (hℓ : D.B.ell φ = 0) (h0 : (X.H w).coeff 0 = 1)
    (hdeg : (X.H w).natDegree ≤ p) (hax : (X.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev)
    {k : Type} [Field k] (j : M.A →+* k) :
    (M.V φ).charpolyRev.map j = (((X.H w).map (algebraMap X.Λ (Iwasawa X.Λ D.Γ))).comp
      (.C (of X.Λ (D.toΓ φ)) * .X)).map (j.comp (algebraMap _ _)) := by
  rw [Frob.frob hw hg hd hφ hℓ P hX M hk, Polynomial.map_map]

end ArtinSoluble.L.Rep
