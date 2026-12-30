import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.RepresentationDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.DeepEulerFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.DeepDisc
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Axis
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.MatrixLemmas
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

theorem DeepPrimes.dvd_series {A : Type} [CommRing A] (f : R →+* A) {P H : Polynomial R} {e : R}
    (h : ∃ u : Polynomial R, P.comp (C e * .X) ∣ H.comp (C e * .X) * u ∧ IsUnit (u.eval 1)) :
    aeval (PowerSeries.C (f e) * (1 + .X) : PowerSeries A) (P.map f) ∣ aeval (PowerSeries.C (f e) * (1 + .X) : PowerSeries A) (H.map f) := by
  obtain ⟨u, h, hu⟩ := h
  have : IsUnit (aeval (1 + .X : PowerSeries A) (u.map f)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, aeval_def, hom_eval₂]; simpa using hu.map f
  simpa [map_comp, aeval_comp, this.dvd_mul_right] using _root_.map_dvd (aeval (1 + .X : PowerSeries A)) (Polynomial.map_dvd f h)

theorem PreRep.Descends.frob {M : PreRep X} {θ ρ} (hM : M.Descends θ ρ) (h : Laws θ) {w : Place p} (hw : w ∉ D.R) (hg : D.Good w)
    (hd : w.IsDeep D.K) {φ : D.GK} (hφ : w.IsFrob D.K φ) : (M.ρ φ).charpolyRev = (X.H w).map (algebraMap _ _) := by
  have hw : w ∉ D.pR := fun m => m.elim hg.1 hw
  have eP : (ρ.poly φ).map (algebraMap _ M.A) = (M.ρ φ).charpolyRev := congrArg (·.poly φ) hM.map_eq
  have c0 : (ρ.poly φ).coeff 0 = 1 := M.injective (by rw [← coeff_map, eP, map_one, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev])
  obtain ⟨v, hv, vg, vd, γ, hγ, hℓ, hω, root, simple⟩ := h.pivot _ (Place.isPrimeSet_prime D.K w)
  rw [← hM.isDet.frob v (fun m => hv (.inr m)) vg vd γ hγ hℓ] at root simple
  have key (b : Bool) := DeepPrimes.dvd_series (algebraMap X.Λ M.A) (P := ρ.poly φ) (H := (θ b).H w) (e := D.branch X.Λ (θ b).b φ) (by
    obtain ⟨S, T, hS, hT, n, e, o, d, h1, h2, u⟩ := DeepPrimes.exists_disc (h.through b) hw hg hd hφ
      (fun m => hv (Or.imp_right (Or.resolve_left · vg.1) m)) hγ hℓ
    have hρ : IsDet ρ (θ b).H := h.H_eq b ▸ hM.isDet
    exact DeepPrimes.dvd_of_disc d h1 (by rw [comp_C_mul_X_coeff, c0, pow_zero, mul_one]) fun R _ _ f hf => (u.map f).dvd_mul_right.1
      (DeepPrimes.euler_dvd ((hM.genericKuriharaRelation b).tie_of_genericKuriharaRelation hρ) hρ ⟨(D.good_iff vg.1 hγ).1 vg, vd.2 ⟨hγ.mem_D, γ.2⟩, hℓ, root⟩ (D.branch_Kω _ hω)
        (hM.irr.mono le_rfl bot_le) (fun z => simple (z ▸ zero_mem _)) hS hT n e hd hφ (f.comp d.x.toRingHom)
        ((congrArg f h2).trans f.map_one) fun a n => (congrArg (IsUnit <| f ·) (d.x.commutes a)).mpr (hf a n)))
  simp only [eP, h.H_eq, h.b_eq, D.map_branch (algebraMap X.Λ M.A)] at key
  have := M.isLocalHom
  have : CharP (ResidueField M.A) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    simpa only [map_natCast] using (residue_eq_zero_iff _).2 (map_nonunit (algebraMap X.Λ M.A) _ X.p_mem_maximalIdeal))
  obtain ⟨a, b, hab⟩ := ArtinSoluble.R.Nine.charpolyRev_permutationModuleBar_dvd D.toR (ResidueField M.A) φ
  obtain ⟨h1, h2⟩ := ArtinSoluble.R.Nine.charpolyRev_lead ((Group.isUnit φ).map M.ρ)
  refine (ArtinSoluble.R.Nine.eq_of_dvd_branches (e := ((D.ω φ : ℤ) : M.A)) (a := a) (b := b)
    ((residue_ne_zero_iff_isUnit _).mp (by rw [map_ofNat]; exact Ring.two_ne_zero ((ringChar.eq _ p).trans_ne D.p_ne_two)))
    ((Int.units_eq_one_or (D.ω φ)).imp (by simp [·]) (by simp [·])) h1
    (by rw [h2, ZMod.card]; exact natDegree_map_le.trans (h.H_natDegree w hw)) (by rw [← eP, coeff_map, c0, map_one])
    (by simp [h.H_coeff_zero w hw]) ?_ ?_).symm
  · have : (M.ρ φ).map (residue M.A) = D.PermutationModuleBar _ φ := Matrix.ext fun i j =>
      Eq.trans (Ideal.Quotient.eq.2 (M.isLift.lift φ i j)) (ArtinSoluble.R.Main.map_permutationModuleBar D.toR (residue M.A) φ i j)
    rwa [← Amitsur.charpolyRev_map, this, map_intCast]
  · rintro _ (rfl | rfl); exacts [key false, key true]

end ArtinSoluble.L.Rep
