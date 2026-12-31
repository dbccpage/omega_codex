import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeParameters
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.SatakeBaseChange
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.SatakeInduced
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.EulerFactors
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Multivectors.Germ Polynomial
open Main.LayerFamilies (pl)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (M' : Model G' B)
  {A A' : Type} [CommRing A] [CommRing A'] {f : G.fam.TT →+* A}

variable (hF : Main.FamilyTheorems)
include hF

theorem euler_deg (h : IsGerm G.fam f) {w Q} (e : EulerAt G.fam f w Q) : Q.coeff 0 = 1 ∧ Q.natDegree ≤ J.p := by
  suffices k : ∀ i n : ℕ, (∀ a : Multiset ℂ, a.card = J.p → (ArtinGalois.Fam.hp J a).coeff i = n) → Q.coeff i = n from
    ⟨by simpa using k 0 1 fun a _ => by simp [hp_deg], natDegree_le_iff_coeff_eq_zero.2 fun i l => by
      simpa using k i 0 fun a e => by simpa using coeff_eq_zero_of_natDegree_lt ((hp_deg (J := J) a).2.trans_lt (e.trans_lt l))⟩
  intro i n k
  obtain ⟨d, P, ne, e, lim⟩ := e
  have u := h.unit d ne
  generalize algebraMap G.fam.A G.fam.TT d = d at e lim u
  obtain ⟨t, ht⟩ := (show ∀ {T : Type} [CommRing T] (d : T) (P : T[X]), ∃ t, ∀ (R : Type) [CommRing R] (x : T →+* R), x t = x d * ((P.map x).coeff i - x d * n) from
    fun d P => ⟨d * (P.coeff i - d * n), by simp⟩) d P
  suffices f t = 0 by rwa [ht, u.mul_right_eq_zero, sub_eq_zero, e, coeff_smul, smul_eq_mul, u.mul_right_inj] at this
  refine h.eq_zero hF fun χ x Fs ap μ sp => ?_
  rw [ht, mul_eq_zero, or_iff_not_imp_left, sub_eq_zero]
  intro z
  obtain ⟨a, s, l⟩ := lim χ x Fs ap μ z sp
  have := tendsto_nhds_unique_of_eventuallyEq (l i) tendsto_const_nhds (s.mono fun m ⟨_, _, _, s⟩ => k _ s.1)
  rwa [coeff_smul, inv_smul_eq_iff₀ z] at this

theorem exists_vert [IsLocalRing A] [Algebra (PadicAlgCl J.p) A] [Module.Finite (PadicAlgCl J.p) A] {r : A →ₐ[PadicAlgCl J.p] PadicAlgCl J.p}
    (h : IsGerm G.fam f) (h0 : G.fam.LiesOverAnchor (r.toRingHom.comp f)) : ∃ V : Vert M.seed r, ∀ (G' : Main.Ground Δ c) (M' : Model G' B) (d : Down G G'),
    IsGerm G'.fam (f.comp d.f) → ∀ g ∈ B.E₀, EulerAt G'.fam (f.comp d.f) (pl _ ((toAbsoluteGalois J.p g)⁻¹ • B.v₀)) (∏ j, (1 - C (V.α g j (B.fld M'.S.K g)).1 * X)) := by
  choose! Q hQ using fun w m => (h.exists_euler (w := w) hF m).exists
  replace hQ (g : 𝔾 J.p) := hQ _ (p_mem _ B (toAbsoluteGalois J.p g))
  refine (Vert.of_euler (S := M.seed) (r := r) (fun g => Q (pl _ ((toAbsoluteGalois J.p g)⁻¹ • B.v₀))) (fun g s a m => congrArg Q ?_) (fun g m => ?_)
    fun g => euler_deg hF h (hQ g)).imp fun V e G' M' d h' g m => ?_
  · rw [map_mul, map_mul, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, QPlace.mem_D.1 (inv_mem (toAbsoluteGalois_dec_mem B s))]
    exact IsDedekindDomain.HeightOneSpectrum.ext (R.Construct.samePl_iff.2 ⟨_, inv_mem ((M.fits.K a).1 m), rfl⟩)
  · obtain ⟨a, s, e⟩ := ((hQ g).map r.toRingHom).seed hF h0
    exact e.trans (sat_seed M hF m s)
  have := eulerAt_baseChange hF d.bc h h' (p_mem _ B _) (Main.LayerFamilies.ovDeg (Main.LayerFamilies.K_le d.l) _) (e g m ▸ hQ g)
  rw [resDeg_eq M, resDeg_eq M'] at this
  have k (j) : (V.α g j (B.fld M'.S.K g)).1 = _ := V.α_res m (d.le M M') j
  simp only [k]; exact this

end ArtinSoluble.L.Crys.CrystallineJets
