import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Spherical.Main
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.SphericalTraceIntegrality
open Filter Topology Polynomial NumberField
open ArtinGalois.Fam (SatAt UnrAt hp)
open DworkFamily.St (Ql)
open L.Fam.Partner (moreF)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {w : RamanujanSelberg.Pl D.K}

variable (𝓕) in
theorem eulerP (hF : Main.FamilyTheorems) (e : D.P = ∅) (max : ∀ u : RamanujanSelberg.Pl D.F, ↑J.p ∈ u.asIdeal → ¬ D.nn ≤ u.asIdeal) (m : ↑J.p ∈ w.asIdeal) : ∃ (k : ℕ) (P : 𝓕.TT[X]),
    ∀ χ x Fs, 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter, ArtinGalois.Aut.Sph (Fs n)) → ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter, SatAt w (Fs n) (a n)) ∧
      ArtinGalois.Fam.PolynomialTendsto (fun n => hp J (a n)) (((J.p : PadicAlgCl J.p) ^ k)⁻¹ • P.map x) := by
  have hw := in_S0 m fun ⟨_, m, _⟩ => e.subset m
  obtain ⟨a, sat, h, -⟩ := isHeckeInterpolated_satake_esymm (𝓕 := 𝓕) hF.up moreF.fake moreF.rings moreF.weights 𝓕.can hw moreF.ins.smo fun j =>
    (j.spec.1.and j.sph).mono fun n h => unr_of_max h.1.1 h.2 hw (max _ (by simpa using m))
  have sat (j) := (eventually_and.1 (sat j)).1
  refine h.exists.imp fun k h => (exists_poly sat _ h).imp fun P h χ x Fs ap sp => ⟨_, sat ⟨χ, x, Fs, ap, sp⟩, fun i => ?_⟩
  rw [coeff_smul, coeff_map]
  exact ((h.2 ⟨χ, x, Fs, ap, sp⟩ i).const_mul _).congr fun n => inv_mul_cancel_left₀ (pow_ne_zero _ (NeZero.ne _)) _

theorem isEuler {Δ : Main.Data J} {G : Main.Ground Δ c} {B : L.Base J.p} {v : QPlace} (hF : Main.FamilyTheorems) (hB : B.toZ.Fits) (hv : v.char = J.p)
    (h : ¬ L.PatchedFamilies.IsHida G v) : ∃ k P, L.PatchedFamilies.IsEuler G B v k P ∧ P.natDegree = J.p := by
  have hw := in_S0 (Main.LayerFamilies.natCast_mem_place_iff.2 ((v.natCast_mem_iff _).2 hv.dvd)) h
  obtain ⟨a, ne, h, m, b, hb⟩ := isHeckeInterpolated_satake_esymm (𝓕 := G.fam) hF.up moreF.fake moreF.rings moreF.weights G.fam.can hw moreF.ins.smo
    (Ap.unr hF.up moreF.fake hw ((hF.f10_1 J _ _ c _ G.seed).1.2 _))
  have sat (j) := (eventually_and.1 (ne j)).1
  have ext {x y} (h : ∀ j : Ap G.fam, j.x x = j.x y) : x = y := sub_eq_zero.1 (Ap.dense hF.up moreF.fake _ _ fun j => by rw [map_sub, h, sub_self])
  obtain ⟨k, h⟩ := eventually_atTop.1 h
  obtain ⟨P, le, lim⟩ := exists_poly sat (fun i => J.p ^ (k * i)) fun i le => by
    obtain rfl | pos := i.eq_zero_or_pos
    exacts [⟨1, by simp [Multiset.esymm]⟩, h _ (Nat.le_mul_of_pos_right _ pos) i le]
  have e : P.coeff G.D.N * -b = J.p ^ (k * G.D.N + m) := ext fun j => by
    rw [map_mul, map_neg, map_pow, map_natCast]
    refine tendsto_nhds_unique ((lim j _).mul (hb j).neg) (tendsto_nhds_of_eventually_eq ((ne j).mono fun n h => ?_))
    have := (_root_.map_ne_zero J.iC.symm).2 h.2
    beta_reduce
    rw [coeff_hp, Odd.neg_one_pow ⟨_, J.hp⟩, map_inv₀, pow_add]; field_simp
  have deg := le.antisymm (le_natDegree_of_ne_zero fun z => one_ne_zero (ext fun j => by
    have := congrArg j.x e.symm
    simp [z, J.fp.1.ne_zero] at this))
  refine ⟨k, P, ⟨ext fun j => Eq.symm (by simpa [coeff_hp, Multiset.esymm] using lim j 0), ⟨_, -b, by rw [leadingCoeff, deg, e]⟩, fun χ x π ⟨Fs, ap, is⟩ _ => ?_⟩, deg⟩
  let j : Ap G.fam := ⟨χ, x, Fs, ap, is.mono fun _ a => (L.Fam.Tr.euler_satAt moreF a).2.1⟩
  have eq : ∀ᶠ n in NatHyperfilter, ∀ i, ((π n).H B.ι v).coeff i = algebraMap (Ql J.p) ℂ_[J.p] ((hp J (a j n)).coeff i) := by
    filter_upwards [is, sat j] with n is s i
    rw [Z.Form.H, (L.Fam.Tr.euler_satAt moreF is).2.2 v _ s, hp_eq, coeff_map, coeff_map]
    exact (congrArg B.ι (J.iC.apply_symm_apply _)).symm.trans (hB.ι _)
  refine ⟨(eq.and (sat j)).mono fun n h => natDegree_le_iff_coeff_eq_zero.2 fun i lt => by rw [h.1, coeff_big h.2 (deg ▸ lt), map_zero], fun i =>
    (((continuous_algebraMap (Ql J.p) ℂ_[J.p]).tendsto _).comp (lim j i)).congr' (eq.mono fun n e => ?_)⟩
  simp only [Function.comp_apply, map_mul, map_pow, map_natCast, e, pow_mul]
  exact mul_comm ..
end ArtinSoluble.SphericalTraceIntegrality
