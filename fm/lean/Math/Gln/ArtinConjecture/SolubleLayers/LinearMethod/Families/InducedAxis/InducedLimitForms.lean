import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.AbstractAxis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.LocalComponents
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Polarised
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ScalarConstants
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GroundFieldData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.ContinuityAndLevel

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Filter Topology IsLocalRing Main.LayerFamilies
open Z (Form)
open DworkFamily.St (Gal)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

theorem weights_eq (g) : Main.weights J g = Basic.weights ⟨J.b, J.κ⟩ := by
  ext k
  simp only [Main.weights, ArtinGalois.Data.stepWeights, Basic.weights, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ j, Basic.wt ⟨J.b, J.κ⟩ j = ((j.1 : ℤ) - J.b) * J.κ := fun j => by simp [Basic.wt, Basic.top]; ring
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨⟨(a + J.b).toNat, show _ < 2 * J.b + 1 by omega⟩, (e _).trans (congrArg (· * _) (by simp only; omega))⟩
  · rintro ⟨j, rfl⟩
    have : j.1 < 2 * J.b + 1 := j.2
    exact ⟨_, by omega, (e j).symm⟩

theorem abs_le_top {g k} (h : k ∈ Main.weights J g) : |k| ≤ Basic.top ⟨J.b, J.κ⟩ := by
  obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h)
  have : |a| ≤ J.b := abs_le.2 (by simpa using m)
  simp [Basic.top]; nlinarith [Int.natCast_nonneg J.κ]

theorem mem_rotationKernelField (g) : g ∈ RotationKernelField M.setting ↔ toAbsoluteGalois J.p g ∈ Gal (G.D.K ⊔ G.A.M) := by
  rw [Main.LayerFamilies.mem_sup, ← M.fits.K]
  refine and_congr_right fun m => ?_
  rw [G.A.hM, ← M.fits.rot _ (M.S.K_le_F m)]
  exact (and_iff_right ((M.fits.F _).1 (M.S.K_le_F m))).symm

theorem toAbsoluteGalois_mem_grpM (g : (RotationKernelField M.setting).toSubgroup) : toAbsoluteGalois J.p g ∈ grpM G := (mem_M_iff le_rfl ((M.fits.K _).1 g.2.1)).1 ((mem_rotationKernelField M _).1 g.2)

variable (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) (inf : Arch) (form : ArtinGalois.Fam.DescentsToralLevelZero)
include hM

theorem pro_p {φ : RamanujanSelberg.G G.D.K G.D.N → ℂ} (_ : IsIso B) (cu : RamanujanSelberg.IsCuspForm φ) (sp : ArtinGalois.Aut.Sph φ) {π : ℕ → Form} (h : ∀ᶠ m in NatHyperfilter, Like φ (π m)) :
    ∃ N : OpenSubgroup GQ, ∀ᶠ m in NatHyperfilter, ∀ ω, IsCC B (π m) ω → ∀ g ∈ (π m).G, g ∈ N → ‖ω g - 1‖ < 1 := by
  have gr : ∀ {π}, Like φ π → π.G = Gal G.D.K ∧ π.N = J.p := by rintro _ ⟨_, ⟨_, _, _, _, _, _, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
  obtain no | ⟨π₀, ω₀, l₀, c₀⟩ := em' (∃ π ω, Like φ π ∧ IsCC B π ω)
  · exact ⟨⊤, h.mono fun _ l ω c => (no ⟨_, ω, l, c⟩).elim⟩
  obtain ⟨O, near, o, one⟩ := eventually_nhds_iff.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 (c₀.1.cont.continuousAt (π₀.isOpen.mem_nhds π₀.G.one_mem))).eventually_lt_const one_pos)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o one
  refine ⟨N.1, h.mono fun m l ω c g hg n => ?_⟩
  have e := (gr l).1.trans (gr l₀).1.symm
  have c : IsCC B π₀ ω := ⟨e ▸ c.1, by
    filter_upwards [c.2, Main.LayerFamilies.tendsto_place_cofinite _ sp] with v c ⟨a, s⟩ f hf
    rw [c f (e ▸ hf), Form.H, Form.H, l.euler hM (satAt cu sp s), l₀.euler hM (satAt cu sp s), (gr l).2, (gr l₀).2]⟩
  rw [LimitFieldTwists.cc_unique c c₀ g (e.le hg), ← c₀.1.one]; exact near g (hN n)

theorem like_axis {η e φ} (fin : IsOfFinOrder η) (ev : G.A.EvI (c := c) η e) (hφ : G.A.IsPi η φ) {y} (ext : G.fam.Ext (e.comp G.axis.α) y) :
    y ∈ M.X.pts ∧ ∀ᶠ m in NatHyperfilter, Like φ (M.X.π y m) := by
  obtain ⟨χ, -, an, ap⟩ := G.axis.cl η e φ fin ev hφ
  have hy : y ∈ M.X.pts := M.fake.pts.ge ⟨χ, _, ap.1, ext⟩
  obtain ⟨π, is, cj⟩ := M.fake.old y χ _ φ ap.1 ext ⟨an.2.1, ap.2.1⟩
  obtain ⟨-, -, Fs, -, -, h⟩ := M.fake.forms y hy
  exact ⟨hy, (h.and cj).mono fun _ h => like_of_conj hM is h.1 h.2⟩

include M hF form in
theorem exists_seed : ∃ π : Form, π.IsUnitaryFormOf G.φ0 ∧ ∀ v, π.Unr v := by
  obtain ⟨χ, -, an, ap⟩ := G.axis.cl 1 ((Subring.subtype _).comp (Iwasawa.aug c.O _).toRingHom) _ .one ⟨by simp, by simp⟩ G.seed.2.2.2
  obtain ⟨y, ext, -⟩ := (hF.f8_0 J _ c _ _ G.fam).2.2.2.2.1 χ _ ap.1
  obtain ⟨π, is, -⟩ := M.fake.old y χ _ G.φ0 ap.1 ext ⟨an.2.1, ap.2.1⟩
  exact ⟨π, is, fun v => ((axis_form hM .one G.seed.2.2.2 form).2 rfl (pl _ v)).elim fun _ s => (Pol.of_sat hM is s).1⟩

end ArtinSoluble.L.Fam.Tr
