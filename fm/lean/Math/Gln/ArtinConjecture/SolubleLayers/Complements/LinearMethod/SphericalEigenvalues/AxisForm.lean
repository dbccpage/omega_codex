import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AxisInduction
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
open scoped Classical
open Iwasawa
open scoped Classical
open Iwasawa
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G : Ground Δ c} {Bz : Z.Base B.p}

end ArtinSoluble.Main.LayerFamilies

namespace ArtinSoluble.L.PatchedFamilies.EulerAxis
open Main.LayerFamilies Fam.Tr Filter
open DworkFamily.St (Gal)
open PadicHodge (Qp)

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_ind (hF : Main.FamilyTheorems) (M : Model G B) {η : G.A.Wax →* (Qp J.p)ˣ} {n : ℕ} (hη : ∀ g, η g ^ J.p ^ n = 1) : ∃ χ e, ∃ π α : Z.Form, G.A.EvI (c := c) η e ∧
    HasAppr G χ (e.comp G.axis.α) (fun _ => π) ∧ π.G = Gal G.D.K ∧ π.N = J.p ∧ α.G = Gal (G.D.K ⊔ G.A.M) ∧ (α.IsPadicAvatar B.ι fun g => (psiEta η g : ℂ_[J.p])) ∧ π.IsInd α := by
  have hM := Fam.Partner.moreF
  have fin : IsOfFinOrder η := isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos (J.p ^ n), MonoidHom.ext hη⟩
  obtain ⟨f, f1, f2⟩ := exists_ev (Main.CrystallineBoundaryPoints.toQ M.toMain) (η.comp M.toAxisHom.toMonoidHom) ((cont_of_fin fin).comp M.toAxisHom.continuous) fun _ => hη _
  obtain ⟨η', e, val, ev, -, -, ind⟩ := axis_char M.toMain f f1 n fun g => by rw [f2]; exact congrArg Units.val (hη _)
  obtain rfl : η = η' := MonoidHom.ext fun x => by obtain ⟨y, rfl, h⟩ := val x; exact Units.ext (h.trans (f2 y)).symm
  obtain ⟨φ, hφ, -⟩ := hF.f10_4 J G.D G.A η G.seed.1.1 G.seed.1.2 G.seed.2.1 fin
  obtain ⟨χ, -, an, ap⟩ := G.axis.cl η e φ fin ev hφ
  obtain ⟨π, is, w⟩ : ∃ π : Z.Form, π.IsUnitaryFormOf φ ∧ π.wt = Main.weights J := by
    obtain ⟨y, ext, -⟩ := (hF.f8_0 J _ c _ _ G.fam).2.2.2.2.1 χ _ ap.1
    obtain ⟨π, is, cj⟩ := M.fake.old y χ _ φ ap.1 ext ⟨an.2.1, ap.2.1⟩
    obtain ⟨-, -, -, ex, un, -⟩ := hM.weights J G.D c
    obtain ⟨χ', a, b, m, -⟩ := ex χ.μ χ.δ ap.1.2.1 χ.fδ
    rw [un _ _ a b] at m
    exact ⟨π, is, Main.LayerFamilies.wt_eq Fam.Partner.arch m an.2.1.1.2.2.1 is⟩
  have gr : π.G = Gal G.D.K ∧ π.N = J.p := by obtain ⟨_, _, _, _, _, _, rfl⟩ := is; exact ⟨rfl, rfl⟩
  obtain ⟨α, aG, av, ew, -⟩ := exists_avatar_with_weights (G' := G) B.toZ hη le_rfl
  have sub : α.G ≤ π.G := by rw [aG, gr.1]; exact fun _ h => (Main.LayerFamilies.mem_sup.1 h).1
  refine ⟨χ, e, π, α, ev, ⟨_, ap, .of_forall fun _ => is⟩, gr.1, gr.2, aG, av, sub, ind_frob (Bz := B.toZ) sub av (t := G.A.t) ?_ ?_ ?_ ?_, ?_⟩ <;> simp only [aG, gr.1, w]
  · exact G.A.cos.1
  · exact G.A.cos.2.1
  · exact G.A.cos.2.2
  swap; exact ew
  refine (hasLog_baseChange (G' := G) hM M.fits M.base le_rfl hη fin hφ (M.Y.ind.map f) ind).mono fun v ⟨r, hr, h⟩ => ?_
  have d0 : Z.resDeg (Gal G.D.K) v / Z.resDeg (Gal G.D.K) v ≠ 0 := deg_ne (ovDeg le_rfl v)
  simp only [Nat.div_self (Nat.pos_of_ne_zero (Nat.div_ne_zero_iff.1 d0).1), pow_one, Multiset.map_id'] at h
  rwa [Z.Form.H, (euler_satAt hM is).2.2 _ _ (satAt hφ.1 hφ.2.1.1 hr)]

end ArtinSoluble.L.PatchedFamilies.EulerAxis
