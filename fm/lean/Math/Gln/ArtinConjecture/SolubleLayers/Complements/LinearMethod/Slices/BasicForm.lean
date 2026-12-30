import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.SliceTowers
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.Normalisation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.RankOne
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Cut
open Filter Polynomial Fam Main.LayerFamilies
open Z (Reached reached_K)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : G.Model B.toZ)

theorem isBasic (o : B.Over M.S.K.toSubgroup) {Λ : Type} [CommRing Λ] {F : Z.Family B.toZ M.S.K Λ} {s Q} (h : G.IsPushedForwardFamily F s Q) {x} (hx : x ∈ F.pts) :
    ∀ᶠ m in NatHyperfilter, IsBasic B ⟨J.b, J.κ⟩ (F.π x m) := by
  obtain ⟨χ, y, Fs, ⟨cl, ⟨f, hf, -⟩, -⟩, -, is⟩ := h.forms x hx
  obtain ⟨-, -, -, ex, un, -⟩ := Partner.moreF.weights J G.D c
  obtain ⟨χ', a, b, m, -⟩ := ex χ.μ χ.δ cl.2.1 χ.fδ
  obtain rfl := un _ _ a b
  have le (E : OpenSubgroup GQ) (h : ∀ g ∈ M.S.K, toAbsoluteGalois _ g ∈ E) : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (F.π x m).G, g ∈ E :=
    Z.los_eventually_forall fun s k => (Z.toGQ_ofSeq_mem_iff_eventually _ s).1 (h _ ((F.field x hx s).2 k))
  filter_upwards [is, hf, le _ F.le_E, le ⟨_, B.F₀.fixingSubgroup_isOpen⟩ o.le_E₀, F.rank x hx] with n is hf a b r
  exact ⟨a, b, r.trans (h.rank.trans J.hp), fun g => (congrFun (wt_eq Partner.arch m hf.1.2.2.1 is) g).trans
    (Tr.weights_eq g)⟩

theorem raw (hF : Main.FamilyTheorems) (o : B.Over M.S.K.toSubgroup) {A : R.Slice M.S} (laws : Main.SliceFamilyLaws A) {F : ∀ L, Reached M.S L → Z.Family B.toZ L A.Λ} {s Q}
    (h : G.IsPushedForwardFamily (F _ (reached_K _)) s Q) (j : M.Y.𝕋 →+* A.Λ) (hj : ∀ t, s (M.eW (algebraMap _ _ t)) = j t) (H : ∀ w, A.H w = (M.Y.H w).map j)
    (blk : ∀ b q, cond b A.Hminus A.Hplus q = (cond b M.Y.Hminus M.Y.Hplus q).map j) (δ : ∀ q, A.δ q = j (M.Y.δ q)) (lv : ∀ L h, (F L h).S₀ = M.S.pR)
    (bc : ∀ L h, ∃ d ∈ nonZeroDivisors A.Λ, ∀ x ∈ (F _ (reached_K _)).pts, x d ≠ 0 →
      x ∈ (F L h).pts ∧ ∀ᶠ m in NatHyperfilter, ((F _ (reached_K _)).π x m).IsBC ((F L h).π x m)) : Raw A F := by
  have := isIso M
  replace hj (t) := (congrArg s (M.extendedEquiv_algebraMap t)).symm.trans (hj t)
  refine ⟨laws, fun w g a => by rw [H, H, M.H_smul w g a], fun w n => ?_, lv, bc, fun L r x a b => ?_, block J false, fun q hw hq x hx => ?_⟩
  · obtain ⟨v, g, hg, e⟩ := Z.exists_ofSeq_mem_prime M.S.K w
    have n' : Place.ofSeq J.p v ∉ M.S.pR := e ▸ mt (M.S.isGoodModulus_basePlaces.stable.smul_mem_iff hg).1 n
    have l (n) : ArtinGalois.Fam.Lies (v n).ideal (Main.LayerFamilies.pl G.D.K (v n)) := ⟨QPlace.isMaximal _, rfl⟩
    rw [← Z.Family.H_smul _ w g hg, ← laws.H_smul w n g hg, e, H, h.H v _ n' l, ← M.H v _ n' l, Polynomial.map_map]
    exact congrArg (Polynomial.map · _) (RingHom.ext hj)
  · filter_upwards [isBasic M o h a, LimitFormBaseChange.Lim.reach (PatchedFamilies.SliceLimitForms.reach r.1) ((F _ _).field x a) ((F _ _).field x b)] with m b r bc v γ s
    exact LimitFormBaseChange.isSumAt b bc r s
  obtain ⟨χ, y, Fs, ap, ext, is⟩ := h.forms x hx
  obtain ⟨v, t, f, γ, h, k⟩ := exists_sumLim hF M hw hq ap is
  have e (a) : ArtinGalois.Fam.cstQ J.p (y (M.e a)) = x (j a) := (ext.1 _).symm.trans (congrArg x (hj a))
  refine ⟨v, t, f, γ, h, fun b => ?_⟩
  rw [show cond b (block J false)ᶜ (block J false) = block J b by cases b <;> simp [block], blk,
    show cond b (A.δ q) 1 = j (cond b (M.Y.δ q) 1) by cases b <;> simp [δ]]
  simp only [coeff_map, ← e]; exact k b

end ArtinSoluble.L.Cut

namespace ArtinSoluble.L.Model.Slices
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B} (s : M.Slices) (hF : Main.FamilyTheorems)

include hF in
theorem raw : Cut.Raw (B := M.setting.B) s.X₀ s.𝒯.fam :=
  Cut.raw M.toMain hF (M.setting.isOver M.setting.K_le_kF) s.cut₀.laws s.fake (s.cut₀.f.comp (algebraMap _ _)) (fun _ => s.e_s _) s.cut₀.H
    (fun b => by cases b; exacts [s.cut₀.Hplus, s.cut₀.Hminus]) s.cut₀.δ s.𝒯.level s.𝒯.bc

noncomputable abbrev tidy : M.Slices := { s with 𝒯 := (s.raw hF).lin, fake := (s.raw hF).sliceTower_aux M.toMain s.fake }

theorem tidy_H : ((s.tidy hF).𝒯.fam _ (Z.reached_K _)).H = s.X₀.H := (s.raw hF).H_eq

theorem map_heckePolynomial_eq_charpolyRev (L : M.setting.Layer) (h) (cl : L.Clean s.X₀.n) : ((s.tidy hF).𝒯.fam L.U h).EulerAt M.setting.R ∧
    ∀ w ∈ M.setting.R, ∀ φ : M.setting.GK, w.IsFrob L.U φ →
      (((s.tidy hF).𝒯.fam L.U h).H w).map (Ideal.Quotient.mk s.X₀.𝔓) = (s.X₀.V φ).charpolyRev := by
  have : Fam.IsIso M.setting.B := Cut.isIso M.toMain
  refine ⟨((s.raw hF).clean L h cl).1, (s.raw hF).clean.axis s.cut₀.laws (fun q a b => ?_) L h cl⟩
  rw [s.cut₀.Hplus, s.cut₀.Hminus, ← Polynomial.map_mul]
  exact s.cut₀.of_axis (ArtinSoluble.X.J.axis_R M.toMain hF Fam.Partner.moreF M.hecke b a)

end ArtinSoluble.L.Model.Slices
