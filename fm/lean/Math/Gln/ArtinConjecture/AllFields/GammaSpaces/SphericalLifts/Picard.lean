import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.OrientedSphere
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.SmashUnit
open CategoryTheory MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum LiftTensorProduct

variable {p : ℕ} [Fact p.Prime]

namespace LiftTensorProduct
variable {I : Type} [SmallCategory I] {X Y : Cx p I} {a : GammaLift X} {b : GammaLift Y}

theorem IsSphericalQuasiIso.exists_map {f} (h : IsSphericalQuasiIso a b f) : ∃ φ, chMap φ = a.iso.inv ≫ h.cx.iso.hom ≫ b.iso.hom := (spherical_iff _).1 ((gammaSpherical_iff_spherical (complexHomMk h.cx.1)).1 h.1)

theorem IsSphericalQuasiIso.ho {f} (h : IsSphericalQuasiIso a b f) : Nonempty ((toHo p I).obj a.sp ≅ (toHo p I).obj b.sp) := by
  obtain ⟨φ, e⟩ := h.exists_map
  have i : IsIso (chMap φ) := by rw [e]; infer_instance
  rw [chMap, conjMap, isIso_comp_left_iff, isIso_comp_right_iff] at i
  have := (isIso_iff_of_reflects_iso φ (homotopyChains p I)).1 i
  exact ⟨asIso φ⟩

def chainsIsoOfHomotopyIso {A B} (e : (toHo p I).obj A ≅ (toHo p I).obj B) : (chD (ZMod p) I).obj A ≅ (chD (ZMod p) I).obj B :=
  ((homotopyChainsFac p I).app A).symm ≪≫ (homotopyChains p I).mapIso e ≪≫ (homotopyChainsFac p I).app B

theorem span_of_iso (e : (toHo p I).obj a.sp ≅ (toHo p I).obj b.sp) : ∃ (P : Cx p I) (w : GammaLift P) (f g : _), IsSphericalQuasiIso w a f ∧ IsSphericalQuasiIso w b g := by
  obtain ⟨P, f, g, h, k, c⟩ := exists_span (a.iso ≪≫ chainsIsoOfHomotopyIso e ≪≫ b.iso.symm)
  obtain ⟨w, s⟩ := GSph.exists_source a h.1 h.2
  obtain ⟨φ, r⟩ := IsSphericalQuasiIso.exists_map ⟨s, h.2⟩
  refine ⟨P, w, f, g, ⟨s, h.2⟩, (gammaSpherical_iff_spherical (complexHomMk k.1)).2 ((spherical_iff _).2 ⟨φ ≫ e.hom, ?_⟩), k.2⟩
  rw [show chMap (φ ≫ e.hom) = chMap φ ≫ (chainsIsoOfHomotopyIso e).hom by simp [chMap, conjMap, chainsIsoOfHomotopyIso], r, ← k.iso_hom, ← c]
  simp
end LiftTensorProduct

variable {G : Type} [Group G] {U : Cx p (SingleObj G)} (o : U.Unit)

namespace Pic
include o

theorem line_unit : Nonempty (Line U) := by
  have e := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod p) _ (o.one (.star G))) (o.bijective _)).symm
  refine ⟨e, by simp [unit_d o], fun n k x m => by simp [unit_deg o m k], fun g x _ => ?_, fun x _ h => ⟨0, ?_⟩, fun r => ⟨e.symm r, unit_d o _, by simp⟩⟩
  · obtain ⟨r, rfl⟩ := unit_surj o x
    rw [ZMod.map_smul (U.map g), o.map_one]
  · exact (map_zero _).trans (e.map_eq_zero_iff.1 h).symm

theorem sph_of_iso {a b : GammaLift U} (e : (toHo p _).obj a.sp ≅ (toHo p _).obj b.sp) : GSph a b 0 fun _ z => z := by
  obtain ⟨P, w, f, g, h, k⟩ := span_of_iso e
  have (f g : P.M (.star G) →ₗ[ZMod p] U.M (.star G)) (hf : IsHom 0 f) (hg : IsHom 0 g) (q : IsQuasiIsomorphism g) : ∃ r : ZMod p, ∀ x, r • g x = f x := by
    obtain ⟨y, z, c, e⟩ := q.surj (o.one _) (unit_d o _)
    rw [unit_d o, add_zero] at e
    obtain ⟨r, hr⟩ := unit_surj o (f y)
    refine ⟨r, (P.isDG _).induct (fun n x m => ?_) fun _ _ a b => by simp [a, b]⟩
    obtain rfl | k := eq_or_ne n 0
    · obtain ⟨s, hs⟩ := unit_surj o (g x)
      have dx : d x = 0 := (d_cases (P.isDG _) (n := 0) m).resolve_right (by simp)
      obtain ⟨z, hz⟩ := q.inj (x - s • y) 0 (by simp [dx, (P.isDG _).d_smul, c]) (by simp [e, hs])
      rw [← hs, ← add_eq_of_eq_sub hz, map_add, ← hf.comm, unit_d o, zero_add, map_smul, ← hr, smul_comm]
    · rw [unit_deg o (hf.deg m) (by omega), unit_deg o (hg.deg m) (by omega), smul_zero]
  obtain ⟨r, e⟩ := this _ _ (SphericalLifts.isHom h.cx.1 _) (SphericalLifts.isHom k.cx.1 _) (k.2 _)
  have s (n : ℕ) : GSph w b 0 fun i x => (n + 1 : ZMod p) • g i x := by
    induction n with
    | zero => simpa using k.1
    | succ n ih => exact sph_congr (ih.add k.1) (by simp [add_smul])
  exact sq_source h (.id b) (s (r - 1).val) (mp_id U) fun i x => by rw [ZMod.natCast_zmod_val, sub_add_cancel]; exact (e x).symm
end Pic

theorem smashProductLift_exists_inv (β : U.Tens U U) (a) : ∃ b, GSph (smashProductLift β a b) (sphericalWittLift o.toMeans) 0 fun _ z => z := by
  obtain ⟨l⟩ := Pic.line_unit o
  obtain ⟨_, q, -⟩ := witt_sphere o
  obtain ⟨L, _, w, _, _, s, t⟩ := exists_flat a
  obtain ⟨B, ⟨e⟩⟩ := (Pic.pic (l.target q.cx).some ((l.source t.cx).target s.cx).some).1
  replace e : (toHo p _).obj (fl p (L ⊗ B)).sp ≅ (toHo p _).obj (fl p (𝟙_ _)).sp := e
  have u : (toHo p _).obj (fl p (𝟙_ _ ⊗ B)).sp ≅ (toHo p _).obj (fl p B).sp := (FlatGammaDiagram.ho p _).mapIso (λ_ B)
  have ε := q.cx.iso ≪≫ (fl p _).iso ≪≫ chainsIsoOfHomotopyIso e.symm ≪≫ (fl p _).iso.symm ≪≫ ((s.smash (.id _)).comp (smash_flat L B)).cx.iso.symm ≪≫
    (t.smash (.id (fl p B))).cx.iso ≪≫ ((q.smash (.id _)).comp (smash_flat _ B)).cx.iso ≪≫ (fl p _).iso ≪≫ chainsIsoOfHomotopyIso u
  obtain ⟨_, v, _, _, t', s'⟩ := span_of_iso (a := .ofIso _ ε) (b := fl p B) (.refl _)
  exact ⟨.ofIso _ ε, Pic.sph_of_iso o (((t.smash t').comp (sq_smashProductLift β _ _)).ho.some.symm ≪≫ ((s.smash s').comp (smash_flat L B)).ho.some ≪≫ e ≪≫ q.ho.some.symm)⟩

theorem smashProductLift_sqrt (hp : p ≠ 2) (β : U.Tens U U) (a) (h : GSph (smashProductLift β a a) (sphericalWittLift o.toMeans) 0 fun _ z => z) : GSph a (sphericalWittLift o.toMeans) 0 fun _ z => z := by
  obtain ⟨l⟩ := Pic.line_unit o
  obtain ⟨_, q, -⟩ := witt_sphere o
  obtain ⟨L, _, w, _, _, s, t⟩ := exists_flat a
  have v := ((s.smash s).comp (smash_flat L L)).ho.some.symm ≪≫ ((((t.smash t).comp (sq_smashProductLift β _ _)).comp ⟨h, (IsDiagramQuasiIso.id U).2⟩).comp q).ho.some
  obtain ⟨e⟩ := (Pic.pic (l.target q.cx).some ((l.source t.cx).target s.cx).some).2 hp v
  exact Pic.sph_of_iso o (t.ho.some.symm ≪≫ s.ho.some ≪≫ e ≪≫ q.ho.some.symm)

end ArtinAllFields.GammaSpaceModel
