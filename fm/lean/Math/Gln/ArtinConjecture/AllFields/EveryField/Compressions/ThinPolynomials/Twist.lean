import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.PolynomialIdentities
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionIndependence
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.HeckeRingRegularity
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}
variable {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} {g g' F F' : X.Poly n S} {c : X.OperatorForm n S}

open Classical in
def twist (c : X.OperatorForm n S) (F : X.Poly n S) : X.OperatorForm n S := fun T => if h : T ∈ X.polys n S then lin X c (F * .single ⟨T, h⟩ 1 * F) else 0
theorem twist_eq (T : X.polys n S) : twist c F T.1 = lin X c (F * .single T 1 * F) := dif_pos T.2
theorem twist_one : twist c F 1 = lin X c (F * F) := (twist_eq 1).trans (by rw [← MonoidAlgebra.one_def, mul_one])
theorem free_iff : (∀ T, FrameFree (F.coeff T)) ↔ mp (CompressionFaces.forgetFrame (OO W) D n).toRingHom F = F := (mp_fix _).symm

variable (L : IsHighLevel X n b S) (pos : 0 < m)
include L

theorem lin_form (s : Site X b S 𝔭) (k : X.IsForm b m 𝔭 g c) (γ : X.Gen n b m S) (F) :
    γ.x (lin X c F) = γ.x (c 1) * form (lin X γ.val) (mp γ.x g) (mp γ.x F) := ev_form _ (((isForm_iff L s.reg.le).1 k).2.2 γ) F

include pos
theorem unitAt_mul (s : Site X b S 𝔭) (h : X.UnitAt b 𝔭 F) (h' : X.UnitAt b 𝔭 F') : X.UnitAt b 𝔭 (F * F') := by
  obtain ⟨γ⟩ := L.nonempty pos
  rw [unitAt_iff L (L.gen γ).1 γ.pt] at h h' ⊢
  exact frac_mul s.reg.1 h h' (by rw [RingHom.map_mul]; exact ((L.gen γ).1.isCoef L).mul _ _)

theorem unitAt_form (s : Site X b S 𝔭) (k : X.IsForm b m 𝔭 g c) (e : ∀ γ : X.Gen n b m S, same (lin X γ.val) (mp γ.x F') (mp γ.x F)) :
    X.UnitAt b 𝔭 F ↔ lin X c F' ∉ overK 𝔭 := by
  obtain ⟨γ⟩ := L.nonempty pos
  rw [unitAt_iff L (L.gen γ).1 γ.pt]
  refine frac_unit s.reg.1 (γ.pt.le.trans s.reg.le) k.one ?_
  rw [lin_form L s k, form_same (e γ), RingHom.map_mul, ((L.gen γ).1.isCoef L).res_form (((isThin_iff L s.reg.le).1 k.1).2 γ).1]

theorem isForm_twist (s : Site X b S 𝔭) (k : X.IsForm b m 𝔭 g c) (e : ∀ γ : X.Gen n b m S, same (lin X γ.val) (mp γ.x F') (mp γ.x F))
    (ne : lin X c F' ∉ overK 𝔭) : X.IsForm b m 𝔭 (F * g * F) (twist c F') := by
  have u := (unitAt_form L pos s k e).2 ne
  have t := ((isThin_iff L s.reg.le).1 k.1).2
  have un (γ : X.Gen n b m S) : IsUnit (lin X γ.val (mp γ.x F)) := by
    obtain ⟨u, -, v, ne, k⟩ := (unitAt_iff L (L.gen γ).1 γ.pt).1 u
    exact not_not.1 fun n => ne (s.reg.le (γ.pt.le ((Submodule.sub_mem_iff_right (maximalIdeal γ.R) (Ideal.mul_mem_left _ _ n)).1 k)))
  rw [isForm_iff L s.reg.le, isThin_iff L s.reg.le, twist_one]
  refine ⟨⟨unitAt_mul L pos s (unitAt_mul L pos s u k.unit) u, fun γ => ?_⟩, (unitAt_form L pos s k fun γ => ?_).1 (unitAt_mul L pos s u u), fun γ T => ?_⟩
  · simp only [RingHom.map_mul]; exact (t γ).mul ((L.gen γ).1.isCoef L) (un γ)
  · simp only [RingHom.map_mul]; exact RingCon.mul _ (e γ) (e γ)
  · simp only [twist_eq, lin_form L s k, RingHom.map_mul, mp_single, γ.x.map_one]
    rw [form_same (RingCon.mul _ (e γ) (e γ)), form_same (RingCon.mul _ (RingCon.mul _ (e γ) (RingCon.refl _ _)) (e γ)), mul_assoc (γ.x _),
      (t γ).form_mul ((L.gen γ).1.isCoef L) (un γ)]

theorem free_twist (s : Site X b S 𝔭) (s' : Site X b S (X.B.P 0 n b S)) (r : RegAt (RankInduction₂.hecke (X.Y n b S)) ((overK (X.B.P 0 n b S)).comap (plainDataHom (OO W) D n)))
    {f} (h : Simple X b m 𝔭 f) {Q : Polynomial (PlainUniversalRingEmpty (OO W) D n)} (k : X.IsForm b m 𝔭 (Polynomial.aeval (MonoidAlgebra.single f 1 : X.Poly n S) Q) c)
    (e : ∀ γ : X.Gen n b m S, same (lin X γ.val) (mp γ.x F') (mp γ.x F)) (ne : lin X c F' ∉ overK 𝔭) (fr : ∀ T, FrameFree (F.coeff T)) : X.Free b m (twist c F') := by
  have l : overK (X.B.P 0 n b S) ≤ overK 𝔭 := Ideal.comap_mono s.ge
  obtain ⟨Q', t⟩ := h.hecke _ s'.reg.1 s'.reg.le l r
  replace t := t.isThin L
  refine ⟨_, isForm_twist L pos s' ((isForm_iff L s'.reg.le).2 ⟨t, mt (l ·) k.one, fun γ T => ?_⟩) e (mt (l ·) ne), ?_⟩
  · rw [← ((isForm_iff L s.reg.le).1 k).2.2 γ T, (((isThin_iff L s'.reg.le).1 t).2 γ).form_comm ((L.gen γ).1.isCoef L) (((isThin_iff L s.reg.le).1 k.1).2 γ)]
    exact (comm_aeval _ f Q' Q).map _
  · rw [free_iff] at fr ⊢
    rw [RingHom.map_mul, RingHom.map_mul, fr, free_iff.1 fun T => by rw [coeff_mp]; exact frameFree_dataP _]

end ArtinAllFields.EF.Rat.ThinPolynomials
