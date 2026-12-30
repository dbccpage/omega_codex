import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.Statements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlock
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlockParts

variable {p : ℕ} [Fact p.Prime]

theorem ringHom_eq {R : Type} [CommRing R] (hp : IsNilpotent (p : R)) (f g : ℤ_[p] →+* R) : f = g := by
  obtain ⟨k, hk⟩ := hp
  ext t
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k t)
  have ht : t = c * (p : ℤ_[p]) ^ k + ((t.appr k : ℕ) : ℤ_[p]) := by rw [hc]; ring
  rw [ht, map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, map_natCast,
    map_natCast, hk, mul_zero, mul_zero]

theorem not_isUnit_p {E : PField p} (B : Dom E) : ¬ IsUnit (p : B) := by
  intro h
  have h' : IsUnit (algebraMap (IntegerSubring₂ E) B (p : IntegerSubring₂ E)) := by rwa [map_natCast]
  obtain ⟨w, hw⟩ := (isUnit_of_map_unit (algebraMap (IntegerSubring₂ E) B) _ h').exists_right_inv
  have h2 := congrArg (fun x : IntegerSubring₂ E => ‖(x : PadicAlgCl p)‖) hw
  simp only [Subring.coe_mul, Subring.coe_natCast, norm_mul, Subring.coe_one, norm_one] at h2
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  have hw1 : ‖(w : PadicAlgCl p)‖ ≤ 1 := w.2.2
  nlinarith [norm_nonneg (w : PadicAlgCl p), norm_nonneg (p : PadicAlgCl p)]

def std (E : PField p) : ℤ_[p] →+* IntegerSubring₂ E where
  toFun t := ⟨algebraMap ℚ_[p] (PadicAlgCl p) (t : ℚ_[p]), IntermediateField.algebraMap_mem E _,
    by rw [PadicAlgCl.norm_extends]; exact PadicInt.norm_le_one t⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem toQ_zpow (u : ℤ_[p]ˣ) (n : ℤ) :
    toQ (u ^ n) = ((Units.map ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).toMonoidHom u : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ n := by
  rw [← Units.val_zpow_eq_zpow_val, ← map_zpow]; rfl

theorem part3 : ConstantLiftOnWildPlaces := by
  intro p _ D 𝔫 V S δ x hδ L hL V' e hpl hs jB i
  have hst : Sh.IsSt p (Sh.TruncatedStageRing L.B i.1) := Sh.isSt_st (not_isUnit_p L.B) i.1
  have : ArtinSoluble.PComplete p (Sh.TruncatedStageRing L.B i.1) := ArtinSoluble.PComplete.of_isNilpotent hst.nil
  have hP : ∀ u, V'.pl u ∈ 𝔫.X.P ↔ V'.s u = true := fun u => by
    obtain ⟨P, -, hw⟩ := hpl u
    rw [← hw, (𝔫.stagePlace_wild _ 0).2.1, hs u, ArtinAllFields.Gal.up, decide_eq_true_iff]
  let δ' : Fin D.N → S.H →* (Sh.TruncatedStageRing L.B i.1)ˣ := fun k => (L.y.st.at_ i).δ k
  let U : ℤ_[p]ˣ →* (Sh.TruncatedStageRing L.B i.1)ˣ := Units.map (algebraMap ℤ_[p] (Sh.TruncatedStageRing L.B i.1)).toMonoidHom
  let z : V'.ι → Fin D.N → (Sh.TruncatedStageRing L.B i.1)ˣ := fun u k =>
    δ' k (S.loc (e u).1.1.place (ArtinAllFields.Gal.frob (e u).1.1)) ^ (bif V'.s u then (1 : ℤ) else -1) *
      U (D.K.ε (ArtinAllFields.Gal.frob (e u).1.1) ^ (-D.h k))
  have hin : ∀ u k (g : ArtinAllFields.Gal.Dec (e u).1.1), (g : D.K.G).1 ∈ (e u).1.1.place.I →
      δ' k (S.loc (e u).1.1.place g.1) = U (D.K.ε g.1 ^ if ArtinAllFields.Gal.up (e u).1.1 then D.h k else -D.h k) := by
    intro u k g hg
    set t : ℤ_[p]ˣ := D.K.ε g.1 ^ if ArtinAllFields.Gal.up (e u).1.1 then D.h k else -D.h k with ht
    have hf : L.b.f (L.y.δ k (S.loc (e u).1.1.place g.1) : L.B) = L.b.f (algebraMap (IntegerSubring₂ L.E) L.B (std L.E t)) := by
      rw [L.δ_eq (e u) g k, hδ (e u) g hg k, L.b.lin]
      change toQ (D.K.ε g.1) ^ _ = toQ t
      rw [ht, toQ_zpow]; rfl
    obtain ⟨c, hc⟩ := hL.1.2 (L.y.δ k (S.loc (e u).1.1.place g.1) : L.B)
    have hinj : ∀ c₁ c₂ : IntegerSubring₂ L.E, L.b.f (algebraMap (IntegerSubring₂ L.E) L.B c₁) = L.b.f (algebraMap (IntegerSubring₂ L.E) L.B c₂) → c₁ = c₂ := by
      intro c₁ c₂ h; rw [L.b.lin, L.b.lin] at h; exact Subtype.ext h
    rw [← hc] at hf
    have hc2 := hinj _ _ hf
    have hΦ := ringHom_eq hst.nil ((algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp ((algebraMap (IntegerSubring₂ L.E) L.B).comp (std L.E)))
      (algebraMap ℤ_[p] (Sh.TruncatedStageRing L.B i.1))
    ext
    show algebraMap L.B (Sh.TruncatedStageRing L.B i.1) (L.y.δ k (S.loc (e u).1.1.place g.1) : L.B) = algebraMap ℤ_[p] (Sh.TruncatedStageRing L.B i.1) (t : ℤ_[p])
    rw [← hc, hc2, ← hΦ]; rfl
  refine ⟨z⁻¹, ?_⟩
  refine BlockExistence.isOrd_of V' 𝔫.X V.𝒱 hP (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) (fun k => 𝔫.chr (δ' k) i.2) z ?_
  intro u k y hy
  obtain ⟨P, eP, hw⟩ := hpl u
  rw [V.wt]
  refine BlockExistence.chr_unr 𝔫 eP hw ((BlockExistence.isCpl V' u).wild p) (δ' k) _ _ (z u k) (fun g => ⟨fun hg => ?_, fun hg => ?_⟩) i.2 y hy
  · have hU : ∀ w : ℤ_[p]ˣ, algebraMap ℤ_[p] (Sh.TruncatedStageRing L.B i.1) (w : ℤ_[p]) = ((U w : (Sh.TruncatedStageRing L.B i.1)ˣ) : Sh.TruncatedStageRing L.B i.1) :=
      fun _ => rfl
    rw [hin u k g hg, ← map_zpow, hU, ← Units.val_mul, ← map_mul, ← zpow_mul, ← zpow_add]
    have hexp : (if ArtinAllFields.Gal.up (e u).1.1 then D.h k else -D.h k) * (bif V'.s u then (1 : ℤ) else -1) + -D.h k = 0 := by
      rw [hs u]; cases ArtinAllFields.Gal.up (e u).1.1 <;> simp
    rw [hexp, zpow_zero, map_one, Units.val_one]
  · simp only [z, hg, Units.val_mul]; rfl

end ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlock
