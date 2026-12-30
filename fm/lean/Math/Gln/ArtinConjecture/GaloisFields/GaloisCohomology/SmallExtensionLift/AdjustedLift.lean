import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.UnobstructedLift
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint
section
variable {p : ℕ} [Fact p.Prime] {δ s : Qb} {F : Fld} {A : Type} [CommRing A] {J : Ideal A} {T : Finset ℕ}
  {F₀ : Fld} {V : Finset (Ideal Zb)} {D : Type} [CommRing D] {ρl : Ideal Zb → G → GL (Fin p) D} {f : D →+* A}
  {r : G → GL (Fin p) (A ⧸ J)}

lemma locHom_of_isLift {σ : Rep p A} (h1 : IsLift δ s F σ) {H : Subgroup G} (hH : H ≤ Gal F) : LocHom δ H σ :=
  ⟨fun a ha b hb => h1.hom a (hH ha) b (hH hb), fun N => by
    obtain ⟨U, hU, hU'⟩ := h1.cont N
    exact ⟨U, hU, fun g hg hgH => hU' g hg (hH hgH)⟩⟩

lemma loc_data (h : Hyp p δ s F A J T F₀ V D ρl f r) (hDC : LiftsDifferByCocycle) {ρ₁ : Rep p A} (h1 : IsLift δ s F ρ₁)
    (h3 : Over (Gal F) J ρ₁ r) {H : Subgroup G} (hH : H ≤ Gal F) {σ' : Rep p A} (hl : LocHom δ H σ')
    (ho : Over H J σ' r) : ∃ z : G → Matrix (Fin p) (Fin p) J, Z1 H (fun g => actAddMonoidHom δ s g) z ∧ IsLocallyConstantOnSubgroup H z ∧
      ∀ g ∈ H, σ' g = opU J h.jj (z g) * ρ₁ g := by
  obtain ⟨p1, -, -⟩ := hDC p δ s F A J h.p7 h.ok h.complete₅ h.fin h.jj H hH ρ₁ (locHom_of_isLift h1 hH)
  obtain ⟨z, hz, hsm, hrel⟩ := p1 σ' hl (fun g hg => by rw [ho g hg]; exact (h3 g (hH hg)).symm)
  exact ⟨z, fun g hg k hk => by
    dsimp only; rw [hz g hg k hk, adjointAction_eq_actAddMonoidHom h.mj h.ideal_le_jacobson_of_hypotheses h.lift (hH hg) (h3 g (hH hg))], hsm,
    fun g hg => Units.ext (hrel g hg)⟩

lemma conj_data (h : Hyp p δ s F A J T F₀ V D ρl f r) (hDC : LiftsDifferByCocycle) {ρ₁ : Rep p A}
    {H : Subgroup G} (hH : H ≤ Gal F) {σ' : Rep p A} (hl : LocHom δ H σ') (ho : Over H J σ' r)
    {z w : G → Matrix (Fin p) (Fin p) J} (hrel : ∀ g ∈ H, σ' g = opU J h.jj (z g) * ρ₁ g)
    {m : Matrix (Fin p) (Fin p) J} (hm : ∀ g ∈ H, w g - z g = actAddMonoidHom δ s g m - m) :
    ∃ X : GL (Fin p) A, ∀ g ∈ H, opU J h.jj (w g) * ρ₁ g = X * σ' g * th (chi δ g) X⁻¹ := by
  obtain ⟨-, -, p3⟩ := hDC p δ s F A J h.p7 h.ok h.complete₅ h.fin h.jj H hH σ' hl
  exact p3 (fun g => opU J h.jj (w g) * ρ₁ g) m (fun g hg => by
    show (opU J h.jj (w g) * ρ₁ g).val = op J (adM δ σ' g m - m) * (σ' g).val
    rw [adjointAction_eq_actAddMonoidHom h.mj h.ideal_le_jacobson_of_hypotheses h.lift (hH hg) (ho g hg), hrel g hg, ← hm g hg, ← oneAddUnit_val h.jj, ← Units.val_mul,
      ← mul_assoc, ← oneAddUnit_add, sub_add_cancel])

lemma act_one (δ s : Qb) (x : Matrix (Fin p) (Fin p) J) : actAddMonoidHom δ s 1 x = x := act_triv rfl rfl x

lemma combinedRelationPoly_lift (h : Hyp p δ s F A J T F₀ V D ρl f r) {ρ₁ : Rep p A} (h1 : IsLift δ s F ρ₁)
    (h3 : Over (Gal F) J ρ₁ r) {w : G → Matrix (Fin p) (Fin p) J} (hw : Z1 (Gal F) (fun g => actAddMonoidHom δ s g) w)
    (hws : IsLocallyConstantOnSubgroup (Gal F) w) :
    IsLift δ s F (fun g => opU J h.jj (w g) * ρ₁ g) ∧ Over (Gal F) J (fun g => opU J h.jj (w g) * ρ₁ g) r := by
  refine ⟨⟨fun a ha b hb => ?_, fun n => ?_, fun g hg i j => ?_⟩, fun g hg => ?_⟩
  · have key : ρ₁ a * th (chi δ a) (opU J h.jj (w b)) = opU J h.jj (actAddMonoidHom δ s a (w b)) * ρ₁ a := Units.ext (by
      simp only [Units.val_mul]; rw [mul_twist_oneAddUnit_eq_adjointAction_mul, adjointAction_eq_actAddMonoidHom h.mj h.ideal_le_jacobson_of_hypotheses h.lift ha (h3 a ha)]; rfl)
    show opU J h.jj (w (a * b)) * ρ₁ (a * b) = (opU J h.jj (w a) * ρ₁ a) * th (chi δ a) (opU J h.jj (w b) * ρ₁ b)
    rw [h1.hom a ha b hb, hw a ha b hb, th_mul, oneAddUnit_add]
    simp only [mul_assoc]; rw [← mul_assoc (ρ₁ a), key]; simp only [mul_assoc]
  · obtain ⟨N, fN, hN⟩ := hws
    have w1 : w 1 = 0 := by
      have := hw 1 (one_mem _) 1 (one_mem _)
      simp only [mul_one, act_one] at this
      exact (add_eq_left.1 this.symm)
    obtain ⟨U, hU, hU'⟩ := h1.cont n
    have := fN
    refine ⟨U ∩ (Gal N : Set G), Filter.inter_mem hU ((isOpen_Gal N).mem_nhds (one_mem _)), fun g hg hgF i j => ?_⟩
    have : w g = 0 := by rw [← w1, ← hN 1 (one_mem _) g ⟨hgF, hg.2⟩, one_mul]
    show ((opU J h.jj (w g) * ρ₁ g).val - 1) i j ∈ _
    rw [this, oneAddUnit_zero, one_mul]; exact hU' g hg.1 hgF i j
  · show (opU J h.jj (w g) * ρ₁ g).val i j - _ ∈ _
    rw [Units.val_mul, oneAddUnit_val, op, add_mul, one_mul, Matrix.add_apply, add_sub_right_comm]
    exact add_mem (h1.red g hg i j) (by
      simp only [Matrix.mul_apply, Matrix.map_apply]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (h.ideal_le_jacobson_of_hypotheses (w g i k).2))
  · show Matrix.GeneralLinearGroup.map _ (opU J h.jj (w g) * ρ₁ g) = r g
    rw [map_mul, show Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) (opU J h.jj (w g)) = 1 from
      Units.ext (mk_op _), one_mul]
    exact h3 g hg

lemma conj_id {r' : Rep p A} (hr : IsTwistedGroupHom (chi δ) (Gal F) r') {u x : G} (hu : u ∈ Gal F) (hx : x ∈ Gal F)
    (hxδ : x δ = δ) : r' x = r' u * th (chi δ u) (r' (u⁻¹ * x * u)) * (r' u)⁻¹ := by
  have e1 := hr u hu (u⁻¹ * x * u) ((Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hu) hx) hu)
  have e2 := hr x hx u hu
  rw [chi_eq_one_of_fixed hxδ, th1] at e2
  rw [show u * (u⁻¹ * x * u) = x * u by group, e2] at e1
  rw [← e1]; group
end
end ArtinGaloisProofs.QuadraticCharacterAdjoint
