import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Specialization
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.TransportOfStructure
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.MarkedCurves
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Moduli Transfer Rigidity Function
open scoped Pointwise

variable {g : ℕ} {P : ProfiniteGrp.{0}}

namespace Moduli.Twist
variable {A B C : Type}

theorem exists_ringEquiv_of_range [CommRing A] [CommRing B] [CommRing C] (f : A →+* C) (h : B →+* C)
    (hf : Injective f) (hh : Injective h) (H : ∀ c, (∃ a, f a = c) ↔ ∃ b, h b = c) :
    ∃ e : A ≃+* B, ∀ a, h (e a) = f a := by
  choose e he using fun a => (H _).1 ⟨a, rfl⟩
  choose d hd using fun b => (H _).2 ⟨b, rfl⟩
  exact ⟨⟨⟨e, d, fun a => hf (by rw [hd, he]), fun b => hh (by rw [he, hd])⟩,
    fun a b => hh (by simp [he]), fun a b => hh (by simp [he])⟩, he⟩

theorem exists_ringEquiv_of_surjective [CommRing A] [IsLocalRing A] [Field B] [Field C] (f : A →+* B) (h : A →+* C)
    (hf : Surjective f) (hh : Surjective h) : ∃ e : B ≃+* C, ∀ a, e (f a) = h a := by
  obtain ⟨e, he⟩ : ∃ e : B →+* C, ∀ a, e (f a) = h a := ⟨_, f.liftOfSurjective_comp_apply hf
    ⟨h, ((IsLocalRing.ker_eq_maximalIdeal f hf).trans (IsLocalRing.ker_eq_maximalIdeal h hh).symm).le⟩⟩
  exact ⟨.ofBijective e ⟨e.injective, hh.forall.2 fun a => ⟨_, he a⟩⟩, he⟩

variable [Field A] [Field B] [Algebra Qbar A] [Algebra Qbar B]

theorem exists_genus_eq [IsFunctionField Qbar A] (e : A ≃+* B)
    (he : ∀ c, e (algebraMap Qbar _ c) = algebraMap Qbar _ c) :
    ∃ _ : IsFunctionField Qbar B, genus Qbar B = genus Qbar A := by
  have : IsFunctionField Qbar B :=
    ⟨Transport.exists_transcendental (σ := .refl _) he IsFunctionField.exists_transcendental⟩
  exact ⟨this, by simpa [rank_holomorphic_one] using Transport.rank_holomorphic (σ := .refl _) he 1⟩

theorem value_eq {w : Point A} {v : Point B} (σ : A →+* B) (τ : Qbar →+* Qbar)
    (hσ : ∀ c, σ (algebraMap Qbar _ c) = algebraMap Qbar _ (τ c)) (hv : ∀ a, σ a ∈ v.ring ↔ a ∈ w.ring) (a : A) :
    v (σ a) = τ (w a) := by
  by_cases ha : a ∈ w.ring
  · rw [v.value_eq_iff ((hv a).2 ha), ← hσ, ← map_sub, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, hv,
      map_eq_zero, ← ValuationSubring.mem_nonunits_iff_or, ← w.value_eq_iff ha]
  · rw [w.value_of_notMem ha, v.value_of_notMem (by rwa [hv]), map_zero]

end Moduli.Twist

namespace MarkedCurve
variable (X : MarkedCurve g P)

theorem exists_algebraMap_eq_iff {y : X.E} : (∃ f, algebraMap X.F _ f = y) ↔ ∀ γ : P, γ • y = y :=
  ⟨fun ⟨f, h⟩ γ => h ▸ smul_algebraMap γ f, X.isGaloisGroup.isInvariant.isInvariant y⟩

theorem exists_genus_fixedPoints :
    ∃ _ : IsFunctionField Qbar (FixedPoints.intermediateField P : IntermediateField Qbar X.E),
      Rigidity.genus Qbar (FixedPoints.intermediateField P : IntermediateField Qbar X.E) = g := by
  obtain ⟨e, he⟩ := Twist.exists_ringEquiv_of_range (algebraMap X.F X.E)
    (algebraMap (FixedPoints.intermediateField P : IntermediateField Qbar X.E) X.E) (RingHom.injective _)
    (RingHom.injective _) fun y => X.exists_algebraMap_eq_iff.trans (by simp)
  exact (Twist.exists_genus_eq e fun c => Subtype.ext (he _)).imp fun _ h => h.trans X.genus_eq

abbrev toProCurve : ProCurve Qbar g P where
  E := X.E
  isOpen := X.isOpen
  free v := X.unramified v.ring v.ne_top v.algebraMap_mem
  isFunctionField := X.exists_genus_fixedPoints.1
  genus_eq := X.exists_genus_fixedPoints.2

variable {X} {Y : MarkedCurve g P} {α : P ≃ₜ* P} {σ : Qbar ≃+* Qbar}

theorem exists_induces_of_cover (ε : X.E ≃+* Y.E) (hσ : ∀ c, ε (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c))
    (hα : ∀ (γ : P) y, ε (γ • y) = α γ • ε y) :
    ∃ e, X.Induces Y e α σ ∧ ∀ y, ε (algebraMap X.F _ y) = algebraMap Y.F _ (e y) := by
  obtain ⟨e, he⟩ := Twist.exists_ringEquiv_of_range ((ε : X.E →+* Y.E).comp (algebraMap X.F X.E))
    (algebraMap Y.F Y.E) (RingHom.injective _) (RingHom.injective _) <| ε.surjective.forall.2 fun y => by
      rw [Y.exists_algebraMap_eq_iff, (EquivLike.surjective α).forall]
      simp [← hα, X.exists_algebraMap_eq_iff]
  exact ⟨e, ⟨fun c => (algebraMap Y.F Y.E).injective ((he _).trans (hσ c)), ε, fun y => (he y).symm, hα⟩,
    fun y => (he y).symm⟩

theorem Induces.exists_coverEquiv {e} (h : X.Induces Y e α σ) : ∃ ε : X.E ≃+* Y.E,
    (∀ c, ε (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c)) ∧ (∀ (γ : P) y, ε (γ • y) = α γ • ε y) ∧
      ∀ y, ε (algebraMap X.F _ y) = algebraMap Y.F _ (e y) :=
  h.2.imp fun _ hε => ⟨fun c => (hε.1 _).trans (congrArg (algebraMap Y.F Y.E) (h.1 c)), hε.2, hε.1⟩

theorem toProCurve_induces : X.toProCurve.Induces Y.toProCurve α σ ↔ ∃ e, X.Induces Y e α σ :=
  ⟨fun ⟨ε, hσ, hα⟩ => (exists_induces_of_cover ε hσ hα).imp fun _ h => h.1,
    fun ⟨_, h⟩ => h.exists_coverEquiv.imp fun _ h => ⟨h.1, h.2.1⟩⟩

end MarkedCurve

namespace Moduli

theorem ProCurve.exists_markedCurve (X : ProCurve Qbar g P) :
    ∃ Y : MarkedCurve g P, X.Induces Y.toProCurve (.refl P) (.refl Qbar) :=
  ⟨{ toCurve := .of X.base X.genus_eq
     E := X.E
     isGaloisGroup := X.isGaloisGroup
     isOpen := X.isOpen
     unramified V hV hc := X.free ⟨V, hV, hc⟩ }, .refl X.E, fun _ => rfl, fun _ _ => rfl⟩

theorem Twist.exists_levelEquiv {K K' : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K']
    [CharZero K'] {X : ProCurve K g P} {Y : ProCurve K' g P} {N N' : OpenNormalSubgroup P} {α : P ≃ₜ* P}
    {σ : K ≃+* K'} (ε : X.E ≃+* Y.E) (hε : ∀ c, ε (algebraMap K _ c) = algebraMap K' _ (σ c))
    (hα : ∀ (γ : P) y, ε (γ • y) = α γ • ε y) (hN : ∀ γ, α γ ∈ N' ↔ γ ∈ N) :
    ∃ (d : Deck N ≃* Deck N') (ε' : (X.level N).F ≃+* (Y.level N').F),
      (∀ f, Y.inclusion N' (ε' f) = ε (X.inclusion N f)) ∧ (∀ c, ε' (algebraMap K _ c) = algebraMap K' _ (σ c)) ∧
      ∀ (γ : Deck N) f, ε' (γ • f) = d γ • ε' f := by
  obtain ⟨d, hd⟩ : ∃ d : Deck N ≃* Deck N', ∀ γ, d (Deck.mk N γ) = Deck.mk N' (α γ) :=
    ⟨QuotientGroup.congr N.toSubgroup N'.toSubgroup α.toMulEquiv <| SetLike.ext <|
      α.surjective.forall.2 fun γ => α.injective.mem_set_image.trans (hN γ).symm, fun _ => rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε' : (X.level N).F ≃+* (Y.level N').F, ∀ f, Y.inclusion N' (ε' f) = ε (X.inclusion N f) :=
    exists_ringEquiv_of_range ((ε : X.E →+* Y.E).comp (X.inclusion N).toRingHom)
      (Y.inclusion N').toRingHom (RingHom.injective _) (RingHom.injective _) <|
      ε.surjective.forall.2 fun y => .trans (by
        rw [(EquivLike.surjective α).forall]
        simpa [hN, ← hα] using X.mem_range_inclusion N (y := y)) (Y.mem_range_inclusion N').symm
  have hi : Injective (Y.inclusion N') := RingHom.injective _
  exact ⟨d, ε', hε', fun c => hi (by simp [hε', hε]),
    (show Surjective (Deck.mk N) from QuotientGroup.mk_surjective).forall.2 fun γ f =>
      hi (by simp [hε', hd, ProCurve.inclusion_smul, hα])⟩

namespace GenericCurve
variable (𝒳 : GenericCurve g P) (α : P ≃ₜ* P)

theorem exists_twist :
    ∃ Y : ProCurve 𝒳.K g P, 𝒳.curve.Induces Y α (.refl _) ∧ IsGeneric Qbar 𝒳.K Y.base g := by
  have h (L : IntermediateField 𝒳.K 𝒳.curve.E) (hL : ∀ y, y ∈ L ↔ ∀ γ : P, α.symm γ • y = y) :
      ∃ _ : IsFunctionField 𝒳.K L, genus 𝒳.K L = g ∧ IsGeneric Qbar 𝒳.K L g := by
    obtain rfl : L = 𝒳.curve.base := SetLike.ext fun y =>
      (hL y).trans ((EquivLike.surjective α.symm).forall (p := fun γ => γ • y = y)).symm
    exact ⟨inferInstance, 𝒳.curve.genus_eq, 𝒳.isGeneric⟩
  exact ⟨{
    E := 𝒳.curve.E
    action := MulSemiringAction.compHom _ α.symm.toMonoidHom
    commutes := @SMulCommClass.mk _ _ _ (_) _ fun γ => smul_comm (α.symm γ)
    isOpen y := (𝒳.curve.isOpen y).preimage α.symm.continuous
    free v γ hγ := (map_eq_one_iff _ α.symm.injective).1 (𝒳.curve.free v (α.symm γ) hγ)
    isFunctionField := by refine (h _ ?_).1; exact fun _ => .rfl
    genus_eq := by refine (h _ ?_).2.1; exact fun _ => .rfl },
    ⟨.refl _, fun _ => rfl, fun γ y => congrArg (fun δ : P => δ • y) (α.symm_apply_apply γ).symm⟩,
    by refine (h _ ?_).2.2; exact fun _ => .rfl⟩

abbrev twist : GenericCurve g P where
  K := 𝒳.K
  curve := (𝒳.exists_twist α).choose
  isGeneric := (𝒳.exists_twist α).choose_spec.2

theorem induces_twist : 𝒳.curve.Induces (𝒳.twist α).curve α (.refl _) := (𝒳.exists_twist α).choose_spec.1

variable {𝒳 α} {𝒴 : GenericCurve g P} {w : Point 𝒳.K} {v : Point 𝒴.K} {X Y : MarkedCurve g P} {e : X.F ≃+* Y.F}
  {N N' : OpenNormalSubgroup P}

theorem Specialization.exists_transport (r : 𝒳.Specialization w X) {σ : 𝒳.K ≃+* 𝒴.K} {τ}
    (ε : 𝒳.curve.E ≃+* 𝒴.curve.E) (hε : ∀ c, ε (algebraMap 𝒳.K _ c) = algebraMap 𝒴.K _ (σ c))
    (hα : ∀ (γ : P) y, ε (γ • y) = α γ • ε y) (hσ : ∀ c, σ (algebraMap Qbar _ c) = algebraMap Qbar _ (τ c))
    (hv : ∀ a, σ a ∈ v.ring ↔ a ∈ w.ring) (he : X.Induces Y e α τ) : ∃ r' : 𝒴.Specialization v Y,
      ∀ (f : r.ring) y, r.reduce f = algebraMap X.F _ y → ∃ h, r'.reduce ⟨ε f, h⟩ = algebraMap Y.F _ (e y) := by
  obtain ⟨ε₀, h₁, h₂, h₃⟩ := he.exists_coverEquiv
  let V := r.ring.comap (ε.symm : 𝒴.curve.E →+* _)
  let ρ : V →+* Y.E := (ε₀ : X.E →+* Y.E).comp
    (r.reduce.comp ((ε.symm : 𝒴.curve.E →+* _).restrict V r.ring fun _ h => h))
  have H (f : r.ring) {y z} (hy : ε f = y) (hz : ε₀ (r.reduce f) = z) : ∃ h, ρ ⟨y, h⟩ = z := by
    subst hy hz
    exact ⟨by simp [V], congrArg (fun f => ε₀ (r.reduce f)) (Subtype.ext (ε.symm_apply_apply f))⟩
  refine ⟨⟨V, ρ, (ε₀.surjective.comp r.surjective).forall.2 fun f => ⟨_, (H f rfl rfl).2⟩,
    σ.surjective.forall.2 fun a ha => ?_, (EquivLike.surjective α).forall.2 fun γ f => ?_⟩,
    fun f y h => H f rfl (h ▸ h₃ y)⟩
  · obtain ⟨h, h'⟩ := r.reduce_const a ((hv a).1 ha)
    refine H ⟨_, h⟩ (hε a) ?_
    rw [h', h₁]
    exact congrArg _ (Twist.value_eq (σ : 𝒳.K →+* 𝒴.K) τ hσ hv a).symm
  · obtain ⟨h, h'⟩ := r.reduce_smul γ ⟨ε.symm f, f.2⟩
    exact H ⟨_, h⟩ (by simp [hα]) (h' ▸ h₂ γ _)

theorem Specialization.nonempty_of_induces (r : 𝒳.Specialization w X) {σ τ} (h : 𝒳.curve.Induces 𝒴.curve α σ)
    (hσ : ∀ c, σ (algebraMap Qbar _ c) = algebraMap Qbar _ (τ c)) (hv : ∀ a, σ a ∈ v.ring ↔ a ∈ w.ring)
    (he : X.Induces Y e α τ) : Nonempty (𝒴.Specialization v Y) :=
  let ⟨ε, hε, hα⟩ := h; (r.exists_transport ε hε hα hσ hv he).nonempty

theorem Specialization.nonempty_twist (r : 𝒳.Specialization w X) (he : X.Induces Y e α (.refl Qbar)) :
    Nonempty ((𝒳.twist α).Specialization w Y) :=
  r.nonempty_of_induces (𝒴 := 𝒳.twist α) (𝒳.induces_twist α) (fun _ => rfl) (fun _ => .rfl) he

theorem Specialization.HasFrame.map_of_reduce {r : 𝒳.Specialization w X} {r' : 𝒳.Specialization w Y}
    {M : 𝒳.LocalModel N} {q} (hq : r.HasFrame M q)
    (h : ∀ (f : r.ring) y, r.reduce f = algebraMap X.F _ y → ∃ h, r'.reduce ⟨f, h⟩ = algebraMap Y.F _ (e y)) :
    r'.HasFrame M (q.map e) :=
  have H {s y} : r.Reduces M s (algebraMap X.F _ y) → r'.Reduces M s (algebraMap Y.F _ (e y)) :=
    fun ⟨f, _, h₁, h₂⟩ => ⟨f, _, h₁, (h _ y h₂).2⟩
  ⟨H hq.1, fun i => H (hq.2 i)⟩

theorem Specialization.exists_map (r : 𝒳.Specialization w X) (he : X.Induces Y e (.refl P) (.refl Qbar)) :
    ∃ r' : 𝒳.Specialization w Y, ∀ N (M : 𝒳.LocalModel N) q, r.HasFrame M q → r'.HasFrame M (q.map e) :=
  (r.exists_transport (𝒴 := 𝒳) (σ := .refl _) (α := .refl P) (τ := .refl _) (.refl _) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => .rfl) he).imp fun _ h _ _ _ hq => hq.map_of_reduce h

theorem Specialization.exists_induces_of_ring_eq (r : 𝒳.Specialization w X) (r' : 𝒳.Specialization w Y)
    (h : r.ring = r'.ring) : ∃ e, X.Induces Y e (.refl P) (.refl Qbar) ∧
      ∀ N (M : 𝒳.LocalModel N) q, r.HasFrame M q → r'.HasFrame M (q.map e) := by
  obtain ⟨V, ρ, hρ, h₁, h₂⟩ := r'
  subst h
  obtain ⟨ε, hε⟩ := Twist.exists_ringEquiv_of_surjective r.reduce ρ r.surjective hρ
  obtain ⟨e, he, he'⟩ := MarkedCurve.exists_induces_of_cover (α := .refl P) (σ := .refl _) ε
    (fun c => by
      rw [← w.value_algebraMap c, ← (r.reduce_const _ (w.algebraMap_mem c)).2, hε]
      exact (h₁ _ (w.algebraMap_mem c)).2)
    fun γ => r.surjective.forall.2 fun f => by
      rw [← (r.reduce_smul γ f).2, hε, hε]
      exact (h₂ γ f).2
  exact ⟨e, he, fun _ _ _ hq => hq.map_of_reduce fun f y h => ⟨f.2, by rw [← he', ← h, hε]⟩⟩

theorem LocalModel.exists_map (M : 𝒳.LocalModel N) {σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K}
    (h : 𝒳.curve.Induces 𝒴.curve α σ.toRingEquiv) (hN : ∀ γ, α γ ∈ N' ↔ γ ∈ N) :
    ∃ (M' : 𝒴.LocalModel N') (φ : M.A ≃ₐ[Qbar] M'.A), (∀ a, M'.embed (φ a) = σ (M.embed a)) ∧
      (∀ a, M'.centre (φ a) = M.centre a) ∧ (∀ i, φ (M.coordinate i) = M'.coordinate i) ∧
      φ M.boundary = M'.boundary ∧ ∀ w v X Y e (r : 𝒳.Specialization w X), (∀ a, σ a ∈ v.ring ↔ a ∈ w.ring) →
        X.Induces Y e α (.refl Qbar) →
          ∃ r' : 𝒴.Specialization v Y, ∀ q, r.HasFrame M q → r'.HasFrame M' (q.map e) := by
  obtain ⟨ε, hε, hα⟩ := h
  obtain ⟨d, ε', hε', hc, hd⟩ := Twist.exists_levelEquiv ε hε hα hN
  obtain ⟨j, hj⟩ := M.presentation.exists_relabel d (W' := (M.relabel d).fibre (σ.toAlgHom.comp M.embed))
    σ.toRingEquiv ε' hc hd (by rw [Slice.fibre_relabel, Cover.map_map]; rfl)
  let M' : 𝒴.LocalModel N' := ⟨M.relabel d, σ.toAlgHom.comp M.embed, σ.injective.comp M.injective, j⟩
  refine ⟨M', .refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun w v X Y e r hv he => ?_⟩
  obtain ⟨r', hr'⟩ := r.exists_transport (τ := .refl _) ε hε hα σ.commutes hv he
  have H {s y} : r.Reduces M s (algebraMap X.F _ y) →
      r'.Reduces M' (Series.relabel d s) (algebraMap Y.F _ (e y)) := by
    rintro ⟨f, _, h₁, h₂⟩
    refine ⟨ε' f, ?_⟩
    rw [hε']
    exact ⟨_, (hj f).trans (by rw [h₁]; rfl), (hr' _ y h₂).2⟩
  exact ⟨r', fun q hq => ⟨H hq.1, fun i => H (hq.2 i)⟩⟩

end GenericCurve
end Moduli
end MainClauses.AnabelianReciprocity.Forms
