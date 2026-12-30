import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.ClassicalTheorems
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.InertiaAndRamification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

section cuspidal
variable {F L : Type} [Field F] [Field L] [Algebra F L] {x : ValuationSubring F}

def IsCuspidal (x : ValuationSubring F) (σ : L ≃ₐ[F] L) : Prop :=
  ∃ w : ValuationSubring L, w.comap (algebraMap F L) = x ∧ σ ∈ stab F w

theorem isCuspidal_iff_cusps {σ : L ≃ₐ[F] L} : IsCuspidal x σ ↔ ∃ I ∈ cusps {x}, σ ∈ I :=
  ⟨fun ⟨w, h, hσ⟩ => ⟨_, ⟨w, h, rfl⟩, hσ⟩, fun ⟨_, ⟨w, h, e⟩, hσ⟩ => ⟨w, h, e ▸ hσ⟩⟩

theorem IsCuspidal.conj {σ : L ≃ₐ[F] L} (h : IsCuspidal x σ) (τ : L ≃ₐ[F] L) :
    IsCuspidal x (τ⁻¹ * σ * τ) := by
  obtain ⟨w, rfl, hσ⟩ := h
  exact ⟨w.comap (τ : L →+* L), by ext; simp, fun y => by simpa using hσ (τ y)⟩

theorem isCuspidal_iff_exists [CurveTheory] [Normal F L] (M : IntermediateField F L) [Normal F M]
    {τ : M ≃ₐ[F] M} :
    IsCuspidal x τ ↔ ∃ σ : L ≃ₐ[F] L, IsCuspidal x σ ∧ AlgEquiv.restrictNormalHom M σ = τ := by
  have key := OneBranchPointSpecialisation.stab_comap (F := F) (L := M) (M := L) CurveTheory.places
  constructor
  · rintro ⟨v, hv, hτ⟩
    obtain ⟨w, rfl⟩ := exists_comap_eq (E := L) v
    rw [key] at hτ
    exact hτ.imp fun σ h => ⟨⟨w, hv, h.1⟩, h.2⟩
  · rintro ⟨σ, ⟨w, hw, hσ⟩, rfl⟩
    exact ⟨w.comap (algebraMap M L), hw, key w ▸ Subgroup.mem_map_of_mem _ hσ⟩

theorem exists_conj_sends [Normal F L] {A : Type} [Field A] (R R' : Red L A)
    (h : ∀ a b, R.Sends (algebraMap F L a) b → R'.Sends (algebraMap F L a) b) :
    ∃ τ : L ≃ₐ[F] L, ∀ y b, R'.Sends (τ y) b ↔ R.Sends y b := by
  have hloc (R : Red L A) : IsLocalHom R.r := ⟨fun y hy => by_contra fun hn =>
    hy.ne_zero ((R.ker y).2 (ValuationSubring.coe_mem_nonunits_iff.2 hn))⟩
  have hW := MovingPointSpecialisation.W_eq (R := MovingPointSpecialisation.pull R (algebraMap F L) (.id A))
    (R' := MovingPointSpecialisation.pull R' (algebraMap F L) (.id A)) h
  obtain ⟨τ, hτ, hr⟩ := exists_conj_residue (F := F) (w := R.W) (w' := R'.W)
    (SetLike.ext_iff.1 hW.symm) R.r R'.r fun a ha => (h a _ ⟨ha, rfl⟩).2.symm
  exact ⟨τ, fun y b => ⟨fun ⟨hy, e⟩ => ⟨(hτ y).1 hy, (hr ⟨y, _⟩).symm.trans e⟩,
    fun ⟨hy, e⟩ => ⟨(hτ y).2 hy, (hr ⟨y, hy⟩).trans e⟩⟩⟩

end cuspidal

theorem exists_specialisation [CurveTheory] {k F A F₁ B : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Field A] [IsAlgClosed A] [Field F₁] [Field B] [Algebra k F] [Algebra F A] [Algebra k A]
    [IsScalarTower k F A] [Algebra A F₁] [Algebra F₁ B] [IsGalois F₁ B]
    (hA : Cardinal.mk A ≤ .continuum) (hF : IsCurve k F) {i : F →+* F₁} (hi : IsConstExt k F A F₁ i)
    (z : Red A k) (hz : Arch z.W) (hzk : ∀ a, z.Sends (algebraMap k A a) a) (R : Red B A)
    (hRz : ∀ a b, z.Sends a b → R.Sends (algebraMap F₁ B (algebraMap A F₁ a)) (algebraMap k A b))
    (hRF : ∀ a, R.Sends (algebraMap F₁ B (i a)) (algebraMap F A a))
    (hR : ∀ σ : B ≃ₐ[F₁] B, Inertial R.W σ → σ = 1) (ξ : Place A F₁) (x : Place k F)
    (hx : ∀ a b b', i a - algebraMap A F₁ b ∈ ξ.1.nonunits → z.Sends b b' →
      a - algebraMap k F b' ∈ x.1.nonunits)
    (L : IntermediateField F₁ B) (T : IntermediateField F A) [Normal F₁ L] [Normal F T]
    (hL : IsUnr A F₁ {ξ.1} L) (hT : IsUnr k F {x.1} T) :
    ∃ e : (L ≃ₐ[F₁] L) ≃* (T ≃ₐ[F] T), (∀ σ, IsCuspidal x.1 (e σ) ↔ IsCuspidal ξ.1 σ) ∧
      ∀ (d : B ≃ₐ[F₁] B) (γ : A ≃ₐ[F] A), (∀ y a, R.Sends y a → R.Sends (d y) (γ a)) →
        e (AlgEquiv.restrictNormalHom L d) = AlgEquiv.restrictNormalHom T γ := by
  let : Algebra A L := ((algebraMap F₁ L).comp (algebraMap A F₁)).toAlgebra
  have : IsScalarTower A F₁ L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨Z, e, hZz, hZF, -, hact, hcusp, -⟩ := CurveTheory.specialisation k F A F₁ L k F T i (.id F) z ξ x
    hA ((Cardinal.mk_le_of_injective (algebraMap k A).injective).trans hA) hF hi
    ⟨fun _ => rfl, hF.finite.imp fun _ h => h.1, by simp⟩ hz hzk hx hL hT
  obtain ⟨τ, hτ⟩ := exists_conj_sends (F := F₁) (MovingPointSpecialisation.pull R (algebraMap L B) (.id A))
    (MovingPointSpecialisation.pull Z (.id L) (algebraMap T A)) <|
    MovingPointSpecialisation.const_unique hi z (algebraMap F A)
      (fun _ _ h => h.map' (IsScalarTower.toAlgHom k F A).toLinearMap
        (LinearMap.ker_eq_bot.2 (algebraMap F A).injective))
      (MovingPointSpecialisation.pull R (algebraMap F₁ B) (.id A)) (MovingPointSpecialisation.pull Z (algebraMap F₁ L) (algebraMap T A)) hRz
      (fun a b h => MovingPointSpecialisation.pull_sends.2 ⟨_, hZz.2 a b h, rfl⟩) hRF
      fun a => MovingPointSpecialisation.pull_sends.2 ⟨_, hZF a, rfl⟩
  replace hτ (y : L) (b : A) : R.Sends y b ↔ ∃ t : T, Z.Sends (τ y) t ∧ t = b :=
    (hτ y b).symm.trans MovingPointSpecialisation.pull_sends
  let e' := (MulAut.conj τ).trans e
  have hact' (σ : L ≃ₐ[F₁] L) (y : L) (t : T) (h : R.Sends y t) : R.Sends (σ y) (e' σ t) := by
    obtain ⟨t', h', ht⟩ := (hτ _ _).1 h
    obtain rfl := Subtype.ext ht
    exact (hτ _ _).2 ⟨_, by simpa [e'] using hact (MulAut.conj τ σ) _ _ h', rfl⟩
  have hres (y : L) (hy : y.1 ∈ R.W) : ∃ t : T, R.Sends y t := by
    obtain ⟨b, hb⟩ := MovingPointSpecialisation.ex hy
    obtain ⟨t, -, rfl⟩ := (hτ _ _).1 hb
    exact ⟨t, hb⟩
  refine ⟨e', fun σ => ?_, fun d γ h => ?_⟩
  · have : IsCuspidal x.1 (e' σ) ↔ IsCuspidal ξ.1 (τ * σ * τ⁻¹) := by
      rw [isCuspidal_iff_cusps, isCuspidal_iff_cusps, ← hcusp, Set.exists_mem_image]
      exact exists_congr fun I => and_congr_right fun _ => Subgroup.mem_map_iff_mem e.injective
    exact this.trans ⟨fun h => by simpa [mul_assoc] using h.conj τ, fun h => by simpa using h.conj τ⁻¹⟩
  have hmem (σ : L ≃ₐ[F₁] L) (y : L) (hy : y.1 ∈ R.W) : (σ y).1 ∈ R.W :=
    (hres y hy).elim fun t ht => (hact' σ y t ht).1
  obtain ⟨σ, hσ⟩ := e'.surjective (AlgEquiv.restrictNormalHom T γ)
  obtain ⟨g, hg, hgL⟩ := exists_inertial_lift L R.W (σ⁻¹ * AlgEquiv.restrictNormalHom L d)
    ⟨fun y => ⟨fun hy => by simpa using hmem (σ⁻¹ * AlgEquiv.restrictNormalHom L d)⁻¹ _ hy, hmem _ y⟩,
      fun y hy => by
        obtain ⟨t, ht⟩ := hres y hy
        have h₁ := hact' σ⁻¹ (AlgEquiv.restrictNormalHom L d y) (e' σ t) (by
          rw [hσ, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
          exact h _ _ ht)
        rw [MovingPointSpecialisation.nonunits_comap, ← MovingPointSpecialisation.zero_iff]
        simpa using MovingPointSpecialisation.sub h₁ ht⟩
  obtain rfl := hR g hg
  rw [← hσ, inv_mul_eq_one.1 (AlgEquiv.ext fun y => Subtype.ext (hgL y).symm : σ⁻¹ * _ = 1)]

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
