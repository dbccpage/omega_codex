import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.AnnulusDoubleCover
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.GaloisSubcovers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise MulAction IntermediateField Polynomial

namespace Disc
variable {q : ℕ} [Fact q.Prime] {Γ G M E : Type} [Field M] [Algebra (PadicAlgCl q) M] [Field E]
  [Algebra (PadicAlgCl q) E] [Group Γ] [MulSemiringAction Γ M] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [Group G] [MulSemiringAction G E] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {t s z : M} {c : PadicAlgCl q}

theorem IsCover.exists_eq_comp (h : IsCover (PadicAlgCl q) Γ t) (ι φ : M →ₐ[PadicAlgCl q] E)
    (ht : φ t = ι t) : ∃ g : Γ, ∀ x, φ x = ι (g • x) := by
  have agree (x : M) (hx : ∀ g : Γ, g • x = x) : φ x = ι x := by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ x).1 ((h.fixed x).1 hx)
    simp only [map_div₀, ← aeval_algHom_apply, ht]
  have mem (x : M) : φ x ∈ ι.range := by
    have fin := finite_orbit h.smooth x
    have : (∏ w ∈ fin.toFinset, (X - C w)).map (φ : M →+* E) = (∏ w ∈ fin.toFinset, (X - C w)).map ι := by
      ext n
      rw [coeff_map, coeff_map]
      exact agree _ fun g => by rw [← coeff_smul, smul_prod_X_sub_C]
    have := congrArg (eval (φ x)) this
    simp only [Polynomial.map_prod, eval_prod] at this
    obtain ⟨w, -, e⟩ := Finset.prod_eq_zero_iff.1
      (this.symm.trans (Finset.prod_eq_zero (i := x) (by simp) (by simp)))
    exact ⟨w, Eq.symm (by simpa [sub_eq_zero] using e)⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : M →ₐ[PadicAlgCl q] M, ∀ x, ι (ψ x) = φ x :=
    ⟨(AlgEquiv.ofInjectiveField ι).symm.toAlgHom.comp (φ.codRestrict _ mem),
      fun x => congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι).apply_symm_apply ⟨_, mem x⟩)⟩
  obtain ⟨g, hg⟩ := exists_smul_eq_apply h.smooth (ψ : M →+* M) fun x hx =>
    ι.injective ((hψ x).trans (agree x hx))
  exact ⟨g, fun x => (hψ x).symm.trans (congrArg ι (hg x))⟩

section
variable [Algebra M E] [IsScalarTower (PadicAlgCl q) M E]

theorem isGalois_of_isAlgClosed (F M E : Type) [Field F] [Field M] [Field E] [CharZero F] [IsAlgClosed E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E] [Algebra.IsAlgebraic F M]
    [Algebra.IsAlgebraic M E] : IsGalois F E :=
  have : IsAlgClosure F E := ⟨‹_›, .trans F M E⟩
  inferInstance

theorem isCover_galois (hz : Transcendental (PadicAlgCl q) z) [IsGalois (PadicAlgCl q)⟮z⟯ E] :
    IsCover (PadicAlgCl q) (E ≃ₐ[(PadicAlgCl q)⟮z⟯] E) (IsScalarTower.toAlgHom (PadicAlgCl q) M E z) where
  smooth := stabilizer_isOpen_of_isIntegral
  transcendental := (transcendental_algebraMap_iff (algebraMap M E).injective).2 hz
  fixed x := by
    rw [← Set.image_singleton (f := IsScalarTower.toAlgHom (PadicAlgCl q) M E), ← adjoin_map]
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed x).symm.trans
      ⟨fun ⟨y, e⟩ => ⟨y, y.2, e⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, e⟩⟩

theorem exists_sameCentre_lift [IsGalois M E] {ι : M →ₐ[PadicAlgCl q] E} (hι : ∀ x, algebraMap M E x = ι x)
    {V : ValuationSubring E} {V' : ValuationSubring M} (hV : IsEnd q z (V.comap (ι : M →+* E)))
    (hV' : IsEnd q z V') (same : SameCentre q z (V.comap (ι : M →+* E)) V') :
    ∃ V₁ : ValuationSubring E, V₁.comap (ι : M →+* E) = V' ∧ SameCentre q (ι z) V V₁ := by
  obtain ⟨V', rfl⟩ := exists_comap_eq (ι : M →+* E) V'
  rw [isEnd_comap] at hV hV'
  have fixed (x : M) (g : E ≃ₐ[M] E) : g • ι x = ι x := hι x ▸ g.commutes x
  obtain ⟨g, hg⟩ := exists_sameCentre (Γ := E ≃ₐ[M] E) stabilizer_isOpen_of_isIntegral (fixed z)
    ⟨hV.1, hV.2⟩ ⟨hV'.1, hV'.2⟩ fun f hf inv => by
    obtain ⟨f, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed f).2 inv
    rw [hι] at hf ⊢
    simpa [comap_lt_one] using same f ((isBounded_map ι).1 hf)
  refine ⟨_, SetLike.ext fun x => ?_, hg⟩
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    RingHom.coe_coe, fixed]

end

namespace IsAnnulus

theorem isAlgebraic (A : IsAnnulus c t s) (h : IsCover (PadicAlgCl q) Γ t) :
    Algebra.IsAlgebraic (PadicAlgCl q)⟮t + s⟯ M := by
  let F := algebraicClosure (PadicAlgCl q)⟮t + s⟯ M
  have : (PadicAlgCl q)⟮t⟯ ≤ F.restrictScalars _ := adjoin_simple_le_iff.2
    ⟨X ^ 2 - C (AdjoinSimple.gen _ (t + s)) * X + C (algebraMap _ _ c), by monicity!, by
      simp [← A.mul, eval₂_sub]; ring⟩
  have : Algebra.IsAlgebraic F M :=
    isAlgebraic_of_fixed h.smooth fun x hx => ⟨⟨x, this ((h.fixed x).1 hx)⟩, rfl⟩
  exact .trans _ F M

theorem mem_iff_of_sameCentre {t s y : E} (A : IsAnnulus c t s) (h : IsCover (PadicAlgCl q) G (t + s))
    (max : MaximumPrinciple) {n : ℕ} (hn : ¬ q ∣ n) (tame : ∀ g : G, g • t = t → g ^ n • y = y)
    (unramified : ∀ a W, ‖c‖ < ‖a‖ ∧ ‖a‖ < 1 → HasValue q t a W → ∀ g : G, g • t = t → g • W = W → g • y = y)
    {V V₁ V₂ : ValuationSubring E} (hV : IsEnd q t V) (h₁ : IsEnd q t V₁) (h₂ : IsEnd q s V₂)
    (same₁ : SameCentre q (t + s) V V₁) (same₂ : SameCentre q (t + s) V V₂) : y ∈ V ↔ y ∈ V₁ := by
  have := h.smulCommClass
  have conj (g k : G) (x : E) : (k⁻¹ * g * k) • x = x ↔ g • k • x = k • x := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  have normal {g : G} (hg : g • t = t) (k : G) : g • k • t = k • t := by
    rcases A.smul_eq_or h k with e | e <;> rw [e]
    exacts [hg, by simpa [hg] using h.smul_self g]
  obtain ⟨L, hL, ker⟩ := h.exists_level {t, y} (by simp)
  replace ker (g : G) (hg : g • t = t) (hy : ∀ k : G, (k⁻¹ * g * k) • y = y) : L.π g = 1 := ker g <| by
    rintro _ (rfl | rfl) k
    exacts [normal hg k, (conj ..).1 (hy k)]
  replace unramified (a W) (ha : ‖a‖ < 1) (hW : HasValue q (t + s) a W) :
      ∀ g : G, g • t = t → g • W = W → g • y = y := by
    obtain ⟨V₀, le, h₀⟩ := exists_extends_le hW.1
    have lt := lt_one_of_hasValue hW ha le h₀
    obtain ⟨b, hb⟩ := exists_constant (h.isParameter hW).ne ((h.sub a).isAlgebraic.1 t)
      (le (V₀.mem_of_valuation_le_one _ (A.lt_one h₀ lt).le))
    exact unramified b W ((A.lt_one_iff ⟨hW.1, hb⟩ le h₀).1 lt) ⟨hW.1, hb⟩
  obtain ⟨t, rfl⟩ := hL t (by simp)
  obtain ⟨y, rfl⟩ := hL y (by simp)
  obtain ⟨s, rfl⟩ : ∃ s', L.ι s' = s := ⟨algebraMap _ _ c / t, by
    rw [map_div₀, L.ι.commutes, ← A.mul, mul_div_cancel_left₀ _ hV.ne_zero]⟩
  have A' : IsAnnulus c t s := ⟨A.1, A.2, L.ι.injective (by simpa using A.mul)⟩
  rw [← map_add] at h same₁ same₂ unramified
  have h' := L.isCover h
  refine SetLike.ext_iff.1 (A'.eq_of_sameCentre h' (fun a W ha hW γ ht hγ => ?_) max (fun γ ht => ?_)
    ((isEnd_comap L.ι).2 hV) ((isEnd_comap L.ι).2 h₁) ((isEnd_comap L.ι).2 h₂)
    (sameCentre_comap L.ι same₁) (sameCentre_comap L.ι same₂)) y
  · obtain ⟨W, rfl⟩ := exists_comap_eq (L.ι : L.M →+* E) W
    obtain ⟨g, rfl, hg⟩ := L.exists_lift h.smooth hγ
    rw [L.smul_eq_iff] at ht
    rw [hasValue_comap _ (h'.sub_ne_zero a)] at hW
    exact ker g ht fun k => unramified a _ ha (hasValue_smul (h.smul_self k⁻¹) (h.sub_ne_zero a) hW) _
      ((conj ..).2 (normal ht k)) (by simp [mul_smul, hg])
  · obtain ⟨g, rfl⟩ := L.surjective γ
    rw [L.smul_eq_iff] at ht
    refine fun dvd => hn (dvd.trans (orderOf_dvd_of_pow_eq_one ?_))
    rw [← map_pow]
    refine ker _ ((stabilizer G _).pow_mem ht n) fun k => ?_
    have e := conj_pow (i := n) (a := k⁻¹) (b := g)
    rw [inv_inv] at e
    exact e ▸ tame _ ((conj ..).2 (normal ht k))

theorem comap_eq_of_sameCentre (A : IsAnnulus c t s) (h : IsCover (PadicAlgCl q) Γ t)
    (ι : M →ₐ[PadicAlgCl q] E) (hE : IsCover (PadicAlgCl q) G (ι (t + s))) (max : MaximumPrinciple)
    (tame : ∀ L : Level (PadicAlgCl q) Γ M, ¬ q ∣ Nat.card L.Γ)
    (unramified : ∀ a W, ‖c‖ < ‖a‖ ∧ ‖a‖ < 1 → HasValue q t a W → ∀ g : Γ, g • W = W → g = 1)
    {V V₁ V₂ : ValuationSubring E} (hV : IsEnd q (ι t) V) (h₁ : IsEnd q (ι t) V₁) (h₂ : IsEnd q (ι s) V₂)
    (same₁ : SameCentre q (ι (t + s)) V V₁) (same₂ : SameCentre q (ι (t + s)) V V₂) :
    V.comap (ι : M →+* E) = V₁.comap (ι : M →+* E) := by
  have := hE.smulCommClass
  have restrict (g : G) (hg : g • ι t = ι t) : ∃ γ : Γ, ∀ x, g • ι x = ι (γ • x) :=
    h.exists_eq_comp ι ((MulSemiringAction.toAlgHom _ E g).comp ι) hg
  rw [map_add] at hE same₁ same₂
  ext y
  obtain ⟨L, hL, -⟩ := h.exists_level {y} (by simp)
  refine mem_iff_of_sameCentre (y := ι y) ⟨A.1, A.2, by simpa using congrArg ι A.mul⟩ hE max (tame L)
    (fun g ht => ?_) (fun a W ha hW g ht hg => ?_) hV h₁ h₂ same₁ same₂ <;> obtain ⟨γ, hγ⟩ := restrict g ht
  · have (n : ℕ) : g ^ n • ι y = ι (γ ^ n • y) := by
      induction n with
      | zero => simp
      | succ n ih => simp only [pow_succ', mul_smul, ih, hγ]
    obtain ⟨y, rfl⟩ := hL y rfl
    rw [this, ← L.map_smul, map_pow, pow_card_eq_one', one_smul]
  · rw [hγ, unramified a _ ha ((hasValue_comap ι (h.sub_ne_zero a)).2 hW) γ, one_smul]
    refine smul_eq_of_mapsTo h.smooth fun x hx => ?_
    simpa [hg, hγ] using W.smul_mem_pointwise_smul g (ι x) hx

end IsAnnulus
end Disc
open Disc

theorem annulusCovers_of (max : MaximumPrinciple) : AnnulusCovers := by
  intro q _ G M _ _ _ _ _ _ _ _ _ P t c hP c0 c1 unramified V hV
  have h := isCover_of_isTameCover hP
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  have A : IsAnnulus c t (algebraMap _ M c / t) := ⟨c0, c1, mul_div_cancel₀ _ h.ne_zero⟩
  generalize algebraMap _ M c / t = s at A
  obtain ⟨V₂, h₂, same₂⟩ := A.exists_inner_end h hV
  refine ⟨fun V₁ h₁ same₁ => ?_, V₂, h₂, same₂⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl q) M).injective
  obtain ⟨E, _, _, _, _, _, _⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra M E) (_ : Algebra (PadicAlgCl q) E),
      IsScalarTower (PadicAlgCl q) M E ∧ IsAlgClosure M E :=
    ⟨AlgebraicClosure M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := A.isAlgebraic h
  have := isGalois_of_isAlgClosed M M E
  have := isGalois_of_isAlgClosed (PadicAlgCl q)⟮t + s⟯ M E
  have hE := isCover_galois (q := q) (E := E) (z := t + s) <| transcendental_iff_ne.2 fun b e =>
    (isParameter_end (A.isEnd hV)).ne b (by rw [e])
  let ι := IsScalarTower.toAlgHom (PadicAlgCl q) M E
  obtain ⟨V, rfl⟩ := exists_comap_eq (ι : M →+* E) V
  obtain ⟨V₁, rfl, lift₁⟩ := exists_sameCentre_lift (ι := ι) (fun _ => rfl) (A.isEnd hV) (A.isEnd h₁) same₁
  obtain ⟨V₂, rfl, lift₂⟩ := exists_sameCentre_lift (ι := ι) (fun _ => rfl) (A.isEnd hV) (A.isEnd' h₂) same₂
  rw [isEnd_comap] at hV h₁ h₂
  exact A.comap_eq_of_sameCentre h ι hE max (fun L => L.not_dvd_card hP.primeTo)
    (fun a W ha hW g hg => Subtype.ext (unramified a ha.1 ha.2 W hW g g.2 hg)) hV h₁ h₂ lift₁ lift₂

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
