import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.VanishingRanges
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S : SmallScheme₂}

theorem inv_pow_spec_field {κ : Type} [Field κ] {l : ℕ} (hl : (l : κ) ≠ 0) (k : ℕ) : Inv (l ^ k) (Sp κ) := by
  have : IsUnit ((l ^ k : ℕ) : κ) := by push_cast; exact (Ne.isUnit (pow_ne_zero k hl))
  have := this.map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom
  unfold Inv; simpa using this

theorem exists_lift_spec_field_of_isOpenImmersion {Ω : Type} [Field Ω] (j : X ⟶ Y) [IsOpenImmersion j] (x : Sp Ω ⟶ Y)
    (hx : x (IsLocalRing.closedPoint Ω) ∈ Set.range j) : ∃ y : Sp Ω ⟶ X, y ≫ j = x := by
  refine ⟨IsOpenImmersion.lift j x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  have : p = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
  subst this; exact hx

theorem exists_isIso_of_isA1 {B B' : SmallScheme₂} {q : B ⟶ S} {t : Γ(B, ⊤)} {q' : B' ⟶ S} {t' : Γ(B', ⊤)} (h : IsAffineLineOver q t)
    (h' : IsAffineLineOver q' t') : ∃ ψ : B' ⟶ B, IsIso ψ ∧ ψ ≫ q = q' := by
  obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := h B' q' fun _ => t'
  obtain ⟨χ, ⟨h3, h4⟩, -⟩ := h' B q fun _ => t
  refine ⟨ψ, ⟨χ, (h' B' q' fun _ => t').unique ⟨by simp [h1, h3], fun i => ?_⟩ ⟨by simp, fun i => by simp [fn]⟩,
    (h B q fun _ => t).unique ⟨by simp [h1, h3], fun i => ?_⟩ ⟨by simp, fun i => by simp [fn]⟩⟩, h1⟩
  · have e : fn (ψ ≫ χ) t' = fn ψ (fn χ t') := rfl
    exact e.trans ((congrArg (fn ψ) (h4 i)).trans (h2 i))
  · have e : fn (χ ≫ ψ) t = fn χ (fn ψ t) := rfl
    exact e.trans ((congrArg (fn χ) (h2 i)).trans (h4 i))

theorem isAff_id_elim0 (S : SmallScheme₂) : IsAff (𝟙 S) (Fin.elim0 : Fin 0 → Γ(S, ⊤)) := fun _ g _ =>
  ⟨g, ⟨by simp, fun i => i.elim0⟩, fun a ha => by simpa using ha.1⟩

theorem tdu_projectiveLine_one (hA : AffSt) {κ : Type} [Field κ] (Q : P1 (Sp κ)) : TDu Q.p 1 := by
  intro Ω _ _ x hx hp
  have key : ∀ {A : SmallScheme₂} (j : A ⟶ Q.P) [IsOpenImmersion j] (t : Γ(A, ⊤)), IsAffineLineOver (j ≫ Q.p) t →
      x (IsLocalRing.closedPoint Ω) ∈ Set.range j → Algebra.trdeg κ Ω ≤ (1 : ℕ) := by
    intro A j _ t ht hj
    obtain ⟨y, rfl⟩ := exists_lift_spec_field_of_isOpenImmersion j x hj
    exact (hA ((isAff_id_elim0 _).succ ht)).2.2 Ω y (by simpa using hx) (IsPreimmersion.of_comp y j)
  exact (Q.cov _).elim (key Q.j Q.t Q.a1) (key Q.j' Q.t' Q.a1')

theorem isLE_stalk_at_infinity {l m : ℕ} (hA : AffSt) (hloc : LocSt Λ l m) {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
    {b : Y ⟶ Sp κ} {s : Fin m → Γ(Y, ⊤)} (hb : IsAff b s) (Q : P1 Y) (F : Sh Λ Q.A) {J : D Λ Q.P}
    {φ : DerivedArrowOver Q.j 0 ((singleTerm₂ Λ _).obj F) J} (hφ : φ.IsPush) (w : Sp κ ⟶ Q.A')
    (hw : Q.j' (w (IsLocalRing.closedPoint κ)) ∉ Set.range Q.j) :
    ((derivedEtalePullback Λ w).obj ((derivedEtalePullback Λ Q.j').obj J)).IsLE ((m : ℤ) + 1) := by
  obtain ⟨h1, h2, h3⟩ := hA (hb.succ Q.a1')
  have : IsQuasiCompactSeparated Q.A' := IsQuasiCompactSeparated.of_isAffine
  have : IsAffineHom (Q.j ≫ Q.p) := IsAff.isAffineHom Q.a1
  have : QuasiCompact Q.j := QuasiCompact.of_comp Q.j Q.p
  have : IsQuasiCompactSeparated (pullback Q.j Q.j') := IsQuasiCompactSeparated.of_hom (pullback.snd Q.j Q.j')
  obtain ⟨φ', h'⟩ := (baseChangeAlong_etale (Λ := Λ) Q.j Q.j').push (IsPullback.of_hasPullback Q.j Q.j') hφ (bounded_single₂ F)
    (shc_isCartesianOfDegree _ F)
  refine stalk_le h' (bounded_single₂ _) ⟨κ, w⟩ _ fun A _ _ σ r hσ e n hn => ?_
  refine hloc κ hl Q.A' _ (fun Ω _ _ x a b _ => h3 Ω x a b) A σ hσ Q.t' ?_ _ (pullback.snd Q.j Q.j') ?_ _ _ _
    (IsPullback.of_hasPullback _ σ) _ n hn
  · by_contra hu
    have hu1 : IsUnit ((Scheme.ΓSpecIso (.of A)).hom (fn σ Q.t')) := by
      simpa [IsLocalRing.mem_maximalIdeal] using hu
    have hu2 : IsUnit (fn σ Q.t') := by
      simpa using hu1.map (Scheme.ΓSpecIso (.of A)).inv.hom
    have e' : specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ σ = w := e
    have hu3 : IsUnit (fn w Q.t') := by
      rw [← e']
      exact hu2.map (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))).appTop.hom
    apply hw
    rw [Q.ov']
    have : IsLocalRing.closedPoint κ ∈ w ⁻¹ᵁ Q.A'.basicOpen Q.t' := by
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hu3]; trivial
    exact this
  · rw [Scheme.Pullback.range_snd]
    ext y
    exact Q.ov' y

theorem isLE_stalk_push_projectiveLine_chart {l k m : ℕ} [Coef Λ l k] (hm : 1 ≤ m) (hA : AffSt) (hloc : LocSt Λ l m) {κ : Type} [Field κ]
    [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {b : Y ⟶ Sp κ} {s : Fin m → Γ(Y, ⊤)} (hb : IsAff b s) (Q : P1 Y)
    (F : Sh Λ Q.A) {L : D Λ Y} {φ : DerivedArrowOver (Q.j ≫ Q.p) 0 ((singleTerm₂ Λ _).obj F) L} (hφ : φ.IsPush) (x : Sp κ ⟶ Y) :
    ((derivedEtalePullback Λ x).obj L).IsLE ((m : ℤ) + 1) := by
  have : IsAffine Y := (hA hb).1
  have : IsQuasiCompactSeparated Y := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨J, φj, hJ0, hφj⟩ := DerivedArrowOver.exists_push Q.j ((singleTerm₂ Λ Q.A).obj F) 0
  have hJ : Bdd J := ⟨0, hJ0⟩
  obtain ⟨φp, hp⟩ := (hφj.bij Q.p (Q.j ≫ Q.p) rfl 0 0 (by simp) L).2 φ
  have hp' : φj.comp φp (Q.j ≫ Q.p) 0 rfl (by simp) = φ := hp
  have hφp : φp.IsPush := DerivedArrowOver.IsPush.of_comp (fg := Q.j ≫ Q.p) (k := 0) rfl (by simp) (by rw [hp']; exact hφ) hφj
  obtain ⟨P', p', g', sq⟩ : ∃ (P' : SmallScheme₂) (p' : P' ⟶ Sp κ) (g' : P' ⟶ Q.P), IsPullback g' p' Q.p x :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨Q', rfl, a, a', e, sa, sa', -, -⟩ := Q.bc sq
  simp only [eqToHom_refl, Category.id_comp] at e sa sa'
  subst e
  obtain ⟨φ', h'⟩ := ((properBaseChange_projLine (Λ := Λ) ((inv_pow_spec_field hl k).pull b) Q).baseChangeAlong_of_properBaseChange x).push sq hφp hJ (DerivedArrowOver.cart_isCartesianOfDegree g' J)
  obtain ⟨i, -, hic, hir⟩ := Q'.exists_inf
  refine (isLE_iff_hypercohomology _ _).2 ((h'.acyc.van _).1 (van_of_point i 2 _ (by omega) (by omega)
    (fun G n hn => cohomologicalDim_proper hl Q'.p (properBaseChange_projLine (inv_pow_spec_field hl k) Q') 1 (tdu_projectiveLine_one hA Q') G n (by omega)) _
    ((DerivedArrowOver.cart_isCartesianOfDegree g' J).bdd hJ) (fun z hz => ?_) ?_))
  · rw [hir, Set.notMem_compl_iff] at hz
    obtain ⟨y, hy⟩ := exists_lift_spec_field_of_isOpenImmersion Q'.j z.x hz
    have h0 : ((derivedEtalePullback Λ Q.j).obj J).IsLE 0 := open_le hφj (bounded_single₂ F) 0
    refine (isLE_pullback_iff_of_cartesian z.x (DerivedArrowOver.cart_isCartesianOfDegree g' J) ((y ≫ a) ≫ Q.j) (by rw [← hy, Category.assoc, Category.assoc, sa.w]) 0).1 ?_
    exact (isLE_pullback_iff_of_cartesian (y ≫ a) (DerivedArrowOver.cart_isCartesianOfDegree Q.j J) _ rfl 0).2 (IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 0 (add_zero _))
  · have hi : i (IsLocalRing.closedPoint κ) ∉ Set.range Q'.j := by
      rw [← Set.mem_compl_iff, ← hir]; exact ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := exists_lift_spec_field_of_isOpenImmersion Q'.j' i ((Q'.cov _).resolve_left hi)
    have hc : i ≫ g' = (y ≫ a') ≫ Q.j' := by rw [← hy, Category.assoc, Category.assoc, sa'.w]
    refine (isLE_pullback_iff_of_cartesian i (DerivedArrowOver.cart_isCartesianOfDegree g' J) _ hc _).1 ((isLE_pullback_iff_of_cartesian (y ≫ a') (DerivedArrowOver.cart_isCartesianOfDegree Q.j' J) _ rfl _).2
      (isLE_stalk_at_infinity hA hloc hl hb Q F hφj _ ?_))
    rintro ⟨u, hu⟩
    have hu' : Q.j u = g' (i (IsLocalRing.closedPoint κ)) :=
      hu.trans (congrArg (fun f : Sp κ ⟶ Q.P => f (IsLocalRing.closedPoint κ)) hc).symm
    obtain ⟨v, -, hv⟩ := Scheme.exists_preimage_of_isPullback sa u _ hu'
    exact hi ⟨v, hv⟩

theorem stalkBound_rational_points {l k : ℕ} [Coef Λ l k] (m : ℕ) (hm : 1 ≤ m) (hA : AffSt) (hloc : LocSt Λ l m) : ArtinStalkBoundRational Λ l m := by
  intro κ _ _ hl Y b s hb B q t hq F L φ hφ x _
  obtain ⟨Q⟩ := P1.nonempty Y
  obtain ⟨ψ, _, hψ⟩ := exists_isIso_of_isA1 hq Q.a1
  have h1 := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (shc_isCartesianOfDegree ψ F)).comp hφ hψ (add_zero 0)
  rw [max_eq_right (by omega)]
  exact isLE_stalk_push_projectiveLine_chart hm hA hloc hl hb Q _ h1 x

end EtaleCohomologyTheory
