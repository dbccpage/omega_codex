import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.EtaleLocus
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.Frames
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.GenericFibre
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Translates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Rigidity Points Filter
open Transfer (Point)

variable {g k : ℕ} {P : ProfiniteGrp.{0}} {N : OpenNormalSubgroup P} {X Y : MarkedCurve g P} {φ : Rule g P}

theorem mem_closure_range_iff {B E : Type} [CommRing B] [Field E] (j : B →+* E) (y : E) :
    y ∈ Subfield.closure (Set.range j) ↔ ∃ a b, y = j a / j b := by
  rw [Subfield.mem_closure_iff, ← j.coe_range, Subring.closure_eq]
  simp [eq_comm (a := y)]

theorem hasFibre_iff {𝒞 : Family g P} {t q} : 𝒞.HasFibre N t X q ↔ ∃ j : 𝒞.B →+* (X.toProCurve.level N).F,
    IsFibre t j ∧ (∀ (γ : P) b, j (γ • b) = Deck.mk N γ • j b) ∧ j 𝒞.x = toLevel N X q.x ∧
      ∀ i, j (𝒞.u i) = toLevel N X (q.u i) := by
  have hc (c) : algebraMap X.F X.E (algebraMap Qbar _ c) = X.toProCurve.inclusion N (algebraMap Qbar _ c) :=
    (AlgHom.commutes _ c).symm
  have hs := X.toProCurve.inclusion_smul N
  have hr (y) := X.toProCurve.mem_range_inclusion N (y := y)
  simp only [Family.HasFibre, hc, mem_closure_range_iff]
  simp only [← inclusion_toLevel N, ← hr]
  generalize X.toProCurve.inclusion N = ι at hs
  have hi : Function.Injective ι := ι.injective
  constructor
  · rintro ⟨j, h₁, h₂, h₃, h₄, h₅, h₆⟩
    obtain ⟨j, rfl⟩ : ∃ j', ι.toRingHom.comp j' = j :=
      ⟨(AlgEquiv.ofInjective ι hi).symm.toRingEquiv.toRingHom.comp (j.codRestrict ι.range fun b => (h₃ _).1 ⟨b, 1, by simp⟩),
        RingHom.ext fun b => congrArg Subtype.val ((AlgEquiv.ofInjective ι hi).apply_symm_apply _)⟩
    refine ⟨j, ⟨fun a => hi (h₁ a), (RingHom.ker_comp_of_injective j hi).symm.trans h₂, fun y => ?_⟩,
      fun γ b => hi ((h₄ γ b).trans (hs γ _).symm), hi h₅, fun i => hi (h₆ i)⟩
    obtain ⟨a, b, e⟩ := (h₃ _).2 ⟨y, rfl⟩
    exact ⟨a, b, hi (e.trans (map_div₀ ι _ _).symm)⟩
  · rintro ⟨j, h, h₄, h₅, h₆⟩
    refine ⟨ι.toRingHom.comp j, fun a => congrArg ι (h.const a), (RingHom.ker_comp_of_injective j hi).trans h.ker,
      fun y => ⟨?_, ?_⟩, fun γ b => (congrArg ι (h₄ γ b)).trans (hs γ _), congrArg ι h₅, fun i => congrArg ι (h₆ i)⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨_, map_div₀ ι _ _⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨a, b, rfl⟩ := h.exists_div y
      exact ⟨a, b, map_div₀ ι _ _⟩

theorem KeepsLevel.apply_map {e} (he : KeepsLevel N X Y e) (h : IsRegularAtLevel N φ) (q : X.Frame) :
    φ Y (q.map e.toRingEquiv) = φ X q := by
  obtain ⟨𝒞, ⟨t⟩, ht⟩ := X.exists_family q N
  obtain ⟨a, ha⟩ := h 𝒞 fun t => ⟨X, q, ht t⟩
  obtain ⟨j, hj, hs, hx, hu⟩ := hasFibre_iff.1 (ht t)
  obtain ⟨ε, hε, he⟩ := he
  refine (ha t _ _ (hasFibre_iff.2 ⟨ε.toRingEquiv.toRingHom.comp j, ⟨by simp [hj.const],
    (RingHom.ker_comp_of_injective j ε.injective).trans hj.ker, ε.surjective.forall.2 fun y => ?_⟩,
    by simp [hs, hε], by simp [hx, he], by simp [hu, he]⟩)).trans (ha t X q (ht t)).symm
  obtain ⟨a, b, rfl⟩ := hj.exists_div y
  exact ⟨a, b, map_div₀ ε _ _⟩

open Series in
theorem exists_isFibre_away {G A : Type} [Group G] [Fintype G] [CommRing A] [Algebra Qbar A] {n : ℕ} {W : Cover G n A}
    {Δ : Polynomial A} (hΔ : Δ.Monic) {t : A →ₐ[Qbar] Qbar} {C : GaloisCurve Qbar g G} {W₀} (j₀ : C.Presentation W₀)
    (hW : W.map (t : A →+* Qbar) = W₀) (hi : Function.Injective j₀.expand) :
    ∃ j : away W Δ →+* C.F, IsFibre t j ∧ ∀ b, j₀.expand (j b) = Series.map (t : A →+* Qbar) b.1 := by
  subst hW
  obtain ⟨j, hj⟩ : ∃ j : away W Δ →+* C.F, ∀ b, j₀.expand (j b) = Series.map (t : A →+* Qbar) b.1 :=
    ⟨(AlgEquiv.ofInjective _ hi).symm.toRingEquiv.toRingHom.comp
      (((Series.map (t : A →+* Qbar)).comp (away W Δ).val.toRingHom).codRestrict j₀.expand.range fun ⟨b, m, h⟩ =>
        j₀.range_eq.ge (W.mapsTo_fractions _ ⟨Δ ^ m, hΔ.pow m, by rwa [map_pow]⟩)),
      fun b => congrArg Subtype.val ((AlgEquiv.ofInjective _ hi).apply_symm_apply _)⟩
  have hc (a) : j (algebraMap A _ a) = algebraMap Qbar _ (t a) := hi (by simp [hj])
  let R : Subalgebra Qbar (Series G n Qbar) := ⟨(j₀.expand.toRingHom.comp j).rangeS, fun c =>
    ⟨algebraMap A _ (algebraMap Qbar A c), by simp only [RingHom.comp_apply, hc]; simp⟩⟩
  have hR : (W.map (t : A →+* Qbar)).ring ≤ R := Algebra.adjoin_le <| by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨w, ring_le_away W Δ hw⟩, hj _⟩
  have hs (f) (hf : f ∈ (W.map (t : A →+* Qbar)).ring) : ∃ b, j₀.expand (j b) = f := hR hf
  refine ⟨j, ⟨hc, le_antisymm (fun b (hb : j b = 0) => mem_map_away hΔ (t : A →+* Qbar) (by rw [← hj, hb, map_zero]))
    (Ideal.map_le_iff_le_comap.2 fun a ha => (hc a).trans ((map_eq_zero _).2 ha)), fun y => ?_⟩, hj⟩
  obtain ⟨p, hp, h⟩ := j₀.range_eq.le (j₀.expand.mem_range_self y)
  obtain ⟨a, ha⟩ := hs _ h
  obtain ⟨b, hb⟩ := hs _ (Cover.poly_mem _ p)
  have := hi.nontrivial
  exact ⟨a, b, eq_div_of_mul_eq (ne_zero_of_map (f := j₀.expand) (hb ▸ (isUnit_poly hp).ne_zero))
    (hi (by rw [map_mul, ha, hb, mul_comm]))⟩

theorem isRegularRule_of_isRegularAtLevel (h : IsRegularAtLevel N φ) (S : Slice Qbar g (Deck N))
    (hS : ∀ t : S.A →ₐ[Qbar] Qbar, t S.boundary ≠ 0 → ∃ X q, S.HasMarkedFibre t X q) : S.IsRegularRule φ := by
  obtain ⟨A, _, _, _, _, _⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra Qbar A) (_ : Algebra S.A A),
      IsScalarTower Qbar S.A A ∧ IsLocalization.Away S.boundary A :=
    ⟨Localization.Away S.boundary, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := Algebra.Smooth.of_isLocalization_Away (A := A) S.boundary
  have := Algebra.Smooth.comp Qbar S.A A
  let := ((algebraMap Qbar S.A).comp (algebraMap ℚ Qbar)).toAlgebra
  let := ((algebraMap Qbar A).comp (algebraMap ℚ Qbar)).toAlgebra
  obtain ⟨Δ, hΔ⟩ := exists_isStable S
  let η := algebraMap S.A A
  have hW := hΔ.toIsAdmissible.map η
  let 𝒞 : Family g P :=
    letI := MulSemiringAction.compHom (away (S.cover.map η) (Δ.map η)) (Deck.mk N)
    { A := A
      B := away (S.cover.map η) (Δ.map η)
      smooth := smooth_away hW
      commutes := ⟨fun _ _ _ => rfl⟩
      x := ⟨Series.coord, ring_le_away _ _ (Cover.coord_mem _)⟩
      u i := ⟨Series.map η (S.frame i), 1, by
        simpa only [pow_one, map_mul, Series.map_poly] using
          S.cover.map_mem η (hΔ.poly_mul_mem (frame_mem_quadratic S i).1.1)⟩ }
  have key (t : A →ₐ[Qbar] Qbar) (X q) (h : S.HasMarkedFibre (t.comp (IsScalarTower.toAlgHom Qbar S.A A)) X q) :
      𝒞.HasFibre N t X q := by
    obtain ⟨-, j₀, hx, hu⟩ := h
    have hi := injective_expand S j₀
    obtain ⟨j, hj, e⟩ := exists_isFibre_away (t := t) hW.monic j₀ (S.cover.map_map η _) hi
    exact hasFibre_iff.2 ⟨j, hj, fun γ b => hi ((e _).trans ((j₀.expand_smul _ _).trans (congrArg _ (e b))).symm),
      hi ((e _).trans ((Series.map_coord _).trans hx.symm)), fun i => hi ((e _).trans (hu i).symm)⟩
  obtain ⟨b, hb⟩ := h 𝒞 fun t => (hS (t.comp (IsScalarTower.toAlgHom Qbar S.A A))
    ((IsLocalization.Away.algebraMap_isUnit (S := A) S.boundary).map t).ne_zero).imp fun X h => h.imp (key t X)
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (S := A) S.boundary b
  refine ⟨a, n, fun t X q ht => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t' : A →ₐ[Qbar] Qbar, t'.comp (IsScalarTower.toAlgHom Qbar S.A A) = t :=
    ⟨IsLocalization.Away.liftAlgHom _ ht.1.isUnit, AlgHom.ext fun a => by simp⟩
  rw [hb t X q (key t X q ht)]
  simpa using congrArg t e

theorem exists_deckAction (𝒞 : Family g P) (h : ∀ t, ∃ X q, 𝒞.HasFibre N t X q) :
    ∃ act : Deck N →* 𝒞.B ≃ₐ[𝒞.A] 𝒞.B, ∀ γ b, act (Deck.mk N γ) b = γ • b := by
  refine ⟨QuotientGroup.lift N.toSubgroup (MulSemiringAction.toAlgAut P 𝒞.A 𝒞.B) fun γ hγ =>
    AlgEquiv.ext fun b => by_contra fun (hb : γ • b ≠ b) => ?_, fun _ _ => rfl⟩
  let := ((algebraMap 𝒞.A 𝒞.B).comp (algebraMap Qbar 𝒞.A)).toAlgebra
  have : IsScalarTower Qbar 𝒞.A 𝒞.B := .of_algebraMap_eq' rfl
  have := Algebra.Smooth.comp Qbar 𝒞.A 𝒞.B
  obtain ⟨τ, hτ⟩ := exists_apply_ne_zero Qbar (sub_ne_zero.2 hb)
  obtain ⟨X, q, h⟩ := h (τ.comp (IsScalarTower.toAlgHom Qbar 𝒞.A 𝒞.B))
  obtain ⟨j, hj, hs, -⟩ := hasFibre_iff.1 h
  exact hτ (hj.apply_eq_zero τ (fun _ => rfl) (by rw [map_sub, hs, mk_eq_one.2 hγ, one_smul, sub_self]))

theorem IsGeneral.exists_value (hg : 2 ≤ g) (hφ : HasWeight k φ) {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Algebra Qbar L] {I : Type*} {l : Filter I} [l.NeBot] {w : I → Point L} (hl : Tendsto w l (general L))
    {C : GaloisCurve L g (Deck N)} {X : I → MarkedCurve g P} {q : ∀ i, (X i).Frame}
    {r : ∀ i, ConstantReduction (w i) C.F ((X i).toProCurve.level N).F} (h : IsGeneral r l)
    (hG : ∀ i (γ : Deck N) f f₀, (r i).Maps f f₀ → (r i).Maps (γ • f) (γ • f₀)) {x u}
    (hq : ∀ i, (r i).MapsFrame (q i) (toLevel N (X i)) x u) {S : Slice Qbar g (Deck N)} (hS : S.IsRegularRule φ)
    {i₀ t₀ q₀} (h₀ : S.HasMarkedFibre t₀ (X i₀) q₀) :
    ∃ c, ∀ᶠ i in pure i₀ ⊔ l, c ∈ (w i).ring ∧ w i c = φ (X i) (q i) := by
  let ρ (i) : C.Reduction (w i).trait ((X i).toProCurve.level N) :=
    { ring := (r i).ring
      reduce := (r i).reduce
      surjective f₀ := let ⟨f, hf⟩ := h.surjective i f₀; ⟨⟨f, hf.mem⟩, hf.eq⟩
      reduce_const a := ⟨((r i).maps_const a.2).mem,
        ((r i).maps_const a.2).eq.trans (congrArg _ ((w i).special_rationalPlace a).symm)⟩
      reduce_smul γ f := ⟨(hG i γ _ _ ((r i).maps f.2)).mem, (hG i γ _ _ ((r i).maps f.2)).eq⟩ }
  obtain ⟨ht₀, j₀, -⟩ := h₀
  obtain ⟨η, hη, -, ⟨j⟩⟩ := exists_presentation_generic hg (ρ i₀) ht₀ j₀
  have hfr (a) := quadratic_le_fractions _ (frame_mem_quadratic S a)
  choose! lift hlift using fun s (hs : s ∈ S.cover.fractions) => j.range_eq.ge (S.cover.mapsTo_fractions (η : S.A →+* L) hs)
  have key : ∀ᶠ i in pure i₀ ⊔ l, ∃ t q', IsCentre (w i) η t ∧ S.HasMarkedFibre t (X i) q' ∧
      (r i).MapsFrame q' (toLevel N (X i)) (lift Series.coord) (lift ∘ S.frame) := by
    refine (eventually_sup.2 ⟨eventually_pure.2 ⟨t₀, hη⟩, hl.eventually (eventually_isCentre η)⟩).mono fun i ⟨t, ht⟩ => ?_
    obtain ⟨h0, j₀, hj⟩ := exists_presentation_special hg ht j (ρ i)
    obtain ⟨q', -, hx, hu⟩ := exists_hasFrame hg h0 j₀ (toLevel N (X i)) (mem_range_toLevel N (X i))
    have hm {s y} (hs : s ∈ S.cover.fractions) (e : j₀.expand y = Series.map (t : S.A →+* Qbar) s) : (r i).Maps (lift s) y := by
      obtain ⟨f, e₁, e₂⟩ := hj s hs
      rw [injective_expand S j ((hlift s hs).trans e₁.symm), injective_expand S j₀ (e.trans e₂.symm)]
      exact (r i).maps f.2
    exact ⟨t, q', ht, ⟨h0, j₀, hx, hu⟩, hm (coord_mem_fractions _) (by simpa), fun a => hm (hfr a) (hu a)⟩
  have hJ (a) : ∃ J : _ → L, u a * derivative L (lift Series.coord) x ^ 2 = ∑ b, J b • lift (S.frame b) := by
    simp only [eq_comm (a := u a * _), ← Submodule.mem_span_range_iff_exists_fun]
    by_contra hu
    obtain ⟨-, q', -, -, h'⟩ := eventually_pure.1 (eventually_sup.1 key).1
    have := ConstantReduction.linearIndependent h'.2
      (q'.linearIndependent.map' (toLevel N _).toLinearMap (LinearMap.ker_eq_bot.2 (toLevel N (X i₀)).injective))
    obtain ⟨i, hi, -, q', -, -, h'⟩ := ((h.linearIndependent (this.finCons hu)).and (eventually_sup.1 key).2).exists
    obtain ⟨m, -, hm⟩ := q'.exists_matrix (q i)
    rw [Fin.comp_cons, linearIndependent_finCons, (h'.maps hg (hq i) a).eq,
      (q'.differential_eq_sum_iff hg _ _ _).1 (hm a), map_sum] at hi
    exact hi.2 (sum_mem fun b _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, (h'.2 b).eq⟩))
  choose J hJ using hJ
  obtain ⟨a, n, ha⟩ := hS
  refine ⟨η a / η (S.boundary ^ n) / Matrix.det J ^ k, key.mono fun i ⟨t, q', ht, hf, h'⟩ => ?_⟩
  have hd := h'.frameRatio hg (hq i) hJ
  have h₁ : w i (η (S.boundary ^ n)) ≠ 0 := by simp [(ht _).2, hf.1]
  have h₂ : w i (Matrix.det J ^ k) ≠ 0 := by simp [hd.ne_zero]
  have h₃ := (w i).div_mem (ht a).1 h₁
  refine ⟨(w i).div_mem h₃ h₂, ?_⟩
  rw [(w i).value_div h₃ h₂, (w i).value_div (ht a).1 h₁, (ht _).2, (ht _).2, ← ha t _ _ hf, hd.apply_eq hφ]
  simp [hf.1, hd.ne_zero]

theorem isRegularAtLevel_of_slices (hg : 2 ≤ g) (hφ : HasWeight k φ)
    (H : ∀ X, ∃ (S : Slice Qbar g (Deck N)) (t q : _), S.HasMarkedFibre t X q ∧ S.IsRegularRule φ) :
    IsRegularAtLevel N φ := fun 𝒞 h𝒞 => by
  refine (exists_forall_apply_eq (fun t v => ∃ X q, 𝒞.HasFibre N t X q ∧ φ X q = v)
    (fun t => let ⟨X, q, h⟩ := h𝒞 t; ⟨_, X, q, h, rfl⟩) fun L _ _ _ _ ι => ?_).imp
    fun a ha t X q h => ha t _ ⟨X, q, h, rfl⟩
  let := ι.toAlgebra
  have := IsScalarTower.of_algHom ι
  let I := {i : Point L × (𝒞.A →ₐ[Qbar] Qbar) × Σ X : MarkedCurve g P, X.Frame //
    IsCentre i.1 ι i.2.1 ∧ 𝒞.HasFibre N i.2.1 i.2.2.1 i.2.2.2}
  let l := (general L).comap fun i : I => i.1.1
  have hl : Tendsto (fun i : I => i.1.1) l (general L) := tendsto_comap
  have : l.NeBot := NeBot.comap_of_range_mem inferInstance <| (eventually_isCentre ι).mono fun w ⟨t, ht⟩ =>
    let ⟨X, q, h⟩ := h𝒞 t; ⟨⟨(w, t, ⟨X, q⟩), ht, h⟩, rfl⟩
  obtain ⟨act, hact⟩ := exists_deckAction 𝒞 h𝒞
  choose j hj hs hx hu using fun i : I => hasFibre_iff.1 i.2.2
  obtain ⟨C, β, r, h, hβ, hG⟩ := exists_galoisCurve (x := 𝒞.x) act hl (fun i : I => i.2.1) hj
    (fun i => (surjective_mk N).forall.2 fun γ b => by rw [hact, hs]) fun i => by
      rw [hx]; exact mt (isAlgebraic_algHom_iff _ (toLevel N i.1.2.2.1).injective).1 (Curve.Frame.transcendental _ hg)
  choose S t q hq hS using H
  choose c hc using fun i : I => h.exists_value hg hφ hl (X := fun i : I => i.1.2.2.1) (q := fun i => i.1.2.2.2) hG
    (x := β 𝒞.x) (u := β ∘ 𝒞.u) (fun i => ⟨hx i ▸ hβ i _, fun a => hu i a ▸ hβ i _⟩) (hS _) (hq i.1.2.2.1)
  simp only [eventually_sup, eventually_pure] at hc
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have e (i) : c i₀ = c i := eq_of_frequently_value_eq <| hl.frequently
    (((hc i₀).2.and (hc i).2).mono fun _ h => h.1.2.trans h.2.2.symm).frequently
  refine ⟨c i₀, ?_⟩
  rintro w t _ ht ⟨X, q, h, rfl⟩
  rw [e ⟨(w, t, ⟨X, q⟩), ht, h⟩]
  exact (hc ⟨(w, t, ⟨X, q⟩), ht, h⟩).1

end MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
