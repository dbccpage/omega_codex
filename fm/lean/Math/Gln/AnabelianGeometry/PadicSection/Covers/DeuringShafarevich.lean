import Gln.AnabelianGeometry.PadicSection.Covers.InertiaFreeCovers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Forms ProPGrothendieck.MotivicMarkedExtensions.T1 KaehlerDifferential

namespace DeuringShafarevich
variable {p : ℕ} [Fact p.Prime] {κ R H : Type} [Field κ] [Field R] [Algebra κ R] [Group H]

theorem exists_inclusion {S T : Subgroup H} (h : S ≤ T) :
    ∃ ι : S →* T, (∀ σ, (ι σ).1 = σ.1) ∧ ∀ τ : T, τ.1 ∈ S → ∃ σ, ι σ = τ :=
  ⟨Subgroup.inclusion h, fun _ => rfl, fun τ hτ => ⟨⟨τ, hτ⟩, rfl⟩⟩

theorem exists_fixed [CharP R p] [Finite H] (hH : IsPGroup p H) (act : H →* R ≃ₐ[κ] R)
    {M : AddSubgroup R} {a : R} (ha : a ≠ 0) (hM : ∀ h, act h a ∈ M) :
    ∃ b ∈ M, b ≠ 0 ∧ ∀ h, act h b = b := by
  let N := AddSubgroup.closure (Set.range fun h => act h a)
  have tors (b : N) : p • b = 0 := Subtype.ext (by simp)
  have : Finite N := AddCommGroup.finite_of_fg_isAddTorsion N fun b =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p, (Fact.out : p.Prime).pos, tors b⟩
  have stable (h : H) : N ≤ N.comap (act h : R →+ R) :=
    (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun g =>
      AddSubgroup.subset_closure ⟨h * g, by simp⟩)
  let _ : MulAction H N :=
    { smul h b := ⟨act h b, stable h b.2⟩
      one_smul b := Subtype.ext (show act 1 b = b by simp)
      mul_smul g h b := Subtype.ext (show act (g * h) b = act g (act h b) by simp) }
  have dvd := addOrderOf_dvd_natCard (⟨a, AddSubgroup.subset_closure ⟨1, by simp⟩⟩ : N)
  rw [addOrderOf_eq_prime (tors _) fun e => ha (congrArg Subtype.val e)] at dvd
  obtain ⟨b, hb, h0⟩ := hH.exists_fixed_point_of_prime_dvd_card_of_fixed_point N dvd (a := 0)
    fun h => Subtype.ext (map_zero (act h))
  exact ⟨b, (AddSubgroup.closure_le M).2 (Set.range_subset_iff.2 hM) b.2,
    fun e => h0 (Subtype.ext e.symm), fun h => congrArg Subtype.val (hb h)⟩

section Derivation
variable {d : Derivation κ R R} {x : R} (hd : ∀ f, D κ R f = d f • D κ R x)
include hd

theorem regular_apply (g : R ≃ₐ[κ] R) (hg : ∀ f, d (g f) = g (d f)) {f : R}
    (hf : D κ R f ∈ regular κ R) : D κ R (g f) ∈ regular κ R := by
  let T : Ω[R⁄κ] →ₗ[κ] Ω[R⁄κ] := (LinearMap.toSpanSingleton R _ (D κ R x)).restrictScalars κ ∘ₗ
    g.toLinearMap ∘ₗ d.liftKaehlerDifferential.restrictScalars κ
  have hT (a b : R) : T (a • D κ R b) = g a • D κ R (g b) := by
    rw [hd (g b), hg]
    simp [T, mul_smul]
  simp only [regular, Submodule.mem_iInf] at hf ⊢
  intro P hP
  have place : IsPlace κ (P.comap (g : R →+* R)) :=
    ⟨fun e => hP.ne (eq_top_iff.2 (g.surjective.forall.2 fun a _ => eq_top_iff.1 e (x := a) trivial)),
      fun c => by simpa using hP.mem c⟩
  rw [show D κ R (g f) = T (D κ R f) by simpa using (hT 1 f).symm, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (hf _ place)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.subset_span ⟨g a, ha, g b, hb, hT a b⟩

theorem fixes_exact [CharP R p] [Finite H] (hH : IsPGroup p H) (act : H →* R ≃ₐ[κ] R)
    (faithful : Function.Injective act) (γ : R ≃ₐ[κ] R) {l : ℕ} (hl : ¬ p ∣ l) (order : γ ^ l = 1)
    (comm : ∀ h, Commute γ (act h)) (dH : ∀ h f, d (act h f) = act h (d f))
    (dγ : ∀ f, d (γ f) = γ (d f))
    (base : ∀ f, (∀ h, act h f = f) → D κ R f ∈ regular κ R → γ (d f) = d f) {f : R}
    (hf : D κ R f ∈ regular κ R) : γ (d f) = d f := by
  let M : AddSubgroup R :=
    ((((regular κ R).comap (D κ R).toLinearMap).map d.toLinearMap) ⊓
      LinearMap.ker (∑ i ∈ Finset.range l, (γ ^ i).toLinearMap)).toAddSubgroup
  have mem (b : R) : b ∈ M ↔
      (∃ f, D κ R f ∈ regular κ R ∧ d f = b) ∧ ∑ i ∈ Finset.range l, (γ ^ i) b = 0 :=
    and_congr Iff.rfl (by rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply]; rfl)
  by_contra hne
  obtain ⟨b, hb, h0, fixed⟩ := exists_fixed (M := M) hH act (sub_ne_zero.2 hne) fun h => by
    refine (mem _).2 ⟨⟨act h (γ f - f), regular_apply hd _ (dH h) ?_, by rw [dH, map_sub d, dγ]⟩, ?_⟩
    · rw [map_sub]
      exact sub_mem (regular_apply hd γ dγ hf) hf
    · simp only [map_sub, ← AlgEquiv.mul_apply (act h) γ, ← (comm h).eq]
      exact (Finset.sum_range_sub (fun i => (γ ^ i) (act h (d f))) l).trans (by simp [order])
  obtain ⟨⟨g, hg, rfl⟩, trace⟩ := (mem b).1 hb
  have := Fintype.ofFinite H
  obtain ⟨θ, hθ⟩ := Deck.exists_sum_eq_one act faithful
  have e : d (∑ h, act h (θ ^ p * g)) = d g := by
    have : d (θ ^ p * g) = θ ^ p * d g := by simp
    simp only [map_sum, dH, this]
    simp only [map_mul, map_pow, fixed]
    rw [← Finset.sum_mul, ← sum_pow_char, hθ, one_pow, one_mul]
  have hγ : γ (d g) = d g := e ▸ base _
    (fun h => (map_sum _ _ _).trans (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun r => by simp))
    (by rwa [hd, e, ← hd])
  simp [Function.iterate_fixed hγ, h0, CharP.cast_eq_zero_iff R p, hl] at trace

end Derivation

variable {X : Curve p} {v : ValuationSubring X.Ω} [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v)
  {B Y₀ Y : X.Cover} {c : PadicAlgCl p → κ} {d : Derivation κ R R} {r : X.Ω → R} {f g : X.Ω}

theorem derivation_mem (hY : Φ.IsSmooth Y) (hf : f ∈ Φ.field Y) (hv : Φ.abs f ≤ 1) :
    Φ.D f ∈ Φ.field Y ∧ Φ.abs (Φ.D f) ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := hY.good.1.2.2.2.2 f hf
  rw [Φ.D_x, map_one, mul_one] at h₂
  exact ⟨h₁, h₂.trans hv⟩

theorem derivation_eq_iff (hY : Φ.IsSmooth Y) (hr : CurvesPositiveChar.IsResidueFieldOf Φ.abs Φ.D (Φ.field Y) c d r)
    (hf : f ∈ Φ.field Y) (hfv : Φ.abs f ≤ 1) (hg : g ∈ Φ.field Y) (hgv : Φ.abs g ≤ 1) :
    d (r f) = d (r g) ↔ Φ.abs (Φ.D f - Φ.D g) < 1 := by
  have := CurvesPositiveChar.absValueResidueHom_eq_zero_iff Φ.isNonarchimedean hr
    (⟨_, derivation_mem Φ hY hf hfv⟩ - ⟨_, derivation_mem Φ hY hg hgv⟩)
  rw [map_sub, sub_eq_zero] at this
  rwa [(hr.1 f hf f hf hfv hfv).2.2.2, (hr.1 g hg g hg hgv hgv).2.2.2]

variable (Y) in
def FixesExact (γ : X.Galois) : Prop :=
  ∀ f ∈ Φ.field Y, Φ.abs f ≤ 1 → ProPGrothendieck.CurveTowers.G.ReducesToRegularForm Φ.abs Φ.D (Φ.field Y) (Φ.D f) →
    Φ.abs (Φ.D (γ f) - Φ.D f) < 1

variable (generic : GenericFibreStep) (coordinate : CoordinateStep) (canonical : CanonicalStep)
include generic coordinate canonical

theorem forms (hY : Φ.IsSmooth Y) (curve : IsCurve κ R) (hc : CurvesPositiveChar.IsConstantResidueMap c)
    (hr : CurvesPositiveChar.IsResidueFieldOf Φ.abs Φ.D (Φ.field Y) c d r) :
    (∀ a, D κ R a = d a • D κ R (r Φ.x)) ∧ (∀ a b, D κ R a = D κ R b ↔ d a = d b) ∧
      (∀ g : R ≃ₐ[κ] R, g (r Φ.x) = r Φ.x → ∀ a, d (g a) = g (d a)) ∧
      ∀ f ∈ Φ.field Y, Φ.abs f ≤ 1 →
        (D κ R (r f) ∈ regular κ R ↔ ProPGrothendieck.CurveTowers.G.ReducesToRegularForm Φ.abs Φ.D (Φ.field Y) (Φ.D f)) := by
  obtain ⟨_, _, -⟩ := (CurvesPositiveChar.rc_holds p).2 κ c hc
  obtain ⟨_, _, _, -⟩ := coordinate κ R curve
  obtain ⟨gal, g, -, -, gn, -⟩ := generic p X v Φ Y hY.isEtale
  have hx := Deck.derivation_x Φ hY hr
  obtain ⟨-, ⟨K, hK⟩, -, chain, -⟩ := CurvesPositiveChar.hs_holds p κ ⟨R⟩ d _ hx
  obtain ⟨h0, hd, reg⟩ := (canonical p κ ⟨R⟩).2.2 d _ hx
  refine ⟨hd, fun a b => ?_, fun g hg a => ?_, fun f hf hv => ?_⟩
  · rw [hd a, hd b]
    exact (smul_left_injective R h0).eq_iff
  · exact ((chain R).2 g.toAlgHom d a).trans (by simp [hg, hx])
  · obtain ⟨h₁, h₂⟩ := derivation_mem Φ hY hf hv
    rw [hd, reg K hK, (hr.1 f hf f hf hv hv).2.2.2,
      (CurvesPositiveChar.reductionPointsAndForms_holds p X.Ω Φ.abs Φ.D _ Φ.ne_two Φ.isNonarchimedean Φ.abs_algebraMap g Φ.x gn gal Φ.D_x
        hY.good κ c ⟨R⟩ d r K hc hr hK).2.2 _ h₁, and_iff_right h₂]

theorem isNewOrdinary_iff (special : SpecialFibreStep) (hY : Φ.IsSmooth Y) {γ : X.Galois}
    (hγ : ∀ f ∈ Φ.field Y, γ f ∈ Φ.field Y ∧ Φ.abs (γ f) = Φ.abs f) :
    IsNewOrdinary X Y v γ ↔ FixesExact Φ Y γ := by
  obtain ⟨curve, c, d, hc, hr⟩ := special p X v Φ Y hY
  obtain ⟨-, eq, -, reg⟩ := forms Φ generic coordinate canonical hY curve hc hr
  have key (f f' : integers X Y v) := imp_congr (reg f.1.1 f.1.2 ((Φ.mem_iff _).1 f.2))
    ((eq _ _).trans (derivation_eq_iff Φ hY hr f'.1.2 ((Φ.mem_iff _).1 f'.2) f.1.2
      ((Φ.mem_iff _).1 f.2)))
  simp only [reduce_coe] at key
  refine ⟨fun h f hf hv => ?_, fun h f f' e => (key f f').2 ?_⟩
  · exact (key ⟨⟨f, hf⟩, (Φ.mem_iff f).2 hv⟩
      ⟨⟨γ f, (hγ f hf).1⟩, (Φ.mem_iff _).2 ((hγ f hf).2.le.trans hv)⟩).1 (h _ _ rfl)
  · rw [e]
    exact h _ f.1.2 ((Φ.mem_iff _).1 f.2)

theorem fixesExact_cover (hurwitz : HurwitzStep) [Finite H] {l : ℕ}
    {χ : geometricGroup X B →* Multiplicative (ZMod l)} {ρ : geometricGroup X B →* H}
    {γ : geometricGroup X B} (hB : Φ.IsSmooth B) (hl : ¬ p ∣ l) (hH : IsPGroup p H)
    (unramified : IsUnramified v (χ.prod ρ)) (onto : Function.Surjective (χ.prod ρ))
    (hY₀ : IsCoverOf χ Y₀) (hY : IsCoverOf (χ.prod ρ) Y) (hγ : ρ γ = 1) (smooth₀ : Φ.IsSmooth Y₀)
    (base : FixesExact Φ Y₀ γ.1) (curve : IsCurve κ R) (hc : CurvesPositiveChar.IsConstantResidueMap c)
    (hr : CurvesPositiveChar.IsResidueFieldOf Φ.abs Φ.D (Φ.field Y) c d r) (zero : ∀ f, ¬ (f ∈ Y ⊔ X.geometric ∧ f ∈ v) → r f = 0) :
    FixesExact Φ Y γ.1 := by
  obtain ⟨smooth, free⟩ := smoothCoverStep_of generic hurwitz p X v Φ B Y _ _ hB unramified hY
  obtain ⟨act, freely, hact, -⟩ :=
    Deck.exists_act Φ generic hurwitz coordinate hB unramified hY onto curve hc hr zero
  obtain ⟨hd, -, chain, reg⟩ := forms Φ generic coordinate canonical smooth curve hc hr
  obtain ⟨ι, hι, range⟩ := exists_inclusion (geometricGroup_anti hY₀.le)
  have χι (σ) : χ (ι σ) = 1 := (hY₀.mem_geometricGroup_iff _).1 (by rw [hι]; exact σ.2)
  have le : Y₀ ⊔ X.geometric ≤ Y ⊔ X.geometric := fun f hf =>
    hY.mem_sup_iff.2 fun σ h => hY₀.mem_sup_iff.1 hf σ (congrArg Prod.fst h)
  have sup : Y₀ ⊔ Y ⊔ X.geometric = Y ⊔ X.geometric := by
    rw [sup_assoc, sup_eq_right.2 (le_sup_left.trans le)]
  have field : Φ.field (Y₀ ⊔ Y) = Φ.field Y := IntermediateField.ext fun f => by
    rw [Φ.mem_field, Φ.mem_field, sup]
  have cover : IsCoverOf (ρ.comp ι) (Y₀ ⊔ Y) := ⟨hY₀.isEtale.sup hY.isEtale, le_sup_left, fun σ => by
    rw [Curve.mem_fixingSubgroup_sup, and_iff_right (mem_geometricGroup.1 σ.2).1, ← hι, hY.mem_iff,
      MonoidHom.prod_apply, Prod.mk_eq_one, and_iff_right (χι σ), MonoidHom.comp_apply]⟩
  have unramified' : IsUnramified v (ρ.comp ι) := ⟨⟨_, cover.isEtale, fun σ => (cover.mem_iff σ).1⟩,
    fun σ h => (ρ.comp_apply ι σ).trans (congrArg Prod.snd (unramified.inertia (ι σ) (by rwa [hι])))⟩
  have onto' : Function.Surjective (ρ.comp ι) := fun h => by
    obtain ⟨σ, e⟩ := onto (1, h)
    obtain ⟨τ, rfl⟩ := range σ ((hY₀.mem_geometricGroup_iff σ).2 (congrArg Prod.fst e))
    exact ⟨τ, (ρ.comp_apply ι τ).trans (congrArg Prod.snd e)⟩
  obtain ⟨act', -, hact', descend⟩ := Deck.exists_act Φ generic hurwitz coordinate smooth₀ unramified'
    cover onto' curve hc (d := d) (r := r) (by rwa [field]) (by rwa [sup])
  have param := (Deck.of_unramified Φ generic hurwitz smooth₀ unramified' cover CurvesPositiveChar.u2_holds).1
  rw [field] at param
  have agree : ∀ h, act' h = act (1, h) := onto'.forall.2 fun σ => AlgEquiv.ext fun a => by
    obtain ⟨f, -, -, rfl⟩ := hr.2.2 a
    rw [hact', ← χι σ, MonoidHom.comp_apply, ← MonoidHom.prod_apply, hact, hι]
  have commute : ∀ q a, d (act q a) = act q (d a) := onto.forall.2 fun σ =>
    chain _ ((hact σ _).trans (congrArg r (σ.2 ⟨Φ.x, hB.good.1.1.1⟩)))
  have fixed (f) (hf : f ∈ Φ.field Y) (hv : Φ.abs f ≤ 1) :
      act (χ γ, 1) (d (r f)) = d (r f) ↔ Φ.abs (Φ.D (γ.1 f) - Φ.D f) < 1 := by
    obtain ⟨h₁, h₂⟩ := (free.2 (Deck.galoisEquiv B Φ γ)).1 f hf
    rw [← commute, ← hγ, ← MonoidHom.prod_apply, hact]
    exact derivation_eq_iff Φ smooth hr h₁ (h₂.le.trans hv) hf hv
  obtain ⟨_, _, -⟩ := (CurvesPositiveChar.rc_holds p).2 κ c hc
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring R, IsPlace κ P := by
    obtain ⟨_, _, _, -⟩ := coordinate κ R curve
    obtain ⟨P⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_place (k := κ) (F := R)
    exact ⟨P.1, P.2.2, P.2.1⟩
  refine fun f hf hv h => (fixed f hf hv).1 (fixes_exact hd hH act' ?_ _ hl ?_ (fun h => ?_)
    (fun h => agree h ▸ commute _) (commute _) (fun a ha h => ?_) ((reg f hf hv).2 h))
  · exact (injective_iff_map_eq_one act').2 fun h e =>
      congrArg Prod.snd (freely (1, h) P hP fun a => by rw [← agree, e, AlgEquiv.one_apply])
  · rw [← map_pow, ← map_one act]
    exact congrArg act (Prod.ext (Multiplicative.toAdd.injective (by simp)) (one_pow l))
  · exact agree h ▸ ((Commute.one_right _).prod (Commute.one_left _)).map act
  · obtain ⟨g, hg, hv, rfl⟩ := descend a ha
    rw [Φ.mem_iff] at hv
    exact (fixed g (le hg) hv).2 (base g hg hv ⟨(derivation_mem Φ smooth₀ hg hv).1, fun W s hW hs =>
      ((reg g (le hg) hv).1 h).2 W s hW (param W s hW hs)⟩)

end DeuringShafarevich

open DeuringShafarevich in
theorem newOrdinaryDeuringShafarevich_of (generic : GenericFibreStep) (hurwitz : HurwitzStep)
    (special : SpecialFibreStep) (coordinate : CoordinateStep) (canonical : CanonicalStep) :
    NewOrdinaryDeuringShafarevich := by
  rintro p l _ X v B Y₀ Y H _ _ χ ρ γ ⟨_, Φ, hB⟩ hl hH unramified onto hY₀ hY hγ base
  obtain ⟨smooth₀, free₀⟩ := smoothCoverStep_of generic hurwitz p X v Φ B Y₀ _ χ hB
    (unramified.mono fun _ h => congrArg Prod.fst h) hY₀
  obtain ⟨smooth, free⟩ := smoothCoverStep_of generic hurwitz p X v Φ B Y _ _ hB unramified hY
  rw [isNewOrdinary_iff Φ generic coordinate canonical special smooth₀ (γ := γ.1)
    (free₀.2 (Deck.galoisEquiv B Φ γ)).1] at base
  rw [isNewOrdinary_iff Φ generic coordinate canonical special smooth (γ := γ.1)
    (free.2 (Deck.galoisEquiv B Φ γ)).1]
  obtain ⟨curve, c, d, hc, hr⟩ := special p X v Φ Y smooth
  refine fixesExact_cover Φ generic coordinate canonical hurwitz hB hl hH unramified onto hY₀ hY hγ
    smooth₀ base curve hc hr fun f hf => ?_
  rw [reduce, dif_neg hf]

end MainClauses.AnabelianReciprocity.PadicSection.Covers
