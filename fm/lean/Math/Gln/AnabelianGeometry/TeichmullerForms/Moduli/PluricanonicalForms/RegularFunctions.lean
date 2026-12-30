import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Traits
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Henselization
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Filter TensorProduct nonZeroDivisors
open Transfer (Point)

section smooth
variable (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
include k

theorem exists_mul_eq_zero_or (p : Ideal A) [hp : p.IsPrime] {x y : A} (h : x * y = 0) :
    ∃ s ∉ p, s * x = 0 ∨ s * y = 0 := by
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let φ : Localization.Away f →+* Localization.AtPrime p :=
    IsLocalization.Away.lift f (IsLocalization.map_units (M := p.primeCompl) _ ⟨f, hf⟩)
  have key {e z} (he : IsUnit (φ e)) (hz : algebraMap A _ z * e = 0) : ∃ s : p.primeCompl, s * z = 0 :=
    (IsLocalization.map_eq_zero_iff _ (Localization.AtPrime p) _).1 <| he.mul_left_eq_zero.1 <| by
      simpa [φ] using congrArg φ hz
  obtain ⟨e, he, a, ha, b, hb⟩ := Prym.Henselization.exists_mul_eq_self (MvPolynomial (Fin n) k)
    (algebraMap A (Localization.Away f) x)
  obtain hu | hu := IsLocalRing.isUnit_or_isUnit_one_sub_self (φ e)
  · obtain ⟨s, hs⟩ := key (z := y) hu <| (Module.Flat.isSMulRegular_of_nonZeroDivisors ha).right_eq_zero_of_smul <| by
      rw [Algebra.smul_def, mul_comm, mul_assoc, hb, ← mul_assoc, ← map_mul, mul_comm y, h, map_zero, zero_mul]
    exact ⟨s, s.2, .inr hs⟩
  · obtain ⟨s, hs⟩ := key (e := 1 - e) (z := x) (by simpa using hu) (by rw [mul_sub, he]; ring)
    exact ⟨s, s.2, .inl hs⟩

theorem exists_isPrime_mul_eq_zero (p : Ideal A) [p.IsPrime] :
    ∃ q : Ideal A, q.IsPrime ∧ ∃ s ∉ p, s ∉ q ∧ ∀ a ∈ q, s * a = 0 := by
  let q := RingHom.ker (algebraMap A (Localization.AtPrime p))
  have hq (a) : a ∈ q ↔ ∃ s : p.primeCompl, s * a = 0 := IsLocalization.map_eq_zero_iff _ _ _
  have := Algebra.FiniteType.isNoetherianRing k A
  have : ⟨p, ‹_›⟩ ∉ Module.support A q := Module.notMem_support_iff'.2 fun a =>
    let ⟨s, hs⟩ := (hq a).1 a.2; ⟨s, s.2, Subtype.ext hs⟩
  obtain ⟨s, hs, hp⟩ := Set.not_subset.1 (mt Module.mem_support_iff_of_finite.2 this)
  refine ⟨q, ⟨RingHom.ker_ne_top _, fun {x y} h => ?_⟩, s, hp,
    (IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p) ⟨s, hp⟩).ne_zero,
    fun a ha => congrArg Subtype.val (Module.mem_annihilator.1 hs ⟨a, ha⟩)⟩
  obtain ⟨u, hu⟩ := (hq _).1 h
  obtain ⟨v, hv, h⟩ := exists_mul_eq_zero_or k p ((mul_assoc _ _ _).trans hu)
  exact h.imp (fun h => (hq _).2 ⟨⟨v, hv⟩ * u, (mul_assoc _ _ _).trans h⟩) fun h => (hq _).2 ⟨⟨v, hv⟩, h⟩

theorem exists_le_ker [IsAlgClosed k] {I : Ideal A} (hI : I ≠ ⊤) : ∃ t : A →ₐ[k] k, ∀ a ∈ I, t a = 0 := by
  obtain ⟨m, _, hm⟩ := I.exists_le_maximal hI
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), fun a ha => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 (hm ha)]⟩

theorem exists_apply_ne_zero [IsAlgClosed k] {a : A} (ha : a ≠ 0) : ∃ t : A →ₐ[k] k, t a ≠ 0 := by
  have : IsReduced A := ⟨fun a ⟨n, hn⟩ => eq_zero_of_localization a fun p _ => by
    obtain ⟨q, hq, s, hs, -, h⟩ := exists_isPrime_mul_eq_zero k p
    exact (IsLocalization.map_eq_zero_iff p.primeCompl _ _).2 ⟨⟨s, hs⟩, h a (hq.mem_of_pow_mem n (hn ▸ zero_mem q))⟩⟩
  have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away a) a
  have := Algebra.Smooth.comp k A (Localization.Away a)
  have : Nontrivial (Localization.Away a) := not_subsingleton_iff_nontrivial.1 fun h =>
    ha (IsNilpotent.eq_zero ((IsLocalization.subsingleton_iff (M := .powers a)).1 h))
  obtain ⟨t, -⟩ := exists_le_ker k (A := Localization.Away a) bot_ne_top
  exact ⟨t.comp (IsScalarTower.toAlgHom k A _), ((IsLocalization.Away.algebraMap_isUnit a).map t).ne_zero⟩

end smooth

theorem isIntegrallyClosed_of_smooth (O T : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [CommRing T]
    [IsDomain T] [Algebra O T] [Algebra.Smooth O T] : IsIntegrallyClosed T := by
  have h := Prym.Henselization.isIntegrallyClosedIn_genericFibre O T
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 (isIntegrallyClosedIn_iff.1 h).1
  have : IsDomain (T ⊗[O] FractionRing O) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Algebra.algebraMapSubmonoid T O⁰) _
      (map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective O T) le_rfl)
  let e := (Algebra.TensorProduct.comm O (FractionRing O) T).toRingEquiv
  have := e.toMulEquiv.isDomain
  have := Prym.isIntegrallyClosed_of_smooth (FractionRing O) (FractionRing O ⊗[O] T)
  have := IsIntegrallyClosed.of_equiv e
  exact .of_isIntegrallyClosed_of_isIntegrallyClosedIn T (T ⊗[O] FractionRing O)

variable {A L : Type} [CommRing A] [Algebra Qbar A] [Field L] [Algebra Qbar L] {ι : A →ₐ[Qbar] L} {w : Point L}

def IsCentre (w : Point L) (ι : A →ₐ[Qbar] L) (t : A →ₐ[Qbar] Qbar) : Prop := ∀ a, ι a ∈ w.ring ∧ w (ι a) = t a

theorem exists_isCentre (h : ∀ a, ι a ∈ w.ring) : ∃ t, IsCentre w ι t :=
  ⟨(w.eval _ le_rfl).comp (ι.codRestrict w.subalgebra h), fun a => ⟨h a, rfl⟩⟩

theorem IsCentre.value_mul_pow {t} (h : IsCentre w ι t) {c : L} {a s : A} {n : ℕ} (e : c * ι s ^ n = ι a)
    (hs : t s ≠ 0) : c ∈ w.ring ∧ w c * t s ^ n = t a := by
  have h0 : w (ι s ^ n) ≠ 0 := by simp [(h s).2, hs]
  rw [eq_div_of_mul_eq (w.ne_zero_of_value_ne_zero h0) e, w.value_div (h a).1 h0]
  exact ⟨w.div_mem (h a).1 h0, by simp [(h _).2, hs]⟩

variable (L) in
def general : Filter (Point L) := ⨅ a : L, 𝓟 {w | a ∈ w.ring}

instance instNeBotPointGeneral : (general L).NeBot := (hasBasis_iInf_principal_finite _).neBot_iff.2 fun h =>
  (Point.exists_general h).imp fun _ hw => Set.mem_iInter₂.2 fun a ha => (hw a ha).1

theorem eventually_mem (a : L) : ∀ᶠ w in general L, a ∈ w.ring := mem_iInf_of_mem a (mem_principal_self _)

theorem eventually_value_ne_zero {a : L} (ha : a ≠ 0) : ∀ᶠ w : Point L in general L, w a ≠ 0 :=
  ((eventually_mem a).and (eventually_mem a⁻¹)).mono fun w h => w.value_ne_zero_iff.2 ⟨ha, h⟩

theorem eq_of_frequently_value_eq {a b : L} (h : ∃ᶠ w : Point L in general L, w a = w b) : a = b :=
  by_contra fun hne => h <| by
    filter_upwards [eventually_mem a, eventually_mem b, eventually_value_ne_zero (sub_ne_zero.2 hne)] with w ha hb h
    rwa [w.value_sub ha hb, sub_ne_zero] at h

variable (ι) in
theorem eventually_isCentre [Algebra.FiniteType Qbar A] : ∀ᶠ w in general L, ∃ t, IsCentre w ι t := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType Qbar A›.out
  filter_upwards [s.eventually_all.2 fun a _ => eventually_mem (ι a)] with w h
  exact exists_isCentre fun a => Algebra.adjoin_le (S := w.subalgebra.comap ι) h (hs.ge trivial)

variable [Algebra.Smooth Qbar A] [IsAlgClosed L] {s : A} {c : L}

theorem exists_mul_pow_eq (hι : Algebra.IsAlgebraic ι.range L) (hs : ι s ≠ 0) (hker : ∀ a, ι a = 0 → s * a = 0)
    (hσ : ∀ σ : L ≃ₐ[Qbar] L, (∀ a, σ (ι a) = ι a) → σ c = c)
    (hc : ∀ w t, IsCentre w ι t → t s ≠ 0 → c ∈ w.ring) : ∃ a n, c * ι s ^ n = ι a := by
  let η : Localization.Away s →ₐ[Qbar] L := IsLocalization.Away.liftAlgHom s hs.isUnit
  have hη (a) : η (algebraMap A _ a) = ι a := by simp [η]
  have hi : Function.Injective η := IsLocalization.injective_of_map_algebraMap_zero (M := .powers s) _ η.toRingHom
    fun a h => (IsLocalization.map_eq_zero_iff (.powers s) _ _).2
      ⟨⟨s, Submonoid.mem_powers s⟩, hker a ((hη a).symm.trans h)⟩
  have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away s) s
  have := Algebra.Smooth.comp Qbar A (Localization.Away s)
  have := Algebra.Smooth.of_equiv (AlgEquiv.ofInjective η hi)
  obtain ⟨S, hS⟩ := η.range.fg_iff_finiteType.2 inferInstance
  have hint : IsIntegral η.range c := by
    rw [← hS]
    refine (Point.isIntegral_iff S.finite_toSet).2 fun w hw => ?_
    obtain ⟨t, ht⟩ := exists_isCentre (ι := η) fun a => Algebra.adjoin_le (S := w.subalgebra) hw (hS.ge ⟨a, rfl⟩)
    exact hc w (t.comp (IsScalarTower.toAlgHom Qbar A _)) (fun a => hη a ▸ ht _)
      ((IsLocalization.Away.algebraMap_isUnit s).map t).ne_zero
  suffices ∀ (R : Subalgebra Qbar L) [Algebra.Smooth Qbar R], ι.range ≤ R → IsIntegral R c → c ∈ R by
    obtain ⟨b, rfl⟩ := this η.range (fun _ ⟨a, e⟩ => ⟨_, (hη a).trans e⟩) hint
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj s b
    exact ⟨a, n, by simpa only [map_mul, map_pow, hη] using! congrArg η e⟩
  intro R _ hR hint
  let E := IntermediateField.adjoin Qbar (R : Set L)
  have hE : ι.range ≤ E.toSubalgebra := hR.trans (IntermediateField.subset_adjoin _ _)
  have : Algebra.IsAlgebraic E L := ⟨fun y => (hι.1 y).tower_top_of_subalgebra_le hE⟩
  have : IsAlgClosure E L := ⟨inferInstance, this⟩
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) c).2 fun σ =>
    hσ (σ.restrictScalars Qbar) fun a => σ.commutes ⟨_, hE ⟨a, rfl⟩⟩
  obtain ⟨a, ha, b, hb, e⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
  rw [Algebra.adjoin_eq] at ha hb
  let j : FractionRing R →ₐ[R] L := IsFractionRing.liftAlgHom (g := Algebra.ofId R L) Subtype.val_injective
  obtain ⟨z, hz⟩ : ∃ z, j z = algebraMap E L y :=
    ⟨algebraMap R _ ⟨a, ha⟩ / algebraMap R _ ⟨b, hb⟩, by rw [map_div₀, j.commutes, j.commutes]; exact e.symm⟩
  have := Prym.isIntegrallyClosed_of_smooth Qbar R
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff j j.injective).1 (hz ▸ hint))
  rw [← hz, j.commutes]
  exact z.2

theorem exists_mul_pow_eq_of_value (hι : Algebra.IsAlgebraic ι.range L) (hs : ι s ≠ 0)
    (hker : ∀ a, ι a = 0 → s * a = 0)
    (hc : ∀ t : A →ₐ[Qbar] Qbar, t s ≠ 0 → ∃ v, ∀ w, IsCentre w ι t → c ∈ w.ring ∧ w c = v) :
    ∃ a n, c * ι s ^ n = ι a := by
  refine exists_mul_pow_eq hι hs hker (fun σ hσ => eq_of_frequently_value_eq (Eventually.frequently ?_))
    fun w t h ht => ((hc t ht).choose_spec w h).1
  filter_upwards [eventually_isCentre ι, eventually_value_ne_zero hs] with w ⟨t, ht⟩ h0
  obtain ⟨v, hv⟩ := hc t ((ht s).2 ▸ h0)
  simpa [(hv w ht).2] using (hv (w.comap σ.toAlgHom) fun a => by simpa [hσ] using ht a).2

theorem exists_forall_apply_eq (R : (A →ₐ[Qbar] Qbar) → Qbar → Prop) (hR : ∀ t, ∃ v, R t v)
    (H : ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] [Algebra Qbar L] (ι : A →ₐ[Qbar] L),
      ∃ c, ∀ w t v, IsCentre w ι t → R t v → c ∈ w.ring ∧ w c = v) : ∃ a, ∀ t v, R t v → v = t a := by
  let I : Ideal A :=
    { carrier := {s | ∃ a, ∀ t v, R t v → v * t s = t a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun t v h => by simp [mul_add, ha t v h, hb t v h]⟩
      smul_mem' := fun b _ ⟨a, ha⟩ => ⟨b * a, fun t v h => by simp [mul_left_comm v, ha t v h]⟩ }
  suffices I = ⊤ from (I.eq_top_iff_one.1 this).imp fun a ha => by simpa using ha
  by_contra hI
  obtain ⟨m, hm, hI⟩ := I.exists_le_maximal hI
  obtain ⟨q, _, s, hs, hq, h0⟩ := exists_isPrime_mul_eq_zero Qbar m
  obtain ⟨L, _, _, _, ι, hker, hι⟩ : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra Qbar L)
      (ι : A →ₐ[Qbar] L), (∀ a, ι a = 0 ↔ a ∈ q) ∧ Algebra.IsAlgebraic ι.range L := by
    let L := AlgebraicClosure (FractionRing (A ⧸ q))
    let η := IsScalarTower.toAlgHom Qbar (A ⧸ q) L
    have hη : Function.Injective η :=
      (algebraMap (FractionRing (A ⧸ q)) L).injective.comp (IsFractionRing.injective _ _)
    have : Algebra.IsAlgebraic (A ⧸ q) L := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (A ⧸ q))).2 inferInstance
    refine ⟨L, inferInstance, inferInstance, inferInstance, η.comp (Ideal.Quotient.mkₐ _ q),
      fun a => (map_eq_zero_iff η hη).trans Ideal.Quotient.eq_zero_iff_mem, ?_⟩
    exact this.ringHom_of_comp_eq (η.codRestrict (η.comp (Ideal.Quotient.mkₐ _ q)).range
      (Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨a, rfl⟩))
      (RingHom.id L) (fun _ _ h => hη (congrArg Subtype.val h)) Function.surjective_id rfl
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Qbar _).injective
  obtain ⟨c, hc⟩ := H L ι
  simp only [← hker] at hq h0
  obtain ⟨a, n, e⟩ := exists_mul_pow_eq_of_value hι hq h0 fun t _ => (hR t).imp fun v hv w hw => hc w t v hw hv
  refine hs (hm.isPrime.mem_of_pow_mem (n + 1) (hI ⟨a * s, fun t v hv => ?_⟩))
  by_cases ht : t s = 0
  · simp [ht]
  obtain ⟨w, hw⟩ := Point.exists_of_specializes ι t fun a ha => by simpa [ht] using congrArg t (h0 a ha)
  rw [map_mul, ← (IsCentre.value_mul_pow hw e ht).2, (hc w t v hw hv).2, map_pow]
  ring

end MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
