import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
namespace ArtinSoluble.CA
open IsLocalRing Polynomial

structure Deform (D : Type) [CommRing D] where
  A : Type
  [commRing : CommRing A]
  [noeth : IsNoetherianRing A]
  u : A
  [complete : IsAdicComplete (Ideal.span {u}) A]
  π : A →+* D
  surj : Function.Surjective π
  ker : ∀ a, π a = 0 ↔ u ∣ a
  reg : u ∈ nonZeroDivisors A

namespace Deform
attribute [instance] commRing noeth complete
variable {A D D' D'' : Type} [CommRing A] [CommRing D] [CommRing D'] [CommRing D'']

@[simp] theorem π_u (Z : Deform D) : Z.π Z.u = 0 := (Z.ker _).2 dvd_rfl
theorem ker_eq (Z : Deform D) : RingHom.ker Z.π = Ideal.span {Z.u} :=
  Ideal.ext fun a => (Z.ker a).trans Ideal.mem_span_singleton.symm
noncomputable def equiv (Z : Deform D) : Z.A ⧸ Ideal.span {Z.u} ≃+* D :=
  (Ideal.quotEquivOfEq Z.ker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective Z.surj)
instance [IsDomain D] (Z : Deform D) : IsDomain Z.A := isDomain_of_reduction Z.π Z.u Z.ker Z.reg
instance (Z : Deform D) : IsLocalHom Z.π := ⟨fun a h =>
  (isLocalHom_of_le_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (Ideal.span {Z.u}))).1 a ((isUnit_map_iff Z.equiv _).1 h)⟩
instance [IsLocalRing D] (Z : Deform D) : IsLocalRing Z.A := Z.π.domain_isLocalRing

instance [IsCNL D] (Z : Deform D) : IsCNL Z.A := by
  suffices IsPrecomplete (maximalIdeal Z.A) Z.A from { isAdicComplete := {} }
  have hI : (maximalIdeal Z.A).FG := IsNoetherian.noetherian _
  suffices Function.Surjective (algebraMap Z.A (AdicCompletion (maximalIdeal Z.A) Z.A)) from AdicCompletion.of_surjective_iff.1 this
  have h1 := completion_approx hI
  have h2 := completion_algebraMap_mem hI
  have h3 := AdicCompletion.maximalIdeal_eq_map (R := Z.A)
  rw [← h3] at h1 h2
  generalize algebraMap Z.A (AdicCompletion (maximalIdeal Z.A) Z.A) = f at *
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span {Z.u}) f (haus := .of_isLocalRing _ _
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (h3 ▸ Ideal.map_mono (le_maximalIdeal (Z.ker_eq ▸ RingHom.ker_ne_top _)))))
    (Ideal.Quotient.mk_surjective.forall.2 fun z => ?_)
  choose a ha using fun n => h1 n z
  have hm : ∀ n : ℕ, (maximalIdeal Z.A ^ n).map Z.π = maximalIdeal D ^ n := fun n => by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ Z.surj]
  obtain ⟨L, hL⟩ := exists_lim' (maximalIdeal D) (fun n => Z.π (a n)) fun n => by
    rw [← hm, ← map_sub]
    exact Ideal.mem_map_of_mem _ ((h2 _ _).1 (by simpa using sub_mem (ha n) (Ideal.pow_le_pow_right n.le_succ (ha _))))
  obtain ⟨L, rfl⟩ := Z.surj L
  refine ⟨L, Ideal.Quotient.eq.2 (mem_of_mem_sup_pow fun n => ?_)⟩
  obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective _ Z.surj).1 ((hm n).ge (hL n))
  exact Submodule.mem_sup.2 ⟨f (L - a n - b), Ideal.mem_map_of_mem _ (Z.ker_eq.le (by simp [e])), _,
    sub_mem ((h2 n b).2 hb) (ha n), by simp only [map_sub]; ring⟩

theorem exists_blowup {u : A} (hu : u ∈ nonZeroDivisors A) (h : A) :
    ∃ (A' : Type) (_ : CommRing A') (q : A[X] →+* A'), Function.Surjective q ∧ q (C u) = q (C h) * q X ∧
      q (C u) ∈ nonZeroDivisors A' ∧ ∀ (P : Type) [CommRing P] [IsDomain P] (φ : A →+* P) (v : P), φ h ≠ 0 → φ u = φ h * v →
        ∃ ψ : A' →+* P, ∀ F, ψ (q F) = F.eval₂ φ v := by
  obtain ⟨w, hw⟩ : algebraMap A (Localization.Away h) h ∣ algebraMap A _ u := (IsLocalization.Away.algebraMap_isUnit h).dvd
  let q := eval₂RingHom (algebraMap A _) w
  refine ⟨q.range, inferInstance, q.rangeRestrict, q.rangeRestrict_surjective, Subtype.ext (by simpa [q] using hw), ?_, ?_⟩
  · refine mem_nonZeroDivisors_of_injective (f := q.range.subtype) Subtype.val_injective ?_
    simpa [q] using IsLocalization.nonZeroDivisors_le_comap (.powers h) (Localization.Away h) hu
  · intro P _ _ φ v h0 e
    refine ⟨_, q.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv q.rangeRestrict_surjective)
      ⟨eval₂RingHom φ v, fun F hF => ?_⟩⟩
    obtain ⟨l, hl⟩ : ∃ l : Localization.Away h →+* FractionRing P, ∀ a, l (algebraMap A _ a) = algebraMap P _ (φ a) :=
      ⟨_, IsLocalization.Away.lift_eq h (g := (algebraMap P (FractionRing P)).comp φ) (by simpa using h0)⟩
    have hlw : algebraMap P _ v = l w := by simpa [hl, e, h0] using congrArg l hw
    have : (algebraMap P _).comp (eval₂RingHom φ v) = l.comp q := by ext <;> simp [q, hl, hlw]
    have hq : q F = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hF)
    simpa [hq] using RingHom.congr_fun this F

theorem exists_completion [IsNoetherianRing A] {u : A} (hu : u ∈ nonZeroDivisors A) (π : A →+* D) (hπ : Function.Surjective π)
    (h0 : π u = 0) (hk : ∀ a, π a = 0 → u ∣ a) : ∃ (Z : Deform D) (g : A →+* Z.A), (∀ a, Z.π (g a) = π a) ∧ Z.u = g u ∧
      ∀ (P : Type) [CommRing P] (φ : A →+* P), IsAdicComplete (Ideal.span {φ u}) P → ∃ ψ : Z.A →+* P, ∀ a, ψ (g a) = φ a := by
  have hI : (Ideal.span {u}).FG := IsNoetherian.noetherian _
  have h1 := completion_approx hI
  have h2 := completion_algebraMap_mem hI
  have h3 := AdicCompletion.isAdicComplete_self _ hI
  simp only [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1 h2 h3
  obtain ⟨ϖ, hϖ⟩ := exists_lift (Ideal.span {u}) ⊥ π (by simpa)
  refine ⟨{ A := AdicCompletion (Ideal.span {u}) A, u := algebraMap A _ u, complete := h3, π := ϖ,
            surj := hπ.forall.2 fun a => ⟨_, hϖ a⟩, ker := fun z => ⟨fun hz => ?_, ?_⟩, reg := ?_ }, algebraMap A (AdicCompletion _ A), hϖ, rfl,
    fun P _ φ _ => exists_lift (Ideal.span {u}) (Ideal.span {φ u}) φ (by simp)⟩
  · obtain ⟨a, w, e⟩ := h1 1 z
    obtain ⟨b, rfl⟩ := hk a (by simpa [hz, hϖ, h0] using congrArg ϖ e)
    exact ⟨w + algebraMap A _ b, by rw [map_mul] at e; linear_combination e⟩
  · rintro ⟨w, rfl⟩; simp [hϖ, h0]
  · refine mem_nonZeroDivisors_iff_left.2 fun z hz => eq_zero_of_mem_pow (Ideal.span {algebraMap A _ u}) fun n => ?_
    obtain ⟨a, w, e⟩ := h1 n z
    obtain ⟨b, hb⟩ := (h2 (n + 1) (u * a)).1 ⟨-w, by
      rw [map_mul]; linear_combination hz - algebraMap A (AdicCompletion (Ideal.span {u}) A) u * e⟩
    rw [sub_eq_zero.1 (hu.1 (a - u ^ n * b) (by linear_combination hb)), map_mul, map_pow] at e
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨w + algebraMap A _ b, by linear_combination e⟩

variable [IsDomain D] [IsDomain D'] [IsDomain D'']

theorem exists_rescale [IsNoetherianRing A] {u h : A} (hu : u ∈ nonZeroDivisors A) (π : A →+* D) (hπ : Function.Surjective π)
    (h0 : π u = 0) (hh : π h ≠ 0) (hk : ∀ a, π a = 0 → u ∣ h * a) :
    ∃ (Z : Deform D) (g : A →+* Z.A), (∀ a, Z.π (g a) = π a) ∧ g u = g h * Z.u ∧
      ∀ (Y : Deform D) (φ : A →+* Y.A), φ h ≠ 0 → φ u = φ h * Y.u → ∃ ψ : Z.A →+* Y.A, (∀ a, ψ (g a) = φ a) ∧ ψ Z.u = Y.u := by
  obtain ⟨A', _, q, hq, e, hr, U⟩ := exists_blowup hu h
  have := isNoetherianRing_of_surjective _ _ q hq
  obtain ⟨ϖ, hϖ⟩ := U D π 0 hh (by simpa)
  rw [e, mul_mem_nonZeroDivisors] at hr
  obtain ⟨Z, g, h1, h2, h3⟩ := exists_completion hr.2 ϖ (hπ.forall.2 fun a => ⟨q (C a), by simp [hϖ]⟩) (by simp [hϖ])
    (hq.forall.2 fun F hF => by
      obtain ⟨b, hb⟩ := hk (F.coeff 0) (by simpa [hϖ] using hF)
      have h1 := congrArg (fun a => q (C a)) hb
      have h2 := congrArg q (X_mul_divX_add F)
      simp only [map_mul, map_add, e] at h1 h2
      exact ⟨q F.divX + q (C b), sub_eq_zero.1 (hr.1.1 _ (by linear_combination h1 - q (C h) * h2))⟩)
  refine ⟨Z, g.comp (q.comp C), by simp [h1, hϖ], by simp [e, h2], fun Y φ h4 h5 => ?_⟩
  obtain ⟨ψ, hψ⟩ := U _ φ _ h4 h5
  obtain ⟨χ, hχ⟩ := h3 _ ψ (by rw [hψ, eval₂_X]; infer_instance)
  exact ⟨χ, by simp [hχ, hψ, h2]⟩

theorem rescale (W : Deform D) (h : W.A) (hh : W.π h ≠ 0) :
    ∃ (Z : Deform D) (g : W.A →+* Z.A), (∀ a, Z.π (g a) = W.π a) ∧ g W.u = g h * Z.u ∧
      ∀ (Y : Deform D) (φ : W.A →+* Y.A), φ h ≠ 0 → φ W.u = φ h * Y.u → ∃ ψ : Z.A →+* Y.A, (∀ a, ψ (g a) = φ a) ∧ ψ Z.u = Y.u :=
  exists_rescale W.reg W.π W.surj W.π_u hh fun a ha => ((W.ker a).1 ha).mul_left _

theorem exists_uniform [IsNoetherianRing A] (π : A →+* D) (u : A) (H : ∀ a, π a = 0 → ∃ h, π h ≠ 0 ∧ u ∣ h * a) :
    ∃ h, π h ≠ 0 ∧ ∀ a, π a = 0 → u ∣ h * a := by
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker π))
  choose h h1 h2 using fun i => H (v i) (hv.le (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨∏ i, h i, by simp [Finset.prod_eq_zero_iff, h1], fun a ha => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hv.ge ha)
  rw [Finset.mul_sum]
  exact Finset.dvd_sum fun i hi => (h2 i).trans (mul_dvd_mul (Finset.dvd_prod_of_mem h hi) (dvd_mul_left _ _))

def Lifts (f : D →+* D') (h : D') : Prop := ∀ Z : Deform D, ∃ (Y : Deform D') (g : Z.A →+* Y.A) (H : Y.A),
  (∀ a, Y.π (g a) = f (Z.π a)) ∧ g Z.u = H * Y.u ∧ Y.π H = h

theorem Lifts.comp {f : D →+* D'} {f' : D' →+* D''} {h : D'} {h' : D''} (H : Lifts f h) (H' : Lifts f' h') :
    Lifts (f'.comp f) (f' h * h') := fun Z => by
  obtain ⟨Y, g, a, h1, h2, h3⟩ := H Z
  obtain ⟨W, g', b, h4, h5, h6⟩ := H' Y
  exact ⟨W, g'.comp g, g' a * b, by simp [h1, h2, h3, h4, h5, h6, mul_assoc]⟩

theorem lifts_monogenic [IsNoetherianRing D] (q : D[X] →+* D') (hq : Function.Surjective q) (hi : ∀ a, q (C a) = 0 → a = 0)
    (ha : ∃ F ≠ 0, q F = 0) : ∃ h ≠ 0, Lifts (q.comp C) h := by
  obtain ⟨F, ⟨F0, hF⟩, hmin⟩ := (measure (natDegree (R := D))).wf.has_min {F | F ≠ 0 ∧ q F = 0} ha
  obtain ⟨h, h0, hh⟩ := exists_uniform q F fun G hG => by
    induction G using (measure (natDegree (R := D))).wf.induction with | _ G ih
    by_cases G0 : G = 0
    · exact ⟨1, by simp [G0]⟩
    have hpos : 0 < G.natDegree := Nat.pos_of_ne_zero fun h => by
      obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 h
      exact G0 (by simp [hi a hG])
    obtain ⟨h, h0, w, hw⟩ := ih (F.cancelLeads G)
      (natDegree_cancelLeads_lt_of_natDegree_le_natDegree (Nat.not_lt.1 (hmin G ⟨G0, hG⟩)) hpos) (by simp [cancelLeads, hF, hG])
    rw [cancelLeads, Nat.sub_eq_zero_of_le (show F.natDegree ≤ G.natDegree from Nat.not_lt.1 (hmin G ⟨G0, hG⟩))] at hw
    exact ⟨h * C F.leadingCoeff, by rw [map_mul]; exact mul_ne_zero h0 (mt (hi _) (by simpa)),
      w + h * C G.leadingCoeff * X ^ (G.natDegree - F.natDegree), by linear_combination hw⟩
  clear hmin
  refine ⟨q h, h0, fun Z => ?_⟩
  obtain ⟨m, hs, hk, hC⟩ : ∃ m : Z.A[X] →+* D[X], Function.Surjective m ∧ (∀ G, m G = 0 → C Z.u ∣ G) ∧ ∀ a, m (C a) = C (Z.π a) :=
    ⟨mapRingHom Z.π, map_surjective _ Z.surj, fun G => by simp [C_dvd_iff_dvd_coeff, Polynomial.ext_iff, Z.ker], by simp⟩
  obtain ⟨F, rfl⟩ := hs F
  obtain ⟨h, rfl⟩ := hs h
  obtain ⟨A, _, r, π, hr, kr, hπ⟩ : ∃ (A : Type) (_ : CommRing A) (r : Z.A[X] →+* A) (π : A →+* D'),
      Function.Surjective r ∧ (∀ G, r G = 0 ↔ F ∣ G) ∧ ∀ G, π (r G) = q (m G) :=
    ⟨_, inferInstance, Ideal.Quotient.mk (Ideal.span {F}), Ideal.Quotient.lift _ (q.comp m)
      ((Ideal.span_singleton_le_iff_mem (RingHom.ker (q.comp m))).2 hF), Ideal.Quotient.mk_surjective,
      Ideal.Quotient.eq_zero_iff_dvd F, fun _ => rfl⟩
  have := isNoetherianRing_of_surjective _ _ r hr
  have hreg : r (C Z.u) ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_left.2 (hr.forall.2 fun G hG => by
    rw [← map_mul, kr] at hG
    obtain ⟨w, e⟩ := hG
    obtain ⟨w, rfl⟩ := hk w (by simpa [hC, F0] using congrArg m e)
    exact (kr _).2 ⟨w, mul_left_cancel₀ (C_ne_zero.2 (nonZeroDivisors.ne_zero Z.reg)) (by linear_combination e)⟩)
  obtain ⟨Y, g, h1, h2, -⟩ := exists_rescale (h := r h) hreg π ((hq.comp hs).forall.2 fun G => ⟨_, hπ G⟩) (by simp [hπ, hC])
    (by rwa [hπ]) (hr.forall.2 fun G hG => by
      obtain ⟨w, e⟩ := hh (m G) (by rwa [← hπ])
      obtain ⟨w, rfl⟩ := hs w
      simpa [(kr F).2 dvd_rfl] using _root_.map_dvd r (hk (h * G - F * w) (by simp [e])))
  exact ⟨Y, g.comp (r.comp C), _, by simp [h1, hπ, hC], h2, by simp [h1, hπ]⟩

theorem lifts_finite [IsNoetherianRing D] (f : D →+* D') (hf : f.Finite) (hi : Function.Injective f) : ∃ h ≠ 0, Lifts f h := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset D', ∀ T : Subring D', (∀ a, f a ∈ T) → (∀ a ∈ s, a ∈ T) → ∀ a, a ∈ T := by
    algebraize [f]
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := D) (A := D')
    exact ⟨s, fun T h1 h2 a => Algebra.adjoin_le (R := D) (S := ⟨T.toSubsemiring, h1⟩) (s := (s : Set D')) (fun a h => h2 a h) (hs.ge trivial)⟩
  induction s using Finset.induction_on generalizing D with
  | empty =>
    have := lifts_monogenic (eval₂RingHom f 0) (fun b => (hs f.range (by simp) (by simp) b).elim fun a h => ⟨C a, by simpa⟩)
      (by simp [map_eq_zero_iff f hi]) ⟨X, X_ne_zero, by simp⟩
    rwa [eval₂RingHom_comp_C] at this
  | insert a s _ ih =>
    let q := eval₂RingHom f a
    obtain ⟨F, h1, h2⟩ := hf.to_isIntegral a
    obtain ⟨h, h0, H⟩ := lifts_monogenic q.rangeRestrict q.rangeRestrict_surjective
      (fun b hb => hi (by simpa [q] using congrArg Subtype.val hb)) ⟨F, h1.ne_zero, Subtype.ext h2⟩
    have e : q.range.subtype.comp (q.rangeRestrict.comp C) = f := eval₂RingHom_comp_C f a
    obtain ⟨h', h0', H'⟩ := ih q.range.subtype (.of_comp_finite (by rwa [e] : (q.range.subtype.comp (q.rangeRestrict.comp C)).Finite))
      Subtype.val_injective fun T h1 h2 => hs T (fun b => by simpa [q] using h1 (q.rangeRestrict (C b)))
        ((Finset.forall_mem_insert _ _ _).2 ⟨by simpa [q] using h1 (q.rangeRestrict X), h2⟩)
    have := H.comp H'
    rw [e] at this
    exact ⟨_, mul_ne_zero (by simpa using h0) h0', this⟩

theorem exists_frobenius [IsNoetherianRing D] (p : ℕ) [Fact p.Prime] [CharP D p] (hf : (frobenius D p).Finite) (W : Deform D) :
    ∃ (Z : Deform D) (g : W.A →+* Z.A) (H : Z.A), (∀ a, Z.π (g a) = W.π a) ∧ g W.u = H * Z.u ∧ Z.π H ≠ 0 ∧
      ∀ n : ℕ, ∃ (Y : Deform D) (ψ : Z.A →+* Y.A), ψ Z.u = Y.u ∧ ∀ a, Y.π (ψ a) = Z.π a ^ p ^ n := by
  obtain ⟨h, h0, hL⟩ := lifts_finite _ hf (frobenius_inj D p)
  have hp := (Fact.out : p.Prime).two_le
  have iter : ∀ n, ∃ k < p ^ n, Lifts (iterateFrobenius D p n) (h ^ k) := fun n => by
    induction n with
    | zero => exact ⟨0, by simp, fun Z => ⟨Z, .id _, 1, by simp⟩⟩
    | succ n ih =>
      obtain ⟨k, hk, H⟩ := ih
      refine ⟨k * p + 1, by rw [pow_succ]; nlinarith, ?_⟩
      rw [add_comm n, iterateFrobenius_add, iterateFrobenius_one, pow_succ, pow_mul]
      exact H.comp hL
  obtain ⟨h, rfl⟩ := W.surj h
  obtain ⟨Z, g, g1, g2, U⟩ := W.rescale (h ^ 2) (by simpa using h0)
  refine ⟨Z, g, _, g1, g2, by simpa [g1] using h0, fun n => ?_⟩
  obtain ⟨k, hk, H⟩ := iter n
  obtain ⟨Y, a, H, a1, a2, a3⟩ := H W
  obtain ⟨w, hw⟩ := Y.surj (W.π h ^ (p ^ n - k))
  obtain ⟨r, hr⟩ := (Y.ker (a h - H * w)).1 (by simp [a1, a3, hw, iterateFrobenius_def, ← pow_add, hk.le])
  rw [sub_eq_iff_eq_add] at hr
  obtain ⟨Y₁, b, b1, b2, -⟩ := Y.rescale H (by simp [a3, h0])
  obtain ⟨Y₂, c, c1, c2, -⟩ := Y₁.rescale ((b w + Y₁.u * b r) ^ 2) (by simp [b1, hw, h0])
  obtain ⟨ψ, ψ1, ψ2⟩ := U Y₂ (c.comp (b.comp a)) (fun e => by simpa [c1, b1, a1, h0, iterateFrobenius_def] using congrArg Y₂.π e) (by
    simp only [RingHom.comp_apply, map_pow, map_mul, map_add, hr, a2, b2] at c2 ⊢
    linear_combination c (b H) ^ 2 * c2)
  refine ⟨Y₂, ψ, ψ2, fun z => ?_⟩
  obtain ⟨x, hx⟩ := W.surj (Z.π z)
  obtain ⟨t, ht⟩ := (Z.ker (z - g x)).1 (by simp [g1, hx])
  simp [sub_eq_iff_eq_add.1 ht, ψ1, ψ2, c1, b1, a1, g1, iterateFrobenius_def]

end Deform
end ArtinSoluble.CA
