import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.ResidueSurjectivity
noncomputable section
open Classical Filter PadicSections.B PadicSections.V IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.PushforwardModel
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCommonPoints SpecializationCoordinateChart SpecializationResidueSurjectivity LocalSystemEquidistribution HE
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem model (hS : GoodReductionAtUnitConstants) {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] [IsAlgClosed Ω] (hF : IsFunField Ω L) {x : L} (hx : Transcendental Ω x) :
    ∃ (m : ℕ) (u : Fin m → L), (∀ f, f ∈ Algebra.adjoin Ω (Set.range u) ↔ ∀ V : ValuationSubring L, (∀ c, algebraMap Ω L c ∈ V) → x ∈ V → f ∈ V) ∧
      ∀ᶠ O in gen Ω, IsClosedEquicharRankOneValuedField Ω O → ∀ G : ValuationSubring L, (∀ c, algebraMap Ω L c ∈ G ↔ c ∈ O) → (∀ c ∈ O, G.valuation (x - algebraMap Ω L c) = 1) →
        ∀ D : Subring L, (∀ c ∈ O, algebraMap Ω L c ∈ D) → (∀ i, u i ∈ G → u i ∈ D) → (∀ a, G.valuation a < 1 → a ∈ D) →
          (∀ a ∈ D, G.valuation a = 1 → a⁻¹ ∈ D) → ∀ a ∈ G, a ∈ D := by
  obtain ⟨m, u0, hu0⟩ := SpecializationFiniteTypeModel.fg hF hx
  obtain ⟨u, hux, hu⟩ : ∃ u : Fin (m + 1) → L, u 0 = x ∧ ∀ f, f ∈ Algebra.adjoin Ω (Set.range u) ↔
      ∀ V : ValuationSubring L, (∀ c, algebraMap Ω L c ∈ V) → x ∈ V → f ∈ V := by
    refine ⟨Fin.cons x u0, rfl, fun f => ?_⟩
    rw [Fin.range_cons, ← hu0]
    exact ⟨fun h => Algebra.adjoin_le (Set.insert_subset ((hu0 x).2 fun _ _ h => h) Algebra.subset_adjoin) h, fun h => Algebra.adjoin_mono (Set.subset_insert _ _) h⟩
  obtain ⟨J, hJ⟩ := (IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval u : MvPolynomial (Fin (m + 1)) Ω →ₐ[Ω] L)))
  have hfin : {V : HPlace Ω L | x ∉ V.1}.Finite :=
    (finite_zeros_of_transcendental hF (z := x⁻¹) (fun h => hx (IsAlgebraic.inv_iff.1 h))).subset fun V hV => (SpecializationValuationComparison.lt_iff _ _).2 (Or.inr (by simpa using hV))
  have h1 := ev_iff.2 ((hS Ω L _ _ u x ∅ J hF hfin hx (by simp) (fun f => by
    rw [hu, ← SpecializationFiniteTypeModel.places]; simp) hJ).imp fun C h => ⟨h.1, fun O a b => h.2 O b a⟩)
  refine ⟨_, u, hu, h1.mono fun O h1 hO G g1 g2 D d1 d2 d3 d4 a ha => ?_⟩
  obtain ⟨Fb, _, _, R, -, hB, huA, hring, -⟩ := h1 hO
  obtain rfl := (hB G).2 ⟨g1, g2⟩
  have : IsAlgClosed (ResidueField O) := hO.2.2.1
  have hxA : x ∈ R.Gr.A := hux ▸ huA 0
  have hxt : Transcendental (ResidueField O) (R.Gr.red x) := fun h => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    obtain ⟨c, rfl⟩ := residue_surjective c
    rw [← R.Gr.res_const c c.2, Defs_red_mem _ hxA, eq_comm, ← sub_eq_zero, ← map_sub, R.Gr.res_eq_zero] at e
    exact e.ne (g2 c c.2)
  have hK : ∀ f ∈ Algebra.adjoin (ResidueField O) (Set.range fun i => R.Gr.red (u i)), ∃ a : R.Gr.A, a.1 ∈ D ∧ R.Gr.res a = f := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨⟨_, huA i⟩, d2 i (huA i), (Defs_red_mem _ _).symm⟩
    | algebraMap c => obtain ⟨c, rfl⟩ := residue_surjective c; exact ⟨_, d1 c c.2, R.Gr.res_const c c.2⟩
    | add x y _ _ a b => obtain ⟨s, a, rfl⟩ := a; obtain ⟨t, b, rfl⟩ := b; exact ⟨s + t, D.add_mem a b, map_add _ _ _⟩
    | mul x y _ _ a b => obtain ⟨s, a, rfl⟩ := a; obtain ⟨t, b, rfl⟩ := b; exact ⟨s * t, D.mul_mem a b, map_mul _ _ _⟩
  have hle : Algebra.adjoin (ResidueField O) {R.Gr.red x} ≤ Algebra.adjoin (ResidueField O) (Set.range fun i => R.Gr.red (u i)) :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 ⟨0, by simp only [hux]⟩)
  have := PadicSections.Y.Fin_fd R.Gr.isFunField_reduction hxt
  obtain ⟨d, hd, hi⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic
    (R := IntermediateField.adjoin (ResidueField O) {R.Gr.red x}) (R.Gr.res ⟨a, ha⟩))).exists_integral_multiple
  obtain ⟨s, s1, s2⟩ := hK _ (hle d.2)
  obtain ⟨t, t1, t2⟩ := hK _ ((hring _).2 fun W hW => ValConjDet.mem_of_int (Algebra.adjoin (ResidueField O) {R.Gr.red x}).toSubring W.1
    (fun y hy => (hring _).1 (hle hy) W hW) hi)
  have hs : R.Gr.A.valuation s = 1 := (SpecializationValuationComparison.eq_iff _ _).2 ⟨s.2, fun h => hd (Subtype.ext (s2.symm.trans ((R.Gr.res_eq_zero s).2 h)))⟩
  have h3 := d3 _ ((R.Gr.res_eq_zero (s * ⟨a, ha⟩ - t)).1 (by rw [map_sub, map_mul, s2, t2]; exact sub_self _))
  have h4 := D.mul_mem (d4 _ s1 hs) (D.add_mem h3 t1)
  have h0 : (s : L) ≠ 0 := fun h => by simp [h] at hs
  simpa [h0] using h4
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B]
theorem theta (hS : GoodReductionAtUnitConstants) {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (h : PushforwardHypotheses ka kb b R e) (p : ℕ) [ExpChar (FractionRing A) p] : ∃ (L : Type) (_ : Field L) (_ : Algebra L (FractionFieldClosure B)),
    Algebra.IsAlgebraic L (FractionFieldClosure B) ∧ (∀ y : B, ∃ t, algebraMap L (FractionFieldClosure B) t = algebraMap B _ y) ∧ (∀ c, ∃ t, algebraMap L (FractionFieldClosure B) t = e c) ∧
    ∀ᶠ O in gen (FractionFieldClosure A), (∀ a : A, algebraMap A (FractionFieldClosure A) a ∈ O) → IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → ∀ w, IsGaussRingOnChart b e O w → ∀ D : Subring (FractionFieldClosure B), (∀ c ∈ O, e c ∈ D) →
      (∀ y : B, algebraMap B _ y ∈ D) → (∀ a, w.valuation a < 1 → a ∈ D) → (∀ a ∈ D, w.valuation a = 1 → a⁻¹ ∈ D) → (∀ a ∈ w, ∀ n, a ^ p ^ n ∈ D → a ∈ D) →
      ∀ t, algebraMap L (FractionFieldClosure B) t ∈ w → algebraMap L (FractionFieldClosure B) t ∈ D := by
  letI := e.toAlgebra
  obtain ⟨x, hx, hct, hL⟩ := chart h
  obtain ⟨L, hF, hcl, hxL, hBL, -, hfin⟩ := hL ⊤ isOpen_univ
  obtain ⟨-, -, ⟨hb, -, hN⟩, he, -, -, -⟩ := h
  obtain ⟨m, u, hu, hM⟩ := model hS hF (x := ⟨x, hxL⟩) ((transcendental_algebraMap_iff (algebraMap L (FractionFieldClosure B)).injective).1 hx)
  have hb0 : algebraMap B (FractionFieldClosure B) b ≠ 0 := fun h => hb (inj (h.trans (map_zero _).symm))
  have : IsDomain (Localization.Away b) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  obtain ⟨ι, hι', hι⟩ : ∃ ι : Localization.Away b →+* FractionFieldClosure B, (∀ t, ι (algebraMap B _ t) = algebraMap B _ t) ∧ Function.Injective ι :=
    ⟨IsLocalization.Away.lift b hb0.isUnit, IsLocalization.Away.lift_eq _ _, (IsLocalization.lift_injective_iff _).2 fun x y =>
      ⟨fun h => by rw [IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hb) h], fun h => by rw [inj h]⟩⟩
  have hsu : ∀ t : Localization.Away b, ∃ (k : ℕ) (y : B), t * algebraMap B _ (b ^ k) = algebraMap B _ y := fun t => by
    obtain ⟨⟨c, _, k, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers b) t
    exact ⟨k, c, hc⟩
  let j : A →+* Localization.Away b := (algebraMap B _).comp (algebraMap A B)
  have hj : ∀ a, ι (j a) = e (algebraMap A _ a) := fun a => (hι' _).trans (he a).symm
  have hfix : ∀ (g : FractionFieldGaloisGroup B) t, g (ι t) = ι t := fun g t => by
    obtain ⟨k, y, e1⟩ := hsu t
    have := congrArg ι e1
    rw [map_mul, hι', hι', ← eq_div_iff (by rw [map_pow]; exact pow_ne_zero _ hb0)] at this
    rw [this, map_div₀, galois_apply_algebraMap, galois_apply_algebraMap]
  have htop := ev_top hct fun _ => trivial
  obtain ⟨n, Q, hQ⟩ := common (MvPolynomial.eval₂Hom e ι) p Finset.univ (fun i => (u i : FractionFieldClosure B)) fun i => by
    obtain ⟨s, hs⟩ := hfin _ (u i).2
    refine pw e j ι hι hj hfix p (fun y => ⟨_, hι' y⟩) _ s (fun g => hs g trivial) fun V hV hV' => ?_
    refine (hu _).1 (Algebra.subset_adjoin ⟨i, rfl⟩) (V.comap (algebraMap L (FractionFieldClosure B))) hV ((htop V fun c _ => hV c).2 ((centred_iff_inv_mem hb V).2 ⟨fun y => hι' y ▸ hV' _, ?_⟩))
    have := congrArg ι (IsLocalization.Away.mul_invSelf (S := Localization.Away b) b)
    rw [map_mul, map_one, hι'] at this
    exact inv_eq_of_mul_eq_one_right this ▸ hV' _
  refine ⟨L, _, _, hcl, fun y => ⟨⟨_, hBL y⟩, rfl⟩, fun c => ⟨algebraMap _ L c, rfl⟩, ?_⟩
  filter_upwards [hct, hM, eventually_all.2 fun i => (eventually_all_finset (Q i).support).2 fun d _ => ev_mem ((Q i).coeff d)] with O hct hM hQO hA hO w hw D d1 d2 d3 d4 d5 t ht
  have hw' := (gauss_valuation_iff e (hct hA) w).1 hw
  refine hM hO (w.comap (algebraMap L (FractionFieldClosure B))) hw'.1 (fun c hc => (SpecializationValuationComparison.eq_of _ (fun _ => Iff.rfl) _).1 (hw'.2 c hc)) (D.comap (algebraMap L (FractionFieldClosure B))) d1
    (fun i hi => d5 _ hi n ?_) (fun a ha => d3 _ ((SpecializationValuationComparison.lt_of _ (fun _ => Iff.rfl) _).2 ha)) (fun a ha h => ?_) t ht
  · refine (hQ i (Finset.mem_univ i)) ▸ MvPolynomial.eval₂_mem (fun d hd => d1 _ (hQO i d hd)) fun t => ?_
    obtain ⟨k, y, e1⟩ := hsu t
    have := congrArg ι e1
    rw [map_mul, hι', hι', ← eq_div_iff (by rw [map_pow]; exact pow_ne_zero _ hb0)] at this
    rw [this, div_eq_mul_inv, map_pow, ← inv_pow]
    exact D.mul_mem (d2 y) (D.pow_mem (d4 _ (d2 b) hw.1.2) k)
  · rw [Subring.mem_comap, map_inv₀]; exact d4 _ ha ((SpecializationValuationComparison.eq_of _ (fun _ => Iff.rfl) _).2 h)
def PlacesDifferByGeometricGroup (e : FractionFieldClosure A →+* FractionFieldClosure B) (w : ValuationSubring (FractionFieldClosure B)) : Prop := ∀ (F : Type) [Field F] (π₁ π₂ : w →+* F), (∀ a, π₁ a = 0 ↔ w.valuation a.1 < 1) →
  (∀ a, π₂ a = 0 ↔ w.valuation a.1 < 1) → (∀ c h, π₁ ⟨e c, h⟩ = π₂ ⟨e c, h⟩) → (∀ (y : B) h, π₁ ⟨algebraMap B _ y, h⟩ = π₂ ⟨_, h⟩) →
  ∃ g ∈ ImageFixingElements e, (∀ x, g x ∈ w ↔ x ∈ w) ∧ ∀ (x : w) (h' : g x ∈ w), π₂ ⟨g x, h'⟩ = π₁ x
def HasAlgebraicResidueField (e : FractionFieldClosure A →+* FractionFieldClosure B) (w : ValuationSubring (FractionFieldClosure B)) : Prop := ∀ (F D : Type) [Field F] [CommRing D] [IsDomain D] [Algebra D F] (π : w →+* F), Function.Injective (algebraMap D F) →
  (∀ a, π a = 0 ↔ w.valuation a.1 < 1) → (∀ c h, IsAlgebraic D (π ⟨e c, h⟩)) → (∀ (y : B) h, IsAlgebraic D (π ⟨algebraMap B _ y, h⟩)) → ∀ a, IsAlgebraic D (π a)
theorem both (hS : GoodReductionAtUnitConstants) {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (h : PushforwardHypotheses ka kb b R e) :
    ∀ᶠ O in gen (FractionFieldClosure A), (∀ a : A, algebraMap A (FractionFieldClosure A) a ∈ O) → IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → ∀ w, IsGaussRingOnChart b e O w → PlacesDifferByGeometricGroup e w ∧ HasAlgebraicResidueField e w := by
  obtain ⟨p, hp⟩ := ExpChar.exists ka
  have : ExpChar (FractionRing A) p := expChar_of_injective_ringHom ((algebraMap A (FractionRing A)).comp (algebraMap ka A)).injective p
  obtain ⟨L, _, _, hcl, hB, hΩ, ht⟩ := theta hS h p
  have := isAlgClosure_of_isAlgebraic hcl
  refine ht.mono fun O ht hA hO w hw => ?_
  have key : ∀ D : Subring w, (∀ c h, ⟨e c, h⟩ ∈ D) → (∀ (y : B) h, ⟨algebraMap B _ y, h⟩ ∈ D) → (∀ a : w, w.valuation a.1 < 1 → a ∈ D) →
      (∀ a ∈ D, ∀ a', a * a' = 1 → a' ∈ D) → (∀ a n, a ^ p ^ n ∈ D → a ∈ D) → ∀ t h, ⟨algebraMap L (FractionFieldClosure B) t, h⟩ ∈ D := fun D d1 d2 d3 d4 d5 t h => by
    obtain ⟨a, ha, e'⟩ := ht hA hO w hw (D.map w.subtype) (fun c hc => ⟨_, d1 c (show c ∈ w.comap e from hw.2.1 ▸ hc), rfl⟩) (fun y => ⟨_, d2 y (hw.1.1 y), rfl⟩)
      (fun a ha => ⟨⟨a, (w.valuation_le_one_iff _).1 ha.le⟩, d3 _ ha, rfl⟩) (by
        rintro _ ⟨a, ha, rfl⟩ h
        rw [SpecializationValuationComparison.eq_iff, SpecializationValuationComparison.lt_iff, not_or, not_not] at h
        exact ⟨⟨_, h.2.2⟩, d4 a ha _ (Subtype.ext (mul_inv_cancel₀ h.2.1)), rfl⟩)
      (fun a ha n ⟨a', h1, h2⟩ => ⟨⟨a, ha⟩, d5 _ n ((show a' = (⟨a, ha⟩ : w) ^ p ^ n from Subtype.ext h2) ▸ h1), rfl⟩) t h
    exact (show a = ⟨_, h⟩ from Subtype.ext e') ▸ ha
  refine ⟨fun F _ π₁ π₂ a1 a2 a3 a4 => ?_, fun F D _ _ _ _ π hi a1 a2 a3 a => ?_⟩
  · have : ExpChar F p := expChar_of_injective_ringHom (π₁.comp (((algebraMap B (FractionFieldClosure B)).codRestrict w hw.1.1).comp (algebraMap ka B))).injective p
    obtain ⟨τ, t1, t2⟩ := SpecializationValuationComparison.surj (L := L) w π₁ π₂ a1 a2 (key (π₁.eqLocus π₂) a3 a4 (fun a ha => ((a1 a).2 ha).trans ((a2 a).2 ha).symm) (fun a ha a' h => by
      have h1 := congrArg π₁ h
      have h2 := congrArg π₂ h
      rw [map_mul, map_one] at h1 h2
      rw [show π₁ a = π₂ a from ha] at h1
      exact (eq_inv_of_mul_eq_one_right h1).trans (eq_inv_of_mul_eq_one_right h2).symm) fun a n ha =>
        (iterateFrobenius F p n).injective (by rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow]; exact ha))
    obtain ⟨g, hg⟩ := up hB τ
    refine ⟨g, fun c => ?_, fun x => by rw [hg, t1], fun x h' => (congrArg π₂ (Subtype.ext (hg x))).trans (t2 x (hg x ▸ h'))⟩
    obtain ⟨t, ht⟩ := hΩ c
    rw [hg, ← ht, τ.commutes]
  · have k := key ((Subalgebra.algebraicClosure D F).toSubring.comap π) a2 a3 (fun a ha => show IsAlgebraic D (π a) from (a1 a).2 ha ▸ isAlgebraic_zero)
      (fun a ha a' h => by
        have h1 := congrArg π h
        rw [map_mul, map_one] at h1
        change IsAlgebraic D (π a')
        rw [eq_inv_of_mul_eq_one_right h1]; exact IsAlgebraic.inv ha)
      fun a n ha => IsAlgebraic.of_pow (expChar_pow_pos ka p n) (map_pow π a _ ▸ ha)
    obtain ⟨P, j, hj, hP⟩ := SpecializationValuationComparison.alg (L := L) w (w.comap (algebraMap L (FractionFieldClosure B))) (fun _ => Iff.rfl) a
    let ι : w.comap (algebraMap L (FractionFieldClosure B)) →+* w := (algebraMap L (FractionFieldClosure B)).restrict _ w fun x hx => hx
    have h1 : P.eval₂ ι a = 0 := by
      apply w.subtype_injective; rw [Polynomial.hom_eval₂, map_zero]; exact hP
    have h2 : IsAlgebraic (Subalgebra.algebraicClosure D F) (π a) := by
      refine ⟨P.map ((π.comp ι).codRestrict (Subalgebra.algebraicClosure D F) fun t => k t.1 t.2), fun h => by simpa [hj] using congrArg (fun Q => Q.coeff j) h, ?_⟩
      have := congrArg π h1
      rw [Polynomial.hom_eval₂, map_zero] at this
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact this
    have := (Subalgebra.isAlgebraic_iff _).1 (show (Subalgebra.algebraicClosure D F).IsAlgebraic from fun _ h => h)
    exact h2.restrictScalars D
end PadicSections.G.FunctionFieldLanglands.PushforwardModel
