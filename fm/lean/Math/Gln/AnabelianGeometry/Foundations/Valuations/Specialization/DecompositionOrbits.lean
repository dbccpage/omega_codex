import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.ResidueSurjectivity
noncomputable section
open Classical Filter PadicSections.B IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.DecompositionOrbits
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCommonPoints SpecializationCoordinateChart SpecializationResidueSurjectivity LocalSystemEquidistribution HE
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B]
theorem last (hS : GoodReductionAtUnitConstants) {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (h : PushforwardHypotheses ka kb b R e) : ∀ᶠ O in gen (FractionFieldClosure A), (∀ a : A, algebraMap A (FractionFieldClosure A) a ∈ O) →
    IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → ∀ w, IsGaussRingOnChart b e O w →
    ∀ ph : Ab A →+* kb, (∀ x : Ab A, ph x = 0 ↔ O.valuation (x : FractionFieldClosure A) < 1) → ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = ph (algebraMap A _ x)) →
      ∃ O₁, ∀ O', (O' ≤ w ∧ O'.comap e = O ∧ IsValuationCenteredAtZeroLocus b O' ∧ ∀ (y : B) (x : Ab A), O'.valuation (algebraMap B (FractionFieldClosure B) y - e x) < 1 ↔ z y = ph x) ↔
        ∃ g ∈ ImageFixingElements e, act g w = w ∧ act g O₁ = O' := by
  letI := e.toAlgebra
  obtain ⟨x, hx, hct, hL⟩ := chart h
  obtain ⟨L, hF, hcl, hxL, hBL, -, hfin⟩ := hL ⊤ isOpen_univ
  have := isAlgClosure_of_isAlgebraic hcl
  obtain ⟨⟨-, hkb, -⟩, -, ⟨hb, hB, hN⟩, he, -, hpr, -⟩ := h
  have eL : ∀ c, algebraMap L (FractionFieldClosure B) (algebraMap (FractionFieldClosure A) L c) = e c := fun _ => rfl
  obtain ⟨m, u, J, hu, hJ, hM⟩ := SpecializationFiniteTypeModel.model hS hF (x := ⟨x, hxL⟩) ((transcendental_algebraMap_iff (algebraMap L (FractionFieldClosure B)).injective).1 hx)
  obtain ⟨s, hs⟩ := hB.1
  obtain ⟨p, hp⟩ := ExpChar.exists (FractionRing A)
  have : ExpChar (FractionFieldClosure A) p := expChar_of_injective_algebraMap (algebraMap (FractionRing A) (FractionFieldClosure A)).injective p
  have : ExpChar (FractionFieldClosure B) p := expChar_of_injective_ringHom e.injective p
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
  have hev : ∀ P, MvPolynomial.eval₂ e (fun i => (u i : FractionFieldClosure B)) P = algebraMap L (FractionFieldClosure B) (MvPolynomial.aeval u P) := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]; rfl
  have hP : ∀ y : B, ∃ P, MvPolynomial.eval₂ e (fun i => (u i : FractionFieldClosure B)) P = algebraMap B _ y := fun y => by
    have := (hu ⟨_, hBL y⟩).2 fun V hV hxV => by
      obtain ⟨W, hW⟩ := SpecializationValuationComparison.ext_ex (algebraMap L (FractionFieldClosure B)) V
      exact (hW _).1 (((htop W fun c _ => (hW _).2 (hV c)).1 ((hW _).2 hxV)).1 y)
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, (hev P).trans (congrArg _ hP)⟩
  choose P hP using hP
  have hfr := frob p n MvPolynomial.C (MvPolynomial.eval₂Hom e ι) e (MvPolynomial.eval₂Hom_C _ _) Q _ fun i => hQ i (Finset.mem_univ i)
  have r1 := (eventually_all_finset J).2 fun T hT => rel (kb := kb) e j ι hι hj hfix p hpr _ ((hfr T).trans (by
    rw [hev, hJ T hT, map_zero, zero_pow (expChar_pow_pos (FractionFieldClosure A) p n).ne']))
  have r2 := (eventually_all_finset s).2 fun y _ => (cong e (P y)).and (rel (kb := kb) e j ι hι hj hfix p hpr
    (MvPolynomial.eval₂ (MvPolynomial.C.comp (iterateFrobenius _ p n)) Q (P y) - MvPolynomial.X (algebraMap B _ y) ^ p ^ n) (by
    rw [← MvPolynomial.coe_eval₂Hom, map_sub, hfr, hP, map_pow, MvPolynomial.eval₂Hom_X', hι', sub_self]))
  filter_upwards [hct, hM, r1, r2, eventually_all.2 fun i => cong e (Q i)] with O hct hM r1 r2 r3 hA hO w hw ph hph z hz hzp
  obtain ⟨Fb, _, _, Rd, hG, -, hun⟩ := hM hO
  have hw' := (gauss_valuation_iff e (hct hA) w).1 hw
  have hwG : ∀ a, algebraMap L (FractionFieldClosure B) a ∈ w ↔ a ∈ Rd.Gr.A := fun a => by
    rw [← (hG (w.comap (algebraMap L (FractionFieldClosure B)))).2 ⟨hw'.1, fun c hc => (SpecializationValuationComparison.eq_of _ (fun _ => Iff.rfl) _).1 (hw'.2 c hc)⟩]; rfl
  generalize Rd.Gr.A = G at hun hwG
  clear hG
  obtain ⟨z', hz'⟩ : ∃ z' : Localization.Away b →+* kb, ∀ t, z' (algebraMap B _ t) = z t :=
    ⟨IsLocalization.Away.lift b (g := z.toRingHom) hz.isUnit, IsLocalization.Away.lift_eq _ _⟩
  have := hkb.isAlgebraic
  choose ζ hζ using fun t => onto (ka := ka) ph (fun r => by rw [← hzp, ← IsScalarTower.algebraMap_apply, z.commutes]) (z' t)
  have hpt : IsChartPointOverCentre j O ph z' ζ := ⟨hph, fun a => (hz' _).trans (hzp a), hζ⟩
  have hζO : ∀ t : Ab A, (t : FractionFieldClosure A) ∈ O := fun t => ab_mem hA t.2
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (MvPolynomial.eval (fun t => (ζ t : FractionFieldClosure A)) (Q i)) (expChar_pow_pos (FractionFieldClosure A) p n)
  have hve : ∀ i, e (v i) ^ p ^ n = MvPolynomial.eval₂ e (fun t => e (ζ t)) (Q i) := fun i => by
    rw [← map_pow, hv]; exact MvPolynomial.eval₂_comp _ _ _
  have hfv := frob p n MvPolynomial.C (MvPolynomial.eval fun t => (ζ t : FractionFieldClosure A)) (RingHom.id _) (fun _ => MvPolynomial.eval_C _) Q v fun i => (hv i).symm
  have hvO : ∀ i, v i ∈ O := fun i => by
    rw [← hw'.1, ← SpecializationValuationComparison.pow_mem_iff _ _ (expChar_pow_pos (FractionFieldClosure A) p n).ne', hve]
    exact (r3 i w (fun c => (hw'.1 c).2) (fun t => e (ζ t)) _ (fun t => (hw'.1 _).2 (hζO _)) fun t => by simp).1
  obtain ⟨V, ⟨hV1, hV2, hV3⟩, huniq⟩ := hun v hvO fun T hT => by
    have := r1 T hT ph z' ζ hpt
    rwa [hfv, map_pow, pow_lt_one_iff (expChar_pow_pos (FractionFieldClosure A) p n).ne'] at this
  obtain ⟨O₁, hO1, hO1V⟩ := under w G V hwG hV1
  have hcg : ∀ {O' : ValuationSubring (FractionFieldClosure B)}, (∀ c, e c ∈ O' ↔ c ∈ O) → ∀ a a' : Ab A, O'.valuation (e a - e a') < 1 ↔ ph a = ph a' := fun h a a' => by
    rw [← map_sub, SpecializationValuationComparison.lt_of e h, ← sub_eq_zero, ← map_sub, hph]; rfl
  refine ⟨O₁, fun O' => ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, ?_⟩⟩
  · have h2' : ∀ c, e c ∈ O' ↔ c ∈ O := fun c => h2 ▸ Iff.rfl
    have h5 : ∀ t, O'.valuation (ι t - e (ζ t)) < 1 := fun t => by
      obtain ⟨k, y, e1⟩ := hsu t
      have e2 := congrArg ι e1
      have e3 := congrArg z' e1
      rw [map_mul, hι', hι'] at e2
      have a1 := (h4 y (ζ t * ζ (algebraMap B _ (b ^ k)))).2 (by rw [map_mul, hζ, hζ, ← map_mul, e3, hz'])
      have a2 := lt_mul (a := e (ζ t)) (b := e (ζ t)) (by simp) ((h4 (b ^ k) (ζ (algebraMap B _ (b ^ k)))).2 (by rw [hζ, hz']))
        ((h2' _).2 (hζO _)) ((h2' _).2 (hζO _))
      rw [← map_mul] at a2
      have a3 := lt_trans' a1 (lt_symm a2)
      rwa [← e2, ← sub_mul, map_mul, map_pow, map_pow, h3.2, one_pow, mul_one] at a3
    have := huniq (O'.comap (algebraMap L (FractionFieldClosure B))) ⟨fun a ha => (hwG a).1 (h1 ha), fun c hc => (h2' c).2 hc, fun i => by
      rw [← SpecializationValuationComparison.lt_of (algebraMap L (FractionFieldClosure B)) (W := O') fun _ => Iff.rfl, map_sub, eL]
      refine root_lt p n _ ?_
      rw [hve]
      exact (hQ i (Finset.mem_univ i)) ▸ (r3 i O' (fun c => (h2' c).2) _ _ (fun t => (h2' _).2 (hζO _)) h5).2⟩
    obtain ⟨τ, t1, t2⟩ := exists_algEquiv_conj_valuationSubring_le (L := L) h1 hO1 fun a => by rw [hO1V, ← this]; rfl
    obtain ⟨g, hg⟩ := up (L := L) (fun y => ⟨⟨_, hBL y⟩, rfl⟩) τ
    exact ⟨g, fun c => by rw [hg, ← eL, τ.commutes], (act_iff _ _ _).2 fun a => by rw [hg, t1], (act_iff _ _ _).2 fun a => by rw [hg, t2]⟩
  · rintro ⟨g, hg, g1, g2⟩
    rw [act_iff] at g1 g2
    have h2 := pull e hw'.1 hO1 fun c hc => (hO1V _).2 (hV2 c hc)
    have h5 : ∀ y : B, O₁.valuation (algebraMap B _ y - e (ζ (algebraMap B _ y))) < 1 := fun y => by
      have hy : y ∈ Algebra.adjoin ka (s : Set B) := hs ▸ trivial
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        have a1 := ((r2 y hy).1 O₁ (fun c => (h2 c).2) (fun i => (u i : FractionFieldClosure B)) (fun i => e (v i)) (fun i => (h2 _).2 (hvO i))
          fun i => (SpecializationValuationComparison.lt_of _ hO1V _).2 (hV3 i)).2
        have a2 := (r2 y hy).2 ph z' ζ hpt
        rw [map_sub, hfv, map_pow, MvPolynomial.eval_X] at a2
        have a3 := (SpecializationValuationComparison.lt_of e h2 _).2 (root_lt p n _ a2)
        rw [map_sub, MvPolynomial.eval₂_comp_left] at a3
        rw [hP] at a1
        exact lt_trans' a1 a3
      | algebraMap r =>
        rw [IsScalarTower.algebraMap_apply ka A B, ← he]
        exact (hcg h2 (algebraMap A _ _) _).2 (by rw [hζ, hz', hzp])
      | add x y _ _ a b =>
        refine lt_trans' ?_ ((hcg h2 (ζ (algebraMap B _ x) + ζ (algebraMap B _ y)) _).2 (by simp only [map_add, hζ]))
        rw [map_add, Subalgebra.coe_add, map_add, add_sub_add_comm]
        exact Valuation.map_add_lt _ a b
      | mul x y _ _ a b =>
        refine lt_trans' ?_ ((hcg h2 (ζ (algebraMap B _ x) * ζ (algebraMap B _ y)) _).2 (by simp only [map_mul, hζ]))
        rw [map_mul, Subalgebra.coe_mul, map_mul]
        exact lt_mul a b ((h2 _).2 (hζO _)) ((h2 _).2 (hζO _))
    have h6 : ∀ (y : B) (x : Ab A), O'.valuation (algebraMap B (FractionFieldClosure B) y - e x) < 1 ↔ z y = ph x := fun y x => by
      rw [← galois_apply_algebraMap g, ← hg, ← map_sub]
      refine (SpecializationValuationComparison.lt_of (g : FractionFieldClosure B →+* FractionFieldClosure B) g2 _).trans ?_
      rw [← hz', ← hζ, ← hcg h2]
      exact ⟨lt_trans' (lt_symm (h5 y)), lt_trans' (h5 y)⟩
    have h7 : ∀ y : B, algebraMap B (FractionFieldClosure B) y ∈ O' := fun y => by
      rw [← galois_apply_algebraMap g, g2]; exact mem_of_lt (h5 y) ((h2 _).2 (hζO _))
    refine ⟨fun a ha => ?_, ValuationSubring.ext _ _ fun c => ?_, ⟨h7, (SpecializationValuationComparison.eq_iff _ _).2 ⟨h7 b, fun h => hz ?_⟩⟩, h6⟩
    · obtain ⟨a, rfl⟩ := g.surjective a
      exact (g1 a).2 (hO1 ((g2 a).1 ha))
    · rw [← h2, ← g2, hg]; rfl
    · simpa using (h6 b 0).1 (by simpa using h)
end PadicSections.G.FunctionFieldLanglands.DecompositionOrbits
