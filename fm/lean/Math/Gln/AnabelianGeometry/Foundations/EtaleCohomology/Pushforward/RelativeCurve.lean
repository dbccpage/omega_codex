import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.FibreTraceFormula
noncomputable section
open Classical IsLocalRing Matrix Filter
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardCyclotomicCharacter PushforwardCocycleRestriction PushforwardModel PushforwardGeometricGaloisGroup PushforwardInertiaCocycle PushforwardSpecialization PushforwardTraceFormula HE
theorem relativeCurve_pushforward_of (hS : GoodReductionAtUnitConstants) (hZ : SpZ) (hP : Pts) (hG : ZFg) (hT : TM) (hU : BranchLocusPurity) (hC : Arc) : PushforwardRelDimOne := by
  intro ka kb _ _ _ l _ A B _ _ _ _ _ _ _ _ b R e hb hA hB he htr hpr hR
  have h : PushforwardHypotheses ka kb b R e := ⟨hb, hA, hB, he, htr, hpr, hR⟩
  have := hb.1
  have := hb.2.1.isAlgClosed
  have := hb.2.1.isAlgebraic
  have := hB.2.1
  have hl : ∀ {k : Type} [Field k] (f : ka →+* k), (l : k) ≠ 0 := fun f => by rw [← map_natCast f, _root_.map_ne_zero]; exact hb.2.2
  obtain ⟨cy, cy1, cy2⟩ := cyc (A := A) (hl ((algebraMap A (FractionFieldClosure A)).comp (algebraMap ka A)))
  have hcy : ∀ n (z : A →ₐ[ka] kb) g, Frb z n g → (cy g : PadicAlgCl l) = (Nat.card ka : PadicAlgCl l) ^ n := fun n z g ⟨ph, _, h2⟩ =>
    (cy2 g _ kb ph (hl (algebraMap ka kb)) h2).trans (Nat.cast_pow _ _)
  obtain ⟨q, qc, hq⟩ := res e (heG h)
  have hq' : ∀ g (g' : FractionFieldGaloisGroup B), (∀ x, g' (e x) = e (g x)) → q g' = g := fun g g' h => AlgEquiv.ext fun x => e.injective ((hq _ _).trans (h x))
  have hN := nf_normal e (heG h)
  obtain ⟨T, hT1, hT2⟩ := hG ka kb l A B b R e h
  obtain ⟨R1, R2, i, m, c, hi, hsp, hrep⟩ := reps R (fx e) (ChartInertia b e ⊤ ⊤) (conj_mem_Jn (heG h)) (fun g ⟨V, _, a, _, a'⟩ => unr hR a a') T hT1 hT2 q
    (fun g => (hpr g).imp (hq' g)) qc (fun g hg x => by rw [← hq, hg]; rfl) cy cy1
  obtain ⟨a₁, ha₁, hgo⟩ := go h hS hZ
  have hin : ∀ a, a₁ ∣ a → ∀ (O : ValuationSubring (FractionFieldClosure A)) (g : FractionFieldGaloisGroup A), IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → IsValuationCenteredAtZeroLocus a O → InertAt g O → R1.ρ g = 1 ∧ R2.ρ g = 1 := by
    rintro _ ⟨a, rfl⟩ O g hO hc hg
    obtain ⟨w, G⟩ := hgo O hO (centred_of_centred_mul hc).1
    obtain ⟨g', h1, h2⟩ := lift_in G hpr g hg
    have := cy2 g 1 _ ((residue O).comp ((Ab A).val.toRingHom.codRestrict O fun y => ab_mem hc.1 y.2))
      (hl ((residue O).comp (((algebraMap A (FractionFieldClosure A)).codRestrict O hc.1).comp (algebraMap ka A)))) fun x y hxy => by
      rw [pow_one, ← sub_eq_zero, ← map_sub, RingHom.comp_apply, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      have := hg.2 _ (ab_mem hc.1 x.2)
      rw [hxy] at this; exact this
    rw [← hq' g g' h2] at this ⊢
    exact (hrep g').2.1 (Units.ext (this.trans Nat.cast_one)) (unr hR G.gs.1 h1) (conj_cocycle_eq_of_inertAt h G g' h1)
  have PA := hP ka kb l A hb hA
  obtain ⟨a₂, d2, n2, -⟩ := PA.1 a₁ ha₁
  obtain ⟨a₃, d3, n3, u1⟩ := hU ka kb l A a₂ R1 hb n2 fun O g x1 x2 x3 x4 => (hin _ d2 O g x1 ⟨x2, x3⟩ x4).1
  obtain ⟨a₄, d4, n4, u2⟩ := hU ka kb l A a₃ R2 hb n3 fun O g x1 x2 x3 x4 => (hin _ (d2.trans d3) O g x1 ⟨x2, x3⟩ x4).2
  obtain ⟨a, d5, n5, hsm⟩ := PA.1 a₄ n4.1
  have v1 : R1.Unr kb ka a := fun z hz => u1 z (ne_zero_of_dvd_ne_zero hz (map_dvd z (d4.trans d5)))
  have v2 : R2.Unr kb ka a := fun z hz => u2 z (ne_zero_of_dvd_ne_zero hz (map_dvd z d5))
  have arc : ¬ Algebra.IsAlgebraic ka A → ∀ n, 1 ≤ n → ∀ u : A →ₐ[ka] kb, u a ≠ 0 → Rat n u → ∃ (O : ValuationSubring (FractionFieldClosure A)) (w : ValuationSubring (FractionFieldClosure B)) (r : O →+* kb)
      (ph : Ab A →+* kb) (hA : ∀ x : Ab A, x.1 ∈ O) (g : FractionFieldGaloisGroup A), GaussRingFibreData ka kb b R e O w ∧ Function.Surjective r ∧ (∀ c, r c = 0 ↔ O.valuation c.1 < 1) ∧
      (∀ x, ph x = r ⟨x.1, hA x⟩) ∧ (∀ x, ph (algebraMap A _ x) = u x) ∧ (∀ y, g y ∈ O ↔ y ∈ O) ∧ ∀ y ∈ O, O.valuation (g y - y ^ Nat.card ka ^ n) < 1 := fun hal n hn u hu hr => by
    obtain ⟨O, ε, g, b1, b2, b3, b4⟩ := hC ka kb l A a n u hb n5 hsm hal hn hu hr
    choose b0 b2 using b2
    have hr : ∀ c, (ε.toRingHom.comp (residue O)) c = 0 ↔ O.valuation c.1 < 1 := fun c => by
      rw [RingHom.comp_apply, _root_.map_eq_zero, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    obtain ⟨a', rfl⟩ := d2.trans (d3.trans (d4.trans d5))
    obtain ⟨w, G⟩ := hgo O b1 (centred_of_centred_mul (a' := a') ⟨b0, (SpecializationValuationComparison.eq_iff _ _).2 ⟨b0 _, fun x => hu ((b2 _).symm.trans ((hr ⟨_, b0 _⟩).2 x))⟩⟩).1
    exact ⟨O, w, _, (ε.toRingHom.comp (residue O)).comp ((Ab A).val.toRingHom.codRestrict O fun y => ab_mem b0 y.2), fun y => ab_mem b0 y.2, g, G,
      ε.surjective.comp residue_surjective, hr, fun _ => rfl, b2, b3, b4⟩
  have fld : Algebra.IsAlgebraic ka A → IsField A ∧ (∀ x : FractionFieldClosure A, x ∈ Ab A) ∧ ∀ x : FractionFieldClosure A, ∃ N, 2 ≤ N ∧ x ^ N = x := fun hal => by
    have := isAlgebraic_fractionField_closure (A := A)
    have : Algebra.IsAlgebraic ka (FractionFieldClosure A) := Algebra.IsAlgebraic.trans ka A (FractionFieldClosure A)
    exact ⟨isField_of_isIntegral_of_isField' (Field.toIsField ka), fun x => (Algebra.IsIntegral.isIntegral (R := ka) x).tower_top, per (ka := ka)⟩
  refine ⟨a, R1, R2, n5, v1, v2, ⟨i, cy, hcy, fun g g' hg v => hq' g g' hg ▸ (hrep g').1 v⟩, fun n hn u hu hr => ?_, fun u hu => ?_⟩
  · suffices ∃ g' : FractionFieldGaloisGroup B, Frb u n (q g') ∧ ∀ M : Matrix (Fin m) (Fin m) (PadicAlgCl l), (∀ i, cj R g' (c i) = ∑ j, M i j • c j) →
        ∑ᶠ (z : B →ₐ[ka] kb) (_ : z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x), (R.ev n z).sum =
          (Nat.card ka : PadicAlgCl l) ^ n * ((R.ρ g'⁻¹).val.trace - M.trace) by
      obtain ⟨g', x1, x2⟩ := this
      obtain ⟨M, y1, y2⟩ := (hrep g').2.2
      have := (PA.2.2 a n n5 u ⟨hu, hr⟩).2 (q g')
      rw [(this R1 x1 v1).2, (this R2 x1 v2).2, ← trace_eq_sum_roots_charpoly, ← trace_eq_sum_roots_charpoly, y2, hcy n u _ x1, x2 M y1]
    by_cases hal : Algebra.IsAlgebraic ka A
    · obtain ⟨f1, f2, -⟩ := fld hal
      obtain ⟨g, hg⟩ := (PA.2.2 a n n5 u ⟨hu, hr⟩).1
      obtain ⟨g', hg'⟩ := hpr g
      refine ⟨g', (hq' g g' hg').symm ▸ hg, fun M hM => hT ka kb l A B b R e h f1 m c hi hsp n u g' M hn (fun x => ?_) hM⟩
      obtain ⟨ph, -, p2⟩ := hg
      rw [hg', ← map_pow]
      exact congrArg e ((ph.comp ((RingHom.id _).codRestrict (Ab A) f2)).injective ((p2 ⟨x, f2 x⟩ ⟨_, f2 _⟩ rfl).trans (map_pow (ph.comp ((RingHom.id _).codRestrict (Ab A) f2)) x _).symm))
    · obtain ⟨O, w, r, ph, hA', g, G, r1, r2, p1, p2, g1, g2⟩ := arc hal n hn u hu hr
      obtain ⟨g', k1, k2⟩ := keep G hpr g g1
      refine ⟨g', (hq' g g' k2).symm ▸ ⟨ph, p2, fun x y hxy => ?_⟩, trace h hP hT G r r1 r2 u ph hA' p1 p2 n hn g' k1 (fun c hc => ?_) c hi hsp⟩
      · rw [← map_pow, ← sub_eq_zero, ← map_sub, p1, r2]
        have := g2 _ (hA' x)
        rw [hxy] at this; exact this
      · rw [k2, ← map_pow, ← map_sub]; exact (SpecializationValuationComparison.lt_of e (wO G.gs) _).2 (g2 c hc)
  · by_cases hal : Algebra.IsAlgebraic ka A
    · obtain ⟨f1, -, f3⟩ := fld hal
      refine sp h u (w := ⊤) ((centred_iff_inv_mem hB.1 _).2 ⟨fun _ => trivial, trivial⟩) (fun x hx => ?_) (fun g hg => ⟨g, hg, fun _ => Iff.rfl, rfl⟩) (fun z _ _ y hy => ?_)
        fun g hg _ _ => ⟨g, fun x => ?_, fun x y hxy => ?_⟩
      · by_cases h0 : x = 0
        · simp [h0]
        · obtain ⟨y, hy⟩ := f1.mul_inv_cancel h0
          simpa [hx] using congrArg u hy
      · rw [inj ((((SpecializationValuationComparison.lt_iff _ _).1 hy).resolve_right fun a => a trivial).trans (map_zero _).symm), map_zero]
      · by_cases h0 : x = 0
        · simp [h0]
        · obtain ⟨N, hN, e'⟩ := f3 x
          obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
          refine hg _ (isOfFinOrder_iff_pow_eq_one.2 ⟨N + 1, Nat.succ_pos _, ?_⟩)
          rw [← map_pow, mul_right_cancel₀ h0 ((pow_succ x (N + 1)).symm.trans (e'.trans (one_mul _).symm)), map_one]
      · rw [inv_mul_cancel] at hxy
        rw [show y = x from Subtype.ext hxy.symm, sub_self]; exact Ideal.zero_mem _
    · obtain ⟨n, hn, hr⟩ := rat u
      obtain ⟨O, w, r, ph, hA', g, G, r1, r2, p1, p2, -, -⟩ := arc hal n hn u hu hr
      have p0 : ∀ x : Ab A, ph x = 0 ↔ O.valuation (x : FractionFieldClosure A) < 1 := fun x => by rw [p1, r2]
      have hlt := SpecializationValuationComparison.lt_of e (wO G.gs)
      refine sp h u G.gs.1 (fun x hx => he x ▸ (hlt _).2 ((p0 (algebraMap A _ x)).1 ((p2 x).trans hx))) G.im (fun z z1 z2 y hy => ?_)
        fun g _ => back G.gs.1.1 G.kl G.al (fun c hc => ?_) g
      · obtain ⟨V, hV⟩ := G.la ph p0 z z1 fun x => (z2 x).trans (p2 x).symm
        obtain ⟨a1, -, -, a4⟩ := (hV V).2 ⟨1, fun _ => rfl, (act_iff _ _ _).2 fun _ => Iff.rfl, (act_iff _ _ _).2 fun _ => Iff.rfl⟩
        simpa using (a4 y 0).1 (by simpa using SpecializationValuationComparison.lt_mono a1 hy)
      · obtain ⟨x, hx⟩ := onto (ka := ka) ph (fun t => (p2 _).trans (u.commutes t)) (r ⟨c, (wO G.gs c).1 hc⟩)
        obtain ⟨N, hN, e'⟩ := per (ka := ka) (ph x)
        refine ⟨⟨e x, IsIntegral.map_of_comp_eq (algebraMap A B) e (RingHom.ext fun t => (he t).symm) x.2⟩, ?_, N, hN, (mem_centre_iff₂ _ _ _).2 ?_⟩
        · rw [p1, eq_comm, ← sub_eq_zero, ← map_sub, r2] at hx
          exact map_sub e _ _ ▸ (hlt _).2 hx
        · have := (hlt _).2 ((p0 (x ^ N - x)).1 (by rw [map_sub, map_pow, e', sub_self]))
          rw [Subalgebra.coe_sub, Subalgebra.coe_pow, map_sub, map_pow] at this
          exact this
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
