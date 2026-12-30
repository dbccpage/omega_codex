import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Derivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries ProPGrothendieck.IR Filter Topology TensorProduct TrivSqZeroExt
open scoped MvPowerSeries.WithPiTopology Classical
theorem formallySmooth_field_of_charZero (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] : Algebra.FormallySmooth K L := by
  obtain ⟨T, h⟩ := exists_isTranscendenceBasis K L
  have := h.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable h.1
theorem exists_ringHom_section_extending {A B L : Type} [CommRing A] [CommRing B] [Field L] [CharZero L] (π : B →+* L) (s : Function.Surjective π) (n : IsNilpotent (RingHom.ker π)) (u : ∀ b, π b ≠ 0 → IsUnit b)
    (e : A →+* B) (k : ∀ a, π (e a) = 0 → e a = 0) : ∃ t : L →+* B, (∀ z, π (t z) = z) ∧ ∀ a, t (π (e a)) = e a := by
  have i : ∀ b : e.range, π b = 0 → b = 0 := by rintro ⟨_, a, rfl⟩ h; exact Subtype.ext (k a h)
  have : IsDomain e.range := ((injective_iff_map_eq_zero (π.comp e.range.subtype)).2 i).isDomain _
  let j : FractionRing e.range →+* B := IsLocalization.lift (M := nonZeroDivisors e.range) (g := e.range.subtype) fun b => u _ (mt (i _) (nonZeroDivisors.ne_zero b.2))
  let _ := j.toAlgebra
  let _ := (π.comp j).toAlgebra
  have : CharZero (FractionRing e.range) := (π.comp j).charZero
  have := formallySmooth_field_of_charZero (FractionRing e.range) L
  let g : B →ₐ[FractionRing e.range] L := ⟨π, fun _ => rfl⟩
  let t := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id _ L) g s n
  refine ⟨t, Algebra.FormallySmooth.liftOfSurjective_apply _ g s n, fun a => ?_⟩
  have q : j (algebraMap e.range _ ⟨_, a, rfl⟩) = e a := IsLocalization.lift_eq _ _
  exact q ▸ t.commutes (algebraMap e.range _ ⟨_, a, rfl⟩)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem exists_ringHom_krB_tmul_eq_mul {B : Type} [CommRing B] (e : krL p n →+* B) (c : PadicAlgCl p →+* B) (h : ∀ a, e (C a) = c (algebraMap _ _ a)) : ∃ φ : krB p n →+* B, ∀ f a, φ (f ⊗ₜ a) = e f * c a := by
  let _ := (e.comp C).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (S := ℤ_[p]) ⟨e, fun a => rfl⟩ ⟨c, fun a => (h a).symm⟩ fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {x : Fin n → V} {χ : V →* krL p n} {ψ : Pt p V} {e : krL p n →+* ℂ_[p]}
omit [TopologicalSpace V] [IsTopologicalGroup V] in
theorem exists_Dw_of_derivation (ce : Continuous e) (he : ∀ y, e (χ y) = ψ y) {l : V → ℂ_[p]} (d : krL p n →+ ℂ_[p]) (cd : Continuous d) (m : ∀ a b, d (a * b) = e a * d b + e b * d a) (hd : ∀ y, d (χ y) = ψ y * l y)
    (k : ∀ a, e a = 0 → d a = 0) : ∃ D, IsDerivationAlong₅ ψ l D := by
  let E : krL p n →+* DualNumber ℂ_[p] :=
    { toFun := fun a => inl (e a) + inr (d a)
      map_one' := by simp [show d 1 = 0 by simpa using m 1 1]
      map_zero' := by simp
      map_mul' := fun a b => by ext <;> simp [m, mul_comm]
      map_add' := fun a b => by ext <;> simp }
  obtain ⟨t, t1, t2⟩ := exists_ringHom_section_extending (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom (fun z => ⟨inl z, rfl⟩) ⟨2, kerIdeal_sq _ _⟩ (fun b h => isUnit_iff_isUnit_fst.2 (Ne.isUnit h)) E fun a h => by
    have : e a = 0 := by simpa [E] using h
    simp [E, this, k a this]
  have t1 : ∀ z, (t z).fst = z := t1
  refine ⟨(sndHom ℂ_[p] ℂ_[p]).toAddMonoidHom.comp t, fun a b => by simp [t1, mul_comm], fun a u v h1 h2 => ?_⟩
  obtain ⟨f, s, ms, c⟩ := CompactSpace.tendsto_subseq fun n => Finsupp.linearCombination ℤ χ (a n)
  rw [tendsto_nhds_unique (h1.comp ms.tendsto_atTop) (((ce.tendsto f).comp c).congr fun n => by simp [Finsupp.linearCombination_apply, Finsupp.sum, he]),
    tendsto_nhds_unique (h2.comp ms.tendsto_atTop) (((cd.tendsto f).comp c).congr fun n => by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, map_sum, map_zsmul, hd]; simp)]
  simpa [E] using congrArg snd (t2 f)
theorem tensor_hom_apply_eq_value (u : IsUniversalCharacterBasis x χ) (f : Br p V) : ∃ t : krB p n, ∀ (φ : krB p n →+* ℂ_[p]) (e : krL p n →+* ℂ_[p]) (Ψ : ContinuousCharacterPoint p V), Continuous e → (∀ y, e (χ y) = Ψ.1 y) → (∀ g a, φ (g ⊗ₜ a) = e g * algebraMap _ _ a) → φ t = vl Ψ f := by
  obtain ⟨g, m, h⟩ := exists_boundedFunction_eq_value f
  obtain ⟨r, hr⟩ := (mem_bf_iff_exists_finsupp u g).1 m
  refine ⟨r.sum fun g a => g ⊗ₜ a, fun φ e Ψ c q k => ?_⟩
  rw [← h, ← show e.toMonoidHom.comp χ = Ψ.1 from MonoidHom.ext q, hr e c]
  simp [Finsupp.sum, k, Algebra.smul_def, mul_comm]
omit [IsTopologicalGroup V] in
theorem exists_dualNumber_lift (u : IsUniversalCharacterBasis x χ) (ce : Continuous e) (he : ∀ y, e (χ y) = ψ y) {l} (m : l ∈ ContinuousTwistedCocycles (1 : Pt p V)) : ∃ (E : krL p n →+* DualNumber ℂ_[p]) (φ : krB p n →+* DualNumber ℂ_[p]), Continuous E ∧ (∀ a, (E a).fst = e a) ∧
    (∀ y, (E (χ y)).snd = ψ y * l y) ∧ (∀ g, φ (g ⊗ₜ 1) = E g) ∧ ∀ g a, (φ (g ⊗ₜ a)).fst = e g * algebraMap _ _ a := by
  obtain ⟨cl, hl⟩ := continuous_and_cocycle_of_mem_Zc₂ m
  have cψ : Continuous ψ := (ce.comp u.2.2.2.1).congr he
  let θ : V →* DualNumber ℂ_[p] :=
    { toFun := fun y => inl (ψ y) + inr (ψ y * l y)
      map_one' := by simp [twistedCocycle_one hl]
      map_mul' := fun u v => by
        ext
        · simp
        · simp [hl]; ring }
  have eX : ∀ i, (θ (x i) - 1).fst = e (X i) := fun i => by simp [θ, ← he, u.2.2.2.2.1]
  obtain ⟨E, c, h⟩ := exists_continuous_eval_dualNumber (fun i => θ (x i) - 1) fun i => eX i ▸ (isPowerSeriesPoint_iff_continuous.2 ce _).2 (by simp [isUnit_iff_constantCoeff])
  have f : (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp E = e := continuous_eval_mvPowerSeries_ext (TrivSqZeroExt.continuous_fst.comp c) ce fun i => (congrArg fst (h i)).trans (eX i)
  have f : ∀ a, (E a).fst = e a := RingHom.congr_fun f
  have q := mem_closed_subgroup_of_generators_mem₄ u ((E.toMonoidHom.comp χ).eqLocus θ) (isClosed_eq (c.comp u.2.2.2.1) ((TrivSqZeroExt.continuous_inl.comp cψ).add (TrivSqZeroExt.continuous_inr.comp (cψ.mul cl)))) fun i => show E (χ _) = _ by simp [u.2.2.2.2.1, h]
  obtain ⟨φ, hφ⟩ := exists_ringHom_krB_tmul_eq_mul E ((inlHom _ _).comp (algebraMap _ ℂ_[p])) fun a => (show E (C a) = inl (zC p a) from
    PadicInt.denseRange_natCast.induction_on a (isClosed_eq (c.comp WithPiTopology.continuous_C) (TrivSqZeroExt.continuous_inl.comp SurfaceActionWeightCriterion.continuous_zC)) (by simp)).trans (congrArg inl (IsScalarTower.algebraMap_apply ℚ_[p] _ _ a.1))
  exact ⟨E, φ, c, f, fun y => (congrArg snd (q y)).trans (by simp [θ]), fun g => by simp [hφ], fun g a => by simp [hφ, f]⟩
theorem genericPointDerivations_holds : GenericPointDerivations₂ := by
  intro p _ V _ _ _ fv S ψ l hl m hm gp
  obtain ⟨-, -, k3, -, k5, -⟩ := boundedRingNoetherianFactorial_holds p V fv
  obtain ⟨a1, a2, a3, n, x, χ, a4⟩ := fv
  have u : IsUniversalCharacterBasis x χ := ⟨a1, a2, a3, a4⟩
  obtain ⟨E, hE⟩ := exists_evaluation_universalCharacter u
  obtain ⟨ce, he⟩ := hE ψ gp.2.1
  obtain ⟨φ, ⟨g1, g2⟩, g3⟩ := exists_point_ker_eq_bot (p := p) n
  have c0 := isPowerSeriesPoint_iff_continuous.1 g2
  let Ψ : ContinuousCharacterPoint p V := ⟨(φ.comp Algebra.TensorProduct.includeLeftRingHom).toMonoidHom.comp χ, c0.comp a4.1⟩
  choose T hT using tensor_hom_apply_eq_value u
  have g4 : ∀ f, φ (T f) = vl Ψ f := fun f => hT f φ _ Ψ c0 (fun _ => rfl) fun g a => by rw [← g1]; simp [← map_mul]
  have inj := (RingHom.injective_iff_ker_eq_bot φ).2 g3
  have bf : ∀ g, (E · g) ∈ BoundedCharacterFunctions p V := fun g => (mem_bf_iff_exists_finsupp u _).2 ⟨.single g 1, fun v c => by
    have := hE (v.toMonoidHom.comp χ) (c.comp a4.1)
    rw [ringHom_ext_of_character u this.1 c this.2]; simp⟩
  have g5 : ∀ g, φ (g ⊗ₜ 1) = vl Ψ (bq (bf g)) := fun g => (RingHom.congr_fun (ringHom_ext_of_character u (hE _ Ψ.2).1 c0 (hE _ Ψ.2).2) g).symm
  obtain ⟨L, φl, l1, l2, l3, l4, l5⟩ := exists_dualNumber_lift u ce he hl
  obtain ⟨M, φm, m1, m2, m3, m4, m5⟩ := exists_dualNumber_lift u ce he hm
  have main : ∀ (F : Br p V) (a b : ℂ_[p]), vl ⟨ψ, gp.2.1⟩ F = 0 → (∀ f, vl ⟨ψ, gp.2.1⟩ f = 0 → F ∣ f) → a * (φl (T F)).snd + b * (φm (T F)).snd = 0 → ∃ D, IsDerivationAlong₅ ψ (a • l + b • m) D := fun F a b z v w => by
    refine exists_Dw_of_derivation ce he (.mk' (fun g => a * (L g).snd + b * (M g).snd) fun _ _ => by simp; ring)
      (((TrivSqZeroExt.continuous_snd.comp l1).const_mul a).add ((TrivSqZeroExt.continuous_snd.comp m1).const_mul b)) (fun _ _ => by simp [l2, m2]; ring) (fun y => by simp [l3, m3]; ring) fun g o => ?_
    obtain ⟨r, hr⟩ := v (bq (bf g)) o
    have q : g ⊗ₜ 1 = T F * T r := inj (by rw [g5, map_mul, g4, g4, hr, map_mul])
    have s1 : ∀ f, (φl (T f)).fst = _ := fun f => hT f ((fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp φl) _ ⟨ψ, gp.2.1⟩ ce he l5
    have s2 : ∀ f, (φm (T f)).fst = _ := fun f => hT f ((fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp φm) _ ⟨ψ, gp.2.1⟩ ce he m5
    show a * (L g).snd + b * (M g).snd = 0
    rw [← l4, ← m4, q, map_mul, map_mul, DualNumber.snd_mul, DualNumber.snd_mul, s1, s1, s2, s2, z]
    linear_combination vl ⟨ψ, gp.2.1⟩ r * w
  refine ⟨?_, fun pd => ?_⟩
  · rintro rfl
    simpa using main 0 1 0 (map_zero _) (fun f o => zero_dvd_iff.2 (Gp_univ_iff_value_injective.1 gp (o.trans (map_zero _).symm))) (by rw [show T 0 = 0 from inj (by rw [g4, map_zero, map_zero])]; simp)
  obtain ⟨F, pF, rfl⟩ := (k5 S).1 pd
  obtain ⟨Φ, hΦ⟩ := k3 _ ((Ideal.span_singleton_prime pF.ne_zero).2 pF)
  have z : vl ⟨ψ, gp.2.1⟩ F = 0 := by obtain ⟨Ψ', o, rfl⟩ := gp.1; exact o
  have v : ∀ f, vl ⟨ψ, gp.2.1⟩ f = 0 → F ∣ f := fun f o => by_contra fun nd => gp.2.2 (fun θ => ∀ c : Continuous θ, vl ⟨θ, c⟩ f ≠ 0)
    (Ti_iff_exists_nonvanishing_function.2 ⟨f, ⟨Φ, ⟨Φ, hΦ.ge (Ideal.mem_span_singleton_self F), rfl⟩, fun k => nd (Ideal.mem_span_singleton.1 (hΦ.le k))⟩, fun _ _ k _ => k⟩) _ o
  by_cases w : (φl (T F)).snd = 0
  · exact ⟨1, 0, .inl one_ne_zero, main F _ _ z v (by simp [w])⟩
  · exact ⟨-(φm (T F)).snd, _, .inr w, main F _ _ z v (by ring)⟩
end ProPGrothendieck.VirtuallySolubleAction
