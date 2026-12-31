import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CuspFromInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TranscendenceInduction.Gluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField)
open scoped TensorProduct
theorem u4_val {B U R : Type} [CommRing B] [Field U] [CommRing R] [Nontrivial R] (φ : B →+* U) (i : Function.Injective φ) (μ : B →+* R) :
    ∃ V : ValuationSubring U, ∀ b, φ b ∈ V ∧ (μ b = 0 → φ b ∈ V.nonunits) := by
  let e := RingEquiv.ofBijective φ.rangeRestrict ⟨fun _ _ h => i (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  obtain ⟨V, a, b⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker (μ.comp e.symm.toRingHom)) (RingHom.ker_ne_top _)
  exact ⟨V, fun x => ⟨a ⟨x, rfl⟩, fun h => b ⟨e x, (congrArg μ (e.symm_apply_apply x)).trans h, rfl⟩⟩⟩
theorem u4_ne {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
    (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) {V : ValuationSubring Ω} (pl : IsPlaceTrivialOnConstants K V)
    (hC : V.comap (algebraMap L Ω) ∈ C) : NuS L C {p} ≠ NuS L ∅ {p} := fun e => by
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  obtain ⟨x, xL, hx, xa⟩ := exists_transcendental_over_algebraicClosure L d
  have key : ∀ y ∈ L, Transcendental (algebraicClosure K Ω) y → y⁻¹ ∉ V := fun y yL hy yV => by
    obtain ⟨W, hW⟩ := u4_val (Polynomial.aeval (R := algebraicClosure K Ω) y).toRingHom (transcendental_iff_injective.1 hy) (Polynomial.evalRingHom (0 : algebraicClosure K Ω))
    have n : y⁻¹ ∉ W := (W.mem_nonunits_iff_or.1 (by simpa using (hW .X).2 (by simp))).resolve_left fun z => hy (z ▸ isAlgebraic_zero)
    refine n ((mem_iff_mem_of_stabilizer_le f d c na pl (V' := W) ⟨fun z => n (z ▸ trivial), fun z hz => by simpa using (hW (.C ⟨z, mem_algebraicClosure_iff.2 hz⟩)).1⟩ hC (fun u hu => ⟨1, fun _ => .rfl, ?_⟩) (inv_mem yL)).1 yV)
    rw [one_mul, e]
    exact inv_mem (Subgroup.mem_sInf.2 fun U h => h.2.2.2 V pl id u ((mem_iff_map_mem_iff_valuation_sub_lt_one (k := algebraicClosure K Ω) V u.1.toRingEquiv (geometricGroup_fixes_algebraicClosure L u)
      (rational_residue_of_isAlgebraic _ Ω x xa ⟨V, fun c => pl.2 _ (mem_algebraicClosure_iff.1 c.2), pl.1⟩)).1 hu))
  exact (V.mem_or_inv_mem x).elim (fun h => key _ (inv_mem xL) (fun a => hx (IsAlgebraic.inv_iff.1 a)) (by rwa [inv_inv])) (key x xL hx)
section
variable {k Ω Ω' : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra Ω Ω'] {J : Ω →+* Ω'} {φ : Ω ⊗[k] Ω →+* Ω'} (i : Function.Injective φ) (h : ∀ c z, φ (c ⊗ₜ z) = algebraMap Ω Ω' c * J z)
include i h
theorem exists_valuationSubring_diagonal : ∃ V : ValuationSubring Ω', ∀ z, algebraMap Ω Ω' z ∈ V ∧ J z ∈ V ∧ J z - algebraMap Ω Ω' z ∈ V.nonunits := by
  obtain ⟨V, a⟩ := u4_val φ i (Algebra.TensorProduct.lmul' k).toRingHom
  exact ⟨V, fun z => ⟨by simpa [h] using (a (z ⊗ₜ 1)).1, by simpa [h] using (a (1 ⊗ₜ z)).1, by
    have := (a (1 ⊗ₜ z - z ⊗ₜ 1)).2 (by simp)
    rwa [φ.map_sub, h, h, map_one, map_one, one_mul, mul_one] at this⟩⟩
theorem u4_up (W : ValuationSubring Ω) (c : ∀ a, algebraMap k Ω a ∈ W) : ∃ V : ValuationSubring Ω', (∀ z, algebraMap Ω Ω' z ∈ V) ∧ V.comap J = W := by
  let _ : Algebra k W := ((algebraMap k Ω).codRestrict W c).toAlgebra
  let j : W →ₐ[k] Ω := { W.subtype with commutes' := fun _ => rfl }
  let := Ideal.Quotient.field (IsLocalRing.maximalIdeal W)
  obtain ⟨V, a⟩ := u4_val (φ.comp (Algebra.TensorProduct.map (.id k Ω) j).toRingHom) (i.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) j.toLinearMap Subtype.val_injective))
    (Algebra.TensorProduct.map (.id k Ω) (Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal W))).toRingHom
  have e : ∀ w : W, φ.comp (Algebra.TensorProduct.map (.id k Ω) j).toRingHom (1 ⊗ₜ w) = J w := fun w => (h 1 w).trans (by rw [map_one, one_mul])
  refine ⟨V, fun z => by simpa [h] using (a (z ⊗ₜ 1)).1, SetLike.ext fun z => ⟨fun m => by_contra fun n => ?_, fun m => (congrArg (· ∈ V) (e ⟨z, m⟩)).mp (a _).1⟩⟩
  have u := W.inv_mem_nonunits_iff.2 (.inr n)
  have := e _ ▸ (a (1 ⊗ₜ ⟨_, W.nonunits_subset u⟩)).2 ((congrArg (1 ⊗ₜ ·) (Ideal.Quotient.eq_zero_iff_mem.2 (W.coe_mem_nonunits_iff.1 u))).trans (TensorProduct.tmul_zero _ _))
  rw [map_inv₀, V.inv_mem_nonunits_iff, map_eq_zero] at this
  exact this.elim (fun q => n (q ▸ zero_mem W)) (· m)
end
theorem u4_holds : U4 := by
  rintro p _ P K Ω _ _ _ _ _ L _ C - - - f d c ⟨a, b, na⟩ - Ω' _ _ _ F J M D ⟨le, hJ, e, d', al, fD, hD⟩
  classical
  let k := algebraicClosure K Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero k := algebraRat.charZero _
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have := hs_alg le
  have hk : ∀ z : k, J (algebraMap k Ω z) = algebraMap Ω Ω' (algebraMap k Ω z) := fun z => hJ _ (mem_algebraicClosure_iff.1 z.2)
  have cs : ∀ z, IsAlgebraic F z ↔ ∃ y, algebraMap Ω Ω' y = z := fun z => ⟨fun o => AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (o.tower_top Ω), fun ⟨y, o⟩ => o ▸ (Algebra.IsAlgebraic.isAlgebraic y).algebraMap⟩
  have aj : ∀ {z}, IsAlgebraic K z → IsAlgebraic F (J z) := fun o => (cs _).2 ⟨_, (hJ _ o).symm⟩
  have jm : ∀ z ∈ L, J z ∈ M := fun z m => e ▸ subset_adjoin _ _ ⟨z, m, rfl⟩
  have fg : M.FG := by
    obtain ⟨t, rfl⟩ := f
    exact ⟨t.image J, by rw [e, AbsoluteGenusZero.adjoin_image_adjoin (algebraMap K F) J fun z => hJ _ (isAlgebraic_algebraMap z), Finset.coe_image]⟩
  obtain ⟨x, ht⟩ : ∃ x : L, Transcendental F (J x) := by
    by_contra hn
    have : Algebra.IsAlgebraic F M := e ▸ isAlgebraic_adjoin (by
      rintro _ ⟨w, hw, rfl⟩
      exact (not_not.1 fun h => hn ⟨⟨w, hw⟩, h⟩ : IsAlgebraic _ _).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans d')
  have xa : Algebra.IsAlgebraic k⟮x.1⟯ Ω := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (by rw [← d, hs_tr, ← trdeg_add_eq K k, trdeg_eq_zero (R := K), zero_add]) _ fun o => ht (aj (o.restrictScalars K))
  obtain ⟨J', cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental (algebraMap k Ω) J hk _ rfl x.1 xa (ht.extendScalars Ω)
  obtain ⟨φ, i, h⟩ := exists_injective_tensorProduct_ringHom (algebraMap Ω Ω') J hk fun n z li g o => Fintype.linearIndependent_iff.1 (cx.ld n z li) g (Subtype.ext (by simpa [ej, Algebra.smul_def] using o))
  obtain ⟨r0, rc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom ((J.comp (algebraMap L Ω)).codRestrict M fun z => jm _ z.2) J fun _ => rfl
  let r : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge L := (r0.comp (ProPGrothendieck.Ge M).subtype).codRestrict _ fun u => (hs_mem _).2 fun z o => J.injective ((hr _ z).trans ((hs_mem _).1 u.2 _ (aj o)))
  have rs : Function.Surjective r := fun s => by
    have v : M ≤ (adjoin Ω (J '' GeometricFunctionField L)).restrictScalars F := e ▸ adjoin_le_iff.2 ((Set.image_mono (subset_adjoin k _)).trans (subset_adjoin Ω _))
    have := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) (adjoin Ω (J '' GeometricFunctionField L)) fun z => v z.2
    obtain ⟨u, hu⟩ := AbsoluteGenusZero.exists_algEquiv_extending (algebraMap k Ω) J hk (GeometricFunctionField L) _ rfl x.1 xa (ht.extendScalars Ω) (.ofRingEquiv (f := s.1.toRingEquiv) fun z => geometricGroup_apply_eq_of_mem_constantExtension L s z z.2)
    refine ⟨⟨.ofRingEquiv (f := u.toRingEquiv) fun z => u.commutes ⟨z, v z.2⟩, (hs_mem _).2 fun z o => ?_⟩, Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr _ z).trans (hu z).symm))⟩
    obtain ⟨y, rfl⟩ := (cs z).1 o
    exact u.commutes (algebraMap Ω _ y)
  have nu : ∀ P, ∀ u ∈ NuS M D P, r u ∈ NuS L C P := fun P u => restrict_mem_unramifiedKernel aj P ((rc.comp continuous_subtype_val).subtype_mk _) rs (fun u => hr u.1) fun V v o => (hD V v).2 (.inl o)
  have na' : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p} := by
    obtain ⟨a, rfl⟩ := rs a
    obtain ⟨b, rfl⟩ := rs b
    exact ⟨a, b, fun o => na (by simpa only [map_mul, map_inv] using nu _ _ o)⟩
  have pl : ∀ V : ValuationSubring Ω', V ≠ ⊤ → (∀ z, algebraMap Ω Ω' z ∈ V) → IsPlaceTrivialOnConstants F V := fun V n o => ⟨n, fun z q => let ⟨y, w⟩ := (cs z).1 q; w ▸ o y⟩
  obtain ⟨V₀, h₀⟩ := exists_valuationSubring_diagonal i h
  have p₀ : IsPlaceTrivialOnConstants F V₀ := pl _ (fun z => (V₀.mem_nonunits_iff_or.1 (h₀ x).2.2).elim (fun o => ht ((cs _).2 ⟨_, (sub_eq_zero.1 o).symm⟩)) fun o => o (z ▸ trivial)) fun z => (h₀ z).1
  have d₀ := (hD V₀ p₀).2 (.inr fun z _ => V₀.mem_nonunits_iff.1 (h₀ z).2.2)
  refine ⟨fg, fun n ⟨W, hW⟩ => ?_, na', u4_ne fg d' fD na' p₀ d₀, r, rs, fun u z => (hr _ z).symm, Subgroup.map_le_iff_le_comap.2 (nu P)⟩
  choose V v1 v2 using fun j => u4_up i h (W j) fun z => (hW j).1.2 _ (mem_algebraicClosure_iff.1 z.2)
  have pv : ∀ j, IsPlaceTrivialOnConstants F (V j) := fun j => pl _ (fun z => (hW j).1.1 (by rw [← v2, z]; rfl)) (v1 j)
  have cm : ∀ (A B : ValuationSubring Ω') (u : Ω' ≃ₐ[M] Ω'), A.comap (u : Ω' →+* Ω') = B → (A.comap J).comap (r0 u : Ω →+* Ω) = B.comap J := fun A B u o =>
    SetLike.ext fun z => o ▸ iff_of_eq (congrArg (· ∈ A) (hr u z))
  refine ⟨Fin.cons V₀ V, Fin.cases ⟨p₀, d₀, Fin.cases (fun _ _ _ => rfl) fun j u _ o => ((hW j).1.1 ?_).elim⟩ fun j =>
    ⟨pv j, (hD _ (pv j)).2 (.inl ((v2 j).symm ▸ ⟨(hW j).1.1, (hW j).2.1⟩)), Fin.cases (fun u _ o => ((hW j).1.1 ?_).elim) fun l u m o => ?_⟩⟩
  · rw [← v2, ← cm V₀ (V j) u o]
    exact top_unique fun z _ => (h₀ _).2.1
  · rw [← v2]
    refine top_unique fun z _ => ?_
    obtain ⟨z, rfl⟩ := (r0 u).surjective z
    exact (cm (V j) V₀ u o).ge (h₀ z).2.1
  · have := cm (V j) (V l) u o
    rw [v2, v2] at this
    exact congrArg _ ((hW j).2.2 l _ (r ⟨u, m⟩).2 this)
theorem u4_of (_gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (_sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (_cf : ProPGrothendieck.HyperbolicCurves.TrivialActionPreservesCusps) : ProPGrothendieck.HyperbolicCurves.U4 := u4_holds
end ProPGrothendieck.HyperbolicCurves
