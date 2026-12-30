import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.CurveOverClosedSubgroup

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
theorem mc_normal (F k : Type) [Field F] [Field k] [Algebra F k] [Normal F k] : Normal F⟮(RatFunc.X : RatFunc k)⟯ (RatFunc k) := by
  let L := F⟮(RatFunc.X : RatFunc k)⟯
  have h : ∀ x ∈ Set.range (algebraMap k (RatFunc k)), IsIntegral L x ∧ ((minpoly L x).map (algebraMap L (RatFunc k))).Splits := by
    rintro _ ⟨c, rfl⟩
    have hc := (Normal.isIntegral (F := F) inferInstance c).algebraMap (B := RatFunc k)
    refine ⟨hc.tower_top, hc.minpoly_splits_tower_top ?_⟩
    rw [minpoly.algebraMap_eq (algebraMap k _).injective, IsScalarTower.algebraMap_eq F k (RatFunc k), ← Polynomial.map_map]
    exact (Normal.splits inferInstance c).map _
  have t := mc_gen (IntermediateField.adjoin L (Set.range (algebraMap k (RatFunc k)))).toSubfield
    (IntermediateField.algebraMap_mem _ (⟨_, IntermediateField.mem_adjoin_simple_self F _⟩ : L)) fun c => IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
  refine normal_iff.2 fun z => ⟨?_, IntermediateField.splits_of_mem_adjoin _ _ h (t z)⟩
  have := IntermediateField.isAlgebraic_adjoin fun x hx => (h x hx).1
  exact IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (⟨z, t z⟩ : IntermediateField.adjoin L _))
theorem exists_punctured_line_places_fixed (p : ℕ) [Fact p.Prime] (F k : Type) [Field F] [Field k] [Algebra F k] [Normal F k] [CharZero k] [IsAlgClosed k] :
    ∃ (C : FunctionFieldGaloisData) (r : C.G →* (k ≃ₐ[F] k)) (b : ℕ → Place C.k C.M), Continuous r ∧ Function.Surjective r ∧
    (∀ γ, r γ = 1 ↔ ∃ δ : C.H, δ.restrictScalars C.L = γ) ∧ (∀ γ, cy p F k (r γ) = cy p C.L C.Ω γ) ∧ gen C.k C.M = 0 ∧
    Function.Injective b ∧ ∀ γ i, carriesPlace₅ γ (b i) (b i) := by
  let M := RatFunc k
  let L := F⟮(RatFunc.X : M)⟯
  let Ω := AlgebraicClosure M
  have := mc_normal F k
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.trans L M Ω
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := {}
  let u := (algebraMap M Ω).comp (algebraMap k M)
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_restriction₂ (L := F) (L' := L) u fun c => ⟨algebraMap F L c, congrArg (algebraMap M Ω) (IsScalarTower.algebraMap_apply F k M c)⟩
  let C : FunctionFieldGaloisData := { k := k, M := M, Ω := Ω, L := L, kp := fun γ c => ⟨_, (hr γ c).symm⟩ }
  have hX : ∀ γ : Ω ≃ₐ[L] Ω, γ (algebraMap M Ω RatFunc.X) = algebraMap M Ω RatFunc.X := fun γ =>
    γ.commutes (⟨_, IntermediateField.mem_adjoin_simple_self F _⟩ : L)
  choose b hb using fun i : ℕ => in_exists_zero (k := k) i
  refine ⟨C, r, b, rc, fun σ => ?_, fun γ => ⟨fun h => ?_, ?_⟩, fun γ => mc_chi u γ _ (hr γ), genus_ratFunc_eq_zero, fun i j e => ?_, fun γ i => ?_⟩
  · let s : M ≃+* M := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
    have s1 : ∀ q, s (algebraMap _ M q) = algebraMap _ M (Polynomial.mapEquiv σ.toRingEquiv q) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
    have s2 : ∀ c, s (algebraMap k M c) = algebraMap k M (σ c) := fun c => by
      rw [IsScalarTower.algebraMap_apply k (Polynomial k) M, s1, IsScalarTower.algebraMap_apply k (Polynomial k) M]
      exact congrArg _ (Polynomial.map_C _)
    let t : M ≃ₐ[L] M := AlgEquiv.ofRingEquiv (f := s) fun y => by
      refine (Subfield.closure_le.2 ?_ : Subfield.closure _ ≤ RingHom.eqLocusField s.toRingHom (RingHom.id M)) y.2
      rintro _ (⟨c, rfl⟩ | rfl)
      · show s _ = algebraMap F M c
        rw [IsScalarTower.algebraMap_apply F k M, s2, σ.commutes]
      · exact (s1 Polynomial.X).trans (congrArg _ (Polynomial.map_X _))
    exact ⟨t.liftNormal Ω, AlgEquiv.ext fun c => u.injective ((hr _ c).trans ((t.liftNormal_commutes Ω _).trans (congrArg _ (s2 c))))⟩
  · exact ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) (mc_gen (RingHom.eqLocusField (γ.toRingEquiv.toRingHom.comp (algebraMap M Ω)) (algebraMap M Ω)) (hX γ)
      fun c => (hr γ c).symm.trans (by rw [h]; rfl)), AlgEquiv.ext fun _ => rfl⟩
  · rintro ⟨δ, rfl⟩
    exact AlgEquiv.ext fun c => u.injective ((hr _ c).trans (δ.commutes _))
  · have h := ord_add_ge (b j) (n := 1) (.inr (hb j)) (g := -(RatFunc.X - algebraMap k M i)) (.inr (by rw [ord_neg, ← e]; exact hb i))
    rw [show RatFunc.X - algebraMap k M j + -(RatFunc.X - algebraMap k M i) = algebraMap k M (i - j) by rw [map_sub]; ring, ord_const, map_eq_zero, sub_eq_zero] at h
    exact Nat.cast_injective (h.resolve_right (by decide))
  · obtain ⟨W, hW⟩ := exists_carriesPlace₂ (C := C) γ (b i)
    by_cases e : W = b i
    · exact e ▸ hW
    have h := hW (RatFunc.X - algebraMap k M i)⁻¹ (RatFunc.X - algebraMap k M i)⁻¹ (by
      show γ (algebraMap M Ω _) = algebraMap M Ω _
      rw [map_natCast, map_inv₀, map_sub, map_natCast, map_inv₀, map_sub, map_natCast, hX])
    have h1 := (in_zero (hb i)).2 W e
    have h2 := hb i
    have h3 := (mem_iff_ord (b i) _).1 (h.2 ((mem_iff_ord (k := k) (F := M) W _).2 (by rw [ord_inv]; exact neg_nonneg.2 h1)))
    rw [ord_inv] at h3
    exact absurd (neg_nonneg.1 h3) (not_le.2 h2)
theorem mc_big (p : ℕ) [Fact p.Prime] (n : ℕ) : ∃ (F E : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
    (M : Mx (cy p ℚ (AlgebraicClosure ℚ)) 0 (n + 3) F E), (∀ J : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), IsClosed J.carrier → IsImageOfCurveGroupOver M J) ∧
    ∀ e i, ∃ q, e * M.j (M.S.c i (ofAdd 1)) * e⁻¹ = M.j (q * M.S.c i (ofAdd (cy p ℚ _ (M.π e) : ℤ_[p])) * q⁻¹) := by
  classical
  have : IsGalois ℚ (AlgebraicClosure ℚ) := @IsAlgClosure.isGalois ℚ _ _ _ (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instIsAlgClosure ℚ) _
  obtain ⟨C, r, b0, rc, rs, rk, hχ, hg, bi, bt⟩ := exists_punctured_line_places_fixed p ℚ (AlgebraicClosure ℚ)
  have : Pf (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := {}
  let b : Fin (n + 3) → Place C.k C.M := fun a => b0 a
  replace bi : Function.Injective b := bi.comp Fin.val_injective
  let S := Finset.univ.image b
  have mS : ∀ V, V ∈ S ↔ ∃ a, b a = V := fun V => by simp [S]
  obtain ⟨⟨ε, hε⟩, ⟨P, _, _, _, _, _, _, π, hπ⟩, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S
  have : Pf P := {}
  have : ∀ a, ∃ ν, AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (b a) ν := fun a => by
    obtain ⟨O, h⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε (b a) hε).1
    obtain ⟨ν, hν⟩ := (gx P π hπ).2 ε hε _ O h
    exact ⟨ν, O, hν⟩
  choose ν n1 using this
  obtain ⟨g, T, t1, t2, -⟩ := exists_system_cusps_isConj_and_eq (x := fun a => π (ν a)) hε hπ ⟨bi, mS, fun a => ⟨_, n1 a, .refl _⟩⟩ 0
  obtain rfl : g = 0 := by omega
  obtain ⟨E, _, _, _, N, i, rfl, is, m1, m2, di⟩ := exists_markedExtension_puncturedCurve (.inl rfl) _ r rc rs rk hχ hg S b ε π T hε hπ ⟨bi, mS, fun a => ⟨_, n1 a, t2 a⟩⟩
    fun γ V V' h hV => by
      obtain ⟨a, rfl⟩ := (mS _).1 hV
      exact puncturedCurve_Tr_unique (bt γ a) h ▸ hV
  replace m2 : ∀ δ, i (geometricGaloisInclusion₃ C δ) = N.j (π δ) := m2
  refine ⟨P, E, _, _, ‹_›, _, _, ‹_›, N, mc_sub N C i di is, is.forall.2 fun γ a => ?_⟩
  obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
  obtain ⟨q, hq⟩ := isConj_iff.1 (t2 a)
  obtain ⟨δ, rfl⟩ := hπ.2.1 q
  obtain ⟨w, hw⟩ := isConj_iff.1 (isConj_cyclotomic_map_conj_inertia_generator N.S.pro hπ.1 hε (n1 a) (n1 a) (bt γ a) (hc _) _ (t2 a))
  refine ⟨π (c δ) * w, ?_⟩
  rw [m1, hχ, ← hq, ← map_inv π, ← map_mul π, ← map_mul π, ← m2, ← map_inv, ← map_mul, ← map_mul, ← hc, m2, map_mul c, map_mul c, map_inv c,
    map_mul π, map_mul π, map_inv π, ← hw]
  congr 1
  group
theorem MC_of : PlaceValuationRingLemma → HyperbolicSurfaceCuspLemma → ExistsCurveExtension := fun _ _ p _ n =>
  let ⟨F, E, a, b, c, d, e, f, M, h, _⟩ := mc_big p n
  ⟨F, E, a, b, c, d, e, f, M, h⟩
theorem MC_holds : ExistsCurveExtension := fun p _ n =>
  let ⟨F, E, a, b, c, d, e, f, M, h, _⟩ := mc_big p n
  ⟨F, E, a, b, c, d, e, f, M, h⟩
end ProPGrothendieck.CuspidalExtension
