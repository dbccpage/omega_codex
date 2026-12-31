import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.CuspFilling
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.FreeActionUnramified

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
theorem exists_ringHom_map_transcendental {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra K F] {t : Ω} {v : F} [Algebra.IsAlgebraic K⟮t⟯ Ω] [IsAlgClosed F]
    (n : Transcendental K t) (m : Transcendental K v) : ∃ J : Ω →+* F, J t = v := by
  let j := K⟮v⟯.val.comp ((RatFunc.algEquivOfTranscendental t n).symm.trans (RatFunc.algEquivOfTranscendental v m)).toAlgHom
  let _ := j.toRingHom.toAlgebra
  exact ⟨(IsAlgClosed.lift (R := K⟮t⟯) (S := Ω) (M := F)).toRingHom, ((IsAlgClosed.lift (R := K⟮t⟯) (S := Ω) (M := F)).commutes (AdjoinSimple.gen K t)).trans
    (show j _ = v by simp [j])⟩
theorem mem_range_of_isAlgebraic₂ {A B Ω F : Type} [Field A] [Field B] [Field Ω] [Field F] [Algebra A B] [IsAlgClosed Ω] (g : B →+* F) (J : Ω →+* F)
    (h : ∀ a, ∃ z, J z = g (algebraMap A B a)) {w : B} (o : IsAlgebraic A w) : ∃ z, J z = g w := by
  obtain ⟨f, e⟩ := SurfaceActionLimitTower.C.fin_hom (g.comp (algebraMap A B)) J h
  let _ := J.toAlgebra
  exact AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (o.ringHom_of_comp_eq f g f.injective (RingHom.ext e))
variable {Ω F : Type} [Field Ω] [CharZero Ω] {t : Ω}
theorem mem_subfield_of_mem_rat_adjoin (B : Subfield Ω) (h : t ∈ B) (z : ℚ⟮t⟯) : z.1 ∈ B :=
  (adjoin_simple_le_iff (K := B.toIntermediateField fun q => SubfieldClass.ratCast_mem B q)).2 h z.2
variable [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω]
theorem exists_embedding_congr_algebraMap (n : Transcendental ℚ t) {v : F} (m : Transcendental Ω v) (O : ValuationSubring F) (o : ∀ c, algebraMap Ω F c ∈ O)
    (r : ∀ z ∈ O, ∃ c, O.valuation (z - algebraMap Ω F c) < 1) (e : O.valuation (v - algebraMap Ω F t) < 1) :
    ∃ J : Ω →+* F, J t = v ∧ (∀ z, O.valuation (J z - algebraMap Ω F z) < 1) ∧ (∀ z, J z ∈ O) ∧ ∀ z, IsAlgebraic ℚ z → J z = algebraMap Ω F z := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  let N := fun w c => O.valuation (w - algebraMap Ω F c) < 1
  have n0 : ∀ c, N (algebraMap Ω F c) c := fun c => by simp [N]
  have n1 : ∀ {w c}, N w c → w ∈ O := fun {w c} a => by simpa using add_mem ((O.valuation_le_one_iff _).1 a.le) (o c)
  have n2 : ∀ {w c w' c'}, N w c → N w' c' → N (w - w') (c - c') := fun a b => by
    have := O.valuation.map_sub_lt a b
    rwa [sub_sub_sub_comm, ← map_sub] at this
  have n3 : ∀ {w c c'}, N w c → N w c' → c = c' := fun a b => by
    have := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (n2 a b)
    rw [sub_self, zero_sub, ← map_neg, map_eq_zero, ← map_inv₀, neg_eq_zero, sub_eq_zero] at this
    exact this.resolve_right (· (o _))
  have n4 : ∀ {w c w' c'}, N w c → N w' c' → N (w + w') (c + c') := fun a b => by simpa using n2 a (n2 (n0 0) b)
  have n5 : ∀ {w c w' c'}, N w c → N w' c' → N (w * w') (c * c') := fun {w c w' c'} a b => by
    have := O.valuation.map_add_lt ((map_mul ..).trans_lt (mul_lt_one_of_lt_of_le a ((O.valuation_le_one_iff _).2 (n1 b))))
      ((map_mul ..).trans_lt (mul_lt_one_of_lt_of_le b ((O.valuation_le_one_iff _).2 (o c))))
    convert this using 2
    rw [map_mul]; ring
  have m' : Transcendental ℚ v := m.restrictScalars (algebraMap ℚ Ω).injective
  obtain ⟨J, jt⟩ := exists_ringHom_map_transcendental n m'
  let B : Subfield Ω :=
    { carrier := {z | N (J z) z}
      mul_mem' := fun a b => by simpa using n5 a b
      one_mem' := by simpa using n0 1
      add_mem' := fun a b => by simpa using n4 a b
      zero_mem' := by simpa using n0 0
      neg_mem' := fun a => by simpa using n2 (n0 0) a
      inv_mem' := fun z a => by
        obtain rfl | z0 := eq_or_ne z 0
        · simpa using a
        have i : J z⁻¹ ∈ O := by_contra fun b => z0 (n3 a (by simpa [N] using (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ O (J z)).2 (.inr (by simpa using b))))
        obtain ⟨c, b⟩ := r _ i
        have := n5 a b
        rw [← map_mul, mul_inv_cancel₀ z0, map_one] at this
        exact (eq_inv_of_mul_eq_one_right (n3 this (by simpa using n0 1))) ▸ b }
  have b := mem_subfield_of_mem_rat_adjoin B (show N (J t) t from jt ▸ e)
  have i : ∀ z, J z ∈ O := fun z => (valuationSubring_eq_top_of_isAlgebraic (A := ℚ⟮t⟯) (O.comap J) fun a => n1 (b a)).ge trivial
  choose ρ q using fun z => r _ (i z)
  let σ : Ω →ₐ[ℚ⟮t⟯] Ω :=
    { toFun := ρ
      map_one' := n3 (q 1) B.one_mem
      map_mul' := fun a b => n3 (q _) (map_mul J a b ▸ n5 (q a) (q b))
      map_zero' := n3 (q 0) B.zero_mem
      map_add' := fun a b => n3 (q _) (map_add J a b ▸ n4 (q a) (q b))
      commutes' := fun a => n3 (q _) (b a) }
  let τ := AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)
  have l : ∀ z, N (J (τ.symm z)) z := fun z => by
    have := q (τ.symm z)
    rwa [show ρ (τ.symm z) = z from τ.apply_symm_apply z] at this
  refine ⟨J.comp τ.symm.toRingEquiv.toRingHom, (congrArg J (τ.symm.commutes (AdjoinSimple.gen ℚ t))).trans jt, l, fun z => i _, fun z a => ?_⟩
  obtain ⟨c, d⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (k := Ω) (a.ringHom_of_comp_eq (algebraMap ℚ Ω) (J.comp τ.symm.toRingEquiv.toRingHom) (algebraMap ℚ Ω).injective (Subsingleton.elim _ _))
  rw [← d, n3 (n0 c) (d ▸ l z)]
theorem restriction_surjective_on_stabilizers {K Ω M : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra Ω F] {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω]
    (sub : ∀ B : Subfield Ω, t ∈ B → ∀ z : K⟮t⟯, z.1 ∈ B) [Field M] [Algebra Ω M] [Algebra M F] [IsScalarTower Ω M F] [Algebra.IsAlgebraic M F] {u : M} (a : Ω⟮u⟯ = ⊤) (m : Transcendental Ω (algebraMap M F u))
    (J : Ω →+* F) (jt : J t = algebraMap M F u) (ja : ∀ z, IsAlgebraic K z → J z = algebraMap Ω F z) :
    ∃ r : (F ≃ₐ[M] F) →* Ge K⟮t⟯, Continuous r ∧ Function.Surjective r ∧ (∀ γ z, J ((r γ).1 z) = γ (J z)) ∧ ∀ O : ValuationSubring F, (∀ c, algebraMap Ω F c ∈ O) → O.comap J ≠ ⊤ →
      ∀ s : Ge K⟮t⟯, (∀ z, J z ∈ O ↔ J (s.1 z) ∈ O) → ∃ γ, r γ = s ∧ ∀ z, z ∈ O ↔ γ z ∈ O := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let k := algebraicClosure K Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hJ : ∀ c, J (algebraMap k Ω c) = algebraMap Ω F (algebraMap k Ω c) := fun c => ja _ (mem_algebraicClosure_iff.1 c.2)
  have ha : Algebra.IsAlgebraic k⟮t⟯ Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := K⟮t⟯) _ (sub k⟮t⟯.toSubfield (mem_adjoin_simple_self k t))
  have cv : ∀ C : IntermediateField Ω F, J t ∈ C → ∀ z, algebraMap M F z ∈ C := fun C h z =>
    (adjoin_simple_le_iff (K := C.comap (IsScalarTower.toAlgHom Ω M F))).2 (show algebraMap M F u ∈ C from jt ▸ h) (a.ge trivial)
  have fc : ∀ (γ : F ≃ₐ[M] F) c, γ (algebraMap Ω F c) = algebraMap Ω F c := fun γ c => by rw [IsScalarTower.algebraMap_apply Ω M F, γ.commutes]
  obtain ⟨j, e⟩ := SurfaceActionLimitTower.C.fin_hom (J.comp (algebraMap K⟮t⟯ Ω)) (algebraMap M F) (sub ((algebraMap M F).fieldRange.comap J) ⟨u, jt.symm⟩)
  obtain ⟨r0, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom j J fun c => (e c).symm
  let r : (F ≃ₐ[M] F) →* Ge K⟮t⟯ := r0.codRestrict _ fun γ => (mem_Ge_iff_fixes_algebraic _ _).2 fun x h => J.injective (by rw [hr, ja x h, fc])
  have rs : Function.Surjective r := fun s => by
    have c := cv (adjoin Ω (J '' CurvesBelowTowersStatements.GeometricFunctionField K⟮t⟯)) (subset_adjoin _ _ ⟨t, subset_adjoin _ _ (mem_adjoin_simple_self K t), rfl⟩)
    have := isAlgebraic_intermediateField_of_algebraMap_mem _ c
    obtain ⟨g, h⟩ := AbsoluteGenusZero.exists_algEquiv_extending _ J hJ (CurvesBelowTowersStatements.GeometricFunctionField K⟮t⟯) _ rfl t ha (jt ▸ m) ((geometricGroupEquiv K⟮t⟯).symm s)
    exact ⟨{ g.toRingEquiv with commutes' := fun z => g.commutes ⟨_, c z⟩ }, Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr _ z).trans (h z).symm))⟩
  refine ⟨r, hc.subtype_mk _, rs, hr, fun O o1 o2 s h => ?_⟩
  obtain ⟨γ, rfl⟩ := rs s
  obtain ⟨J', cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental _ J hJ _ rfl t ha (jt ▸ m)
  have c := cv (adjoin Ω (Set.range J)) (subset_adjoin _ _ ⟨t, rfl⟩)
  have := isAlgebraic_intermediateField_of_algebraMap_mem _ c
  have := isGalois_of_isAlgClosed_of_charZero (adjoin Ω (Set.range J))
  have q := constantExtension_existsUnique_place k Ω _ _ _ J' cx (rational_residue_of_isAlgebraic k _ _ ha) ⟨O.comap J, fun c => show J _ ∈ O from hJ c ▸ o1 _, o2⟩
  have w : ∀ A : ValuationSubring F, (∀ c, algebraMap Ω F c ∈ A) → (∀ z, J z ∈ O ↔ J z ∈ A) → A.comap (algebraMap (adjoin Ω (Set.range J)) F) = q.choose.1 := fun A a b =>
    congrArg Subtype.val (q.choose_spec.2 ⟨A.comap (algebraMap _ F), a, fun e => o2 (top_unique fun z _ => (b z).2 (ej z ▸ (e.ge trivial : J' z ∈ _)))⟩
      (ValuationSubring.ext _ _ fun z => (iff_of_eq (congrArg (· ∈ A) (ej z))).trans (b z).symm))
  obtain ⟨g, l⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ O (O.comap (γ : F →+* F)) ((w O o1 fun _ => .rfl).trans (w (O.comap (γ : F →+* F)) (fun c => show γ _ ∈ O from (fc γ c).symm ▸ o1 c) fun z => (h z).trans (iff_of_eq (congrArg (· ∈ O) (hr γ z)))).symm)
  let g' : F ≃ₐ[M] F := { g.toRingEquiv with commutes' := fun z => g.commutes ⟨_, c z⟩ }
  refine ⟨γ * g', Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr _ z).trans (.trans ?_ (hr γ z).symm))), fun z => (l z).symm⟩
  exact congrArg γ (g.commutes ⟨_, subset_adjoin _ _ ⟨z, rfl⟩⟩)
end ProPGrothendieck.FourPuncturedLine.G
