import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Section
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] {T : BranchedGaloisCover k Q} {σ σ' : k → k} {τ τ' : RingAut T.KK} {κ κ' : MulAut Q} {B : Finset T.KK}
theorem lift_over_comp_mul (h : T.LiesOverWithActionFixing σ τ κ B) (h' : T.LiesOverWithActionFixing σ' τ' κ' B) : T.LiesOverWithActionFixing (σ ∘ σ') (τ * τ') (κ * κ') B :=
  ⟨fun c => (congrArg τ (h'.1 c)).trans (h.1 _), fun d z => (congrArg τ (h'.2.1 d z)).trans (h.2.1 _ _), fun z m => (congrArg τ (h'.2.2 z m)).trans (h.2.2 z m)⟩
theorem lift_over_id_conj (q : Q) (m : ∀ z ∈ B, z ∈ fx k T.af ⊤) : T.LiesOverWithActionFixing id (T.af q) (MulAut.conj q) B :=
  ⟨T.lin.1 q, fun d z => by rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]; simp, fun z h => (tower_mem_fixedField_top_iff T z).1 (m z h) q⟩
theorem exists_eq_mul_conj_of_eqOn_generators [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {S : Set T.KK} (g : fx k T.af ⊤ = adjoin k S) (h : T.LiesOverWithActionFixing σ τ κ ∅) (h' : T.LiesOverWithActionFixing σ τ' κ' ∅)
    (e : ∀ z ∈ S, τ z = τ' z) : ∃ q, κ' = κ * MulAut.conj q := by
  obtain ⟨q, -, hq⟩ := ((ga_holds₂ k Q T).2.1 ⊤ isOpen_univ).2.2 (τ⁻¹ * τ') fun z m => by
    obtain ⟨c, hc⟩ := exists_finset_fixing_of_mem_adjoin S (g ▸ m)
    exact hc (τ⁻¹ * τ').toRingHom (fun a _ => τ.symm_apply_eq.2 ((h'.1 a).trans (h.1 a).symm)) fun z m => τ.symm_apply_eq.2 (e z m).symm
  obtain rfl := inv_mul_eq_iff_eq_mul.1 hq
  refine ⟨q, MulEquiv.ext fun d => T.inj (RingEquiv.ext fun z => ?_)⟩
  obtain ⟨z, rfl⟩ := (τ * T.af q).surjective z
  exact (h'.2.1 d z).symm.trans ((lift_over_comp_mul h (lift_over_id_conj q (by simp))).2.1 d z)
end
theorem map_mem_integralElements_of_mem_range {K L N Ω : Type} [Field K] [Field L] [Field N] [Field Ω] [Algebra K N] [Algebra L Ω] {d d' : ℕ} {t : Fin d → N} {t' : Fin d' → Ω} (f : N →+* Ω)
    (c : ∀ a, ∃ b, f (algebraMap K N a) = algebraMap L Ω b) (e : ∀ i, f (t i) ∈ Set.range t') {y : N} (h : y ∈ CoordinateIntegralClosure K t) : f y ∈ CoordinateIntegralClosure L t' := by
  have m : ∀ z ∈ Algebra.adjoin K (Set.range t), f z ∈ Algebra.adjoin L (Set.range t') := fun z m => by
    induction m using Algebra.adjoin_induction with
    | mem y h => obtain ⟨i, rfl⟩ := h; exact Algebra.subset_adjoin (e i)
    | algebraMap a => obtain ⟨b, e⟩ := c a; rw [e]; exact Subalgebra.algebraMap_mem _ b
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  exact IsIntegral.map_of_comp_eq ((f.comp (Algebra.adjoin K (Set.range t)).val.toRingHom).codRestrict (Algebra.adjoin L (Set.range t')) fun z => m z z.2) f rfl h
theorem exists_algEquiv_restrict_of_fixes_base₄ {K k L : Type} [Field K] [Field k] [Field L] [Algebra K k] [IsAlgClosed k] [Algebra.IsAlgebraic K k] (ι : k →+* L) (σ : L ≃+* L)
    (h : ∀ c, σ (ι (algebraMap K k c)) = ι (algebraMap K k c)) : ∃ σ₀ : k ≃ₐ[K] k, ∀ a, ι (σ₀ a) = σ (ι a) := by
  let _ := ι.toAlgebra
  let _ := (ι.comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K k := ⟨inferInstance, inferInstance⟩
  exact ⟨AlgEquiv.restrictNormal ({ σ with commutes' := h } : L ≃ₐ[K] L) k, AlgEquiv.restrictNormal_commutes _ k⟩
theorem RG_of_MD : CurveModelExists → BranchedCoverRigidity := by
  classical
  rintro md p _ Y E _ _ _ _ _ _ j κ W - - - ι Z V _ i y T B U J ⟨b1, b2, b3, b4⟩ ⟨-, f2, c, hc⟩ ex em ⟨O, π, T', u, R, r, rs, ry, rc, fl, rb, um, gs, uq, rr, rk, ra⟩
  have : CharZero U.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have kd := (uq R gs).2 rfl
  have gl := glu_holds₂ _ _ Y.Q ι T T U U J J ex ex
  have lf : ∀ b : T.KK, ∃ w, b ∈ B → w ∈ R ∧ r w = J b ∧ w ∈ fx V.Ω T'.af ⊤ := fun b => by
    by_cases m : b ∈ B
    · obtain ⟨z, z1, z2⟩ := rr.sur (J b)
      obtain ⟨w, w1, w2, w3⟩ := exists_fixed_lift_of_fixed_residue T'.lin.2 rr ⊤ z fun d _ => ⟨(kd d z).2 z1, by rw [ra d z z1, z2, ← ex.eqv, (tower_mem_fixedField_top_iff T b).1 (f2 ▸ subset_adjoin _ _ m) d]⟩
      exact ⟨w, fun _ => ⟨w1, w2.trans z2, (tower_mem_fixedField_top_iff T' w).2 fun d => w3 d trivial⟩⟩
    · exact ⟨0, fun h => absurd h m⟩
  choose l hl using lf
  obtain ⟨B0, g0, -⟩ := liftsDifferByInner_holds p V.Ω Y.Q (tp Y.a) (tp Y.b) T'
  have mB : ∀ z ∈ insert u (B0 ∪ B.image l), z ∈ fx V.Ω T'.af ⊤ := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | m | ⟨b, m, rfl⟩)
    exacts [um, g0 ▸ subset_adjoin _ _ m, (hl b m).2.2]
  obtain ⟨C1, h1⟩ := rb _ mB
  obtain ⟨C2, h2⟩ := md p Y V.Ω T' fl em _ mB
  obtain ⟨c', h3⟩ := rc (C1 ∪ C2 ∪ (Finset.univ.image V.t ∪ V.S))
  refine ⟨T', _, C1 ∪ C2 ∪ (Finset.univ.image V.t ∪ V.S) ∪ (c' ∪ c.image ι).image (algebraMap _ _), fl, le_antisymm (adjoin_le_iff.2 mB) (g0 ▸ adjoin.mono _ _ _ fun z m => by simp [Finset.mem_coe.1 m]), ?_⟩
  rintro s e ⟨σ, hσ⟩ hs he
  have fc : ∀ a ∈ c' ∪ c.image ι, σ a = a := fun a m => (algebraMap (Qb p) V.Ω).injective ((hσ a).symm.trans (hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))))
  obtain ⟨s', s1, s2, s3⟩ := h3 σ fun a m => fc a (Finset.mem_union_left _ m)
  have d1 : ∀ z ∈ C1 ∪ C2 ∪ (Finset.univ.image V.t ∪ V.S), (s * s'⁻¹) z = z := fun z m => (congrArg s (s'.symm_apply_eq.2 (s2 z m).symm)).trans (hs z (Finset.mem_union_left _ m))
  have d0 : ∀ z, (s * s'⁻¹) (algebraMap V.F V.Ω z) = algebraMap V.F V.Ω z := fun z => by
    refine (Subfield.closure_le (t := (s * s'⁻¹).toRingHom.eqLocusField (RingHom.id _))).2 ?_ (V.gen.le ⟨z, rfl⟩)
    rintro _ ((⟨n, rfl⟩ | m) | ⟨a, rfl⟩)
    · exact d1 _ (by simp)
    · exact d1 _ (by simp [Finset.mem_coe.1 m])
    · exact (congrArg s (s'.symm_apply_eq.2 (by rw [s1, σ.apply_symm_apply]))).trans ((hσ _).trans (congrArg _ (σ.apply_symm_apply _)))
  obtain ⟨e', he'⟩ := V.con.2.1 { (s * s'⁻¹ : RingAut V.Ω) with commutes' := d0 }
  have d2 : ∀ z, V.π e' z = s (s'.symm z) := fun z => by rw [he']; rfl
  obtain ⟨τ1, o1⟩ := h1 e' fun z m => (d2 z).trans (d1 z (by simp [m]))
  obtain ⟨a, a1, a2⟩ := b4 e'
  have e2 : ∀ z, s' (i z) = i (W.Φ (a⁻¹ * e) z) := fun z => (V.π e').injective (by rw [d2, s'.symm_apply_apply, he, a1, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left])
  obtain ⟨σ₀, hσ₀⟩ := exists_algEquiv_restrict_of_fixes_base₄ (K := W.K) ι σ fun x => (algebraMap (Qb p) V.Ω).injective (by rw [← hσ, ← b1, he, AlgEquiv.commutes])
  obtain ⟨e3, τ3, x3, o3⟩ := hc σ₀ fun x m => ι.injective ((hσ₀ x).trans (fc _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))))
  have pc : ∀ x, algebraMap (Qb p) V.Ω x ∈ O ∧ π (algebraMap (Qb p) V.Ω x) = x := fun x => ⟨(ry (algebraMap _ _ x)).1, (ry (algebraMap _ _ x)).2.trans (y.commutes x)⟩
  have ps : ∀ z ∈ O, π (s' z) = σ (π z) := fun z m => by
    have := (valuation_map_lt_one_iff_of_mem_iff₂ (e := s'.toRingHom) s3 _).2 ((residue_eq_iff_valuation_sub_lt_one₃ rs m (pc (π z)).1).1 (pc _).2.symm)
    rw [map_sub] at this
    exact ((residue_eq_iff_valuation_sub_lt_one₃ rs ((s3 z).2 m) ((s3 _).2 (pc _).1)).2 this).trans (by rw [s1, (pc _).2])
  have iA : ∀ z : CoordinateIntegralClosure W.K W.t, i z ∈ CoordinateIntegralClosure (Qb p) V.t := fun z => map_mem_integralElements_of_mem_range i (fun a => ⟨_, b1 a⟩) (fun n => b2.ge ⟨_, ⟨n, rfl⟩, rfl⟩) z.2
  obtain ⟨q0, hq0⟩ := W.un (RingHom.ker W.x) (RingHom.ker_ne_top _) (e3⁻¹ * (a⁻¹ * e)) fun z z' h => by
    have m : W.Φ e3 z' ∈ CoordinateIntegralClosure W.K W.t := map_mem_integralElements_of_mem_range (W.Φ e3 : W.N →+* W.N) (fun a => ⟨a, (W.Φ e3).commutes a⟩) (fun n => ⟨n, ((W.fix _).2 (subset_adjoin _ _ (.inl ⟨n, rfl⟩)) e3).symm⟩) z'.2
    have k := ps _ (ry ⟨_, iA z⟩).1
    rw [(ry ⟨_, iA z⟩).2, b3 z _ rfl, ← hσ₀, e2, show W.Φ (a⁻¹ * e) z = W.Φ e3 z' by rw [h, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left],
      (ry ⟨_, iA ⟨_, m⟩⟩).2.trans (b3 ⟨_, m⟩ _ rfl), x3 z' _ rfl] at k
    rw [RingHom.mem_ker, map_sub, σ₀.injective (ι.injective k), sub_self]
  obtain ⟨τ4, o4, j4⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ _ _ Y.Q) ex σ₀.toRingEquiv σ hσ₀ o3
  obtain ⟨τ2, μ, o2⟩ := h2 s' fun z m => s2 z (by simp [m])
  have k2 : PreservesValuationSubring₃ τ2 R := by
    have m : ∀ z, z ∈ R.comap τ2.toRingHom ↔ τ2 z ∈ R := fun _ => Iff.rfl
    have := (uq (R.comap τ2.toRingHom) ⟨fun x => by rw [m, o2.1, gs.1, s3], fun x hx => by
      rw [← valuation_map_eq_one_iff (e := τ2.toRingHom) (V := R) fun _ => Iff.rfl, map_sub]
      exact (congrArg R.valuation (congrArg₂ _ (o2.2.2 u (by simp)) (o2.1 x))).trans (gs.2 _ ((s3 x).2 hx))⟩).1 fun d z => by rw [m, m, o2.2.1, kd]
    exact fun z => by rw [← m, this]
  obtain ⟨τ0, t0⟩ := exists_residue_ringAut_of_preserves rr τ2 k2
  obtain ⟨q, hq⟩ := exists_eq_mul_conj_of_eqOn_generators (S := J '' B) (τ := τ0) (κ := μ) (by
      rw [gl.2.2.2.1 ⊤ isOpen_univ, ← f2]
      refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.image_mono (subset_adjoin _ _)))
      rintro _ ⟨z, m, rfl⟩
      exact (adjoin_le_iff (T := ((adjoin (Qb p) (J '' B)).toSubfield.comap J).toIntermediateField fun x => by
        show J _ ∈ adjoin (Qb p) (J '' B)
        rw [ex.cst]; exact IntermediateField.algebraMap_mem _ _)).2 (fun b h => subset_adjoin _ _ ⟨b, h, rfl⟩) m)
    ⟨fun x => by
      have := t0 _ ((gs.1 _).2 (pc x).1)
      rwa [o2.1, s1, rk _ (pc _).1, rk _ (pc _).1, (pc _).2, (pc _).2] at this, fun d w => by
      obtain ⟨z, m, rfl⟩ := rr.sur w
      rw [← ra d z m, t0 _ ((kd d z).2 m), t0 _ m, o2.2.1, ra _ _ ((k2 z).2 m)], by simp⟩ o4 (by
    rintro _ ⟨b, m, rfl⟩
    rw [j4, o3.2.2 b m, ← (hl b m).2.1, t0 _ (hl b m).1, o2.2.2 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))])
  have := lift_over_comp_mul o1 (lift_over_comp_mul (lift_over_comp_mul o2 (lift_over_id_conj q mB)) (lift_over_id_conj q0 mB))
  rw [← hq, ← hq0, a2, ← map_mul, ← map_mul, mul_inv_cancel_left, mul_inv_cancel_left] at this
  exact ⟨_, by convert this using 1; funext z; simp [d2]⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
