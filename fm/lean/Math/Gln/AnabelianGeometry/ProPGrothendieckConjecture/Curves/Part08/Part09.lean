import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Projection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField Module Polynomial
open ProPGrothendieck.AbsoluteGenusZero.N (CarriesFunctionTo PadicH1OfSubfield exists_finset_algEquiv_inverting trdeg_eq_of_isAlgebraic_intermediate)
open ProPGrothendieck.AbsoluteGenusZero (ringAut_eq_of_mem_adjoin homsConstantFieldExtension_of map_mem_maxProPUnramifiedKernel algEquiv_mem_geometricGroup_of_isAlgClosed h1_mem completeCurveMapsFreeValues_holds)
open AbsoluteGrothendieck.L0 (Qb)
theorem v0_lift {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed F] {u : F} (tr : Transcendental K u) [Algebra.IsAlgebraic K⟮u⟯ F] (σ : RingAut K) :
    ∃ A : RingAut F, A u = u ∧ ∀ c, A (algebraMap _ F c) = algebraMap _ F (σ c) := by
  have : IsAlgClosure K⟮u⟯ F := ⟨inferInstance, inferInstance⟩
  let e := (RatFunc.algEquivOfTranscendental u tr).toRingEquiv
  let t : RatFunc K ≃+* RatFunc K := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)
  let A : RingAut F := IsAlgClosure.equivOfEquiv F F (e.symm.trans (t.trans e))
  have q : ∀ P : K[X], algebraMap _ F (e (algebraMap _ _ P)) = aeval u P := fun P => by
    rw [show e _ = _ from RatFunc.algEquivOfTranscendental_algebraMap u tr P, ← aeval_algebraMap_apply]; rfl
  have a : ∀ P : K[X], A (aeval u P) = aeval u (P.map σ.toRingHom) := fun P => by
    rw [← q, ← q, IsAlgClosure.equivOfEquiv_algebraMap, RingEquiv.trans_apply, e.symm_apply_apply, RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  exact ⟨A, by simpa using a X, fun c => by simpa using a (C c)⟩
theorem v0_near {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [IsAlgClosed F] (t : Algebra.trdeg K F = 1) (J : Finset F) :
    ∃ S : Finset K, ∀ σ : RingAut K, (∀ c ∈ S, σ c = c) → ∃ A : RingAut F, (∀ c, A (algebraMap _ F c) = algebraMap _ F (σ c)) ∧ ∀ z ∈ J, A z = z := by
  classical
  obtain ⟨u, tr⟩ : ∃ u : F, Transcendental K u := (trdeg_ne_zero_iff.1 (t ▸ one_ne_zero)).1
  have al := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => u)).2 tr |>.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [t])).isAlgebraic_field
  rw [Set.range_const] at al
  have : CharZero K⟮u⟯ := (algebraMap K _).charZero_iff (algebraMap K K⟮u⟯).injective |>.1 inferInstance
  obtain ⟨J', o⟩ := exists_finset_algEquiv_inverting (C := K⟮u⟯) J
  have k : ∀ z ∈ K⟮u⟯, ∃ S : Finset K, ∀ A : RingAut F, A u = u → (∀ c ∈ S, A (algebraMap _ F c) = algebraMap _ F c) → A z = z := fun z m => by
    induction m using adjoin_induction with
    | mem x m => exact ⟨∅, fun A a _ => m ▸ a⟩
    | algebraMap c => exact ⟨{c}, fun A _ a => a c (Finset.mem_singleton_self c)⟩
    | add _ _ _ _ a b =>
      obtain ⟨S, a⟩ := a
      obtain ⟨T, b⟩ := b
      exact ⟨S ∪ T, fun A e f => by rw [map_add, a A e fun c m => f c (Finset.mem_union_left _ m), b A e fun c m => f c (Finset.mem_union_right _ m)]⟩
    | mul _ _ _ _ a b =>
      obtain ⟨S, a⟩ := a
      obtain ⟨T, b⟩ := b
      exact ⟨S ∪ T, fun A e f => by rw [map_mul, a A e fun c m => f c (Finset.mem_union_left _ m), b A e fun c m => f c (Finset.mem_union_right _ m)]⟩
    | inv _ _ a => exact a.imp fun S a A e f => by rw [map_inv₀, a A e f]
  choose S hS using k
  refine ⟨J'.biUnion fun z => S z.1 z.2, fun σ s => ?_⟩
  obtain ⟨A, a, b⟩ := v0_lift tr σ
  obtain ⟨v, e⟩ := o A fun z m => hS z.1 z.2 A a fun c n => by rw [b, s c (Finset.mem_biUnion.2 ⟨z, m, n⟩)]
  exact ⟨A.trans v.toRingEquiv, fun c => (congrArg v (b c)).trans (v.commutes (algebraMap K K⟮u⟯ (σ c))), e⟩
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : Subfield F} {C : IntermediateField (Qb p) F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F} {m : ℕ} (h : IsCyclicCovering C π d m)
include h
theorem v0_gen : ∃ y, C = adjoin _ (insert y L) ∧ ∀ γ : F ≃ₐ[L] F, ∃ c ∈ L, γ y = c * y := by
  obtain ⟨-, -, -, -, -, y, y0, e, ym, ζ, z, -⟩ := h
  refine ⟨y, e, fun γ => ?_⟩
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨a, -, o⟩ := (z.map_of_injective L.subtype.injective).eq_pow_of_pow_eq_one (ξ := γ y / y) (by
    rw [div_pow, ← map_pow, show γ (y ^ p ^ (m + 1)) = y ^ p ^ (m + 1) from γ.commutes ⟨_, ym⟩]; exact div_self (pow_ne_zero _ y0))
  exact ⟨_, o ▸ pow_mem ζ.2 a, (div_mul_cancel₀ _ y0).symm⟩
theorem v0_keep (γ : F ≃ₐ[L] F) {z : F} (o : z ∈ C) : γ z ∈ C := by
  obtain ⟨y, e, k⟩ := v0_gen h
  obtain ⟨c, cm, k⟩ := k γ
  have s : insert y (L : Set F) ⊆ C := e ▸ subset_adjoin _ _
  refine (e.le.trans ((adjoin_le_iff (T := (C.toSubfield.comap γ.toRingEquiv.toRingHom).toIntermediateField fun c => show γ _ ∈ C from (h.2.2.2.1 γ c).symm ▸ C.algebraMap_mem _)).2 ?_)) o
  rintro x (rfl | n)
  · exact show γ x ∈ C from k ▸ mul_mem (s (.inr cm)) (s (.inl rfl))
  · exact show γ x ∈ C from (show γ x = x from γ.commutes ⟨x, n⟩).symm ▸ s (.inr n)
variable [IsAlgClosed F]
theorem exists_conj_on_covering_group (γ : F ≃ₐ[L] F) : ∃ r : Ge C →* Ge C, Continuous r ∧ Function.Surjective r ∧ (∀ s z, γ ((r s).1 z) = s.1 (γ z)) ∧ (∀ s ∈ MaxProPUnramifiedKernel C ∅ p, r s ∈ MaxProPUnramifiedKernel C ∅ p) ∧
    ∀ (R : Type) (l l' : Ge C → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r := by
  obtain ⟨r, a, b, c, -⟩ := homsConstantFieldExtension_of completeCurveMapsFreeValues_holds p (Qb p) F F (π γ).toRingEquiv.toRingHom γ.toRingEquiv.toRingHom _ _ (h.2.2.2.1 γ) h.2.2.1 h.2.2.1
    (le_antisymm (fun z o => subset_adjoin _ (_ '' _) ⟨γ⁻¹ z, v0_keep h _ o, γ.apply_symm_apply z⟩) (adjoin_le_iff.2 fun _ ⟨_, o, e⟩ => e ▸ v0_keep h γ o))
  refine ⟨r, a, b, c, map_mem_maxProPUnramifiedKernel (π γ).toRingEquiv.toRingHom _ p (h.2.2.2.1 γ) _ _ r a b c, fun R l l' => ⟨fun o => funext fun v => o _ v fun z => (c v z).symm, ?_⟩⟩
  rintro rfl s v e
  exact congrArg l (Subtype.ext (AlgEquiv.ext fun z => γ.injective ((c v z).trans (e z))))
theorem v0_act : ∃ T : (F ≃ₐ[L] F) →* End ℚ_[p] (PadicH1OfSubfield p C), (∀ (γ : F ≃ₐ[L] F) l l', CarriesFunctionTo γ l.1 l'.1 ↔ l' = T γ l) ∧ ∀ γ, Commute (T γ) (T d) := by
  choose r c _ e n v using exists_conj_on_covering_group h
  let f : (F ≃ₐ[L] F) → End ℚ_[p] (PadicH1OfSubfield p C) := fun γ => (LinearMap.funLeft ℚ_[p] ℚ_[p] (r γ)).restrict fun l o =>
    have a := h1_mem.1 o
    h1_mem.2 ⟨a.1.comp (c γ), fun s t => (congrArg l (map_mul _ s t)).trans (a.2.1 _ _), fun s o => a.2.2 _ (n γ s o)⟩
  have i : ∀ δ : F ≃ₐ[L] F, (∀ z ∈ C, δ z = z) → f δ = 1 := fun δ o => LinearMap.ext fun l => Subtype.ext (funext fun s => by
    let w : Ge C := ⟨{ δ.toRingEquiv with commutes' := fun z => o z.1 z.2 }, algEquiv_mem_geometricGroup_of_isAlgClosed _ _⟩
    have t := congrArg l.1 (show w * r δ s = s * w from Subtype.ext (AlgEquiv.ext (e δ s)))
    rwa [(h1_mem.1 l.2).2.1, (h1_mem.1 l.2).2.1, add_comm, add_right_cancel_iff] at t)
  let T : (F ≃ₐ[L] F) →* End ℚ_[p] (PadicH1OfSubfield p C) :=
    { toFun := f
      map_one' := i 1 fun _ _ => rfl
      map_mul' := fun a b => LinearMap.ext fun l => Subtype.ext (funext fun s => congrArg l.1 (show r (a * b) s = r b (r a s) from
        Subtype.ext (AlgEquiv.ext fun z => (a * b).injective (by rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e])))) }
  refine ⟨T, fun γ l l' => (v γ _ _ _).trans ⟨fun o => Subtype.ext o, congrArg Subtype.val⟩, fun γ => ?_⟩
  obtain ⟨y, hy, k⟩ := v0_gen h
  have x : ∀ (δ : F ≃ₐ[L] F), ∀ z ∈ L, δ z = z := fun δ z o => δ.commutes ⟨z, o⟩
  have t : T ((d * γ)⁻¹ * (γ * d)) = 1 := i _ fun z o => (d * γ).symm_apply_eq.2 (ringAut_eq_of_mem_adjoin (γ * d).toRingEquiv (d * γ).toRingEquiv _ ?_ (fun c => ?_) z (hy.le o))
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← mul_inv_cancel_left (d * γ) (γ * d), map_mul, t, mul_one]
  · obtain ⟨a, am, ha⟩ := k γ
    obtain ⟨b, bm, hb⟩ := k d
    rintro z (rfl | o)
    · show γ (d _) = d (γ _)
      rw [ha, hb, map_mul, map_mul, x γ b bm, x d a am, ha, hb, mul_left_comm]
    · exact (x _ z o).trans (x _ z o).symm
  · exact ((h.2.2.2.1 _ c).trans (by rw [map_mul, map_mul, h.2.2.2.2.1, one_mul, mul_one])).trans (h.2.2.2.1 _ c).symm
theorem exists_finite_field_forall_exists_lift_fix (J : Finset F) : ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ ∀ σ : padicAbsGaloisGroup p, (∀ c ∈ k, σ c = c) → ∃ γ, π γ = σ ∧ ∀ z ∈ J, γ z = z := by
  classical
  obtain ⟨B, hB⟩ := h.2.1
  have := h.2.2.1.2.2.2.1
  obtain ⟨S, o⟩ := v0_near ((trdeg_eq_of_isAlgebraic_intermediate C).symm.trans h.2.2.1.2.1) (J ∪ B)
  refine ⟨adjoin _ S, finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z, fun σ s => ?_⟩
  obtain ⟨A, a, b⟩ := o σ.toRingEquiv fun c m => s c (subset_adjoin _ _ m)
  have l : L ≤ A.toRingHom.eqLocusField (.id F) := hB.le.trans (Subfield.closure_le.2 (by
    rintro z (m | ⟨c, rfl⟩)
    · exact b z (Finset.mem_union_right _ m)
    · exact (a _).trans (congrArg _ (σ.commutes c))))
  exact ⟨{ A with commutes' := fun z => l z.2 }, AlgEquiv.ext fun c => (algebraMap _ F).injective ((h.2.2.2.1 _ c).symm.trans (a c)), fun z m => b z (Finset.mem_union_left _ m)⟩
omit h
theorem v0_holds : V0 := by
  intro p _ F _ _ _ L C π d m h
  refine ⟨?_, ?_, exists_finite_field_forall_exists_lift_fix h⟩
  · obtain ⟨T, a, c⟩ := v0_act h
    let W := LinearMap.range (T (d ^ p ^ m) - 1)
    have s : ∀ γ, ∀ x ∈ W, T γ x ∈ W := by
      rintro γ _ ⟨x, rfl⟩
      exact ⟨T γ x, (LinearMap.congr_fun ((map_pow T d _ ▸ (c γ).pow_right (p ^ m)).sub_right (.one_right _)).eq x).symm⟩
    refine ⟨W, inferInstance, inferInstance, (Submodule.subtype _) ∘ₗ W.subtype,
      { toFun := fun γ => (T γ).restrict (s γ)
        map_one' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_one T) x.1)
        map_mul' := fun γ δ => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_mul T γ δ) x.1) },
      Subtype.val_injective.comp Subtype.val_injective, fun γ l => (a γ l.1 _).2 rfl, fun l => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, _, (a _ x _).2 rfl, rfl⟩
    · rintro ⟨x, x', o, rfl⟩
      obtain rfl := (a _ _ _).1 o
      exact ⟨⟨_, x, rfl⟩, rfl⟩
  · obtain ⟨B, hB⟩ := h.2.1
    obtain ⟨k, f, o⟩ := exists_finite_field_forall_exists_lift_fix h ∅
    let k' := (L.comap (algebraMap (Qb p) F)).toIntermediateField (K := ℚ_[p]) fun c => hB.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
    have l : k' ≤ k := fun c n => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup k]
      rintro ⟨σ, s⟩
      obtain ⟨γ, rfl, -⟩ := o σ fun c e => s ⟨c, e⟩
      exact (algebraMap _ F).injective ((h.2.2.2.1 γ c).symm.trans (γ.commutes ⟨_, n⟩))
    exact ⟨k', .of_injective (inclusion l).toLinearMap (inclusion_injective l), fun c => .rfl⟩
end ProPGrothendieck.CurveTowers.N
