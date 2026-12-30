import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.ConditionalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
theorem isAlgebraic_algebraicClosure_iff {x : Ω} : IsAlgebraic (algebraicClosure K Ω) x ↔ IsAlgebraic K x :=
  ⟨fun h => h.restrictScalars K, fun h => h.tower_top _⟩
theorem trdeg_eq_trdeg_intermediateField (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] : Algebra.trdeg K Ω = Algebra.trdeg K L := by
  rw [← trdeg_add_eq K L (A := Ω), trdeg_eq_zero (R := L), add_zero]
theorem pl_algebraicClosure_iff {V : ValuationSubring Ω} : IsPlaceTrivialOnConstants (algebraicClosure K Ω) V ↔ IsPlaceTrivialOnConstants K V := by simp only [IsPlaceTrivialOnConstants, isAlgebraic_algebraicClosure_iff]
omit [Fact p.Prime] in
theorem mem_nu_iff_map_mem_nu {M : IntermediateField (algebraicClosure K Ω) Ω} (ψ : ProPGrothendieck.Ge M ≃* ProPGrothendieck.Ge L) (c : Continuous ψ) (c' : Continuous ψ.symm) (e : ∀ u x, (ψ u).1 x = u.1 x) {C D}
    (h : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) (u : ProPGrothendieck.Ge M) : u ∈ MaxProPUnramifiedKernel M D p ↔ ψ u ∈ MaxProPUnramifiedKernel L C p := by
  simp only [MaxProPUnramifiedKernel, Subgroup.mem_sInf, Set.mem_ofPred_eq, and_imp]
  refine mem_inter_pIndex_normal_of_mulEquiv ψ p (fun N => ⟨fun o => ?_, fun o => o.preimage c⟩) (fun N => ⟨fun a V v n s k => ?_, fun a V v n s k => ?_⟩) u
  · convert o.preimage c' using 1
    ext x
    simp
  · obtain ⟨s, rfl⟩ := ψ.surjective s
    exact a V (pl_algebraicClosure_iff.2 v) (fun m => n ((h V v).1 m)) s fun x m => by rw [← e]; exact k x m
  · exact a V (pl_algebraicClosure_iff.1 v) (fun m => n ((h V (pl_algebraicClosure_iff.1 v)).2 m)) (ψ s) fun x m => by rw [e]; exact k x m
variable [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {C : Set (ValuationSubring L)}
variable (p) in
theorem exists_curve_over_algebraicClosure_nu_iff (cv : Cv L C) : ∃ (M : IntermediateField (algebraicClosure K Ω) Ω) (D : _) (ψ : ProPGrothendieck.Ge M ≃* ProPGrothendieck.Ge L), Cv M D ∧ Continuous ψ ∧ (∀ u x, (ψ u).1 x = u.1 x) ∧
    (∀ u, u ∈ MaxProPUnramifiedKernel M D p ↔ ψ u ∈ MaxProPUnramifiedKernel L C p) ∧ (MaxProPUnramifiedKernel L C p ≠ MaxProPUnramifiedKernel L ∅ p → MaxProPUnramifiedKernel M D p ≠ MaxProPUnramifiedKernel M ∅ p) ∧ (HasNonconstantProPUnit p L C → HasNonconstantProPUnit p M D) := by
  obtain ⟨-, al, -, -, ψ, S, c, c', e, hS, -⟩ := geometricGroup_comparison p K Ω L C cv
  obtain ⟨⟨t, ht⟩, hd, -, ha, -⟩ := cv
  let χ : ProPGrothendieck.Ge (GeometricFunctionField L) ≃* (Ω ≃ₐ[GeometricFunctionField L] Ω) :=
    { toFun := fun u => u.1
      invFun := fun γ => ⟨γ, (mem_Ge_iff_fixes_algebraic _ γ).2 fun x hx => γ.commutes (algebraMap (algebraicClosure K Ω) _ ⟨x, mem_algebraicClosure_iff.2 (isAlgebraic_algebraicClosure_iff.1 hx)⟩)⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have c1 : Continuous (χ.trans ψ) := c.comp continuous_subtype_val
  have c2 : Continuous (χ.trans ψ).symm := c'.subtype_mk _
  have e1 : ∀ u x, ((χ.trans ψ) u).1 x = u.1 x := fun u x => e _ x
  have h : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap (GeometricFunctionField L) Ω) ∈ Subtype.val '' (S : Set (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (algebraicClosure K Ω) (GeometricFunctionField L))) ↔ V.comap (algebraMap L Ω) ∈ C) := fun V v =>
    (Subtype.val_injective.mem_set_image (a := (⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => v.1
      (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) V fun a => (show a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩ : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (algebraicClosure K Ω) (GeometricFunctionField L)))).trans (hS _)
  have n := mem_nu_iff_map_mem_nu (p := p) _ c1 c2 e1 h
  refine ⟨GeometricFunctionField L, _, χ.trans ψ, ⟨⟨t, le_antisymm (adjoin.mono _ _ _ (ht ▸ subset_adjoin K _)) ?_⟩, ?_, eq_bot_of_isAlgClosed_of_isAlgebraic _, al, S.finite_toSet.image _⟩, c1, e1, n,
    fun a b => a (Subgroup.ext ((χ.trans ψ).surjective.forall.2 fun u => ?_)), fun ⟨u, u1, u2, u3⟩ => ⟨u, fun a => u1 (isAlgebraic_algebraicClosure_iff.1 a), fun s m => ?_, fun V v m => ?_⟩⟩
  · have : L ≤ (adjoin (algebraicClosure K Ω) (t : Set Ω)).restrictScalars K := by
      rw [← ht, adjoin_le_iff]; exact subset_adjoin (algebraicClosure K Ω) _
    exact adjoin_le_iff.2 this
  · rw [← trdeg_eq_trdeg_intermediateField (GeometricFunctionField L), ← hd, ← trdeg_eq_trdeg_intermediateField L, ← trdeg_add_eq K (algebraicClosure K Ω) (A := Ω), trdeg_eq_zero (R := K), zero_add]
  · exact (n u).symm.trans ((SetLike.ext_iff.1 b u).trans (mem_nu_iff_map_mem_nu _ c1 c2 e1 (fun _ _ => Iff.rfl) u))
  · exact (e1 s u).symm.trans (u2 _ ((n s).1 m))
  · exact u3 V (pl_algebraicClosure_iff.1 v) fun a => m ((h V (pl_algebraicClosure_iff.1 v)).2 a)
omit [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
variable {E : Type} [Group E] {L' : IntermediateField K Ω} (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E)
def CarriesOnGeometricGroups (θ : Ω → Ω) : Prop := ∀ u ∈ ProPGrothendieck.Ge L, ∃ v ∈ ProPGrothendieck.Ge L', (∀ z, u (θ z) = θ (v z)) ∧ j v = φ u
variable {φ j}
theorem exists_algHom_algEquiv_descent [TopologicalSpace E] [T2Space E] [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic L' Ω] (jc : Continuous j) (js : Function.Surjective j)
    (cmp : ∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) (θ : Ω ≃ₐ[algebraicClosure K Ω] Ω) (H : CarriesOnGeometricGroups φ j θ)
    (un : ∀ θ' : Ω ≃ₐ[algebraicClosure K Ω] Ω, CarriesOnGeometricGroups φ j θ' → ∀ z, (∀ u ∈ j.ker, u z = z) → θ' z = θ z) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  have := isGalois_of_isAlgClosed_of_charZero L
  have := isGalois_of_isAlgClosed_of_charZero L'
  have h1 : ∀ x, IsAlgebraic K x → θ x = x := fun x hx => θ.commutes ⟨x, mem_algebraicClosure_iff.2 hx⟩
  have eq : ∀ a b, φ a = j b → ∀ z, (∀ u ∈ j.ker, u z = z) → θ (b z) = a (θ z) := fun a b e z hz => by
    let η : Ω ≃ₐ[algebraicClosure K Ω] Ω := .ofRingEquiv (f := (b.toRingEquiv.trans θ.toRingEquiv).trans a.symm.toRingEquiv) fun c => by
      have m := mem_algebraicClosure_iff.1 c.2
      change a.symm (θ (b c)) = c
      rw [h1 _ (isAlgebraic_algEquiv_apply₂ b m), ← cmp a b e _ m, a.symm_apply_apply]
    have hη : ∀ x, a (η x) = θ (b x) := fun x => a.apply_symm_apply _
    rw [← hη, un η (fun u m => ?_) z hz]
    obtain ⟨v, v0, v1, v2⟩ := H _ (normal_geometricGroup.conj_mem u m a)
    refine ⟨b⁻¹ * v * b, normal_geometricGroup.conj_mem' v v0 b, fun x => a.injective ?_, by simp [v2, ← e, mul_assoc]⟩
    rw [hη, ← AlgEquiv.mul_apply b, ← mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply, ← v1, ← hη, ← AlgEquiv.mul_apply _ a, inv_mul_cancel_right, AlgEquiv.mul_apply]
  obtain ⟨f, hf⟩ := exists_algHom_lift_of_forall_mem_range L.val ((θ.restrictScalars K).toAlgHom.comp L'.val) fun z => by
    have : θ z ∈ (⊥ : IntermediateField L Ω) := (InfiniteGalois.mem_bot_iff_fixed _).2 fun s => by
      obtain ⟨t, ht⟩ := js (φ s)
      rw [← eq s t ht.symm z fun u _ => u.commutes z]
      exact congrArg θ (t.commutes z)
    exact mem_bot.1 this
  replace hf : ∀ z, (f z : Ω) = θ z := hf
  refine ⟨f, ⟨θ.restrictScalars K, h1, fun z => (hf z).symm, fun s t h => ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := js (φ s)
    have : t⁻¹ * b ∈ j.ker := by
      rw [← show _ = j.ker from InfiniteGalois.fixingSubgroup_fixedField ⟨j.ker, isClosed_singleton.preimage jc⟩, IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      rw [AlgEquiv.mul_apply, θ.injective ((eq s b hb.symm z fun u m => hz ⟨u, m⟩).trans (h z).symm)]
      exact t.symm_apply_apply z
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, hb] at this
  · rintro f' ⟨θ', a1, a2, a3⟩
    ext z
    rw [hf, ← a2]
    refine un (.ofRingEquiv (f := θ'.toRingEquiv) fun c => a1 _ (mem_algebraicClosure_iff.1 c.2)) (fun s hs => ?_) z fun u _ => u.commutes z
    let t : Ω ≃ₐ[L'] Ω := .ofRingEquiv (f := (θ'.toRingEquiv.trans s.toRingEquiv).trans θ'.symm.toRingEquiv) fun z => by
      change θ'.symm (s (θ' z)) = z
      rw [AlgEquiv.symm_apply_eq, a2]; exact s.commutes (f' z)
    have ht : ∀ x, θ' (t x) = s (θ' x) := fun x => θ'.apply_symm_apply _
    refine ⟨t, (hm_mem t).2 fun x hx => θ'.injective ?_, fun x => (ht x).symm, a3 s t ht⟩
    rw [ht, a1 x hx, (hm_mem s).1 hs x hx]
omit [CharZero K] [IsAlgClosed Ω]
theorem near_one_almost_commutes (k : Type) [Field k] [Algebra k K] [Normal k K] [Algebra k Ω] [IsScalarTower k K Ω] [Algebra.IsAlgebraic L Ω] (fg : L.FG) (W : Set (Ω ≃ₐ[L] Ω)) (hW : W ∈ 𝓝 1) :
    ∃ S : Finset Ω, ∀ s : Ω ≃ₐ[k] Ω, (∀ z ∈ S, s z = z) → ∀ a : Ω ≃ₐ[L] Ω, ∃ w ∈ W, ∀ x, (w * a) (s x) = s (a x) := by
  classical
  obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
  obtain ⟨t, ht⟩ := fg
  have f : (⋃ x ∈ T, (minpoly L x).rootSet Ω).Finite := T.finite_toSet.biUnion fun x _ => Polynomial.rootSet_finite _ _
  refine ⟨t ∪ f.toFinset, fun s hs a => ?_⟩
  have o : ∀ x ∈ T, ∀ b : Ω ≃ₐ[L] Ω, s (b x) = b x := fun x m b => hs _ (Finset.mem_union_right _ (f.mem_toFinset.2 (Set.mem_biUnion m (by
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]))))
  have l : ∀ x ∈ L, s.symm x ∈ L := fun x m => by
    rw [← ht] at m
    induction m using adjoin_induction with
    | mem x m => rw [s.symm_apply_eq.2 (hs x (Finset.mem_union_left _ m)).symm, ← ht]; exact subset_adjoin _ _ m
    | algebraMap c => rw [← AlgEquiv.restrictNormal_commutes]; exact L.algebraMap_mem _
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | inv x _ h1 => rw [map_inv₀]; exact inv_mem h1
    | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  let b : Ω ≃ₐ[L] Ω := .ofRingEquiv (f := (s.symm.toRingEquiv.trans a.toRingEquiv).trans s.toRingEquiv) fun z =>
    (congrArg s (a.commutes ⟨_, l z z.2⟩)).trans (s.apply_symm_apply _)
  have hb : ∀ x, b (s x) = s (a x) := fun x => congrArg (fun y => s (a y)) (s.symm_apply_apply x)
  refine ⟨b * a⁻¹, hT _ fun x m => ?_, fun x => by rw [inv_mul_cancel_right, hb]⟩
  rw [AlgEquiv.mul_apply, ← o x m, hb, ← AlgEquiv.mul_apply a, mul_inv_cancel]
  exact o x m 1
theorem conj_conjNormal_eq_conjNormal {M : IntermediateField (algebraicClosure K Ω) Ω} (ψ : ProPGrothendieck.Ge M ≃* ProPGrothendieck.Ge L) (e : ∀ u x, (ψ u).1 x = u.1 x) [((ProPGrothendieck.Ge L).map φ).Normal] {s : Ω → Ω} (si : Function.Injective s)
    {κ : MulAut ((ProPGrothendieck.Ge L).map φ)} (h : ProPGrothendieck.Ge M → (ProPGrothendieck.Ge L).map φ) (hh : ∀ u, (h u).1 = φ (ψ u).1) (H : CarriesHomTo s h (κ ∘ h)) {a a' : Ω ≃ₐ[L] Ω} (ha : ∀ x, a' (s x) = s (a x)) :
    κ * MulAut.conjNormal (φ a) * κ⁻¹ = MulAut.conjNormal (φ a') := by
  refine MulEquiv.ext fun ⟨_, u, m, rfl⟩ => ?_
  obtain ⟨v, v1, v2⟩ := H (ψ.symm ⟨u, m⟩)
  obtain ⟨w, w1, w2⟩ := H (ψ.symm ⟨_, normal_geometricGroup.conj_mem u m a'⟩)
  simp only [← e, ψ.apply_symm_apply] at v1 w1
  have e1 : (ψ w).1 * a = a * (ψ v).1 := AlgEquiv.ext fun x => si (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← w1, ← ha, ← ha, ← v1, ← AlgEquiv.mul_apply _ a', inv_mul_cancel_right, AlgEquiv.mul_apply])
  have e2 : κ⁻¹ ⟨φ u, u, m, rfl⟩ = h v := κ.symm_apply_eq.2 (Subtype.ext (by rw [show κ (h v) = _ from v2, hh, ψ.apply_symm_apply]))
  have e3 : MulAut.conjNormal (φ a) (h v) = h w := Subtype.ext (by rw [MulAut.conjNormal_apply, hh, hh, ← map_mul, ← e1, map_mul, mul_inv_cancel_right])
  rw [MulAut.mul_apply, MulAut.mul_apply, e2, e3, show κ (h w) = _ from w2]
  exact Subtype.ext (by rw [MulAut.conjNormal_apply, hh, ψ.apply_symm_apply, map_mul, map_mul, map_inv])
end ProPGrothendieck.HyperbolicCurves
