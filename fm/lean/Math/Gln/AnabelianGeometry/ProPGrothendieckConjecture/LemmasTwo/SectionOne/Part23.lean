import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.MeasureValuedCocycles IntermediateField Filter Topology Module
variable {p : ℕ} [Fact p.Prime] {K Ω Ω' Γ : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
  {r : ℕ} {C : Fin r → IntermediateField Ω Ω'} {π : Γ →* Ω ≃ₐ[K] Ω} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut Ω'} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)}
omit [NumberField K] [IsAlgClosure K Ω] in
theorem cyclotomicCharacter_eq_cy_of_restrict [IsAlgClosed Ω] [CharZero Ω] (s : Ω' ≃+* Ω') (g : Ω ≃ₐ[K] Ω) (h : ∀ c, s (algebraMap Ω Ω' c) = algebraMap Ω Ω' (g c)) : cyclotomicCharacter Ω' p s = cy p K Ω g := Units.ext (PadicInt.ext_of_toZModPow.1 fun n => by
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap Ω Ω').injective
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have y := z.map_of_injective (algebraMap Ω Ω').injective
  exact ZMod.val_injective _ (y.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p s _ y.1).symm.trans ((h ζ).trans ((congrArg _ (cyclotomicCharacter.spec p g.toRingEquiv _ z.1)).trans (map_pow ..))))))
variable (K) in
include K in
theorem isAlgebraic_int_of_algebraic_closure (c : Ω) : IsAlgebraic ℤ c :=
  have : Algebra.IsAlgebraic ℤ K := ⟨fun _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic _)⟩
  (Algebra.IsAlgebraic.isAlgebraic (R := K) c).restrictScalars ℤ
variable (cπ : Continuous π) (oπ : IsOpen (π.range : Set (Ω ≃ₐ[K] Ω))) (h : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (sy : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
include cπ oπ h sy
theorem rho_pi_single_eq_of_intertwining (i) {R : Γ → Prop} (k : ∀ᶠ e in 𝓝 1, R e) : ∃ Z : Finset Ω', ↑Z ⊆ (C i : Set Ω') ∧ ∀ s : Ω' ≃+* Ω', (∀ y ∈ Z, s y = y) → ∃ e, R e ∧ cyclotomicCharacter Ω' p s = cy p K Ω (π e) ∧
    (∀ l (u v : Ge (C i)), (∀ y, v.1 (s y) = s (u.1 y)) → (ρ e l i).1 v = (l i).1 u) ∧ ∀ l l', (∀ u v : Ge (C i), (∀ y, v.1 (s y) = s (u.1 y)) → l'.1 v = l.1 u) → ρ e (Pi.single i l) = Pi.single i l' := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isProfiniteGroup_galoisGroup K Ω
  obtain ⟨A, hA⟩ := (h i).1.1
  have o : ∀ z ∈ C i, ∀ᶠ e in 𝓝 1, σ e i = i ∧ a e i z = z := fun z m => ((h i).2 z m).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h i).2 z m).2 1 1⟩
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior _) isOpen_interior (mem_interior_iff_mem_nhds.2 (k.and ((o 0 (zero_mem _)).and (A.eventually_all.2 fun z m => o z (hA.le (subset_adjoin _ _ m))))))
  have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
  have := π.range.quotient_finite_of_isOpen oπ
  have : (W.toSubgroup.map π).FiniteIndex := ⟨by
    rw [Subgroup.index_map]; exact mul_ne_zero (ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (Subgroup.index_dvd_of_le le_sup_left)) Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨E, _, m⟩ := (krullTopology_mem_nhds_one_iff ..).1 (((W.toSubgroup.map π).isOpen_of_isClosed_of_finiteIndex (W.isClosed.isCompact.image cπ).isClosed).mem_nhds (one_mem _))
  have : NumberField E := .of_module_finite K E
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  refine ⟨insert (algebraMap Ω Ω' b.gen) A, by simpa [Set.insert_subset_iff] using adjoin_le_iff.1 hA.le, fun s f => ?_⟩
  choose g e using exists_algebraMap_eq_ringHom_algebraMap (k := Ω) (isAlgebraic_int_of_algebraic_closure K) (s : Ω' →+* Ω')
  replace e : ∀ c, algebraMap Ω Ω' (g c) = s (algebraMap Ω Ω' c) := e
  have j := (algebraMap Ω Ω').injective
  let g₁ : Ω →+* Ω := ⟨⟨⟨g, j (by simp [e])⟩, fun _ _ => j (by simp [e])⟩, j (by simp [e]), fun _ _ => j (by simp [e])⟩
  have q : ∀ y : E, g y = y := DFunLike.congr_fun (b.algHom_ext (f := (g₁.comp (algebraMap E Ω)).toRatAlgHom) (g := (algebraMap E Ω).toRatAlgHom) (j ((e _).trans (f _ (by simp)))))
  obtain ⟨γ, u, v⟩ := m (show AlgEquiv.ofBijective ⟨g₁, fun y => q (algebraMap K E y)⟩ (Algebra.IsAlgebraic.algHom_bijective _) ∈ E.fixingSubgroup from fun y => q y)
  replace e : ∀ c, s (algebraMap Ω Ω' c) = algebraMap Ω Ω' (π γ c) := fun c => (e c).symm.trans (congrArg _ (DFunLike.congr_fun v c).symm)
  obtain ⟨u0, ⟨u1, -⟩, u2⟩ := interior_subset (w u)
  have y := sy γ i
  rw [u1] at y
  let t : Ge (C i) := ⟨.ofRingEquiv (f := (a γ i).trans s.symm) fun z => s.symm_apply_eq.2 ((adjoin_le_iff (T := (RingHom.eqLocusField (a γ i : Ω' →+* Ω') s).toIntermediateField fun c => (y.1 c).trans (e c).symm)).2
    (fun z m => (u2 z m).2.trans (f z (Finset.mem_insert_of_mem m)).symm) (hA.ge z.2)), algEquiv_mem_geometric_group _⟩
  have ht : ∀ z, a γ i z = s (t.1 z) := fun z => (s.apply_symm_apply _).symm
  have cj : ∀ (l : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) u, l.1 (t * u * t⁻¹) = l.1 u := fun l u => by
    have := (mem_hasTopPowerWeightCofinally_of_mem_span l.2).2.1
    linear_combination this t u - this (t * u * t⁻¹) t - congrArg l.1 (inv_mul_cancel_right (t * u) t).symm
  refine ⟨γ, u0, cyclotomicCharacter_eq_cy_of_restrict s _ e, fun l u v o => (y.2.2 l (t⁻¹ * u * t) v fun z => by simp [ht, o]).trans ((cj ..).symm.trans (congrArg _ (by group))), fun l l' o => funext ((σ γ).surjective.forall.2 fun n => Subtype.ext (funext fun v => ?_))⟩
  let u : Ge (C n) := ⟨.ofRingEquiv (f := ((a γ n).trans v.1.toRingEquiv).trans (a γ n).symm) fun z => (a γ n).symm_apply_eq.2 (v.1.commutes ⟨_, ((sy γ n).2.1 _).2 z.2⟩), algEquiv_mem_geometric_group _⟩
  have x : ∀ z, v.1 (a γ n z) = a γ n (u.1 z) := fun z => ((a γ n).apply_symm_apply _).symm
  rw [(sy γ n).2.2 _ u v x]
  clear_value u
  obtain rfl | d := eq_or_ne n i
  · revert v
    rw [u1, Pi.single_eq_same, Pi.single_eq_same]
    exact fun v x => (cj l u).symm.trans (o _ v (t.1.surjective.forall.2 fun z => by simp [← ht, x])).symm
  rw [Pi.single_eq_of_ne d, Pi.single_eq_of_ne fun e => d ((σ γ).injective (e.trans u1.symm))]; rfl
theorem eq_zero_of_eventually_fixed_near_one (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) {v} (k : ∀ᶠ e in 𝓝 1, ρ e v = v) : v = 0 := funext fun i =>
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  (rho_pi_single_eq_of_intertwining cπ oπ h sy i k).elim fun Z z => Subtype.ext ((cyclotomic_equivariant_functional_eq_zero (isAlgebraic_int_of_algebraic_closure K) rc (h i).1 Z z.1).1 _ (mem_hasTopPowerWeightCofinally_of_mem_span (v i).2) fun s f u w o => (z.2 s f).elim fun e q => q.1 ▸ (q.2.2.1 v u w o).trans (by rw [q.1]))
omit cπ oπ h sy
theorem noWeightTwoQuotient_of (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) : NoWeightTwoQuotient := by
  intro p _ K Ω Ω' Γ _ _ _ _ _ _ _ _ _ _ _ r C π σ a ρ l _ cπ oπ h sy k
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  exact LinearMap.pi_ext' fun i => (rho_pi_single_eq_of_intertwining cπ oπ h sy i k).elim fun Z z => (cyclotomic_equivariant_functional_eq_zero (isAlgebraic_int_of_algebraic_closure K) rc (h i).1 Z z.1).2 _ fun s f u w o => (z.2 s f).elim fun e q => by
    rw [q.2.1]; exact (congrArg (_ * l ·) (q.2.2.2 u w o).symm).trans (q.1 _)
end ProPGrothendieck.MotivicMarkedExtensions
