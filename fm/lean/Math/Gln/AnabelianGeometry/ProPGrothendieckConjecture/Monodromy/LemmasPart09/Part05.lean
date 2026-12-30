import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Nilpotence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part10

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {C Γ V H : Type} [Field C] [CharZero C] [Group Γ] [AddCommGroup V] [Module C V] [AddCommGroup H] [Module C H] [FiniteDimensional C H]
theorem exists_dual_trace_coset (η : Γ →* End C H) {N : Subgroup Γ} [n : N.Normal] [N.FiniteIndex] (ρ : N →* End C V) {B : End C V} (h : ∀ e : N, (η e).trace C H = (B * ρ e).trace C V) (g : Γ) : ∃ ψ : Dual C (End C V), ∀ e : N, (η (g * e)).trace C H = ψ (ρ e) := by
  let S := Submodule.span C (Set.range fun e : N => η e)
  have mu : ∀ x ∈ S, ∀ (u v : Γ), u * v ∈ N → η u * x * η v ∈ S := fun x m u v o => (Submodule.span_le (s := Set.range fun e : N => η e) (p := S.comap (LinearMap.mulLeftRight C (η u, η v)))).2 (Set.range_subset_iff.2 fun e : N =>
    Submodule.subset_span ⟨⟨u * e * v, by simpa [mul_assoc] using mul_mem (n.conj_mem _ e.2 u) o⟩, show η (u * e * v) = η u * η e * η v by rw [map_mul, map_mul]⟩) m
  have nil : ∀ x ∈ S, (∀ e : N, (x * η e).trace C H = 0) → (η g * x).trace C H = 0 := fun x m z => by
    have pw : ∀ k : ℕ, (η g * x) ^ k * η (g ^ k)⁻¹ ∈ S := fun k => by
      induction k with
      | zero => exact Submodule.subset_span ⟨1, by simp⟩
      | succ k i =>
        have : x * ((η g * x) ^ k * η (g ^ k)⁻¹) ∈ S := (Submodule.span_le (p := S.comap (LinearMap.mulLeft C x))).2 (Set.range_subset_iff.2 fun e => by simpa using mu x m 1 e (by simp)) i
        simpa [pow_succ', mul_assoc] using mu _ this g g⁻¹ (by simp)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N))
    obtain ⟨j, hj⟩ := MonodromyTensorLemmas.S.s2_nil (A := (η g * x) ^ (k + 1)) (a := 0) fun i => by
      have := trace_mul_eq_zero_of_mem_span (Set.forall_mem_range.2 z) _ (mu _ (pw ((k + 1) * i + k)) 1 (g ^ ((k + 1) * i + k) * g) (by
        rw [one_mul, ← pow_succ, add_assoc, ← Nat.mul_succ, pow_mul]; exact pow_mem (by rw [← Nat.succ_eq_add_one, ← hk]; exact N.pow_index_mem g) _))
      rw [map_one, one_mul, mul_assoc, ← map_mul η, inv_mul_cancel_left, LinearMap.trace_mul_comm, mul_assoc, ← pow_succ] at this
      rw [zero_mul, ← pow_mul, ← pow_add, ← add_assoc, this]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent ⟨(k + 1) * j, by simpa [pow_mul] using hj⟩).eq_zero
  obtain ⟨ψ, hψ⟩ : LinearMap.trace C H ∘ₗ LinearMap.mulLeft C (η g) ∘ₗ Finsupp.linearCombination C (fun e : N => η e) ∈ (Finsupp.linearCombination C ρ).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    refine fun a m => nil _ ((Finsupp.range_linearCombination C (v := fun e : N => η e)).le ⟨a, rfl⟩) fun e => ?_
    have : LinearMap.trace C H ∘ₗ LinearMap.mulRight C (η e) ∘ₗ Finsupp.linearCombination C (fun e : N => η e) = LinearMap.trace C V ∘ₗ LinearMap.mulLeftRight C (B, ρ e) ∘ₗ Finsupp.linearCombination C ρ :=
      Finsupp.lhom_ext' fun u => LinearMap.ext_ring (by simpa [mul_assoc] using h (u * e))
    simpa [LinearMap.mem_ker.1 m] using DFunLike.congr_fun this a
  exact ⟨ψ, fun e => by simpa using (DFunLike.congr_fun hψ (.single e 1)).symm⟩
theorem exists_trace_eq_induced [FiniteDimensional C V] {W : Type} [AddCommGroup W] [Module C W] (η : Γ →* End C H) {N : Subgroup Γ} [N.Normal] [N.FiniteIndex] (ρ : N →* End C W) {B : End C W} (h : ∀ e : N, (η e).trace C H = (B * ρ e).trace C W)
    {ρ' : Γ →* End C V} {i : W →ₗ[C] V} {q : V →ₗ[C] W} (a : ∀ e : N, q ∘ₗ ρ' e ∘ₗ i = ρ e) (b : ∀ e ∉ N, q ∘ₗ ρ' e ∘ₗ i = 0) : ∃ B' : End C V, ∀ e, (η e).trace C H = (B' * ρ' e).trace C V := by
  choose ψ hψ using exists_dual_trace_coset η ρ h
  have := Fintype.ofFinite (Γ ⧸ N)
  obtain ⟨z, -, hz⟩ := exists_dual_eq_trace_mul ⊤ (fun x _ o => LinearMap.ext fun v => (forall_dual_apply_eq_zero_iff C _).1 fun f => by
    rw [← o (f.smulRight v) trivial, show x * f.smulRight v = f.smulRight (x v) from LinearMap.ext fun w => by simp, LinearMap.trace_smulRight])
    (∑ t : Γ ⧸ N, ψ t.out ∘ₗ LinearMap.llcomp C _ _ _ q ∘ₗ LinearMap.lcomp C _ i ∘ₗ LinearMap.mulLeft C (ρ' t.out⁻¹))
  refine ⟨z, fun e => Eq.trans ?_ (hz _ trivial)⟩
  have m : (e : Γ ⧸ N).out⁻¹ * e ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  rw [LinearMap.sum_apply, Finset.sum_eq_single (e : Γ ⧸ N) (fun t _ o => ?_) (by simp), ← congrArg η (mul_inv_cancel_left (e : Γ ⧸ N).out e), hψ _ ⟨_, m⟩, ← a, map_mul]
  · rfl
  show ψ _ (q ∘ₗ (ρ' _ * ρ' e) ∘ₗ i) = 0
  rw [← map_mul, b _ fun c => o (t.out_eq'.symm.trans (QuotientGroup.eq.2 c)), map_zero]
end
section
variable {p : ℕ} [Fact p.Prime] {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ_[p] V] (ρ : Γ →* End ℂ_[p] V) (S : Set (End ℂ_[p] V))
def InvariantRationalSpanSpansCommutant : Prop := ∃ A : Subring (End ℂ_[p] V), (∀ b, b ∈ A ↔ b ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S ∧ ∀ e, Commute b (ρ e)) ∧ (∀ b ∈ A, ∃ t : ℚ, b.trace ℂ_[p] V = t) ∧
  (∀ b, (∀ e, Commute b (ρ e)) ↔ b ∈ Submodule.span ℂ_[p] (A : Set (End ℂ_[p] V))) ∧ ∀ W : Submodule ℂ_[p] V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W'
theorem centralizer_mem_span_inter [TopologicalSpace Γ] [Pf Γ] {Z : Subfield ℂ_[p]} (A : Submodule Z (End ℂ_[p] V)) (hA : ∀ B ∈ A, (∀ B' ∈ A, B * B' ∈ A) ∧ (∀ e, ρ e * B * ρ e⁻¹ ∈ A) ∧ IsOpen {e | Commute B (ρ e)})
    (sp : ∀ B, (∀ e, Commute B (ρ e)) → B ∈ Submodule.span ℂ_[p] (A : Set (End ℂ_[p] V))) : ∀ x ∈ Subalgebra.centralizer ℂ_[p] (Set.range ρ), x ∈ Submodule.span ℂ_[p] ((A : Set (End ℂ_[p] V)) ∩ Subalgebra.centralizer ℂ_[p] (Set.range ρ)) := by
  let R := Subalgebra.centralizer ℂ_[p] (Set.range ρ)
  have r : ∀ {x}, x ∈ R ↔ ∀ e, Commute x (ρ e) := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
  have iv : ∀ e, ρ e⁻¹ * ρ e = 1 := fun e => by rw [← map_mul, inv_mul_cancel, map_one]
  have av : ∀ x ∈ R, x ∈ Submodule.span ℂ_[p] ((A : Set (End ℂ_[p] V)) ∩ R) := fun x m => by
    obtain ⟨k, c, a, rfl⟩ := Submodule.mem_span_set'.1 (sp x (r.1 m))
    let U : Subgroup Γ := ⟨⟨⟨{e | ∀ i, Commute (a i).1 (ρ e)}, fun u v i => map_mul ρ _ _ ▸ (u i).mul_right (v i)⟩, fun i => map_one ρ ▸ .one_right _⟩, fun {e} u i => (u i).units_inv_right (u := ρ.toHomUnits e)⟩
    have := U.quotient_finite_of_isOpen (Set.ofPred_forall _ ▸ isOpen_iInter_of_finite fun i => (hA _ (a i).2).2.2 :)
    have := Fintype.ofFinite (Γ ⧸ U)
    have w : (Fintype.card (Γ ⧸ U) : ℂ_[p]) • ∑ i, c i • (a i).1 = ∑ i, c i • ∑ q : Γ ⧸ U, ρ q.out * a i * ρ q.out⁻¹ := by
      have : ∀ e, ∑ i, c i • (ρ e * a i * ρ e⁻¹) = ∑ i, c i • (a i).1 := fun e => by
        rw [← mul_one (∑ i, c i • (a i).1), ← iv e⁻¹, inv_inv, ← mul_assoc, (r.1 m e).eq]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      simp only [Finset.smul_sum (f := fun q : Γ ⧸ U => _)]
      rw [Finset.sum_comm]
      simp only [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    refine (Submodule.smul_mem_iff _ (show (Fintype.card (Γ ⧸ U) : ℂ_[p]) ≠ 0 by simp)).1 ?_
    rw [w]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨sum_mem fun q _ => (hA _ (a i).2).2.1 _, r.2 fun e => ?_⟩)
    rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
    refine (Fintype.sum_equiv (MulAction.toPerm e) _ _ fun q => ?_).symm
    obtain ⟨u, z⟩ := QuotientGroup.mk_out_eq_mul U (e * q.out)
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, z, map_mul _ _ u.1, mul_assoc _ (ρ u), ← (u.2 i).eq]
    simp only [mul_assoc, ← map_mul]
    simp [mul_assoc]
  exact av
theorem traceRelation_g [TopologicalSpace Γ] [Pf Γ] (fa : (∀ W : Submodule ℂ_[p] V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') ∧ ∀ B, (∀ e, Commute B (ρ e)) → B ∈ Submodule.span ℂ_[p] S)
    (ca : ∀ (Z : Subfield ℂ_[p]), ∀ B ∈ Submodule.span Z S, (∀ B' ∈ Submodule.span Z S, B * B' ∈ Submodule.span Z S) ∧ (∀ e, ρ e * B * ρ e⁻¹ ∈ Submodule.span Z S) ∧ IsOpen {e | Commute B (ρ e)})
    (rc : ∀ B ∈ S, ∃ t : ℚ, B.trace ℂ_[p] V = t) (o : 1 ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S) : InvariantRationalSpanSpansCommutant ρ S := by
  let R := Subalgebra.centralizer ℂ_[p] (Set.range ρ)
  have r : ∀ {x}, x ∈ R ↔ ∀ e, Commute x (ρ e) := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
  let A : Subring (End ℂ_[p] V) := ⟨⟨⟨⟨Submodule.span (⊥ : Subfield ℂ_[p]) S, fun u v => (ca ⊥ _ u).1 _ v⟩, o⟩, add_mem, zero_mem _⟩, neg_mem⟩
  refine ⟨A ⊓ R.toSubring, fun b => and_congr_right' r, fun b m => ?_, fun b => ⟨fun m => centralizer_mem_span_inter ρ _ (ca ⊥) (fun B m => Submodule.span_mono Submodule.subset_span (fa.2 B m)) b (r.2 m),
    fun m => r.1 ((Submodule.span_le (p := R.toSubmodule)).2 (fun _ h => h.2) m)⟩, fa.1⟩
  obtain ⟨t, h⟩ : (1 * b).trace ℂ_[p] V ∈ (algebraMap ℚ ℂ_[p]).fieldRange := bot_le (a := (algebraMap ℚ ℂ_[p]).fieldRange) (Filter.eventually_top.1 (AbsoluteGenusZero.eventually_trace_mem_of_mem_span (fun _ : Unit => 1) ⊥ ⊤ (fun B m => .of_forall fun _ => by rw [one_mul]; exact rc B m) m.1) ())
  exact ⟨t, by rw [← one_mul b, ← h]; rfl⟩
variable {ρ S} [FiniteDimensional ℂ_[p] V] (ak : InvariantRationalSpanSpansCommutant ρ S)
include ak
theorem sum_additive_coeff_eq_zero {I : Type} [Fintype I] {f : I → Γ → ℂ_[p]} (hB : ∀ i, ∃ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S, ∀ e, Commute B (ρ e) ∧ f i e = (B * ρ e).trace ℂ_[p] V) (c : I → ℂ_[p]) (l : ℂ_[p] →+ ℂ_[p])
    (h : ∀ e, ∑ i, c i * f i e = 0) (e) : ∑ i, l (c i) * f i e = 0 := by
  choose B b1 b2 using hB
  obtain ⟨A, a1, a2, a3, a4⟩ := ak
  obtain ⟨-, -, -, ex, key⟩ := trace_vanishing_transfer ρ a2 a3 a4 _ rfl _ rfl
  have R : ∀ c : I → ℂ_[p], ∑ i, c i • B i ∈ Subalgebra.centralizer ℂ_[p] (Set.range ρ) := fun c => sum_mem fun i _ => Subalgebra.smul_mem _ (by rintro _ ⟨e, rfl⟩; exact (b2 i e).1.symm) _
  have t : ∀ (c : I → ℂ_[p]) e, ((∑ i, c i • B i) * ρ e).trace ℂ_[p] _ = ∑ i, c i * f i e := fun c e => by simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, (b2 _ e).2]
  exact (t _ e).symm.trans (key l _ (R c) _ (R _) (ex l _ c B fun i => (a1 _).2 ⟨b1 i, fun e => (b2 i e).1⟩) (fun e => (t c e).trans (h e)) e)
theorem exists_rational_commuting_trace_eq {f : Γ → ℂ_[p]} (cl : ∀ e e', f (e * e') = f (e' * e)) {B : End ℂ_[p] V} (h : ∀ e, f e = (B * ρ e).trace ℂ_[p] V) : ∃ (k : ℕ) (c : Fin k → ℂ_[p]) (g : Fin k → Γ → ℂ_[p]), (∀ e, f e = ∑ i, c i * g i e) ∧
    (∀ i, ∃ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S, ∀ e, Commute B (ρ e) ∧ g i e = (B * ρ e).trace ℂ_[p] V) ∧
    ∀ d : Fin k → (⊥ : Subfield ℂ_[p]), ∃ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S, ∀ e, Commute B (ρ e) ∧ ∑ i, (d i).1 * g i e = (B * ρ e).trace ℂ_[p] V := by
  obtain ⟨A, a1, a2, a3, a4⟩ := ak
  obtain ⟨x, hx⟩ := exists_commute_trace_eq ρ (trace_vanishing_transfer ρ a2 a3 a4 _ rfl _ rfl).2.1 B fun e e' => by rw [← h, ← h, cl]
  obtain ⟨k, c, y, rfl⟩ := Submodule.mem_span_set'.1 ((a3 x).1 fun e => (hx e).1)
  have t : ∀ (c : Fin k → ℂ_[p]) e, ((∑ i, c i • (y i).1) * ρ e).trace ℂ_[p] V = ∑ i, c i * ((y i).1 * ρ e).trace ℂ_[p] V := fun c e => by simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  have a := fun i => (a1 _).1 (y i).2
  exact ⟨k, c, fun i e => ((y i).1 * ρ e).trace ℂ_[p] V, fun e => by rw [h, (hx e).2, t], fun i => ⟨_, (a i).1, fun e => ⟨(a i).2 e, rfl⟩⟩, fun d => ⟨∑ i, (d i).1 • (y i).1, sum_mem fun i _ => Submodule.smul_mem _ (d i) (a i).1,
    fun e => ⟨Commute.sum_left _ _ _ fun i _ => ((a i).2 e).smul_left _, (t _ e).symm⟩⟩⟩
end
section
variable {p : ℕ} [Fact p.Prime] {K κ Γ : Type} [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group Γ] [TopologicalSpace Γ] [Pf Γ] {π : Γ →* κ ≃ₐ[K] κ} (cπ : Continuous π) (oπ : IsOpen (π.range : Set (κ ≃ₐ[K] κ)))
include cπ oπ
theorem invariant_rational_correspondences (fa : CurveAuxiliaryStatement₂ p) {F : Type} [Field F] [Algebra κ F] [IsAlgClosed F] {r : ℕ} {C : Fin r → IntermediateField κ F} {ρ : Γ →* End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} (cs : IsSmoothCurveAction C (π ·) ρ) : FiniteDimensional ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C) ∧
    (∀ B, Continuous fun e => (B * ρ e).trace ℂ_[p] _) ∧ InvariantRationalSpanSpansCommutant ρ (AbsoluteGenusZero.CurveCorrespondenceOperators p C) := by
  have sm : AbsoluteGenusZero.IsSmoothCurveAction₂ C (π ·) ρ := by unfold AbsoluteGenusZero.IsSmoothCurveAction₂; unfold IsSmoothCurveAction at cs; exact cs
  have ca := fa.2.1 K κ F Γ r C π ρ cπ oπ sm
  have := ca.1
  exact ⟨ca.1, fun B => (ca.2.1 B).congr fun e => LinearMap.trace_mul_comm _ _ _, traceRelation_g ρ _ (fa.1 K κ F Γ r C π ρ cπ oπ sm) ca.2.2 (fa.2.2 K κ F Γ r C π ρ cπ oπ sm) (MonodromyTensorLemmas.E.one_mem_span_correspondences C)⟩
omit [NumberField K] in
theorem isOpen_range_comp_openSubgroup [CharZero K] (U : OpenSubgroup Γ) : IsOpen ((π.comp (SubgroupClass.subtype U)).range : Set (κ ≃ₐ[K] κ)) := by
  have c : Continuous π.rangeRestrict := cπ.subtype_mk _
  exact ((oπ.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c π.rangeRestrict_surjective)).isOpenMap).comp U.isOpen.isOpenMap_subtype_val).isOpen_range
end
theorem isSmoothCurveAction_comp {p : ℕ} [Fact p.Prime] {κ F Γ Γ' : Type} [Field κ] [Field F] [Algebra κ F] [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {r : ℕ} {C : Fin r → IntermediateField κ F} {ϖ : Γ → κ → κ} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)}
    (φ : Γ' →* Γ) (c : Continuous φ) : IsSmoothCurveAction C ϖ ρ → IsSmoothCurveAction C (fun e => ϖ (φ e)) fun e => ρ (φ e) := fun ⟨σ, a, c1, c2⟩ =>
  ⟨σ.comp φ, a ∘ φ, fun i => ⟨(c1 i).1, fun z o => ⟨((c1 i).2 z o).1.preimage c, fun e e' => by simpa using ((c1 i).2 z o).2 (φ e) (φ e')⟩⟩, fun e => c2 _⟩
theorem sum_additive_map_coeff_mul_eq_zero_of_mf (un : UnionsOfCurves) : ForAllGroupActionsOnFields fun p _ _ Γ _ _ _ ϖ => CurveAuxiliaryStatement₂ p → ∀ (I : Type) [Fintype I] (f : I → Γ → ℂ_[p]) (c : I → ℂ_[p]) (l : ℂ_[p] →+ ℂ_[p]), (∀ i, IsCorrespondenceTrace₂ ϖ (f i)) → (∀ e, ∑ i, c i * f i e = 0) → ∀ e, ∑ i, l (c i) * f i e = 0 := by
  classical
  intro p _ K κ Γ _ _ _ _ _ _ _ _ π cπ oπ fa I _ f c l m h e
  obtain ⟨F, _, _, _, r, C, ρ, cs, hB⟩ := (un p K κ Γ π cπ oπ).2 (Finset.univ.image f) (by simpa using m)
  obtain ⟨_, -, ak⟩ := invariant_rational_correspondences cπ oπ fa cs
  exact sum_additive_coeff_eq_zero ak (fun i => hB (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))) c l h e
theorem nodalCurveReduction_of_unionsOfCurves (un : UnionsOfCurves) (id : CoefficientExtensionByZero) : OpenSubgroupsDenseUnionToGroup := by
  intro p _ K κ Γ _ _ _ _ _ _ _ _ π cπ oπ fa H _ _ _ η f hf dn
  have := IsAlgClosure.isAlgClosed K (K := κ)
  obtain ⟨_, U, -, F, _, _, _, r, C, ρ, B, cs, -, hB⟩ := dn.nonempty
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  let φ : N.toOpenSubgroup →* U := Subgroup.inclusion (H := N.toSubgroup) (K := U.toSubgroup) hN
  have cN := isSmoothCurveAction_comp φ (continuous_subtype_val.subtype_mk _) cs
  obtain ⟨r', C', ρ', i, q, cs', a, b⟩ := id p K κ Γ π cπ oπ N.toOpenSubgroup F r C _ cN
  obtain ⟨σ, s, c1, c2⟩ := cN
  have mu := MonodromyTensorLemmas.E.curve_class_action_one_mul (fun i z m => ((c1 i).2 z m).2) c2
  obtain ⟨_, ct, ak⟩ := invariant_rational_correspondences cπ oπ fa cs'
  have := N.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨B', h⟩ := exists_trace_eq_induced η (N := N.toSubgroup) ⟨⟨fun e => ρ (φ e), LinearMap.ext mu.1⟩, fun _ _ => LinearMap.ext (mu.2 _ _)⟩ (fun e => (hf e).symm.trans (hB (φ e)).2) a b
  replace h := fun e => (hf e).trans (h e)
  obtain ⟨k, c, g, g1, g2, g3⟩ := exists_rational_commuting_trace_eq ak (fun e e' => by rw [hf, hf, map_mul, map_mul η, LinearMap.trace_mul_comm]) h
  obtain ⟨l, hl⟩ := (Algebra.linearMap (⊥ : Subfield ℂ_[p]) ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  let L : ℂ_[p] →+ ℂ_[p] := (Subfield.subtype ⊥).toAddMonoidHom.comp l.toAddMonoidHom
  have L1 : L (-1) = -1 := congrArg Subtype.val (DFunLike.congr_fun hl (-1))
  obtain ⟨D, d1, d2⟩ := g3 fun i => l (c i)
  refine ⟨F, _, _, ‹_›, r', C', ρ', D, cs', d1, fun e => ⟨(d2 e).1, congrFun (Continuous.ext_on dn ((ct B').congr fun e => (h e).symm) (ct D) ?_) e⟩⟩
  rintro e ⟨V, m, mf⟩
  have : Pf V := CuspidalExtension.profinite_openSubgroup V
  have := sum_additive_map_coeff_mul_eq_zero_of_mf un p K κ V (π.comp (SubgroupClass.subtype V)) (cπ.comp continuous_subtype_val) (isOpen_range_comp_openSubgroup cπ oπ V) fa (Option (Fin k)) (fun o e => o.elim (f e) fun i => g i e) (·.elim (-1) c) L
    (Option.forall.2 ⟨mf, fun i => (g2 i).elim fun y a => ⟨F, _, _, ‹_›, r', C', _, y, isSmoothCurveAction_comp (SubgroupClass.subtype V) continuous_subtype_val cs', a.1, fun e => a.2 e⟩⟩)
    (fun e => by simp only [Fintype.sum_option, Option.elim, ← g1, neg_one_mul, neg_add_cancel]) ⟨e, m⟩
  simp only [Fintype.sum_option, Option.elim, L1, neg_one_mul, neg_add_eq_zero] at this
  exact this.trans (d2 e).2
end ProPGrothendieck.MonodromyTensorLemmas.V
