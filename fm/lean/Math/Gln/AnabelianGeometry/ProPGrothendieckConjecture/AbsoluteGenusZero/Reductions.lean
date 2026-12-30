import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FrobeniusSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {C Γ V H : Type} [Field C] [Group Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [AddCommGroup H] [Module C H] (ρ : Γ →* End C V) (η : Γ →* End C H)
theorem exists_intertwiners_sum_comp_eq (ss : ∀ W : Submodule C V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') (ir : Algebra.adjoin C (Set.range η) = ⊤) {S : V →ₗ[C] H} (s0 : S ≠ 0)
    (hS : ∀ e, S ∘ₗ ρ e = η e ∘ₗ S) : (∀ x, (∀ e, Commute x (ρ e)) → ∃ b, (∀ e, Commute b (ρ e)) ∧ x * b * x = x) ∧
    (∀ y, (∀ x, (∀ e, Commute x (ρ e)) → Commute y x) → y ∈ Submodule.span C (Set.range ρ)) ∧ FiniteDimensional C H ∧ (∃ T : H →ₗ[C] V, T ≠ 0 ∧ ∀ e, T ∘ₗ η e = ρ e ∘ₗ T) ∧
    ∃ (n : ℕ) (T : Fin n → H →ₗ[C] V) (Q : Fin n → V →ₗ[C] H), (∀ i, Q i ∘ₗ T i = 1 ∧ ∀ e, T i ∘ₗ η e = ρ e ∘ₗ T i ∧ Q i ∘ₗ ρ e = η e ∘ₗ Q i) ∧
      ∀ U : H →ₗ[C] V, (∀ e, U ∘ₗ η e = ρ e ∘ₗ U) → (∑ i, T i ∘ₗ Q i) ∘ₗ U = U := by
  classical
  let a := MonoidAlgebra.lift C (End C V) Γ ρ
  let b := MonoidAlgebra.lift C (End C H) Γ η
  let _ : Module (MonoidAlgebra C Γ) V := Module.compHom V a.toRingHom
  let _ : Module (MonoidAlgebra C Γ) H := Module.compHom H b.toRingHom
  have : IsScalarTower C (MonoidAlgebra C Γ) V := ⟨fun c r v => DFunLike.congr_fun (map_smul a c r) v⟩
  have : IsScalarTower C (MonoidAlgebra C Γ) H := ⟨fun c r v => DFunLike.congr_fun (map_smul b c r) v⟩
  have ga : ∀ e (v : V), MonoidAlgebra.of C Γ e • v = ρ e v := fun e v => DFunLike.congr_fun (MonoidAlgebra.lift_of ρ e) v
  have gb : ∀ e (v : H), MonoidAlgebra.of C Γ e • v = η e v := fun e v => DFunLike.congr_fun (MonoidAlgebra.lift_of η e) v
  have up : ∀ {M N : Type} [AddCommGroup M] [Module C M] [Module (MonoidAlgebra C Γ) M] [IsScalarTower C (MonoidAlgebra C Γ) M] [AddCommGroup N] [Module C N] [Module (MonoidAlgebra C Γ) N] [IsScalarTower C (MonoidAlgebra C Γ) N]
      (f : M →ₗ[C] N), (∀ e v, f (MonoidAlgebra.of C Γ e • v) = MonoidAlgebra.of C Γ e • f v) → ∃ g : M →ₗ[MonoidAlgebra C Γ] N, g.restrictScalars C = f := fun f h =>
    ⟨⟨f.toAddHom, fun r v => by
      show f (r • v) = r • f v
      induction r using MonoidAlgebra.induction_on with
      | of e => exact h e v
      | add r s i j => rw [add_smul, add_smul, map_add, i, j]
      | smul c r i => rw [smul_assoc, smul_assoc, map_smul, i]⟩, rfl⟩
  have : IsSemisimpleModule (MonoidAlgebra C Γ) V := (isSemisimpleModule_iff _ _).2 ⟨fun W => by
    obtain ⟨W', h, c⟩ := ss (W.restrictScalars C) (by rintro e _ ⟨v, m, rfl⟩; exact ga e v ▸ W.smul_mem _ m)
    exact ⟨⟨W'.toAddSubmonoid, fun r v m => by
      show r • v ∈ W'
      induction r using MonoidAlgebra.induction_on with
      | of e => exact ga e v ▸ h e ⟨v, m, rfl⟩
      | add r s i j => exact add_smul r s v ▸ add_mem i j
      | smul c r i => exact smul_assoc c r v ▸ W'.smul_mem c i⟩, (Submodule.isCompl_restrictScalars_iff C).1 c⟩⟩
  obtain ⟨S, rfl⟩ := up S fun e v => by rw [ga, gb]; exact DFunLike.congr_fun (hS e) v
  have : Nontrivial H := not_subsingleton_iff_nontrivial.1 fun _ => s0 (Subsingleton.elim _ _)
  have : IsSimpleModule (MonoidAlgebra C Γ) H := isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun v n w => by
    obtain ⟨f, h⟩ := IsSimpleModule.toSpanSingleton_surjective (End C H) n w
    obtain ⟨r, rfl⟩ : f ∈ b.range := (ir.ge.trans (Algebra.adjoin_le (S := b.range) (Set.range_subset_iff.2 fun e => ⟨_, MonoidAlgebra.lift_of η e⟩))) trivial
    exact ⟨r, h⟩⟩
  have su := LinearMap.surjective_of_ne_zero (f := S) (by rintro rfl; exact s0 rfl)
  have cm : ∀ x : End (MonoidAlgebra C Γ) V, ∀ e, Commute (x.restrictScalars C) (ρ e) := fun x e => LinearMap.ext fun v => by simp [← ga]
  refine ⟨fun x h => ?_, fun y h => ?_, .of_surjective (S.restrictScalars C) su, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := up x fun e v => by rw [ga, ga]; exact DFunLike.congr_fun (h e) v
    obtain ⟨π, u⟩ := IsSemisimpleModule.extension_property _ x.range.subtype_injective .id
    obtain ⟨c, w⟩ := IsSemisimpleModule.lifting_property _ x.surjective_rangeRestrict π
    exact ⟨_, cm c, LinearMap.ext fun v => show x (c (x v)) = x v from (congrArg Subtype.val (DFunLike.congr_fun w (x v))).trans (congrArg Subtype.val (DFunLike.congr_fun u ⟨_, v, rfl⟩))⟩
  · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C) (M := V)
    obtain ⟨r, u⟩ := jacobson_density (R := MonoidAlgebra C Γ) ⟨y.toAddHom, fun x v => DFunLike.congr_fun (h _ (cm x)) v⟩ s
    rw [show y = a r from LinearMap.ext_on hs u]
    clear u
    induction r using MonoidAlgebra.induction_on with
    | of e => exact Submodule.subset_span ⟨e, (MonoidAlgebra.lift_of ρ e).symm⟩
    | add r s i j => exact map_add a r s ▸ add_mem i j
    | smul c r i => exact map_smul a c r ▸ Submodule.smul_mem _ c i
  · obtain ⟨T, u⟩ := IsSemisimpleModule.lifting_property S su .id
    obtain ⟨v, n⟩ := exists_ne (0 : H)
    exact ⟨T.restrictScalars C, fun z => n (by rw [← show S (T v) = v from DFunLike.congr_fun u v, show T v = 0 from DFunLike.congr_fun z v, map_zero]), fun e => LinearMap.ext fun v => by simp [← ga, ← gb]⟩
  have : Module.Finite (MonoidAlgebra C Γ) V := .of_restrictScalars_finite C _ _
  obtain ⟨π, u⟩ := IsSemisimpleModule.extension_property _ (isotypicComponent (MonoidAlgebra C Γ) V H).subtype_injective .id
  replace u : ∀ v : isotypicComponent (MonoidAlgebra C Γ) V H, π v = v := DFunLike.congr_fun u
  have : Module.Finite (MonoidAlgebra C Γ) (isotypicComponent (MonoidAlgebra C Γ) V H) := .of_surjective π fun v => ⟨v, u v⟩
  obtain ⟨n, ⟨φ⟩⟩ := (IsIsotypicOfType.isotypicComponent (MonoidAlgebra C Γ) V H).linearEquiv_fun
  refine ⟨n, fun i => (Submodule.subtype _ ∘ₗ φ.symm.toLinearMap ∘ₗ LinearMap.single _ (fun _ => H) i).restrictScalars C, fun i => (LinearMap.proj i ∘ₗ φ.toLinearMap ∘ₗ π).restrictScalars C,
    fun i => ⟨LinearMap.ext fun v => by simp [u], fun e => ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩⟩, fun U h => LinearMap.ext fun v => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ga, ← gb, LinearMap.restrictScalars_apply, map_smul]; rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ga, ← gb, LinearMap.restrictScalars_apply, map_smul]; rfl
  obtain ⟨U, rfl⟩ := up U fun e v => by rw [ga, gb]; exact DFunLike.congr_fun (h e) v
  have m : U v ∈ isotypicComponent (MonoidAlgebra C Γ) V H := U.le_comap_isotypicComponent H (Submodule.mem_sSup_of_mem (S := {m | Nonempty (m ≃ₗ[MonoidAlgebra C Γ] H)}) (s := ⊤) (Nonempty.intro Submodule.topEquiv) trivial)
  have := congrArg (fun z => (φ.symm z).1) (Finset.univ_sum_single (φ ⟨_, m⟩))
  simpa [u ⟨_, m⟩] using this
end
theorem projectorCoefficientsInSubring_holds (p : ℕ) [Fact p.Prime] : ProjectorCoefficientsInSubring p := by
  intro Γ V H _ _ _ _ _ _ _ _ ρ η Z A 𝓕 S dn ct hA hη ss sp ir s0 hS
  obtain ⟨rg, bi, _, ⟨T₀, t0, h₀⟩, n, T, Q, tq, fx⟩ := exists_intertwiners_sum_comp_eq ρ η ss ir s0 hS
  let R := Subalgebra.centralizer ℂ_[p] (Set.range ρ)
  have r : ∀ {x}, x ∈ R ↔ ∀ e, Commute x (ρ e) := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
  have i0 : ∀ x : End ℂ_[p] V, x * x = x → x.trace ℂ_[p] V = 0 → x = 0 := fun x h => (LinearMap.IsIdempotentElem.trace_eq_zero_iff h).1
  have nd : ∀ x ∈ R, (∀ b ∈ R, (x * b).trace ℂ_[p] V = 0) → x = 0 := fun x m h => by
    obtain ⟨b, u, v⟩ := rg x (r.1 m)
    rw [← v, i0 _ (by rw [← mul_assoc, v]) (h b (r.2 u)), zero_mul]
  have cl : ∀ x, (∀ᶠ e in 𝓕, (ρ e * x).trace ℂ_[p] V = 0) → ∀ e, (ρ e * x).trace ℂ_[p] V = 0 := fun x h => congrFun (Continuous.ext_on (dn _ h) (ct x) continuous_const fun _ => id)
  have iv : ∀ e, ρ e⁻¹ * ρ e = 1 := fun e => by rw [← map_mul, inv_mul_cancel, map_one]
  have av : ∀ x ∈ R, x ∈ Submodule.span ℂ_[p] ((A : Set (End ℂ_[p] V)) ∩ R) := fun x m => by
    obtain ⟨k, c, a, rfl⟩ := Submodule.mem_span_set'.1 (sp x (r.1 m))
    let U : Subgroup Γ := ⟨⟨⟨{e | ∀ i, Commute (a i).1 (ρ e)}, fun u v i => map_mul ρ _ _ ▸ (u i).mul_right (v i)⟩, fun i => map_one ρ ▸ .one_right _⟩, fun {e} u i => (u i).units_inv_right (u := ρ.toHomUnits e)⟩
    have := U.quotient_finite_of_isOpen (Set.ofPred_forall _ ▸ isOpen_iInter_of_finite fun i => (hA _ (a i).2).2.2.1 :)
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
  generalize hε : ∑ i, T i ∘ₗ Q i = ε at fx
  replace hε : ∀ x : End ℂ_[p] V, x * ε = ∑ i, (x ∘ₗ T i) ∘ₗ Q i := fun x => hε ▸ Finset.mul_sum _ _ _
  have eR : ε ∈ R := r.2 fun e => by
    rw [Commute, SemiconjBy, hε, ← one_mul ε, hε, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [← ((tq i).2 e).1, LinearMap.comp_assoc (Q i) (η e), ← ((tq i).2 e).2]; rfl
  have le : ∀ x ∈ R, ε * x * ε = x * ε := fun x m => by
    rw [hε, hε]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ∘ₗ Q i) (fx (x ∘ₗ T i) fun e => by rw [LinearMap.comp_assoc, ((tq i).2 e).1]; exact congrArg (· ∘ₗ T i) (r.1 m e))
  have ce : ∀ x ∈ R, ε * x = x * ε := fun x m => sub_eq_zero.1 (nd _ (sub_mem (mul_mem eR m) (mul_mem m eR)) fun b u => by
    rw [← le x m, show (ε * x - ε * x * ε) * b = ε * (x * b - x * (ε * b)) by noncomm_ring, LinearMap.trace_mul_comm, sub_mul, mul_assoc, mul_assoc x, le b u, sub_self, map_zero])
  have te : ∀ e, (ρ e * ε).trace ℂ_[p] V = n • (η e).trace ℂ_[p] H := fun e => by
    rw [hε, map_sum, Finset.sum_congr rfl fun i _ => show _ = (η e).trace ℂ_[p] H by
      rw [LinearMap.trace_comp_comm', ← ((tq i).2 e).1, ← LinearMap.comp_assoc, (tq i).1]; rfl]
    simp
  obtain ⟨k, c, a, h⟩ := Submodule.mem_span_set'.1 (av ε eR)
  obtain ⟨l, hl⟩ := (Algebra.linearMap Z ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  replace hl : ∀ z : Z, l z = z := DFunLike.congr_fun hl
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ i, l (c i) • (a i).1 := ⟨_, rfl⟩
  have xR : x ∈ R := hx ▸ sum_mem fun i _ => R.smul_mem (a i).2.2 (l (c i)).1
  have key : ∀ φ : End ℂ_[p] (End ℂ_[p] V), (∀ y ∈ A, φ y ∈ A) → ∀ᶠ e in 𝓕, (ρ e * φ x).trace ℂ_[p] V = l ((ρ e * φ ε).trace ℂ_[p] V) := fun φ u => by
    filter_upwards [Filter.eventually_all.2 fun i => (hA _ (u _ (a i).2.1)).2.2.2] with e v
    simp only [hx, ← h, map_sum, Finset.mul_sum, Subfield.smul_def, map_smul, mul_smul_comm, smul_eq_mul, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (c i), show _ * c i = (⟨_, v i⟩ : Z) • c i from rfl, map_smul, mul_comm]; rfl
  have cx : ∀ y ∈ R, x * y = y * x := fun y m => by
    refine Submodule.span_induction (fun y m => sub_eq_zero.1 (nd _ (sub_mem (mul_mem xR m.2) (mul_mem m.2 xR)) fun b u => ?_)) (by simp) (fun _ _ _ _ i j => by rw [mul_add, add_mul, i, j])
      (fun _ _ _ i => by rw [mul_smul_comm, smul_mul_assoc, i]) (av y m)
    refine Submodule.span_induction (fun b u => ?_) (by simp) (fun _ _ _ _ i j => by rw [mul_add, map_add, i, j, add_zero]) (fun _ _ _ i => by rw [mul_smul_comm, map_smul, i, smul_zero]) (av b u)
    rw [← one_mul (_ * b), ← map_one ρ]
    exact cl _ ((key (LinearMap.mulRight _ b ∘ₗ (LinearMap.mulRight _ y - LinearMap.mulLeft _ y)) fun z v => (hA _ (sub_mem ((hA z v).1 y m.1) ((hA y m.1).1 z v))).1 b u.1).mono
      fun e v => v.trans (by simp [ce y m.2])) 1
  obtain rfl : x = ε := by
    have t := cl (x - ε) (((key 1 fun _ => id).and hη).mono fun e v => by
      rw [mul_sub, map_sub, sub_eq_zero]
      exact v.1.trans (congrArg Subtype.val (hl ⟨_, te e ▸ nsmul_mem v.2 n⟩)))
    have yR := sub_mem xR eR
    have cy : ∀ z ∈ R, (x - ε) * z = z * (x - ε) := fun z m => by rw [sub_mul, mul_sub, cx z m, ce z m]
    rw [← sub_eq_zero]
    generalize x - ε = y at t yR cy
    obtain ⟨b, u, v⟩ := rg y (r.1 yR)
    have cb := cy b (r.2 u)
    have w : ∀ z ∈ R, y * b * z = z * (y * b) := fun z m => by
      rw [show y * b * z = y * b * z * (y * b) by rw [cb, mul_assoc b, cy z m, mul_assoc b, mul_assoc z, ← mul_assoc y, v], ← mul_assoc z, ← mul_assoc, mul_assoc _ z, ← cy z m, ← mul_assoc, v]
    have g : ∀ z ∈ Submodule.span ℂ_[p] (Set.range ρ), (z * y).trace ℂ_[p] V = 0 := fun z m => Submodule.span_induction (Set.forall_mem_range.2 t) (by simp)
      (fun _ _ _ _ i j => by rw [add_mul, map_add, i, j, add_zero]) (fun _ _ _ i => by rw [smul_mul_assoc, map_smul, i, smul_zero]) m
    have e1 : y * b * b * y = y * b := by rw [mul_assoc, ← cb, ← mul_assoc, v]
    have := g (y * b * b) (bi _ fun z m => by
      have m := r.2 m
      calc y * b * b * z = b * (z * (y * b)) := by rw [← w z m, w b (r.2 u), mul_assoc]
        _ = y * b * z * b := by rw [← mul_assoc z, ← cy z m, cb]; simp only [mul_assoc]
        _ = _ := by rw [w z m, mul_assoc])
    rw [e1] at this
    rw [← v, i0 _ (by rw [← mul_assoc, v]) this, zero_mul]
  refine ⟨x, hx ▸ sum_mem fun i _ => A.smul_mem _ (a i).2.1, by simpa using le 1 (one_mem _), fun z => t0 (by rw [← fx T₀ h₀, z, LinearMap.zero_comp]), r.1 eR, le_antisymm ?_
    (iSup₂_le fun U u => fx U u ▸ LinearMap.range_comp_le_range _ _)⟩
  rintro _ ⟨v, rfl⟩
  rw [← one_mul x, hε, LinearMap.sum_apply]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem (T i) (Submodule.mem_iSup_of_mem (fun e => ((tq i).2 e).1) ⟨_, rfl⟩)
theorem eventually_trace_mem_of_mem_span {C Γ V : Type} [Field C] [AddCommGroup V] [Module C V] (ρ : Γ → End C V) (Z : Subfield C) (𝓕 : Filter Γ) {S : Set (End C V)} (h : ∀ B ∈ S, ∀ᶠ e in 𝓕, ∃ t : ℚ, (ρ e * B).trace C V = t)
    {B} (m : B ∈ Submodule.span Z S) : ∀ᶠ e in 𝓕, (ρ e * B).trace C V ∈ Z := by
  induction m using Submodule.span_induction with
  | mem B m => exact (h B m).mono fun e ⟨t, y⟩ => y ▸ SubfieldClass.ratCast_mem _ t
  | zero => exact .of_forall fun e => by rw [mul_zero, map_zero]; exact zero_mem _
  | add _ _ _ _ i j => exact (i.and j).mono fun e x => by rw [mul_add, map_add]; exact add_mem x.1 x.2
  | smul t _ _ i => exact i.mono fun e x => by rw [Subfield.smul_def, mul_smul_comm, map_smul]; exact mul_mem t.2 x
theorem motivesOfAbelianLayers_of (p : ℕ) [Fact p.Prime] (ca : CorrespondenceRingSmoothAction p) (fd : FrobeniusDensity₅) (rt : FrobeniusTracesOnLayerModule) (id : InductionOverConjugateCurves) (fa : SemisimpleAndTateProperty p) (wt : RationalCorrespondenceTraces p) : MotivesOfAbelianLayers p := by
  intro n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X I p2 e aa O ψ Γ H η a b c d h0 ir
  subst e
  obtain ⟨o, N, n0, tr⟩ := rt p n K Ω P E X p2 aa O ψ Γ H η a b c d h0
  obtain ⟨Ω', _, _, _, r, C, ρ, S, sm, s0, hS⟩ := id p n K Ω P E X p2 aa O ψ Γ H η a b c d h0
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen o).isCompact
  have : Pf Γ := {}
  let π := X.π.toMonoidHom.comp Γ.subtype
  have pc : Continuous π := X.π.continuous.comp continuous_subtype_val
  have po : IsOpenMap π := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := X.π.toMonoidHom) (X.π.continuous.isClosedMap.isQuotientMap X.π.continuous X.surj)).isOpenMap.comp o.isOpenMap_subtype_val
  obtain ⟨_, ct, ca⟩ := ca K Ω Ω' Γ r C π ρ pc po.isOpen_range sm
  obtain ⟨ss, sp⟩ := fa K Ω Ω' Γ r C π ρ pc po.isOpen_range sm
  have mo : ∀ {M M' : ℕ} {g : Ω ≃ₐ[K] Ω}, M ∣ M' → IsFrobeniusPower₃ M' g → IsFrobeniusPower₃ M g := fun l ⟨w, q, u, v, z⟩ => ⟨w, q, u, fun m => v (w.mem_of_dvd (Nat.cast_dvd_cast l) m), z⟩
  let 𝓕 : Filter Γ := ⟨{s | ∃ M ≠ 0, ∀ e, IsFrobeniusPower₃ M (π e⁻¹) → e ∈ s}, ⟨1, one_ne_zero, fun _ _ => trivial⟩, fun ⟨M, u, v⟩ l => ⟨M, u, fun e x => l (v e x)⟩,
    fun ⟨M, u, v⟩ ⟨M', u', v'⟩ => ⟨M * M', mul_ne_zero u u', fun e x => ⟨v e (mo (dvd_mul_right _ _) x), v' e (mo (dvd_mul_left _ _) x)⟩⟩⟩
  obtain ⟨ε, m, i, z, cm, rg⟩ := projectorCoefficientsInSubring_holds p Γ _ H ρ η (Subfield.closure (Set.range ψ)) (Submodule.span _ (CurveCorrespondenceOperators p C)) 𝓕 S
    (fun s ⟨M, u, v⟩ => ((fd K Ω M u).preimage (po.comp (Homeomorph.inv Γ).isOpenMap)).mono v) ct (fun B m => ⟨(ca _ B m).1, (ca _ B m).2.1, (ca _ B m).2.2, eventually_trace_mem_of_mem_span ρ _ 𝓕 (fun B m =>
      (wt K Ω Ω' Γ r C π ρ pc po.isOpen_range sm B m).imp fun M v => ⟨v.1, fun e x => by have := v.2 _ x; rwa [inv_inv] at this⟩) m⟩)
    ⟨N, n0, fun e x => by have := tr e⁻¹ x; rwa [inv_inv] at this⟩ ss (fun B m => Submodule.span_mono Submodule.subset_span (sp B m)) ir s0 hS
  obtain ⟨σ, a, u, v⟩ := sm
  exact ⟨Ω', _, _, ‹_›, r, C, ε, {T | ∀ e, T ∘ₗ η e = ρ e ∘ₗ T}, σ, a, ρ, u, fun e => ⟨v e, cm e, fun _ x => x e⟩, m, i, z, rg⟩
theorem genusZeroConditionsNecessary_of (p : ℕ) [Fact p.Prime] (na : CurveAbelianLayers) (nv : CurveAtPlaceOfCurve) (nt : GeometricExtensionMotivicLayers) (wt : RationalCorrespondenceTraces p) : GenusZeroConditionsNecessary p := by
  intro n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X I p2 e c
  subst e
  exact ⟨na p n K Ω P E X p2 wt c, nv p n K Ω P E X p2 c, nt p n K Ω P E X p2 c⟩
end ProPGrothendieck.AbsoluteGenusZero
