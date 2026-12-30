import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.RamificationFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.MeasureValuedCocycles
def FunctionFieldGaloisData.c (C : FunctionFieldGaloisData) : C.k →+* C.Ω := (algebraMap C.M C.Ω).comp (algebraMap C.k C.M)
theorem mem_bot_of_map_mem_fieldRange (C : FunctionFieldGaloisData) [Algebra C.k C.Ω] [IsScalarTower C.k C.M C.Ω] [CharZero C.Ω] : ∃ (M' : Type) (_ : Field M') (_ : Algebra (RatFunc C.Ω) M') (_ : FiniteDimensional (RatFunc C.Ω) M')
    (_ : Algebra C.Ω M') (_ : IsScalarTower C.Ω (RatFunc C.Ω) M') (ι : C.M →+* M') (a : C.G →* RingAut M'), IsConstExt C.k C.Ω ι ∧
    (∀ x c, a x (algebraMap C.Ω M' c) = algebraMap C.Ω M' (x c)) ∧ (∀ x z z', x (algebraMap _ _ z) = algebraMap _ _ z' → a x (ι z) = ι z') ∧ (∀ z, IsOpen {e | a e z = z}) ∧
    ∀ {Ω' : Type} [Field Ω'] (u : C.Ω →+* Ω') (j : M' →+* Ω'), (∀ z, u (algebraMap _ _ z) = j (ι z)) → ∀ {z}, u z ∈ j.fieldRange → z ∈ (⊥ : IntermediateField C.M C.Ω) := by
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed C.M
  have km := IsScalarTower.algebraMap_apply C.k C.M C.Ω
  have ce := isConstExt_ruptureEmbedding C.k C.Ω C.M
  have gen := mem_subfield_constantExtension_of_generators (k := C.k) (k' := C.Ω) (M := C.M)
  have cl := @algebraicallyClosed_in_constantExtension C.k C.Ω C.M _ _ _ _ _ _ _ _ _ _ _ C.Ω
  have r := fun (x : C.G) => x.restrictNormal_commutes C.M
  have kp : ∀ (x : C.G) c, ∃ c', x (algebraMap C.k _ c) = algebraMap C.k _ c' ∧ x.restrictNormal C.M (algebraMap _ _ c) = algebraMap _ _ c' := fun x c => (C.kp x c).imp fun _ e =>
    ⟨by rw [km, km, e], (algebraMap C.M C.Ω).injective ((r x _).trans e)⟩
  choose f f1 f2 using fun x : C.G => exists_constantExtension_aut_of_pair x.toRingEquiv (x.restrictNormal C.M).toRingEquiv (kp x) fun c => let ⟨c', e⟩ := C.kp x⁻¹ c
    ⟨c', (x.restrictNormal C.M).eq_symm_apply.2 ((algebraMap C.M C.Ω).injective ((r x _).trans ((congrArg x e.symm).trans (x.apply_symm_apply _))))⟩
  set M' := AdjoinRoot (constExtMinpoly C.k C.Ω C.M)
  generalize toConstantExtension₂ C.k C.Ω C.M = ι at *
  replace f2 : ∀ x z z', x (algebraMap _ _ z) = algebraMap _ _ z' → f x (ι z) = ι z' := fun x z z' e => (f2 x z).trans (congrArg ι ((algebraMap C.M C.Ω).injective ((r x z).trans e)))
  have fm : ∀ x y z, f (x * y) z = f x (f y z) := fun x y => gen ((f (x * y)).eqLocusField ((f x).comp (f y))) (fun c => (f1 _ c).trans ((congrArg _ (f1 y c)).trans (f1 x _)).symm)
    fun z => (f2 _ z _ ((congrArg x (r y z).symm).trans (r x _).symm)).trans ((congrArg _ (f2 y z _ (r y z).symm)).trans (f2 x _ _ (r x _).symm)).symm
  have fo : ∀ z, f 1 z = z := gen ((f 1).eqLocusField (.id _)) (f1 1) fun z => f2 1 z z rfl
  obtain ⟨a, ha⟩ : ∃ a : C.G →* RingAut M', ∀ x z, a x z = f x z := ⟨.mk' (fun x => .ofRingHom (f x) (f x⁻¹) (RingHom.ext fun z => (fm _ _ z).symm.trans (mul_inv_cancel x ▸ fo z))
    (RingHom.ext fun z => (fm _ _ z).symm.trans (inv_mul_cancel x ▸ fo z))) fun x y => RingEquiv.ext (fm x y), fun _ _ => rfl⟩
  simp only [← ha] at f1 f2
  have op : ∀ z, IsOpen {e | a e z = z} := fun z => Subgroup.isOpen_of_mem_nhds ((MulAction.stabilizer (RingAut M') z).comap a) (gen
    { carrier := {z | ∀ᶠ e in nhds 1, a e z = z}, mul_mem' := fun u v => (u.and v).mono fun e o => by rw [map_mul, o.1, o.2], one_mem' := .of_forall fun _ => map_one _
      add_mem' := fun u v => (u.and v).mono fun e o => by rw [map_add, o.1, o.2], zero_mem' := .of_forall fun _ => map_zero _
      neg_mem' := fun u => u.mono fun e o => by rw [map_neg, o], inv_mem' := fun _ u => u.mono fun e o => by rw [map_inv₀, o] }
    (fun c => (mem_nhds_one_galois_iff_exists_finset _).2 ⟨{c}, fun e o => (f1 e c).trans (congrArg _ (o c (by simp)))⟩) (fun w => (mem_nhds_one_galois_iff_exists_finset _).2 ⟨{algebraMap _ _ w}, fun e o => f2 e w w (o _ (by simp))⟩) z)
  exact ⟨M', _, _, inferInstance, _, inferInstance, ι, a, ce, f1, f2, op, fun u j h _ m => cl u j h m⟩
theorem exists_curve_over_functionField_diagonal_place (C : FunctionFieldGaloisData) : ∃ (C' : FunctionFieldGaloisData) (_ : Algebra C.k C'.k) (e₁ : C.Ω ≃+* C'.k) (ι : C.M →+* C'.M) (e₂ : C.Ω →+* C'.Ω) (b₁ b₂ : C'.G →* C.G)
    (b₀ : (C'.Ω ≃ₐ[C'.M] C'.Ω) →* (C.Ω ≃ₐ[C.M] C.Ω)) (η : Place C'.k C'.M) (O : ValuationSubring C'.Ω), IsConstExt C.k C'.k ι ∧ (∀ c, e₁ (C.c c) = algebraMap _ _ c) ∧
    (∀ z, e₂ (algebraMap _ _ z) = algebraMap _ _ (ι z)) ∧ (Continuous b₁ ∧ ∀ γ z, C'.c (e₁ (b₁ γ z)) = γ (C'.c (e₁ z))) ∧ (Continuous b₂ ∧ ∀ γ z, e₂ (b₂ γ z) = γ (e₂ z)) ∧
    (Continuous b₀ ∧ ∀ γ z, e₂ (b₀ γ z) = γ (e₂ z)) ∧ Function.Surjective b₀ ∧ (∀ γ, b₁ γ = 1 ↔ ∃ δ : C'.Ω ≃ₐ[C'.M] C'.Ω, δ.restrictScalars C'.L = γ) ∧
    (∀ γ (z : C.M), b₁ γ (algebraMap _ _ z) = b₂ γ (algebraMap _ _ z)) ∧ O.comap (algebraMap _ _) = η.1 ∧ (∀ z, O.valuation (e₂ z - C'.c (e₁ z)) < 1) ∧
    ∀ x, ∃ γ, b₁ γ = x ∧ b₂ γ = x ∧ ∀ z, z ∈ O ↔ γ z ∈ O := by
  let := C.c.toAlgebra
  have : IsScalarTower C.k C.M C.Ω := .of_algebraMap_eq fun _ => rfl
  have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap C.k C.Ω).injective
  have : CharZero C.M := charZero_of_injective_algebraMap (algebraMap C.k C.M).injective
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed C.M
  have r := fun (x : C.G) => x.restrictNormal_commutes C.M
  obtain ⟨M', _, _, _, _, _, ι, a, ce, f1, f2, op, cl⟩ := mem_bot_of_map_mem_fieldRange C
  obtain ⟨L', hL, nm⟩ := exists_fixed_subfield_normal_of_open_stabilisers a op
  have : CharZero M' := charZero_of_injective_algebraMap (algebraMap C.Ω M').injective
  obtain ⟨Ω', _, _, _⟩ : ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra M' Ω'), IsAlgClosure M' Ω' := ⟨AlgebraicClosure M', _, _, inferInstance⟩
  have : IsAlgClosed Ω' := IsAlgClosure.isAlgClosed M'
  have : IsAlgClosure L' Ω' := .ofAlgebraic L' M' Ω'
  have art : ∀ γ : Ω' ≃ₐ[L'] Ω', ∃ x, ∀ z, γ (algebraMap M' Ω' z) = algebraMap M' Ω' (a x z) := fun γ =>
    (CrossedProductExtension.ProfiniteSections.artinSurjectivity_holds _ _ a op (γ.restrictNormal M').toRingEquiv fun z o => (γ.restrictNormal M').commutes ⟨z, (hL z).2 o⟩).imp fun x e z => by
      rw [show a x = _ from e]; exact (γ.restrictNormal_commutes M' z).symm
  obtain ⟨η, h1, h2⟩ := (FunctionFieldAdelesRiemannRoch.pts C.Ω M' ι ce).1 (IsScalarTower.toAlgHom _ _ _)
  obtain ⟨O, hO⟩ := ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω') η.1
  have mO : ∀ z, z ∈ η.1 ↔ algebraMap M' Ω' z ∈ O := fun z => hO ▸ .rfl
  let u : C.Ω →+* Ω' := (algebraMap M' Ω').comp (algebraMap C.Ω M')
  have u1 : ∀ z, u z ∈ O := fun z => (mO _).1 (η.2.1 z)
  have h3 : ∀ z, O.valuation (algebraMap M' Ω' (ι z) - u (algebraMap _ _ z)) < 1 := fun z => map_sub (algebraMap M' Ω') _ _ ▸ (valuation_map_lt_one_iff₆ _ mO _).2 (h1 z)
  have nr : ∀ {x y}, O.valuation (x - u y) < 1 → x ∈ O := fun {x y} o => sub_add_cancel x (u y) ▸ add_mem (O.mem_of_valuation_le_one _ o.le) (u1 y)
  have tr : ∀ {x y z}, O.valuation (x - u y) < 1 → O.valuation (x - u z) < 1 → y = z := fun {x y z} s t => eq_of_valuation_map_sub_lt_one u u1 (sub_sub_sub_cancel_left (u z) (u y) x ▸ O.valuation.map_sub_lt t s)
  obtain ⟨v, v1, v2⟩ : ∃ v : C.Ω →+* Ω', (∀ z, v (algebraMap _ _ z) = algebraMap M' Ω' (ι z)) ∧ ∀ z, O.valuation (v z - u z) < 1 := by
    let := ((algebraMap M' Ω').comp ι).toAlgebra
    let w : C.Ω →ₐ[C.M] Ω' := IsAlgClosed.lift
    have w1 := map_mem_valuationSubring_of_isAlgebraic (M := C.M) w.toRingHom fun z => w.commutes z ▸ nr (h3 z)
    choose ρ hρ using fun z => show ∃ c, O.valuation (w z - u c) < 1 from fr_res hO (w1 z)
    have c : ∀ z, ρ (algebraMap C.M _ z) = algebraMap _ _ z := fun z => tr (hρ _) (w.commutes z ▸ h3 z)
    let s : C.Ω →ₐ[C.M] C.Ω := ⟨⟨⟨⟨ρ, by simpa using c 1⟩, fun x y => tr (hρ _) (by
      rw [map_mul, map_mul, show _ - _ = w x * (w y - u (ρ y)) + (w x - u (ρ x)) * u (ρ y) by ring]
      exact O.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (O.valuation_le_one ⟨_, w1 x⟩) zero_le (hρ y))
        (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hρ x) (O.valuation_le_one ⟨_, u1 _⟩)))⟩, by simpa using c 0, fun x y => tr (hρ _) (by
      rw [map_add, map_add, add_sub_add_comm]; exact O.valuation.map_add_lt (hρ x) (hρ y))⟩, c⟩
    let t := AlgEquiv.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s)
    exact ⟨w.toRingHom.comp t.symm, fun z => (congrArg w (t.symm.commutes z)).trans (w.commutes z), fun z => by
      have := hρ (t.symm z)
      rwa [show ρ _ = z from t.apply_symm_apply z] at this⟩
  have lm := IsScalarTower.algebraMap_apply C.L C.M C.Ω
  obtain ⟨b₁, c1⟩ := exists_continuous_galois_restriction₂ (L := C.L) (L' := L') u fun c => ⟨⟨_, (hL _).2 fun e => (f1 e _).trans (congrArg _ (e.commutes c))⟩, rfl⟩
  obtain ⟨b₂, c2⟩ := exists_continuous_galois_restriction₂ (L := C.L) (L' := L') v fun c => ⟨⟨_, (hL _).2 fun e => f2 e _ _ (lm c ▸ e.commutes c)⟩, (v1 _).symm.trans (congrArg v (lm c).symm)⟩
  obtain ⟨b₀, c0⟩ := exists_continuous_galois_restriction₂ (L := C.M) (L' := M') v fun c => ⟨_, (v1 c).symm⟩
  replace art : ∀ γ z, γ (algebraMap M' Ω' z) = algebraMap M' Ω' (a (b₁ γ) z) := fun γ => let ⟨x, e⟩ := art γ
    (show x = b₁ γ from AlgEquiv.ext fun z => u.injective ((c1.2 γ z).trans ((e _).trans (congrArg _ (f1 x z)))).symm) ▸ e
  refine ⟨{ k := C.Ω, M := M', Ω := Ω', L := L', kp := fun γ c => ⟨_, (c1.2 γ c).symm⟩ }, inferInstanceAs (Algebra C.k C.Ω), .refl _, ι, v, b₁, b₂, b₀, η, O, ce, fun _ => rfl, v1, c1, c2, c0,
    MonoidHom.range_eq_top.1 ?_, fun γ => ⟨fun e => ⟨{ γ.toRingEquiv with commutes' := fun z => (art γ z).trans (by rw [e, map_one]; rfl) }, rfl⟩, fun ⟨δ, e⟩ =>
      AlgEquiv.ext fun z => u.injective ((c1.2 γ z).trans (e ▸ δ.commutes _))⟩, fun γ z => v.injective ?_, hO, v2, fun x => ?_⟩
  · refine (InfiniteGalois.fixingSubgroup_fixedField ⟨b₀.range, (isCompact_range c0.1).isClosed⟩).symm.trans (.trans ?_ IntermediateField.fixingSubgroup_bot)
    exact congrArg _ (le_bot_iff.1 fun z o => cl v (algebraMap M' Ω') v1 ((InfiniteGalois.mem_range_algebraMap_iff_fixed (v z)).2 fun δ => (c0.2 δ z).symm.trans
      (congrArg v (o ⟨_, δ, rfl⟩))))
  · rw [c2.2, v1, art, f2 _ z _ (r _ z).symm, ← v1, r]
  let g := AlgEquiv.liftNormal (F := L') { a x with commutes' := fun z => (hL z).1 z.2 x } Ω'
  have g1 : ∀ z, g (algebraMap M' Ω' z) = algebraMap M' Ω' (a x z) := AlgEquiv.liftNormal_commutes _ Ω'
  have e := congrArg Subtype.val (h2 ⟨η.1.comap (a x).toRingHom, fun c => show a x _ ∈ η.1 from (f1 x c).symm ▸ η.2.1 _, fun o => η.2.2 (top_unique fun z _ =>
    (a x).apply_symm_apply z ▸ o.ge (ValuationSubring.mem_top _))⟩ fun z => (valuation_map_lt_one_iff₆ (a x).toRingHom (W := η.1) (fun _ => .rfl) _).1 (by
      convert h1 (x.restrictNormal C.M z)
      exact (map_sub _ _ _).trans (congrArg₂ _ (f2 x z _ (r x z).symm) ((f1 x _).trans (congrArg _ (r x z).symm)))))
  obtain ⟨δ, d⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M') O (O.comap g.toRingHom) (hO.trans (e.symm.trans (SetLike.ext fun z => (mO _).trans (g1 z ▸ .rfl))))
  have d1 : b₁ (g * δ.restrictScalars L') = x := AlgEquiv.ext fun z => u.injective ((c1.2 _ z).trans ((congrArg g (δ.commutes _)).trans ((g1 _).trans (congrArg _ (f1 x z)))))
  refine ⟨_, d1, AlgEquiv.ext fun z => tr (v2 _) ?_, fun z => (d z).symm⟩
  rw [← d1, c1.2, c2.2, ← map_sub]
  exact (valuation_map_lt_one_iff₆ (g * δ.restrictScalars L').toRingHom (fun z => (d z).symm) _).2 (v2 z)
theorem existsConstantFieldExtension_holds : ExistsConstantFieldExtension := by
  intro p _ C
  obtain ⟨C', _, e₁, ι, v, b₁, b₂, b₀, η, O, ce, -, v1, c1, c2, c0, s, k, a, hO, v2, d⟩ := exists_curve_over_functionField_diagonal_place C
  have : ∀ D : FunctionFieldGaloisData, CharZero D.Ω ∧ CharZero D.M ∧ IsAlgClosed D.Ω := fun D => ⟨(RingHom.charZero_iff D.c.injective).1 inferInstance,
    charZero_of_injective_algebraMap (algebraMap D.k D.M).injective, IsAlgClosure.isAlgClosed D.M⟩
  obtain ⟨_, _, _⟩ := this C
  obtain ⟨_, _, _⟩ := this C'
  have up := FunctionFieldAdelesRiemannRoch.pt_up_over ce
  have i : ∀ {V O' δ}, Ine (FunctionFieldAdelesRiemannRoch.pt_up ce V) O' δ → Ine V (O'.comap v) (b₀ δ) := fun {V O' δ} h => ⟨by
    rw [← show _ = V.1 from up V, ← h.1]; exact SetLike.ext fun z => by simp [v1], fun z => (h.2 _).trans (c0.2 δ z ▸ .rfl)⟩
  refine ⟨C', algebraMap _ _, b₁, b₂, b₀, ⟨_, FunctionFieldAdelesRiemannRoch.pt_up_inj ce⟩, η, O, c1.1, c2.1, c0.1, s, (FunctionFieldAdelesRiemannRoch.ext _ _ ι ce).1, k, fun δ => AlgEquiv.ext fun z => v.injective
    ((c2.2 _ z).trans (c0.2 δ z).symm), a, fun γ => (CurvesBelowTowersStatements.chi_eq p (C'.c.comp e₁.toRingHom) (b₁ γ).toRingEquiv γ.toRingEquiv (c1.2 γ)).symm, fun ⟨V, e⟩ => V.2.2 (top_unique fun z _ => ?_),
    hO, d, fun V O' δ n h => AlgEquiv.ext fun z => ?_, fun V O' δ h => ⟨_, i h⟩, fun ε V δ ⟨O', h, w⟩ => ⟨_, i h, fun t e r x y => v.injective ?_⟩, fun γ V V' h z z' e => ?_⟩
  · rw [← show _ = V.1 from up V, show FunctionFieldAdelesRiemannRoch.pt_up ce V = η from e, ← hO]
    show algebraMap _ _ (ι z) ∈ O
    rw [← v1, ← sub_add_cancel (v _) (C'.c (e₁ _))]
    exact add_mem (O.mem_of_valuation_le_one _ (v2 _).le) (hO.ge (η.2.1 _))
  · have m := map_mem_valuationSubring_of_isAlgebraic (M := C.M) v (W := O') fun z => by_contra fun y => n ⟨⟨V.1.comap ι, fun c => show ι _ ∈ V.1 from ce.const c ▸ V.2.1 _, fun o =>
      y (v1 z ▸ h.1.ge (o.ge (ValuationSubring.mem_top z)))⟩, (FunctionFieldAdelesRiemannRoch.pt_up_eq ce (by rfl)).symm⟩
    obtain ⟨c, w⟩ := fr_res h.1 (m z)
    have := (valuation_map_lt_one_iff₆ δ.toRingHom h.2 _).2 w
    rw [map_sub, show δ.toRingHom (algebraMap _ _ _) = _ from δ.commutes _, show δ.toRingHom _ = _ from (c0.2 δ z).symm] at this
    exact eq_of_valuation_map_sub_lt_one v m (sub_sub_sub_cancel_right (v (b₀ δ z)) (v z) _ ▸ O'.valuation.map_sub_lt this w)
  · rw [c0.2, w (ι t) e (v r) (isUnif_over_thm ce (up V) x) (by rw [← map_pow, y, v1]), map_mul, v1, ce.const]; rfl
  have r := γ.restrictNormal_commutes C'.M
  have j := (algebraMap C'.M C'.Ω).injective
  obtain rfl : γ.restrictNormal C'.M z = z' := j ((r z).trans e)
  exact SetLike.ext_iff.1 (congrArg Subtype.val (FunctionFieldAdelesRiemannRoch.pt_up_eq ce (V := V) (V' := ⟨(FunctionFieldAdelesRiemannRoch.pt_up ce V').1.comap (γ.restrictNormal C'.M).toRingHom, fun c => let ⟨c', o⟩ := C'.kp γ c
    show γ.restrictNormal C'.M _ ∈ _ from j ((r _).trans o) ▸ (FunctionFieldAdelesRiemannRoch.pt_up ce V').2.1 c', fun o => (FunctionFieldAdelesRiemannRoch.pt_up ce V').2.2 (top_unique fun z _ =>
      (γ.restrictNormal C'.M).apply_symm_apply z ▸ o.ge (ValuationSubring.mem_top _))⟩) (SetLike.ext fun y => by
      have o := ((b₂ γ).restrictNormal_commutes C.M y).symm
      rw [h y _ o, ← show _ = V'.1 from up V']
      exact iff_of_eq (congrArg (· ∈ (FunctionFieldAdelesRiemannRoch.pt_up ce V').1) (j ((r _).trans (by rw [← v1, ← c2.2, o, v1]))))))).symm z
end ProPGrothendieck.CuspidalExtension
