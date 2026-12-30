import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LogarithmRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CoreTransfer

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q}
theorem exists_zmod_character_ne_one {E : Type} [CommGroup E] (h : ∀ a : E, a ^ p = 1) {v : E} (hv : v ≠ 1) : ∃ χ : E →* Multiplicative (ZMod p), χ v ≠ 1 := by
  let inst : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule (n := p) (G := Additive E) fun x => h x.toMul
  have hx : Additive.ofMul v ≠ 0 := fun e => hv (ofMul_eq_zero.1 e)
  have pr : @Module.Projective (ZMod p) _ (Additive E) _ inst := Module.Projective.of_free
  obtain ⟨φ, hφ⟩ := @Module.Projective.exists_dual_ne_zero (Additive E) _ (ZMod p) _ inst pr _ hx
  exact ⟨MonoidHom.mk' (fun a => ofAdd (φ (Additive.ofMul a))) fun a b => by rw [ofMul_mul, map_add, ofAdd_add], fun e => hφ (ofAdd_eq_one.1 e)⟩
theorem exists_finset_dense_subgroup_closure (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ s : Finset Y.Q, Dense (Subgroup.closure (s : Set Y.Q) : Set Y.Q) := by
  classical
  exact ⟨Finset.univ.image (Sum.elim Y.a Y.b), fun y => SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf (Subgroup.topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)
    (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) y⟩
theorem form_map_one_eq_zero {A : Type} [AddGroup A] [TopologicalSpace A] {f : Y.Q → A} (h : IsZeroExtendedHom U f) : f 1 = 0 := by
  have := h.2.2 1 U.one_mem 1 U.one_mem
  simpa using this
theorem finite_zmod_forms_of_isOpen (o : IsOpen (U : Set Y.Q)) : Finite {f : Y.Q → ZMod p // IsZeroExtendedHom U f} := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨s, d⟩ := exists_finset_dense_subgroup_closure Y
  obtain ⟨t, dt⟩ := V.fg_sub d o
  refine Finite.of_injective (fun f (x : t) => f.1 x.1.1) fun f g e => Subtype.ext (funext fun y => ?_)
  by_cases m : y ∈ U
  · let F (f : {f : Y.Q → ZMod p // IsZeroExtendedHom U f}) : U →* Multiplicative (ZMod p) := .mk' (fun x => ofAdd (f.1 x)) fun u v => congrArg ofAdd (f.2.2.2 _ u.2 _ v.2)
    have cl : IsClosed ((F f).eqLocus (F g) : Set U) := isClosed_eq (f := fun x : U => f.1 x) (g := fun x : U => g.1 x) (f.2.1.comp continuous_subtype_val) (g.2.1.comp continuous_subtype_val)
    have le : Subgroup.closure (t : Set U) ≤ (F f).eqLocus (F g) := (Subgroup.closure_le _).2 fun x hx => congrArg ofAdd (congrFun e ⟨x, hx⟩)
    exact ofAdd.injective (cl.closure_subset_iff.2 le (dt ⟨y, m⟩))
  · rw [f.2.2.1 y m, g.2.2.1 y m]
theorem isOpen_frattini_of_isOpen (o : IsOpen (U : Set Y.Q)) : IsOpen {y | ∀ f : Y.Q → ZMod p, IsZeroExtendedHom U f → f y = 0} := by
  have := finite_zmod_forms_of_isOpen (p := p) o
  have e : {y | ∀ f : Y.Q → ZMod p, IsZeroExtendedHom U f → f y = 0} = ⋂ f : {f : Y.Q → ZMod p // IsZeroExtendedHom U f}, f.1 ⁻¹' {0} := by ext y; simp
  rw [e]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {0}).preimage f.2.1
theorem exists_layer_le_ker_of_exponent_class_two (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ N : Subgroup Y.Q, IsOpenCharacteristicSubgroup N ∧ ∀ (P : Type) [Group P] [Finite P] (t : Y.Q →* P), (∀ a : P, a ^ p = 1) → commutator P ≤ .center P → IsLocallyConstant t → N ≤ t.ker := by
  obtain ⟨N1, c1, s1⟩ := exists_Cr_subset_of_isOpen Y (isOpen_frattini_of_isOpen (p := p) (U := (⊤ : Subgroup Y.Q)) isOpen_univ) fun f hf => form_map_one_eq_zero hf
  obtain ⟨N2, c2, s2⟩ := exists_Cr_subset_of_isOpen Y ((isOpen_frattini_of_isOpen (p := p) c1.1).inter c1.1) ⟨fun f hf => form_map_one_eq_zero hf, N1.one_mem⟩
  refine ⟨N2, c2, fun P _ _ t ex cl lc y hy => ?_⟩
  have A : ∀ y ∈ N1, t y ∈ Subgroup.center P := fun y hy => cl (by
    by_contra hn
    obtain ⟨χ, hχ⟩ := exists_zmod_character_ne_one (E := Abelianization P) (p := p) (fun a => QuotientGroup.induction_on (C := fun a : Abelianization P => a ^ p = 1) a fun a =>
      (map_pow Abelianization.of a p).symm.trans ((congrArg Abelianization.of (ex a)).trans (map_one _))) (v := Abelianization.of (t y)) fun e => hn ((QuotientGroup.eq_one_iff _).1 e)
    exact hχ (toAdd_eq_zero.1 (s1 hy (fun z => (χ (Abelianization.of (t z))).toAdd) ⟨(lc.comp fun w => (χ (Abelianization.of w)).toAdd).continuous, fun x m => (m trivial).elim, fun a _ b _ => by simp⟩)))
  let t1 : N1 →* Subgroup.center P := (t.comp N1.subtype).codRestrict _ fun z => A z z.2
  have l1 : IsLocallyConstant t1 := IsLocallyConstant.desc t1 Subtype.val (lc.comp_continuous continuous_subtype_val) Subtype.val_injective
  by_contra hn
  have hy1 : y ∈ N1 := (s2 hy).2
  obtain ⟨χ, hχ⟩ := exists_zmod_character_ne_one (E := Subgroup.center P) (p := p) (fun a => Subtype.ext (by simpa using ex a.1)) (v := t1 ⟨y, hy1⟩) fun e => hn (MonoidHom.mem_ker.2 (congrArg Subtype.val e))
  obtain ⟨f, hf, ef⟩ := IR.exists_extension_of_additive_on_open c1.1 (fun z => (χ (t1 z)).toAdd) (l1.comp fun w => (χ w).toAdd).continuous fun a b => by simp
  exact hχ (toAdd_eq_zero.1 ((ef ⟨y, hy1⟩).symm.trans ((s2 hy).1 f hf)))
variable {k : MulAut Y.Q}
def classStabilizerSubgroup (O : Subgroup Y.Q) (cO : IsOpenCharacteristicSubgroup O) (s : Y.Q) : Subgroup (MulAut Y.Q) where
  carrier := {κ | Continuous κ ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l (κ s) = l s}
  mul_mem' := fun {a b} ha hb => ⟨ha.1.comp hb.1, fun l hl => (hb.2 _ (isForm_comp_of_isOpenInvariant hl ha.1 (Ke_of_Cr cO ha.1))).trans (ha.2 l hl)⟩
  one_mem' := ⟨continuous_id, fun _ _ => rfl⟩
  inv_mem' := fun {a} ha => ⟨continuous_inv_mulAut_of_t2 ha.1, fun l hl => by
    have := ha.2 _ (isForm_comp_of_isOpenInvariant hl (continuous_inv_mulAut_of_t2 ha.1) (Ke_of_Cr cO (continuous_inv_mulAut_of_t2 ha.1)))
    simpa using this.symm⟩
theorem fo_zpowers_sup_of_form_conj_fixed (c : Continuous k) (cO : IsOpenCharacteristicSubgroup O) {t : Y.Q} {m : ℕ} (m0 : m ≠ 0) (f : ∀ q : Y.Q, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ((k ^ m) (q * t * q⁻¹)) = l (q * t * q⁻¹)) :
    VirtuallySolubleAction.HomologyLineHasFiniteOrbit p (.zpowers k ⊔ In Y) O t := by
  have nO := normal_of_Cr cO
  have cj : ∀ q : Y.Q, Continuous (MulAut.conj q) := fun q => (hasMultiplier_conj_one q).1
  have nI : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨g q, by ext x; simp⟩⟩
  have hP : ∀ κ ∈ Subgroup.zpowers k ⊔ In Y, ∃ (z : ℤ) (q : Y.Q), κ = k ^ z * MulAut.conj q := fun κ hκ => by
    have : κ ∈ ((Subgroup.zpowers k ⊔ In Y : Subgroup _) : Set _) := hκ
    rw [Subgroup.mul_normal] at this
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := this
    exact ⟨z, q, rfl⟩
  have ck : ∀ z : ℤ, Continuous ⇑(k ^ z) := fun z => ((classStabilizerSubgroup (p := p) O cO 1).zpow_mem (x := k) ⟨c, fun l _ => by simp⟩ z).1
  have key : ∀ (z : ℤ) (q : Y.Q) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom O l → l ((k ^ z * MulAut.conj q) t) = l ((k ^ (z % m).toNat * MulAut.conj (q : Y.Q ⧸ O).out) t) := fun z q l hl => by
    have e1 : k ^ z = k ^ (z % m).toNat * (k ^ m) ^ (z / m) := by
      rw [← zpow_natCast k (z % m).toNat, Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_ne_zero.2 m0)), ← zpow_natCast k m, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
    have e2 := ((classStabilizerSubgroup (p := p) O cO (q * t * q⁻¹)).zpow_mem (x := k ^ m) ⟨continuous_coe_pow c m, f q⟩ (z / m)).2 _ (isForm_comp_of_isOpenInvariant hl (continuous_coe_pow c (z % m).toNat) (Ke_of_Cr cO (continuous_coe_pow c _)))
    have o : (q : Y.Q ⧸ O).out⁻¹ * q ∈ O := QuotientGroup.eq.1 (q : Y.Q ⧸ O).out_eq'
    have e3 := congrFun (form_comp_conj (isForm_comp_of_isOpenInvariant (isForm_comp_of_isOpenInvariant hl (continuous_coe_pow c (z % m).toNat) (Ke_of_Cr cO (continuous_coe_pow c _))) (cj (q : Y.Q ⧸ O).out) (Ke_of_Cr cO (cj _))) o) t
    simp only [Function.comp_apply, MulAut.conj_apply, MulAut.mul_apply] at e2 e3 ⊢
    rw [e1, MulAut.mul_apply, e2, ← e3]
    congr 2
    group
  refine ⟨(.zpowers k ⊔ In Y) ⊓ classStabilizerSubgroup (p := p) O cO t, inf_le_left, ?_, fun κ hκ => ⟨(Ke_of_Cr cO hκ.2.1).2, fun l l' hl hl' => ?_⟩⟩
  · have : Finite (Y.Q ⧸ O) := O.quotient_finite_of_isOpen cO.1
    have : NeZero m := ⟨m0⟩
    let P : Subgroup (MulAut Y.Q) := .zpowers k ⊔ In Y
    let g : Fin m × (Y.Q ⧸ O) → P ⧸ (P ⊓ classStabilizerSubgroup (p := p) O cO t).subgroupOf P := fun z =>
      QuotientGroup.mk ⟨k ^ (z.1 : ℕ) * MulAut.conj z.2.out, P.mul_mem (P.pow_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers k)) _) (Subgroup.mem_sup_right ⟨_, rfl⟩)⟩
    have sg : Function.Surjective g := fun x => by
      obtain ⟨⟨κ, hκ⟩, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨z, q, rfl⟩ := hP κ hκ
      have lt : (z % m).toNat < m := by
        have := Int.emod_lt_of_pos z (Nat.cast_pos.2 (Nat.pos_of_ne_zero m0))
        omega
      refine ⟨(⟨(z % m).toNat, lt⟩, (q : Y.Q ⧸ O)), QuotientGroup.eq.2 ?_⟩
      set ρ : MulAut Y.Q := k ^ (z % m).toNat * MulAut.conj (q : Y.Q ⧸ O).out with hρ
      have cρ : Continuous ρ := (continuous_coe_pow c _).comp (cj _)
      have hρP : ρ ∈ P := P.mul_mem (P.pow_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers k)) _) (Subgroup.mem_sup_right ⟨_, rfl⟩)
      refine Subgroup.mem_subgroupOf.2 ⟨P.mul_mem (P.inv_mem hρP) hκ, (continuous_inv_mulAut_of_t2 cρ).comp ((ck z).comp (cj q)), fun l hl => ?_⟩
      have := key z q _ (isForm_comp_of_isOpenInvariant hl (continuous_inv_mulAut_of_t2 cρ) (Ke_of_Cr cO (continuous_inv_mulAut_of_t2 cρ)))
      show l ((ρ⁻¹ * (k ^ z * MulAut.conj q)) t) = l t
      exact this.trans (congrArg l (ρ.symm_apply_apply t))
    have := Finite.of_surjective g sg
    exact Subgroup.index_ne_zero_of_finite
  · rw [zC_injective (hκ.2.2 _ (isForm_padicComplex_comp hl)), zC_injective (hκ.2.2 _ (isForm_padicComplex_comp hl'))]
end ProPGrothendieck.SO.U
