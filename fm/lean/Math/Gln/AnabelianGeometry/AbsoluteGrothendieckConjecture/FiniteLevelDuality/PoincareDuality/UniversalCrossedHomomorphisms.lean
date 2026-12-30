import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Statements

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Gen
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]

theorem lc_of2 {Y₁ Y₂ Z : Type} {f : Φ → Y₁} {g : Φ → Y₂} {h : Φ → Z}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (H : ∀ a b, f a = f b → g a = g b → h a = h b) : IsLocallyConstant h := by
  rw [IsLocallyConstant.iff_eventually_eq] at hf hg ⊢
  intro a
  filter_upwards [hf a, hg a] with b h1 h2 using H b a h1 h2

theorem isLocallyConstant_finset_sum {A ι : Type} [AddCommMonoid A] (s : Finset ι) (f : ι → Φ → A)
    (h : ∀ i, IsLocallyConstant (f i)) : IsLocallyConstant (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const (0 : A)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).comp₂ ih (· + ·)

theorem isLocallyConstant_quotient_mk_of_isOpen₃ (U : Subgroup Φ) (hU : IsOpen (U : Set Φ)) :
    IsLocallyConstant (fun g : Φ => (g : Φ ⧸ U)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have ho : IsOpen ((fun b => a⁻¹ * b) ⁻¹' (U : Set Φ)) :=
    hU.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with b hb
  exact (QuotientGroup.eq.2 hb).symm

def multiplicativeToTopHom {P : Type} [Group P] (f : Φ → P) (hf : ∀ a b, f (a * b) = f a * f b) :
    (⊤ : Subgroup Φ) →* P where
  toFun y := f y
  map_one' := by
    show f ((1 : (⊤ : Subgroup Φ)) : Φ) = 1
    rw [OneMemClass.coe_one]
    have h := hf 1 1
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  map_mul' a b := by
    show f ((a * b : (⊤ : Subgroup Φ)) : Φ) = f a * f b
    rw [Subgroup.coe_mul]
    exact hf a b

theorem multiplicativeToTopHom_lc {P : Type} [Group P] (f : Φ → P) (hf : ∀ a b, f (a * b) = f a * f b)
    (hl : IsLocallyConstant f) : IsLocallyConstant (multiplicativeToTopHom f hf) := by
  show IsLocallyConstant (fun y : (⊤ : Subgroup Φ) => f y)
  exact hl.comp_continuous continuous_subtype_val

variable {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)}

theorem locallyConstant_hom_unique_of_freeSystem (hx : FreeSys p ⊤ d x) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (f f' : Φ → P)
    (hf : ∀ a b, f (a * b) = f a * f b) (hf' : ∀ a b, f' (a * b) = f' a * f' b)
    (hl : IsLocallyConstant f) (hl' : IsLocallyConstant f') (hv : ∀ i, f (x i) = f' (x i)) :
    f = f' := by
  obtain ⟨t, _, hu⟩ := hx P hP (fun i => f (x i))
  have e1 := hu (multiplicativeToTopHom f hf) ⟨multiplicativeToTopHom_lc f hf hl, fun i => rfl⟩
  have e2 := hu (multiplicativeToTopHom f' hf') ⟨multiplicativeToTopHom_lc f' hf' hl', fun i => (hv i).symm⟩
  funext g
  exact congrArg (fun t : (⊤ : Subgroup Φ) →* P => t ⟨g, Subgroup.mem_top g⟩) (e1.trans e2.symm)

theorem exists_locallyConstant_hom_of_freeSystem (hx : FreeSys p ⊤ d x) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (α : Fin d → P) :
    ∃ f : Φ → P, (∀ a b, f (a * b) = f a * f b) ∧ IsLocallyConstant f ∧ ∀ i, f (x i) = α i := by
  obtain ⟨t, ⟨hl, hv⟩, _⟩ := hx P hP α
  refine ⟨fun g => t ⟨g, Subgroup.mem_top g⟩, fun a b => ?_, ?_, fun i => hv i⟩
  · rw [← map_mul]; rfl
  · exact hl.comp_continuous (continuous_id.subtype_mk fun g => Subgroup.mem_top g)

theorem finite_and_isPGroup_quotient_of_proP₃ (hP : ProP p Φ) (U : Subgroup Φ) [U.Normal] (hU : IsOpen (U : Set Φ)) :
    Finite (Φ ⧸ U) ∧ IsPGroup p (Φ ⧸ U) := by
  obtain ⟨n, hn⟩ := hP U hU inferInstance
  refine ⟨Subgroup.index_ne_zero_iff_finite.1 ?_, IsPGroup.of_card (n := n) ?_⟩
  · rw [hn]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  · rw [← Subgroup.index_eq_card]; exact hn
end Gen

section Semi
variable {Φ : Type} [Group Φ] (U : Subgroup Φ) [U.Normal]

def groupAlgebraLeftMulAction : Φ ⧸ U →* MulAut (Multiplicative (QuotientGroupAlgebra p U)) where
  toFun g :=
    { toFun := fun n => Multiplicative.ofAdd (MonoidAlgebra.single g (1 : ZMod p) * n.toAdd)
      invFun := fun n => Multiplicative.ofAdd (MonoidAlgebra.single g⁻¹ (1 : ZMod p) * n.toAdd)
      left_inv := fun n => by
        simp only [toAdd_ofAdd, ← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel,
          mul_one, ← MonoidAlgebra.one_def, one_mul, ofAdd_toAdd]
      right_inv := fun n => by
        simp only [toAdd_ofAdd, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel,
          mul_one, ← MonoidAlgebra.one_def, one_mul, ofAdd_toAdd]
      map_mul' := fun a b => by simp only [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := by
    ext n
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.one_apply, ← MonoidAlgebra.one_def,
      one_mul, ofAdd_toAdd]
  map_mul' a b := by
    ext n
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply, toAdd_ofAdd, ← mul_assoc,
      MonoidAlgebra.single_mul_single, mul_one]

theorem quotient_action_apply_eq_single_mul (g : Φ ⧸ U) (n : Multiplicative (QuotientGroupAlgebra p U)) :
    groupAlgebraLeftMulAction p U g n = Multiplicative.ofAdd (MonoidAlgebra.single g (1 : ZMod p) * n.toAdd) := rfl

abbrev groupAlgebraSemidirect := Multiplicative (QuotientGroupAlgebra p U) ⋊[groupAlgebraLeftMulAction p U] (Φ ⧸ U)

theorem groupAlgebraSemidirect_fin (hfin : Finite (Φ ⧸ U)) (hpg : IsPGroup p (Φ ⧸ U)) :
    Finite (groupAlgebraSemidirect p U) ∧ IsPGroup p (groupAlgebraSemidirect p U) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hN : Finite (Multiplicative (QuotientGroupAlgebra p U)) :=
    Finite.of_injective (fun u : Multiplicative (QuotientGroupAlgebra p U) => ⇑(Multiplicative.toAdd u).coeff)
      (fun a b h => by
        have := MonoidAlgebra.coeff_injective (DFunLike.coe_injective h)
        exact this)
  have hNp : IsPGroup p (Multiplicative (QuotientGroupAlgebra p U)) := fun n => ⟨1, by
    rw [pow_one, ← ofAdd_toAdd n, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul, ofAdd_zero]⟩
  have : Finite (groupAlgebraSemidirect p U) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine ⟨inferInstance, ?_⟩
  obtain ⟨a, ha⟩ := hNp.exists_card_eq
  obtain ⟨b, hb⟩ := hpg.exists_card_eq
  exact IsPGroup.of_card (n := a + b) (by rw [SemidirectProduct.card, ha, hb, pow_add])
end Semi

section Crossed
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
  {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)}

theorem crossed_exists (hP : ProP p Φ) (hx : FreeSys p ⊤ d x) (U : Subgroup Φ) [U.Normal]
    (hU : IsOpen (U : Set Φ)) (m : Fin d → QuotientGroupAlgebra p U) :
    ∃ c, Crossed p U c ∧ ∀ i, c (x i) = m i := by
  obtain ⟨hfin, hpg⟩ := finite_and_isPGroup_quotient_of_proP₃ p hP U hU
  obtain ⟨hSf, hS⟩ := groupAlgebraSemidirect_fin p U hfin hpg
  obtain ⟨f, hfm, hfl, hfv⟩ := exists_locallyConstant_hom_of_freeSystem p hx hS
    (fun i => (⟨Multiplicative.ofAdd (m i), ((x i : Φ) : Φ ⧸ U)⟩ : groupAlgebraSemidirect p U))
  have hr : (fun g => (f g).right) = (fun g : Φ => (g : Φ ⧸ U)) :=
    locallyConstant_hom_unique_of_freeSystem p hx hpg _ _ (fun a b => by simp only [hfm, SemidirectProduct.mul_right])
      (fun a b => QuotientGroup.mk_mul U a b) (hfl.comp (fun s : groupAlgebraSemidirect p U => s.right))
      (isLocallyConstant_quotient_mk_of_isOpen₃ U hU) (fun i => by show (f (x i)).right = _; rw [hfv])
  refine ⟨fun g => Multiplicative.toAdd (f g).left,
    ⟨hfl.comp (fun s : groupAlgebraSemidirect p U => Multiplicative.toAdd s.left), fun a b => ?_⟩,
    fun i => by show Multiplicative.toAdd (f (x i)).left = _; rw [hfv]; rfl⟩
  have h2 : (f a).right = (a : Φ ⧸ U) := congrFun hr a
  show Multiplicative.toAdd (f (a * b)).left = _
  rw [hfm a b, SemidirectProduct.mul_left, h2, toAdd_mul, quotient_action_apply_eq_single_mul, toAdd_ofAdd]
  rfl

theorem crossed_unique (hP : ProP p Φ) (hx : FreeSys p ⊤ d x) (U : Subgroup Φ) [U.Normal]
    (hU : IsOpen (U : Set Φ)) (c c' : Φ → QuotientGroupAlgebra p U) (hc : Crossed p U c) (hc' : Crossed p U c')
    (hv : ∀ i, c (x i) = c' (x i)) : c = c' := by
  obtain ⟨hfin, hpg⟩ := finite_and_isPGroup_quotient_of_proP₃ p hP U hU
  obtain ⟨hSf, hS⟩ := groupAlgebraSemidirect_fin p U hfin hpg
  have key : ∀ e : Φ → QuotientGroupAlgebra p U, Crossed p U e → ∀ a b,
      (⟨Multiplicative.ofAdd (e (a * b)), ((a * b : Φ) : Φ ⧸ U)⟩ : groupAlgebraSemidirect p U) =
        ⟨Multiplicative.ofAdd (e a), (a : Φ ⧸ U)⟩ * ⟨Multiplicative.ofAdd (e b), (b : Φ ⧸ U)⟩ := by
    intro e he a b
    ext
    · rw [SemidirectProduct.mul_left, quotient_action_apply_eq_single_mul, he.2]
      simp only [toAdd_ofAdd, ofAdd_add]
      rfl
    · rfl
  have hlc : ∀ e : Φ → QuotientGroupAlgebra p U, Crossed p U e →
      IsLocallyConstant (fun g => (⟨Multiplicative.ofAdd (e g), (g : Φ ⧸ U)⟩ : groupAlgebraSemidirect p U)) :=
    fun e he => lc_of2 he.1 (isLocallyConstant_quotient_mk_of_isOpen₃ U hU)
      (fun a b h1 h2 => congrArg₂ (fun u v => (⟨Multiplicative.ofAdd u, v⟩ : groupAlgebraSemidirect p U)) h1 h2)
  have := locallyConstant_hom_unique_of_freeSystem p hx hS
    (fun g => (⟨Multiplicative.ofAdd (c g), (g : Φ ⧸ U)⟩ : groupAlgebraSemidirect p U))
    (fun g => (⟨Multiplicative.ofAdd (c' g), (g : Φ ⧸ U)⟩ : groupAlgebraSemidirect p U))
    (key c hc) (key c' hc') (hlc c hc) (hlc c' hc') (fun i => by simp only [hv i])
  funext g
  have h := congrArg (fun s : groupAlgebraSemidirect p U => Multiplicative.toAdd s.left) (congrFun this g)
  simpa using h
end Crossed

theorem universalCrossedHomsExist_holds : universalCrossedHomsExist p := by
  unfold universalCrossedHomsExist
  intro Φ _ _ _ _ _ _ d x U _ hP hx hU
  choose dd hdd hdv using
    fun j : Fin d => crossed_exists p hP hx U hU (fun i => if i = j then 1 else 0)
  refine ⟨dd, hdd, fun i j => hdv j i, fun c hc => ?_⟩
  have hd : ∀ j g h, dd j (g * h) = dd j g + bar p U g * dd j h := fun j => (hdd j).2
  have hS : Crossed p U (fun g => ∑ j, dd j g * c (x j)) := by
    refine ⟨isLocallyConstant_finset_sum _ _ fun j => (hdd j).1.comp (· * c (x j)), fun a b => ?_⟩
    simp only [hd, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have := crossed_unique p hP hx U hU c _ hc hS (fun i => by simp [hdv])
  exact fun g => congrFun this g

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
