import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.GenericFlatness
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
section
open TensorProduct CategoryTheory
noncomputable section
namespace ModularityOverCMFields.GenericFibreRegularity

theorem exists_kill {S B : Type} [CommRing S] [IsDomain S] [CommRing B] [IsNoetherianRing B]
    (j : S →+* B) (a : B) (h : ∀ y, a * y = 0 → ∃ s, s ≠ 0 ∧ j s * y = 0) :
    ∃ s, s ≠ 0 ∧ ∀ y, a * y = 0 → j s * y = 0 := by
  classical
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (LinearMap.ker (LinearMap.mulLeft B a)))
  have key : ∀ U : Finset B, (∀ y ∈ U, a * y = 0) → ∃ s, s ≠ 0 ∧ ∀ y ∈ U, j s * y = 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_ne_zero, by simp⟩
    | insert x U _ ih =>
      intro hU
      obtain ⟨s, hs, hsU⟩ := ih fun y hy => hU y (Finset.mem_insert_of_mem hy)
      obtain ⟨t, ht, htx⟩ := h x (hU x (Finset.mem_insert_self _ _))
      refine ⟨s * t, mul_ne_zero hs ht, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [map_mul, mul_assoc, htx, mul_zero]
      · rw [map_mul, mul_right_comm, hsU y hy, zero_mul]
  obtain ⟨s, hs, hsT⟩ := key T fun y hy => by
    have : y ∈ LinearMap.ker (LinearMap.mulLeft B a) := hT ▸ Submodule.subset_span hy
    simpa using this
  refine ⟨s, hs, fun y hy => ?_⟩
  have hle : LinearMap.ker (LinearMap.mulLeft B a) ≤ LinearMap.ker (LinearMap.mulLeft B (j s)) := by
    rw [← hT, Submodule.span_le]
    intro y hy
    simpa using hsT y hy
  have := hle (show y ∈ LinearMap.ker (LinearMap.mulLeft B a) by simpa using hy)
  simpa using this

theorem core {S B L Q κ C : Type} [CommRing S] [CommRing B] [CommRing L] [Algebra S L]
    [AddCommGroup Q] [Module S Q] [Module.Flat S Q] [Field κ] [CommRing C]
    (j : S →+* B) (l : B →+* L) (hl : l.comp j = algebraMap S L) (a : B)
    (g : L →ₗ[S] Q) (hg : Function.Surjective g) (hex : ∀ x, g x = 0 ↔ ∃ y, x = l a * y)
    (hreg : Function.Injective fun x : L => l a * x)
    (φ : S →+* κ) (k : κ →+* C) (m : B →+* C) (e : L →+* C) (he : e.comp l = m)
    (h : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom j) (CommRingCat.ofHom k)
      (CommRingCat.ofHom m)) : IsSMulRegular C (m a) := by
  let _ : Algebra S κ := φ.toAlgebra
  let f : L →ₗ[S] L := LinearMap.mulLeft S (l a)
  have hexact : Function.Exact f g := fun x => by
    rw [hex x]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  have hinj : Function.Injective (f.lTensor κ) :=
    LinearMap.lTensor_injective_of_exact_of_flat g hg f hreg hexact κ
  have hD := CommRingCat.isPushout_tensorProduct S κ L
  let iL : CommRingCat.of κ ⟶ CommRingCat.of (κ ⊗[S] L) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom)
  let iR : CommRingCat.of B ⟶ CommRingCat.of (κ ⊗[S] L) :=
    CommRingCat.ofHom ((Algebra.TensorProduct.includeRight : L →ₐ[S] κ ⊗[S] L).toRingHom.comp l)
  have hw : ∀ x, k (φ x) = m (j x) := fun x => by
    have := congr_arg (fun t => t.hom x) h.w
    simpa using this
  have hlj : ∀ x, l (j x) = algebraMap S L x := fun x => RingHom.congr_fun hl x
  have w1 : CommRingCat.ofHom φ ≫ iL = CommRingCat.ofHom j ≫ iR := by
    ext x
    change (φ x) ⊗ₜ[S] (1 : L) = (1 : κ) ⊗ₜ[S] l (j x)
    rw [hlj, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    exact (mul_one _).symm
  let ι : CommRingCat.of C ⟶ CommRingCat.of (κ ⊗[S] L) := h.desc iL iR w1
  have w2 : CommRingCat.ofHom (algebraMap S κ) ≫ CommRingCat.ofHom k =
      CommRingCat.ofHom (algebraMap S L) ≫ CommRingCat.ofHom e := by
    ext x
    change k (φ x) = e (algebraMap S L x)
    rw [hw, ← hlj, ← he]
    rfl
  let r : CommRingCat.of (κ ⊗[S] L) ⟶ CommRingCat.of C := hD.desc _ _ w2
  have hr1 : iL ≫ r = CommRingCat.ofHom k := hD.inl_desc _ _ w2
  have hr2 : CommRingCat.ofHom (S := κ ⊗[S] L) Algebra.TensorProduct.includeRight.toRingHom ≫ r =
      CommRingCat.ofHom e := hD.inr_desc _ _ w2
  have hid : ι ≫ r = 𝟙 _ := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, hr1, Category.comp_id]
    · rw [← Category.assoc, h.inr_desc, Category.comp_id]
      change CommRingCat.ofHom l ≫ (CommRingCat.ofHom (S := κ ⊗[S] L)
        Algebra.TensorProduct.includeRight.toRingHom ≫ r) = _
      rw [hr2, ← he]
      rfl
  have hid' : ∀ c, r.hom (ι.hom c) = c := fun c => by
    have := congr_arg (fun t => t.hom c) hid
    simpa using this
  have hιm : ι.hom (m a) = (1 : κ) ⊗ₜ[S] l a := by
    exact congr_arg (fun t => t.hom a) (h.inr_desc iL iR w1)
  have hmul : ∀ z, f.lTensor κ z = ((1 : κ) ⊗ₜ[S] l a) * z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [f]
    | add x y hx hy => simp [hx, hy, mul_add]
  intro x y hxy
  have hxy' : m a * x = m a * y := hxy
  have h1 : ι.hom x = ι.hom y := hinj (by
    rw [hmul, hmul, ← hιm, ← map_mul, ← map_mul, hxy'])
  rw [← hid' x, ← hid' y, h1]

theorem loc_regular {B L : Type} [CommRing B] [CommRing L] [Algebra B L] (M : Submonoid B)
    [IsLocalization M L] (a : B) (ha : Function.Injective fun x : B => a * x) :
    Function.Injective fun x : L => algebraMap B L a * x := by
  have hflat : Module.Flat B L := IsLocalization.flat L M
  have hr : IsRegular a := ⟨fun x y h => ha h, fun x y h => ha (by simpa [mul_comm] using h)⟩
  have := Module.Flat.isSMulRegular_of_isRegular (M := L) hr
  intro x y h
  apply this
  simpa [Algebra.smul_def] using h

def quotMapL (S : Type) {B L : Type} [CommRing S] [CommRing B] [CommRing L] [Algebra S L] [Algebra B L]
    [Algebra S B] [IsScalarTower S B L] (a : B) : L →ₗ[S] L ⊗[B] (B ⧸ Ideal.span {a}) :=
  ((TensorProduct.mk B L (B ⧸ Ideal.span {a})).flip 1).restrictScalars S

theorem quotMapL_surj (S : Type) {B L : Type} [CommRing S] [CommRing B] [CommRing L] [Algebra S L]
    [Algebra B L] [Algebra S B] [IsScalarTower S B L] (a : B) : Function.Surjective (quotMapL S (L := L) a) := by
  intro z
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (TensorProduct.tensorQuotEquivQuotSMul L (Ideal.span {a}) z)
  refine ⟨x, ?_⟩
  have := TensorProduct.tensorQuotEquivQuotSMul_symm_mk (M := L) (Ideal.span {a}) x
  rw [hx, LinearEquiv.symm_apply_apply] at this
  exact this.symm

theorem quotMapL_zero (S : Type) {B L : Type} [CommRing S] [CommRing B] [CommRing L] [Algebra S L]
    [Algebra B L] [Algebra S B] [IsScalarTower S B L] (a : B) (x : L) :
    quotMapL S (L := L) a x = 0 ↔ ∃ y, x = algebraMap B L a * y := by
  have h1 : quotMapL S (L := L) a x = (TensorProduct.tensorQuotEquivQuotSMul L (Ideal.span {a})).symm
      (Submodule.Quotient.mk x) := (TensorProduct.tensorQuotEquivQuotSMul_symm_mk _ x).symm
  rw [h1, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩; exact ⟨y, Algebra.smul_def _ _⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, trivial, Algebra.smul_def _ _⟩

theorem away_regular {B B2 : Type} [CommRing B] [CommRing B2] [Algebra B B2] (t a : B)
    [IsLocalization.Away t B2] (h : ∀ y, a * y = 0 → t * y = 0) :
    Function.Injective fun x : B2 => algebraMap B B2 a * x := by
  have key : ∀ z : B2, algebraMap B B2 a * z = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨b, c⟩, hb⟩ := IsLocalization.surj (Submonoid.powers t) z
    have h0 : algebraMap B B2 (a * b) = 0 := by
      rw [map_mul, ← hb, ← mul_assoc, hz, zero_mul]
    obtain ⟨c', hc'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) B2 _).1 h0
    have h1 : t * (c' * b) = 0 := h _ (by rw [mul_left_comm]; exact hc')
    have h2 := congr_arg (algebraMap B B2) h1
    rw [map_mul, map_mul, map_zero,
      (IsLocalization.Away.algebraMap_isUnit t).mul_right_eq_zero,
      (IsLocalization.map_units B2 c').mul_right_eq_zero] at h2
    rw [h2] at hb
    exact (IsLocalization.map_units B2 c).mul_left_eq_zero.1 hb
  intro x y hxy
  have hxy' : algebraMap B B2 a * x = algebraMap B B2 a * y := hxy
  exact sub_eq_zero.1 (key _ (by rw [mul_sub, hxy', sub_self]))

end ModularityOverCMFields.GenericFibreRegularity
end
end
section
open TensorProduct
noncomputable section
namespace ModularityOverCMFields

theorem generic_fibre_regularity : UniformisedCompactification.RegularElementsStayRegular := by
  intro S B _ _ _ _ j a hj ha
  let _ : Algebra S B := j.toAlgebra
  have : Algebra.FiniteType S B := hj
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing S B
  obtain ⟨s0, hs0, hk⟩ := GenericFibreRegularity.exists_kill j a ha
  have hj0 : algebraMap S B = j := rfl
  let B2 := Localization.Away (j s0)
  have : Algebra.FiniteType B B2 := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (j s0)) B2
  have : Algebra.FiniteType S B2 := Algebra.FiniteType.trans (S := B) ‹_› ‹_›
  let a2 := algebraMap B B2 a
  have hreg2 : Function.Injective fun x : B2 => a2 * x := GenericFibreRegularity.away_regular (j s0) a hk
  obtain ⟨s1, hs1, hflat⟩ :=
    FermatProofs.S_Module_Flat_exists_ne_zero_flat_localization_tensorProduct.solution
      (A := S) (B := B2) (M := B2 ⧸ Ideal.span {a2})
  refine ⟨s0 * s1, mul_ne_zero hs0 hs1, ?_⟩
  intro κ _ _ φ hφ C _ k m hBC
  have hφ0 : φ s0 ≠ 0 := fun h => hφ (by rw [map_mul, h, zero_mul])
  have hφ1 : φ s1 ≠ 0 := fun h => hφ (by rw [map_mul, h, mul_zero])
  have hw : ∀ x, k (φ x) = m (j x) := fun x => by
    have := congr_arg (fun t => t.hom x) hBC.w
    simpa using this
  have hu0 : IsUnit (m (j s0)) := hw s0 ▸ (isUnit_iff_ne_zero.2 hφ0).map k
  let e1 : B2 →+* C := IsLocalization.Away.lift (j s0) hu0
  have he1 : ∀ b, e1 (algebraMap B B2 b) = m b := fun b => IsLocalization.Away.lift_eq (j s0) hu0 b
  have hs : ∀ x, algebraMap S B2 x = algebraMap B B2 (j x) := fun x =>
    IsScalarTower.algebraMap_apply S B B2 x
  have hu1 : IsUnit (e1 (algebraMap S B2 s1)) := by
    rw [hs, he1, ← hw]
    exact (isUnit_iff_ne_zero.2 hφ1).map k
  let L := Localization (Submonoid.powers (algebraMap S B2 s1))
  let e2 : L →+* C := IsLocalization.Away.lift (algebraMap S B2 s1) hu1
  have he2 : ∀ b, e2 (algebraMap B2 L b) = e1 b := fun b =>
    IsLocalization.Away.lift_eq (algebraMap S B2 s1) hu1 b
  let l : B →+* L := (algebraMap B2 L).comp (algebraMap B B2)
  have hl : l.comp j = algebraMap S L := by
    ext x
    change algebraMap B2 L (algebraMap B B2 (j x)) = algebraMap S L x
    rw [← hs, ← IsScalarTower.algebraMap_apply S B2 L]
  have he : e2.comp l = m := by
    ext b
    change e2 (algebraMap B2 L (algebraMap B B2 b)) = m b
    rw [he2, he1]
  have := hflat
  exact GenericFibreRegularity.core (L := L) (Q := L ⊗[B2] (B2 ⧸ Ideal.span {a2})) j l hl a
    (GenericFibreRegularity.quotMapL S a2) (GenericFibreRegularity.quotMapL_surj S a2) (GenericFibreRegularity.quotMapL_zero S a2)
    (GenericFibreRegularity.loc_regular (Submonoid.powers (algebraMap S B2 s1)) a2 hreg2) φ k m e2 he hBC

end ModularityOverCMFields
end
end
section
open TensorProduct Finset
noncomputable section
namespace ModularityOverCMFields.GenericFibreIntegrality

theorem exists_tensorProduct_equiv_of_isRingBaseChange {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] [Algebra S A] [Algebra S B]
    (k : A →+* C) (m : B →+* C) (h : UniformisedCompactification.IsRingBaseChange (algebraMap S A) (algebraMap S B) k m) :
    ∃ e : A ⊗[S] B ≃+* C, ∀ a b, e (a ⊗ₜ b) = k a * m b := by
  have T := CommRingCat.isPushout_tensorProduct S A B
  let I := T.isoIsPushout _ _ h
  have h1 : ∀ a : A, I.hom.hom (a ⊗ₜ 1) = k a := fun a =>
    congrArg (fun f => f.hom a) (T.inl_isoIsPushout_hom _ _ h)
  have h2 : ∀ b : B, I.hom.hom (1 ⊗ₜ b) = m b := fun b =>
    congrArg (fun f => f.hom b) (T.inr_isoIsPushout_hom _ _ h)
  refine ⟨I.commRingCatIsoToRingEquiv, fun a b => ?_⟩
  have : a ⊗ₜ[S] b = (a ⊗ₜ[S] (1 : B)) * ((1 : A) ⊗ₜ[S] b) := by simp
  rw [this, map_mul]
  exact congrArg₂ _ (h1 a) (h2 b)

def clo {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (k : A →+* C) (m : B →+* C) (W : AddSubmonoid B) :
    AddSubmonoid C := AddSubmonoid.closure {x | ∃ y, ∃ w ∈ W, x = k y * m w}

theorem mem_clo_top_of_isRingBaseChange {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] [Algebra S A] [Algebra S B]
    {k : A →+* C} {m : B →+* C} (h : UniformisedCompactification.IsRingBaseChange (algebraMap S A) (algebraMap S B) k m) (z : C) : z ∈ clo k m ⊤ := by
  obtain ⟨e, he⟩ := exists_tensorProduct_equiv_of_isRingBaseChange k m h
  obtain ⟨t, rfl⟩ := e.surjective z
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a b => rw [he]; exact AddSubmonoid.subset_closure ⟨a, b, trivial, rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

section core
variable {S B BC : Type} [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] [CommRing B] [Algebra S B]
  [CommRing BC]

theorem exists_ret : ∃ g : ℂ →ₗ[S] FractionRing S, g 1 = 1 := by
  letI := FractionRing.liftAlgebra S ℂ
  obtain ⟨g, hg⟩ := (Algebra.linearMap (FractionRing S) ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap (FractionRing S) ℂ).injective)
  refine ⟨g.restrictScalars S, ?_⟩
  have := LinearMap.congr_fun hg 1
  simpa using this

theorem tens_zero (x : B) (h : (1 : FractionRing S) ⊗ₜ[S] x = 0) : ∃ s : S, s ≠ 0 ∧ s • x = 0 := by
  have : IsLocalizedModule (nonZeroDivisors S) (TensorProduct.mk S (FractionRing S) B 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors S) (FractionRing S) _).2
      (TensorProduct.isBaseChange S B (FractionRing S))
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors S)
    (TensorProduct.mk S (FractionRing S) B 1)).1 h
  exact ⟨c, nonZeroDivisors.ne_zero c.2, hc⟩

def HasNumeratorIn (W : AddSubmonoid B) (T : FractionRing S ⊗[S] B) : Prop :=
  ∃ s : S, s ≠ 0 ∧ ∃ w ∈ W, s • T = (1 : FractionRing S) ⊗ₜ[S] w

theorem hasNumeratorIn_tmul (W : AddSubmonoid B) (hW : ∀ (s : S), ∀ w ∈ W, s • w ∈ W) (x : FractionRing S) (w : B) (hw : w ∈ W) :
    HasNumeratorIn W (x ⊗ₜ[S] w) := by
  obtain ⟨⟨u, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors S) x
  refine ⟨s, nonZeroDivisors.ne_zero s.2, u • w, hW u w hw, ?_⟩
  have e' : (s : S) • x = u • (1 : FractionRing S) := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]; exact e
  rw [TensorProduct.smul_tmul', e', TensorProduct.smul_tmul]

theorem hasNumeratorIn_add (W : AddSubmonoid B) (hW : ∀ (s : S), ∀ w ∈ W, s • w ∈ W) {T T' : FractionRing S ⊗[S] B}
    (h : HasNumeratorIn W T) (h' : HasNumeratorIn W T') : HasNumeratorIn W (T + T') := by
  obtain ⟨s, hs, w, hw, e⟩ := h
  obtain ⟨s', hs', w', hw', e'⟩ := h'
  refine ⟨s * s', mul_ne_zero hs hs', s' • w + s • w', add_mem (hW _ _ hw) (hW _ _ hw'), ?_⟩
  rw [smul_add, mul_comm, mul_smul, e, mul_comm, mul_smul, e', TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]

theorem core {kC : ℂ →+* BC} {mC : B →+* BC} (h : UniformisedCompactification.IsRingBaseChange (algebraMap S ℂ) (algebraMap S B) kC mC) (n : ℕ)
    (W : ℕ → AddSubmonoid B) (hW : ∀ i (s : S), ∀ w ∈ W i, s • w ∈ W i) (e : B) (t : ℕ → BC)
    (ht : ∀ i, i < n → t i ∈ clo kC mC (W i)) (h0 : mC e + ∑ i ∈ range n, t i = 0) :
    ∃ s : S, s ≠ 0 ∧ ∃ w : ℕ → B, (∀ i, i < n → w i ∈ W i) ∧ s • e + ∑ i ∈ range n, w i = 0 := by
  obtain ⟨g, hg⟩ := exists_ret (S := S)
  obtain ⟨E, hE⟩ := exists_tensorProduct_equiv_of_isRingBaseChange kC mC h
  let L : BC →+ FractionRing S ⊗[S] B :=
    ((TensorProduct.map g (LinearMap.id : B →ₗ[S] B)).toAddMonoidHom).comp (E.symm : BC ≃+* _).toAddEquiv.toAddMonoidHom
  have hL : ∀ y b, L (kC y * mC b) = g y ⊗ₜ[S] b := fun y b => by
    rw [← hE]
    show TensorProduct.map g LinearMap.id (E.symm (E (y ⊗ₜ b))) = _
    rw [RingEquiv.symm_apply_apply]; rfl
  have hQ : ∀ i, i < n → HasNumeratorIn (W i) (L (t i)) := fun i hi => by
    refine AddSubmonoid.closure_induction (motive := fun x _ => HasNumeratorIn (W i) (L x)) ?_ ?_ ?_ (ht i hi)
    · rintro _ ⟨y, w, hw, rfl⟩
      rw [hL]; exact hasNumeratorIn_tmul _ (hW i) _ _ hw
    · rw [map_zero]; exact ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
    · intro x y _ _ hx hy
      rw [map_add]; exact hasNumeratorIn_add _ (hW i) hx hy
  choose! s hs w hw hsw using hQ
  have hLe : L (mC e) = (1 : FractionRing S) ⊗ₜ[S] e := by
    have := hL 1 e
    rwa [map_one, one_mul, hg] at this
  let d : ℕ → S := fun i => ∏ l ∈ (range n).erase i, s l
  have hd : ∀ i, i < n → (∏ l ∈ range n, s l) • L (t i) = (1 : FractionRing S) ⊗ₜ[S] (d i • w i) := fun i hi => by
    rw [← Finset.mul_prod_erase _ _ (mem_range.2 hi), mul_comm, mul_smul, hsw i hi, TensorProduct.tmul_smul]
  have h1 : (1 : FractionRing S) ⊗ₜ[S] ((∏ l ∈ range n, s l) • e + ∑ i ∈ range n, d i • w i) = 0 := by
    have := congrArg (fun z => (∏ l ∈ range n, s l) • L z) h0
    simp only [map_add, map_sum, map_zero, smul_zero, smul_add, Finset.smul_sum, hLe] at this
    rw [Finset.sum_congr rfl fun i hi => hd i (mem_range.1 hi)] at this
    rw [TensorProduct.tmul_add, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    exact this
  obtain ⟨c, hc, e2⟩ := tens_zero _ h1
  refine ⟨c * ∏ l ∈ range n, s l, mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun i hi => hs i (mem_range.1 hi)),
    fun i => c • d i • w i, fun i hi => hW i _ _ (hW i _ _ (hw i hi)), ?_⟩
  rw [mul_smul, ← Finset.smul_sum, ← smul_add]
  exact e2
end core

end ModularityOverCMFields.GenericFibreIntegrality
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace ModularityOverCMFields.ComplexPointApproximation
open UnitarySimilitudeShimura.ExtensionOfPoints UnitarySimilitudeShimura.AutomorphicAmpleness

theorem seq_core (m : ℕ) {D : Type} [CommRing D] [Algebra ℂ D] [Algebra (MvPolynomial (Fin m) ℂ) D]
    [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) D] [IsDomain D] [FaithfulSMul (MvPolynomial (Fin m) ℂ) D]
    [Module.Finite (MvPolynomial (Fin m) ℂ) D] [Algebra.FiniteType ℂ D] (g : D) (hg : g ≠ 0) (χ : D →ₐ[ℂ] ℂ) :
    ∃ x : ℕ → (D →ₐ[ℂ] ℂ), (∀ n, x n g ≠ 0) ∧ ∀ b, Tendsto (fun n => x n b) atTop (𝓝 (χ b)) := by
  obtain ⟨e, h, he, hh⟩ := exists_mul_eq (A := MvPolynomial (Fin m) ℂ) hg
  obtain ⟨θ, hθ1, hθ2⟩ := sep (m := m) χ
  have hn : ∀ n : ℕ, ∃ y : D →ₐ[ℂ] ℂ, eval (pt m y) e ≠ 0 ∧ ‖pt m y - pt m χ‖ < 1 / (n + 1 : ℝ) ∧
      ‖y θ - χ θ‖ < 1 / (n + 1 : ℝ) := fun n => near θ χ e he _ (by positivity)
  choose y s1 s2 s3 using hn
  have hyg : ∀ n, y n g ≠ 0 := fun n h0 => s1 n (by rw [← pt_eval, ← hh, map_mul, h0, mul_zero])
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℂ D).FG)
  have hb : ∀ b : D, ∃ C : ℝ, ∀ n, ‖y n b‖ ≤ C := fun b => by
    obtain ⟨C, E, hC, hb⟩ := growth (m := m) b
    refine ⟨C * (1 + (‖pt m χ‖ + 1)) ^ E, fun n => (hb (y n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ E) hC)⟩
    have h1 : ‖pt m (y n)‖ ≤ ‖pt m χ‖ + ‖pt m (y n) - pt m χ‖ := by
      simpa using norm_add_le (pt m χ) (pt m (y n) - pt m χ)
    have h2 : 1 / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith [s2 n]
  choose C hC using hb
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_univ_pi fun s : S => isCompact_closedBall (0 : ℂ) (C s.1)).tendsto_subseq
    (x := fun n (s : S) => y n s.1) fun n s _ => by simpa using hC s.1 n
  have hconv : ∀ b : D, ∃ l, Tendsto (fun n => y (φ n) b) atTop (𝓝 l) := fun b => by
    have hb : b ∈ Algebra.adjoin ℂ (S : Set D) := by rw [hS]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact ⟨a ⟨x, hx⟩, (tendsto_pi_nhds.1 ha) ⟨x, hx⟩⟩
    | algebraMap r => exact ⟨r, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨l₁, h₁⟩ := hu
      obtain ⟨l₂, h₂⟩ := hv
      exact ⟨_, by simpa using h₁.add h₂⟩
    | mul u v _ _ hu hv =>
      obtain ⟨l₁, h₁⟩ := hu
      obtain ⟨l₂, h₂⟩ := hv
      exact ⟨_, by simpa using h₁.mul h₂⟩
  choose l hl using hconv
  let z : D →ₐ[ℂ] ℂ :=
    { toFun := l
      map_one' := tendsto_nhds_unique (hl 1) (by simp)
      map_mul' := fun u v => tendsto_nhds_unique (hl (u * v)) (by simpa using (hl u).mul (hl v))
      map_zero' := tendsto_nhds_unique (hl 0) (by simp)
      map_add' := fun u v => tendsto_nhds_unique (hl (u + v)) (by simpa using (hl u).add (hl v))
      commutes' := fun r => tendsto_nhds_unique (hl _) (by simp) }
  have hz : ∀ b, Tendsto (fun n => y (φ n) b) atTop (𝓝 (z b)) := hl
  have t0 : Tendsto (fun n : ℕ => 1 / ((φ n : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hpt : pt m z = pt m χ := funext fun q => by
    refine tendsto_nhds_unique (hz _) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (norm_le_pi_norm (pt m (y (φ n)) - pt m χ) q).trans (s2 (φ n)).le) t0
  have hth : z θ = 1 := by
    rw [← hθ1]
    refine tendsto_nhds_unique (hz _) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (s3 (φ n)).le) t0
  have hzχ : z = χ := hθ2 z hpt hth
  exact ⟨fun n => y (φ n), fun n => hyg _, fun b => hzχ ▸ hz b⟩

theorem dom_seq {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra.FiniteType ℂ D] (g : D) (hg : g ≠ 0)
    (χ : D →ₐ[ℂ] ℂ) :
    ∃ x : ℕ → (D →ₐ[ℂ] ℂ), (∀ n, x n g ≠ 0) ∧ ∀ b, Tendsto (fun n => x n b) atTop (𝓝 (χ b)) := by
  obtain ⟨m, P, hi, hf⟩ := exists_finite_inj_algHom_of_fg ℂ D
  let _ : Algebra (MvPolynomial (Fin m) ℂ) D := P.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) D := IsScalarTower.of_algebraMap_eq fun r => (P.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin m) ℂ) D := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have : Module.Finite (MvPolynomial (Fin m) ℂ) D := hf
  exact seq_core m g hg χ
end ModularityOverCMFields.ComplexPointApproximation

theorem UniformisedCompactification.tDens : UniformisedCompactification.OpenMeetingComponentsIsDense := by
  intro B _ _ _ G hG χ
  have : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal B)) (J := RingHom.ker χ) bot_le
  have : p.IsPrime := hp.1.1
  obtain ⟨g, hgG, hgp⟩ := hG p hp
  have : Algebra.FiniteType ℂ (B ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ p) (Ideal.Quotient.mkₐ_surjective ℂ p)
  obtain ⟨y, h1, h2⟩ := ModularityOverCMFields.ComplexPointApproximation.dom_seq (Ideal.Quotient.mk p g)
    (fun h => hgp (Ideal.Quotient.eq_zero_iff_mem.1 h))
    (Ideal.Quotient.liftₐ p χ fun a ha => hle ha)
  exact ⟨fun n => (y n).comp (Ideal.Quotient.mkₐ ℂ p), fun n => ⟨g, hgG, h1 n⟩, fun b => h2 (Ideal.Quotient.mk p b)⟩

end
end
section
open Polynomial
noncomputable section
namespace ModularityOverCMFields.GenericFibreIntegrality

theorem ext_dom {A B κ : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field κ] [IsAlgClosed κ]
    (m : A →+* B) (ρ : A →+* κ) (hm : Function.Injective m) (hρ : Function.Injective ρ) (hI : m.IsIntegral) :
    ∃ L : B →+* κ, L.comp m = ρ := by
  let _ := m.toAlgebra
  let _ := ρ.toAlgebra
  have : FaithfulSMul A κ := (faithfulSMul_iff_algebraMap_injective _ _).2 hρ
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).2 hm
  have hA : Algebra.IsAlgebraic A B := ⟨fun z => IsIntegral.isAlgebraic (hI z)⟩
  let L : B →ₐ[A] κ := IsAlgClosed.lift
  exact ⟨L, RingHom.ext fun a => L.commutes a⟩

theorem ext_int {A B κ : Type} [CommRing A] [CommRing B] [Field κ] [IsAlgClosed κ] (f : A →+* B)
    (hf : f.IsIntegral) (hi : Function.Injective f) (χ : A →+* κ) : ∃ ψ : B →+* κ, ψ.comp f = χ := by
  let _ := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  have hp : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) (⊥ : Ideal B) (by
    intro a ha
    have h0 : f a = 0 := ha
    have : a = 0 := hi (by rw [h0, map_zero])
    rw [this]; exact Ideal.zero_mem _)
  have e' : Q.comap f = RingHom.ker χ := e
  let m : A ⧸ RingHom.ker χ →+* B ⧸ Q := Ideal.quotientMap Q f e'.ge
  let ρ : A ⧸ RingHom.ker χ →+* κ := Ideal.Quotient.lift _ χ fun a ha => ha
  have hρ : Function.Injective ρ := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hm : Function.Injective m := Ideal.quotientMap_injective' e'.le
  have hI : m.IsIntegral := fun z => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨P, hP, h⟩ := hf b
    refine ⟨P.map (Ideal.Quotient.mk _), hP.map _, ?_⟩
    rw [eval₂_map]
    have : m.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk Q).comp f := Ideal.quotientMap_comp_mk _
    rw [this, ← hom_eval₂, h, map_zero]
  obtain ⟨L, hL⟩ := ext_dom m ρ hm hρ hI
  refine ⟨L.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 : L (m (Ideal.Quotient.mk _ a)) = ρ (Ideal.Quotient.mk _ a) := RingHom.congr_fun hL _
  exact h1

def AlgClosedPointExtension (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ s : S, s ≠ 0 → ∃ r : R, r ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ), ρ r ≠ 0 →
    ∃ φ : S →+* κ, φ s ≠ 0 ∧ φ.comp (algebraMap R S) = ρ

theorem AlgClosedPointExtension.trans {R A S : Type} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra A S]
    [Algebra R S] [IsScalarTower R A S] (h₁ : AlgClosedPointExtension R A) (h₂ : AlgClosedPointExtension A S) : AlgClosedPointExtension R S := by
  intro s hs
  obtain ⟨u, hu, H⟩ := h₂ s hs
  obtain ⟨r, hr, H'⟩ := h₁ u hu
  refine ⟨r, hr, fun κ _ _ ρ hρ => ?_⟩
  obtain ⟨φ₁, h1, e1⟩ := H' κ ρ hρ
  obtain ⟨φ₂, h2, e2⟩ := H κ φ₁ h1
  refine ⟨φ₂, h2, ?_⟩
  rw [IsScalarTower.algebraMap_eq R A S, ← RingHom.comp_assoc, e2, e1]

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]

theorem ext_alg {κ : Type} [Field κ] [IsAlgClosed κ] (t : S) (ht : Algebra.adjoin R {t} = ⊤) (P : R[X])
    (hP : aeval t P = 0) (ρ : R →+* κ) (hρ : ρ P.leadingCoeff ≠ 0) :
    ∃ φ : S →+* κ, φ.comp (algebraMap R S) = ρ := by
  have ha : P.leadingCoeff ≠ 0 := fun h => hρ (by rw [h, map_zero])
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  let M := Submonoid.powers P.leadingCoeff
  let Rm := Localization M
  let Sm := Localization (Algebra.algebraMapSubmonoid S M)
  have : IsLocalization (M.map (algebraMap R S)) Sm :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid S M) Sm)
  let m : Rm →+* Sm := IsLocalization.map Sm (algebraMap R S) M.le_comap_map
  have hmap : ∀ r, m (algebraMap R Rm r) = algebraMap S Sm (algebraMap R S r) := fun r =>
    IsLocalization.map_eq _ r
  have ht' : m.IsIntegralElem (algebraMap S Sm t) :=
    is_integral_localization_at_leadingCoeff (Rₘ := Rm) (Sₘ := Sm) (M := M) P hP (Submonoid.mem_powers _)
  have h1 : ∀ x : S, m.IsIntegralElem (algebraMap S Sm x) := by
    let _ := m.toAlgebra
    intro x
    have hx : x ∈ Algebra.adjoin R {t} := ht ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun y _ => IsIntegral Rm (algebraMap S Sm y)) ?_ ?_ ?_ ?_ hx
    · rintro y rfl; exact ht'
    · intro r
      have := isIntegral_algebraMap (R := Rm) (A := Sm) (x := algebraMap R Rm r)
      rwa [show algebraMap Rm Sm (algebraMap R Rm r) = _ from hmap r] at this
    · intro a b _ _ ha hb; rw [map_add]; exact ha.add hb
    · intro a b _ _ ha hb; rw [map_mul]; exact ha.mul hb
  have hint : m.IsIntegral := by
    let _ := m.toAlgebra
    intro z
    obtain ⟨⟨x, y⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid S M) z
    obtain ⟨c, hc, hy⟩ := y.2
    have hc1 : algebraMap R Rm c * IsLocalization.mk' Rm 1 (⟨c, hc⟩ : M) = 1 :=
      IsLocalization.mul_mk'_eq_mk'_of_mul .. |>.trans (by simp)
    have e2 : z = algebraMap S Sm x * m (IsLocalization.mk' Rm 1 (⟨c, hc⟩ : M)) := by
      have : m (algebraMap R Rm c) * m (IsLocalization.mk' Rm 1 (⟨c, hc⟩ : M)) = 1 := by
        rw [← map_mul, hc1, map_one]
      rw [hmap, hy] at this
      simp only at e
      rw [← e, mul_assoc, this, mul_one]
    rw [e2]
    exact IsIntegral.mul (h1 x) (isIntegral_algebraMap (R := Rm) (A := Sm))
  have hmi : Function.Injective m :=
    IsLocalization.map_injective_of_injective (M := M) (S := Rm) (Q := Sm) hinj
  have hu : ∀ y : M, IsUnit (ρ y) := by
    rintro ⟨y, k, rfl⟩
    exact (IsUnit.mk0 _ hρ).pow k |>.map (RingHom.id κ) |> fun h => by simpa using h
  obtain ⟨ψ, hψ⟩ := ext_int m hint hmi (IsLocalization.lift hu : Rm →+* κ)
  refine ⟨ψ.comp (algebraMap S Sm), RingHom.ext fun r => ?_⟩
  have h2 := RingHom.congr_fun hψ (algebraMap R Rm r)
  rw [RingHom.comp_apply, hmap, IsLocalization.lift_eq] at h2
  exact h2

theorem ext_one (t : S) (ht : Algebra.adjoin R {t} = ⊤) : AlgClosedPointExtension R S := by
  intro s hs
  by_cases h : IsAlgebraic R t
  · obtain ⟨P, hP0, hP⟩ := h
    have hsa : IsAlgebraic R s := by
      have hle : Algebra.adjoin R {t} ≤ Subalgebra.algebraicClosure R S :=
        Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨P, hP0, hP⟩)
      exact hle (ht ▸ Algebra.mem_top)
    obtain ⟨b, hb, c, e⟩ := hsa.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hs)
    refine ⟨P.leadingCoeff * b, mul_ne_zero (leadingCoeff_ne_zero.2 hP0) hb, fun κ _ _ ρ h => ?_⟩
    rw [map_mul] at h
    obtain ⟨φ, hφ⟩ := ext_alg t ht P hP ρ (left_ne_zero_of_mul h)
    refine ⟨φ, fun h0 => ?_, hφ⟩
    have h1 : ρ b = φ s * φ c := by rw [← hφ, RingHom.comp_apply, e, map_mul]
    exact right_ne_zero_of_mul h (by rw [h1, h0, zero_mul])
  · have hinj : Function.Injective (aeval t : R[X] →ₐ[R] S) := transcendental_iff_injective.1 h
    have hsurj : Function.Surjective (aeval t : R[X] →ₐ[R] S) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
      exact AlgHom.range_eq_top _ |>.1 ht
    let e : R[X] ≃ₐ[R] S := AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩
    obtain ⟨p, rfl⟩ := e.surjective s
    have hp : p ≠ 0 := fun h0 => hs (by rw [h0, map_zero])
    refine ⟨p.leadingCoeff, leadingCoeff_ne_zero.2 hp, fun κ _ _ ρ h => ?_⟩
    have hq : p.map ρ ≠ 0 := fun h0 => h (by
      have := congrArg (fun q => coeff q p.natDegree) h0
      simpa using this)
    obtain ⟨ξ, hξ⟩ : ∃ ξ, (p.map ρ).eval ξ ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hq (Polynomial.funext fun r => by simpa using hc r)
    refine ⟨(eval₂RingHom ρ ξ).comp (e.symm : S →+* R[X]), ?_, RingHom.ext fun r => ?_⟩
    · have : (e.symm : S →+* R[X]) (e p) = p := e.symm_apply_apply p
      rw [RingHom.comp_apply, this]
      simpa [eval_map] using hξ
    · have : (e.symm : S →+* R[X]) (algebraMap R S r) = C r := e.symm.commutes r
      rw [RingHom.comp_apply, RingHom.comp_apply, this]
      simp

theorem ext_gen {S : Type} [CommRing S] [IsDomain S] (T : Finset S) : ∀ (R : Type) [CommRing R] [IsDomain R]
    [Algebra R S] [FaithfulSMul R S], Algebra.adjoin R (T : Set S) = ⊤ → AlgClosedPointExtension R S := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro R _ _ _ _ h
    refine ext_one 0 (top_le_iff.1 (h ▸ Algebra.adjoin_mono ?_))
    simp
  | insert x T _ ih =>
    intro R _ _ _ _ h
    let A := Algebra.adjoin R ({x} : Set S)
    have hx : x ∈ A := Algebra.subset_adjoin rfl
    have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b e =>
      FaithfulSMul.algebraMap_injective R S (congrArg Subtype.val e)
    have hA : AlgClosedPointExtension R A := by
      refine ext_one (⟨x, hx⟩ : A) ?_
      have := Algebra.adjoin_adjoin_coe_preimage (R := R) (s := ({x} : Set S))
      rwa [show ((↑) : A → S) ⁻¹' {x} = {(⟨x, hx⟩ : A)} from by ext y; simp [Subtype.ext_iff]] at this
    have hB : AlgClosedPointExtension A S := by
      refine ih A ?_
      rw [Finset.coe_insert, Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin] at h
      exact Subalgebra.restrictScalars_injective R (h.trans (Subalgebra.restrictScalars_top R).symm)
    exact hA.trans hB

theorem chevalleyPointsOverGenericPoints_holds : UniformisedCompactification.ChevalleyPointsOverGenericPoints := by
  intro R S _ _ _ _ _ _ _ s hs
  obtain ⟨T, hT⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R S).FG)
  exact ext_gen T R hT s hs

end ModularityOverCMFields.GenericFibreIntegrality
end
end
section
open TensorProduct Finset EtaleDuality.IntegralClosureOfIdeal
noncomputable section

theorem UniformisedCompactification.integral_over_ideal_pow_iff {R : Type} [CommRing R] (I : Ideal R) (M : ℕ) (a : R) :
    EtaleDuality.IsIntegralOverIdealPow I M a ↔ ∃ (n : ℕ) (c : ℕ → R), (∀ i, i < n → c i ∈ I ^ ((n - i) * M)) ∧
      a ^ n + ∑ i ∈ range n, c i * a ^ i = 0 :=
  ⟨exists_eqn, fun ⟨n, c, hc, e⟩ => of_eqn n c hc e⟩

theorem UniformisedCompactification.integral_over_ideal_pow_map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') {I : Ideal R} {M : ℕ} {a : R}
    (h : EtaleDuality.IsIntegralOverIdealPow I M a) : EtaleDuality.IsIntegralOverIdealPow (I.map ψ) M (ψ a) := map_int ψ I _ M a le_rfl h

namespace ModularityOverCMFields.GenericFibreIntegrality

theorem isRingBaseChange_comm {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] {φ : S →+* A} {j : S →+* B}
    {k : A →+* C} {m : B →+* C} (h : UniformisedCompactification.IsRingBaseChange φ j k m) : m.comp j = k.comp φ :=
  (congrArg CommRingCat.Hom.hom h.w).symm

theorem map_eval {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] {σ : Type} {φ : S →+* A}
    {j : S →+* B} {k : A →+* C} {m : B →+* C} (hw : m.comp j = k.comp φ) (r : σ → B) (f : MvPolynomial σ S) :
    MvPolynomial.eval₂Hom k (fun i => m (r i)) (MvPolynomial.map φ f) = m (MvPolynomial.eval₂Hom j r f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using (RingHom.congr_fun hw a).symm
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']

theorem mul_mem_clo_ideal {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {k : A →+* C} {m : B →+* C} (J : Ideal B)
    {z x : C} (hz : z ∈ clo k m ⊤) (hx : x ∈ clo k m J.toAddSubmonoid) : z * x ∈ clo k m J.toAddSubmonoid := by
  refine AddSubmonoid.closure_induction (motive := fun x _ => z * x ∈ clo k m J.toAddSubmonoid) ?_ ?_ ?_ hx
  · rintro _ ⟨y, w, hw, rfl⟩
    refine AddSubmonoid.closure_induction (motive := fun z _ => z * (k y * m w) ∈ clo k m J.toAddSubmonoid) ?_ ?_ ?_ hz
    · rintro _ ⟨y', b, -, rfl⟩
      refine AddSubmonoid.subset_closure ⟨y' * y, b * w, J.mul_mem_left b hw, ?_⟩
      rw [map_mul, map_mul]; ring
    · rw [zero_mul]; exact zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact add_mem ha hb
  · rw [mul_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb

section
variable {S B BC : Type} [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] [CommRing B] [Algebra S B]
  [CommRing BC] {kC : ℂ →+* BC} {mC : B →+* BC}

theorem mem_clo_of_mem_ideal_map (h : UniformisedCompactification.IsRingBaseChange (algebraMap S ℂ) (algebraMap S B) kC mC) (J : Ideal B) {x : BC}
    (hx : x ∈ J.map mC) : x ∈ clo kC mC J.toAddSubmonoid := by
  refine Submodule.span_induction (p := fun x _ => x ∈ clo kC mC J.toAddSubmonoid) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    exact AddSubmonoid.subset_closure ⟨1, w, hw, by simp⟩
  · exact zero_mem _
  · intro a b _ _ ha hb; exact add_mem ha hb
  · intro z a _ ha; exact mul_mem_clo_ideal J (mem_clo_top_of_isRingBaseChange h z) ha

theorem int_eqn (h : UniformisedCompactification.IsRingBaseChange (algebraMap S ℂ) (algebraMap S B) kC mC) (I : Ideal B) (M : ℕ) (a : B)
    (hI : EtaleDuality.IsIntegralOverIdealPow (I.map mC) M (mC a)) : ∃ s : S, s ≠ 0 ∧ ∃ (n : ℕ) (z : ℕ → B),
      (∀ i, i < n → z i ∈ I ^ ((n - i) * M)) ∧ s • a ^ n + ∑ i ∈ range n, z i * a ^ i = 0 := by
  obtain ⟨n, c, hc, e⟩ := exists_eqn hI
  let L : ℕ → Ideal B := fun i => I ^ ((n - i) * M) * Ideal.span {a ^ i}
  obtain ⟨s, hs, w, hw, e2⟩ := core h n (fun i => (L i).toAddSubmonoid)
    (fun i s w hw => Submodule.smul_of_tower_mem (L i) s hw) (a ^ n) (fun i => c i * mC a ^ i)
    (fun i hi => mem_clo_of_mem_ideal_map h (L i) (by
      rw [Ideal.map_mul, Ideal.map_pow]
      refine Ideal.mul_mem_mul (hc i hi) ?_
      rw [← map_pow]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))
    (by rw [map_pow]; exact e)
  choose! z hz hz' using fun i (hi : i < n) => Ideal.mem_mul_span_singleton.1 (hw i hi)
  refine ⟨s, hs, n, z, hz, ?_⟩
  rw [Finset.sum_congr rfl fun i hi => hz' i (mem_range.1 hi)]
  exact e2

theorem fin_eqn (h : UniformisedCompactification.IsRingBaseChange (algebraMap S ℂ) (algebraMap S B) kC mC) {σ : Type} (r : σ → B) (b : B)
    (hb : (MvPolynomial.eval₂Hom kC fun i => mC (r i)).IsIntegralElem (mC b)) :
    ∃ s : S, s ≠ 0 ∧ ∃ (n : ℕ) (f : ℕ → MvPolynomial σ S),
      s • b ^ n + ∑ i ∈ range n, MvPolynomial.eval₂Hom (algebraMap S B) r (f i) * b ^ i = 0 := by
  obtain ⟨P, hP, e⟩ := hb
  let g := MvPolynomial.eval₂Hom (algebraMap S B) r
  let F := MvPolynomial.eval₂Hom kC fun i => mC (r i)
  have hw := isRingBaseChange_comm h
  let W : ℕ → AddSubmonoid B := fun i => AddMonoidHom.mrange ((AddMonoidHom.mulRight (b ^ i)).comp g.toAddMonoidHom)
  have hmem : ∀ i f, g f * b ^ i ∈ W i := fun i f => ⟨f, rfl⟩
  have hcl : ∀ i p, F p * mC b ^ i ∈ clo kC mC (W i) := fun i p => by
    induction p using MvPolynomial.induction_on' with
    | monomial u y =>
      refine AddSubmonoid.subset_closure ⟨y, _, hmem i (MvPolynomial.monomial u 1), ?_⟩
      have : F (MvPolynomial.monomial u y) = kC y * mC (g (MvPolynomial.monomial u 1)) := by
        have e1 : F (MvPolynomial.map (algebraMap S ℂ) (MvPolynomial.monomial u 1)) =
            mC (g (MvPolynomial.monomial u 1)) := map_eval hw r _
        have e3 : (MvPolynomial.monomial u y : MvPolynomial σ ℂ) = MvPolynomial.C y * MvPolynomial.monomial u 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [← e1, MvPolynomial.map_monomial, map_one, e3, map_mul]
        congr 1
        simp [F]
      rw [this, map_mul, map_pow, mul_assoc]
    | add p q hp hq => rw [map_add, add_mul]; exact add_mem hp hq
  obtain ⟨s, hs, w, hw', e2⟩ := core h P.natDegree W (fun i s w hw => by
      obtain ⟨f, rfl⟩ := hw
      have : s • ((AddMonoidHom.mulRight (b ^ i)).comp g.toAddMonoidHom) f = g (MvPolynomial.C s * f) * b ^ i := by
        simp [g, Algebra.smul_def, mul_assoc]
      rw [this]; exact hmem i _) (b ^ P.natDegree) (fun i => F (P.coeff i) * mC b ^ i)
    (fun i _ => hcl i _) (by
      have e' : Polynomial.eval₂ F (mC b) P = 0 := e
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul, add_comm] at e'
      rw [map_pow]; exact e')
  choose! f hf using fun i (hi : i < P.natDegree) => hw' i hi
  refine ⟨s, hs, P.natDegree, f, ?_⟩
  have hsum : ∑ i ∈ range P.natDegree, g (f i) * b ^ i = ∑ i ∈ range P.natDegree, w i :=
    Finset.sum_congr rfl fun i hi => hf i (mem_range.1 hi)
  show s • b ^ P.natDegree + ∑ i ∈ range P.natDegree, g (f i) * b ^ i = 0
  rw [hsum]
  exact e2

theorem generic_fibre_integral_over_ideal (h : UniformisedCompactification.IsRingBaseChange (algebraMap S ℂ) (algebraMap S B) kC mC) (I : Ideal B) (M : ℕ) (a : B)
    (hI : EtaleDuality.IsIntegralOverIdealPow (I.map mC) M (mC a)) : UniformisedCompactification.HoldsGenericallyOnBase S fun κ _ φ => ∀ (C : Type) [CommRing C] (k : κ →+* C)
      (m : B →+* C), m.comp (algebraMap S B) = k.comp φ → EtaleDuality.IsIntegralOverIdealPow (I.map m) M (m a) := by
  obtain ⟨s, hs, n, z, hz, e⟩ := int_eqn h I M a hI
  refine ⟨s, hs, fun κ _ _ φ hφ C _ k m hm => ?_⟩
  have hu : k (φ s)⁻¹ * m (algebraMap S B s) = 1 := by
    rw [← RingHom.comp_apply m, hm, RingHom.comp_apply, ← map_mul, inv_mul_cancel₀ hφ, map_one]
  refine of_eqn n (fun i => k (φ s)⁻¹ * m (z i)) (fun i hi => Ideal.mul_mem_left _ _ ?_) ?_
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hz i hi)
  · have e2 := congrArg (fun x => k (φ s)⁻¹ * m x) e
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, mul_zero, mul_add, Algebra.smul_def,
      Finset.mul_sum, ← mul_assoc, hu, one_mul] at e2
    exact e2

theorem generic_fibre_finite_eval [Algebra.FiniteType S B] (h : UniformisedCompactification.IsRingBaseChange (algebraMap S ℂ) (algebraMap S B) kC mC) {M : ℕ}
    (r : Fin M → B) (hF : (MvPolynomial.eval₂Hom kC fun i => mC (r i)).Finite) :
    UniformisedCompactification.HoldsGenericallyOnBase S fun κ _ φ => ∀ (C : Type) [CommRing C] (k : κ →+* C) (m : B →+* C),
      UniformisedCompactification.IsRingBaseChange φ (algebraMap S B) k m → (MvPolynomial.eval₂Hom k fun i => m (r i)).Finite := by
  classical
  have hI := hF.to_isIntegral
  choose sb hsb nb fb eb using fun b => fin_eqn h r b (hI (mC b))
  obtain ⟨T, hT⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra S B).FG)
  refine ⟨∏ b ∈ T, sb b, Finset.prod_ne_zero_iff.2 fun b _ => hsb b, fun κ _ _ φ hφ C _ k m hbc => ?_⟩
  let _ := φ.toAlgebra
  have hbc' : UniformisedCompactification.IsRingBaseChange (algebraMap S κ) (algebraMap S B) k m := hbc
  have hw := isRingBaseChange_comm hbc
  let Fk := MvPolynomial.eval₂Hom k fun i => m (r i)
  have hC : ∀ y, Fk (MvPolynomial.C y) = k y := fun y => by simp [Fk]
  have hT' : ∀ b ∈ T, Fk.IsIntegralElem (m b) := fun b hb => by
    have hφb : φ (sb b) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff] at hφ; exact hφ b hb
    let d : ℕ → MvPolynomial (Fin M) κ := fun i => MvPolynomial.C (φ (sb b))⁻¹ * MvPolynomial.map φ (fb b i)
    refine ⟨_, monic_aux (nb b) d, ?_⟩
    have hu : k (φ (sb b))⁻¹ * m (algebraMap S B (sb b)) = 1 := by
      rw [← RingHom.comp_apply m, hw, RingHom.comp_apply, ← map_mul, inv_mul_cancel₀ hφb, map_one]
    have hFd : ∀ i, Fk (d i) = k (φ (sb b))⁻¹ * m (MvPolynomial.eval₂Hom (algebraMap S B) r (fb b i)) := fun i => by
      have e1 : Fk (MvPolynomial.map φ (fb b i)) = m (MvPolynomial.eval₂Hom (algebraMap S B) r (fb b i)) :=
        map_eval hw r _
      simp only [d, map_mul, hC, e1]
    have e2 := congrArg (fun x => k (φ (sb b))⁻¹ * m x) (eb b)
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, mul_zero, mul_add, Algebra.smul_def,
      Finset.mul_sum, ← mul_assoc, hu, one_mul] at e2
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hFd]
    exact e2
  have hK : ∀ y, Fk.IsIntegralElem (k y) := fun y => by
    rw [← hC]; exact Fk.isIntegralElem_map
  have hB : ∀ x : B, Fk.IsIntegralElem (m x) := fun x => by
    have hx : x ∈ Algebra.adjoin S (T : Set B) := hT ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun y _ => Fk.IsIntegralElem (m y)) (fun y hy => hT' y hy)
      (fun s => ?_) (fun a b _ _ ha hb => ?_) (fun a b _ _ ha hb => ?_) hx
    · have : m (algebraMap S B s) = k (φ s) := RingHom.congr_fun hw s
      rw [this]; exact hK _
    · rw [map_add]; exact RingHom.IsIntegralElem.add _ ha hb
    · rw [map_mul]; exact RingHom.IsIntegralElem.mul _ ha hb
  have hAll : Fk.IsIntegral := fun z => by
    refine AddSubmonoid.closure_induction (motive := fun z _ => Fk.IsIntegralElem z) ?_ ?_ ?_ (mem_clo_top_of_isRingBaseChange hbc' z)
    · rintro _ ⟨y, b, -, rfl⟩; exact RingHom.IsIntegralElem.mul _ (hK y) (hB b)
    · exact Fk.isIntegralElem_zero
    · intro a b _ _ ha hb; exact RingHom.IsIntegralElem.add _ ha hb
  have hk : k.FiniteType := by
    obtain ⟨e, he⟩ := exists_tensorProduct_equiv_of_isRingBaseChange k m hbc'
    have h1 : (algebraMap κ (κ ⊗[S] B)).FiniteType := RingHom.finiteType_algebraMap.2 inferInstance
    have h2 : k = (e : κ ⊗[S] B →+* C).comp (algebraMap κ (κ ⊗[S] B)) := RingHom.ext fun y => by
      have := he y 1
      simpa [Algebra.TensorProduct.algebraMap_apply] using this.symm
    rw [h2]
    exact h1.comp_surjective e.surjective
  have hk' : (Fk.comp MvPolynomial.C).FiniteType := by
    have : Fk.comp MvPolynomial.C = k := RingHom.ext hC
    rwa [this]
  exact hAll.to_finite (RingHom.FiniteType.of_comp_finiteType hk')
end

end ModularityOverCMFields.GenericFibreIntegrality

theorem ModularityOverCMFields.generic_fibre_integrality : UniformisedCompactification.IntegralityDescendsFromComplex := by
  intro S _ _ _ _ _ B BC _ _ j kC mC h
  letI := j.toAlgebra
  exact ⟨fun I M a hI => ModularityOverCMFields.GenericFibreIntegrality.generic_fibre_integral_over_ideal h I M a hI, fun M r hj hF => by
    haveI : Algebra.FiniteType S B := hj
    exact ModularityOverCMFields.GenericFibreIntegrality.generic_fibre_finite_eval h r hF⟩

theorem ModularityOverCMFields.generic_fibre_chevalley : UniformisedCompactification.ChevalleyPointsOverGenericPoints := ModularityOverCMFields.GenericFibreIntegrality.chevalleyPointsOverGenericPoints_holds

end
end
