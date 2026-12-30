module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.EtaleCharts
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev ThetaPresentation.rootRing (P : ThetaPresentation g M) : Subalgebra ℤ P.quot :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.ideal (X (Sum.inr P.root))}

private theorem nonempty_algEquiv_of_countable {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [iL' : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (hLL' : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (hLL' ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (hLL'.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem isDomain_tensor_of_algEquiv {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [iC' : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem exists_common_denominator {ι : Type*} (s : Finset ι) (v : ι → BaseField g)
    (hv : ∀ i, v i ∈ modularField g M) :
    ∃ d ∈ modularSub g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ modularSub g M := by
  classical
  have hcl : ∀ y ∈ Subring.closure (modularSub g M : Set (BaseField g)), y ∈ modularSub g M :=
    fun y hy => (Subring.closure_le (t := (modularSub g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hd0, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hv a)
    by_cases hz0 : z = 0
    · refine ⟨d, hd, hd0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, hz0, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (hcl z hz), mul_ne_zero hd0 hz0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ hz0]; exact mul_mem hd (hcl y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (hcl z hz) (hds i hi)

private theorem linearIndependent_complex (hrat : ModularRational g M) {ι : Type} (v : ι → BaseField g)
    (hv : ∀ i, v i ∈ modularField g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {levelRoot M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, hd0, hds⟩ := exists_common_denominator s v hv
  have hF : ∀ i : s, ∃ F ∈ modularRing g M, algebraMap (BaseRing g) (BaseField g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F hFm hFeq using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (BaseRing g) (BaseField g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (BaseRing g) (BaseField g), hFeq,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {levelRoot M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left hd0
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := hrat s F hFm hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (BaseRing g) (BaseField g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem isDomain_tensor_of_embedding {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (hψi : Function.Injective ψ) (ev : S →+* H)
    (hev : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift hψi k = c)
    (hkey : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift hψi).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hψi a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift hψi (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let evA : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) evA fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift hψi k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have hmove : ∀ (c : A) (x : S),
      algebraMap A (FractionRing A) c • ((1 : FractionRing A) ⊗ₜ[A] x) = 1 ⊗ₜ (c • x) := by
    intro c x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hden : ∀ z : FractionRing A ⊗[A] S, ∃ b : A, b ≠ 0 ∧
      ∃ x : S, algebraMap A (FractionRing A) b • z = 1 ⊗ₜ x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) k
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨b, hb, x, hx⟩ := hz
      obtain ⟨b', hb', x', hx'⟩ := hw
      refine ⟨b * b', mul_ne_zero hb hb', b' • x + b • x', ?_⟩
      have e1 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • z =
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, hmove]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', hmove]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have hβi : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [hev h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have hβmem : ∀ z, β z ∈ F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      rw [hβ]
      refine mul_mem ?_ (hF x)
      obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      rw [IsFractionRing.lift_mk', map_div₀, hψ, hψ]
      exact div_mem (hF _) (hF _)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  let b := Module.Basis.ofVectorSpace (FractionRing A) (FractionRing A ⊗[A] S)
  have hliK : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 hβi)
  have hli' : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at hliK ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := hliK t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift hψi (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := hkey _ (fun i => hβmem (b i)) hli'
  let L := AlgHom.liftEquiv (FractionRing A) ℂ (FractionRing A ⊗[A] S) H β
  have hL : Function.Injective L := by
    classical
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    have hc : c = 0 := by
      apply linearIndependent_iff.1 hli
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [AlgHom.liftEquiv_tmul]
    simp [hc]
  have : IsDomain (ℂ ⊗[FractionRing A] (FractionRing A ⊗[A] S)) := Function.Injective.isDomain L hL
  exact (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing A) ℂ S).symm.toMulEquiv.isDomain _

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

private abbrev evalQuot : P.quot →ₐ[ℤ] BaseField g :=
  Ideal.kerLiftAlg (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g)

private theorem evalQuot_injective : Function.Injective P.evalQuot :=
  Ideal.kerLiftAlg_injective _

private theorem evalQuot_mk (G : MvPolynomial P.Index ℤ) :
    P.evalQuot (Ideal.Quotient.mk P.ideal G) = aeval P.allGen G :=
  Ideal.kerLiftAlg_mk _ _

private theorem evalQuot_mem (x : P.quot) : P.evalQuot x ∈ modularField g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [evalQuot_mk]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact modularSub_le_modularField g M
        (Subalgebra.mem_map.2 ⟨_, thetaNull_mem_modularRing M a, rfl⟩)
    · exact P.mem_field y

instance : P.ideal.IsPrime := RingHom.ker_isPrime (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g)

private def rootGen : P.rootRing := ⟨Ideal.Quotient.mk P.ideal (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem evalQuot_rootGen : P.evalQuot (P.rootGen : P.quot) = algebraMap ℂ (BaseField g) (levelRoot M) := by
  rw [rootGen, evalQuot_mk, aeval_X]
  exact P.gen_root

private theorem exists_pow_levelRoot : ∃ N : ℕ, 0 < N ∧ levelRoot M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [levelRoot]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [levelRoot]
    push_cast at h
    exact h

private theorem isIntegral_rootGen : IsIntegral ℤ (P.rootGen : P.quot) := by
  obtain ⟨N, hN, hζ⟩ := exists_pow_levelRoot (M := M)
  have h : (P.rootGen : P.quot) ^ N = 1 :=
    P.evalQuot_injective (by rw [map_pow, evalQuot_rootGen, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem rootRing_isIntegral : Algebra.IsIntegral ℤ P.rootRing :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.isIntegral_rootGen

private theorem injective_of_ringHom (φ : P.rootRing →+* ℂ) : Function.Injective φ := by
  have := P.rootRing_isIntegral
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem exists_std : ∃ ψ : P.rootRing →+* ℂ,
    ∀ a, algebraMap ℂ (BaseField g) (ψ a) = P.evalQuot (a : P.quot) := by
  let j := algebraMap ℂ (BaseField g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.rootRing, P.evalQuot (a : P.quot) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨levelRoot M, (P.evalQuot_rootGen).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.evalQuot : P.quot →+* BaseField g).comp P.rootRing.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem isDomain_std (hrat : ModularRational g M) (ψ : P.rootRing →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (BaseField g) (ψ a) = P.evalQuot (a : P.quot)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.rootRing] P.quot) := by
  have hψi : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.evalQuot_injective (by rw [← hψ, ← hψ, h]))
  refine isDomain_tensor_of_embedding ψ hψi (P.evalQuot : P.quot →+* BaseField g) P.evalQuot_injective
    hψ (modularField g M) P.evalQuot_mem (IntermediateField.adjoin ℚ {levelRoot M}) ?_
    (fun v hv hli => linearIndependent_complex hrat v hv hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.rootRing) hψi).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : levelRoot M ∈ E := by
    refine ⟨algebraMap P.rootRing (FractionRing P.rootRing) P.rootGen, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (BaseField g)).injective
    rw [hψ, evalQuot_rootGen]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end ThetaPresentation

theorem ThetaPresentation.isDomain_complex_tensor (hrat : ModularRational g M) (P : ThetaPresentation g M)
    (φ : P.rootRing →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.rootRing] P.quot) := by
  obtain ⟨ψ, hψ⟩ := P.exists_std
  have hstd := P.isDomain_std hrat ψ hψ
  have : Countable P.quot := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := nonempty_algEquiv_of_countable (A := P.rootRing) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (iL' := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.injective_of_ringHom φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.injective_of_ringHom ψ))
    hc rfl
  exact isDomain_tensor_of_algEquiv (iC := φ.toAlgebra) (iC' := ψ.toAlgebra) e

end AbcNumberFields.ThetaHeights
