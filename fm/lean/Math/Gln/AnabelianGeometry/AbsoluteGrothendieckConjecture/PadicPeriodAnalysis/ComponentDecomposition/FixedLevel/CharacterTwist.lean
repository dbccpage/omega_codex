import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def restrictedRepSubring : Subring S.Ainf where
  carrier := {x | hasRestrictedRepresentative S x}
  mul_mem' := fun hx hy => hasRep_mul S hx hy
  one_mem' := hasRep_one S
  add_mem' := fun hx hy => hasRep_add S hx hy
  zero_mem' := hasRep_zero S
  neg_mem' := fun hx => hasRep_neg S hx

def restrictedQuotientSeminorm : RingSeminorm (restrictedRepSubring S) where
  toFun x := S.qnorm x
  map_zero' := by
    show S.qnorm ((0 : restrictedRepSubring S) : S.Ainf) = 0
    rw [ZeroMemClass.coe_zero]
    exact qnorm_zero₂ S
  add_le' x y := by
    show S.qnorm ((x + y : restrictedRepSubring S) : S.Ainf) ≤ S.qnorm x + S.qnorm y
    rw [AddMemClass.coe_add]
    exact (qnorm_add S x.2 y.2).trans
      (max_le_add_of_nonneg (qnorm_nonneg S _) (qnorm_nonneg S _))
  neg' x := by
    show S.qnorm ((-x : restrictedRepSubring S) : S.Ainf) = S.qnorm x
    rw [NegMemClass.coe_neg]
    exact qnorm_neg₂ S _ x.2
  mul_le' x y := by
    show S.qnorm ((x * y : restrictedRepSubring S) : S.Ainf) ≤ S.qnorm x * S.qnorm y
    rw [MulMemClass.coe_mul]
    exact qnorm_mul S x.2 y.2

theorem restrictedQuotientSeminorm_apply (x : restrictedRepSubring S) : restrictedQuotientSeminorm S x = S.qnorm x := rfl

theorem snorm_eqR (x : restrictedRepSubring S) : S.snorm x = smoothingFun (restrictedQuotientSeminorm S) x := by
  unfold W4Base.snorm smoothingFun
  rw [← Equiv.iInf_comp Equiv.pnatEquivNat.symm]
  congr 1
  funext k
  rw [restrictedQuotientSeminorm_apply, SubmonoidClass.coe_pow]
  simp [Equiv.pnatEquivNat]

theorem snorm_add' {x y : S.Ainf} (hx : hasRestrictedRepresentative S x) (hy : hasRestrictedRepresentative S y) :
    S.snorm (x + y) ≤ max (S.snorm x) (S.snorm y) := by
  have h1 : restrictedQuotientSeminorm S 1 ≤ 1 := by
    rw [restrictedQuotientSeminorm_apply, OneMemClass.coe_one]
    exact qnorm_one_le₂ S
  have hna : IsNonarchimedean (restrictedQuotientSeminorm S) := by
    intro a b
    simp only [restrictedQuotientSeminorm_apply, AddMemClass.coe_add]
    exact qnorm_add S a.2 b.2
  have h := isNonarchimedean_smoothingFun (restrictedQuotientSeminorm S) h1 hna
    (⟨x, hx⟩ : restrictedRepSubring S) ⟨y, hy⟩
  rw [← snorm_eqR, ← snorm_eqR, ← snorm_eqR] at h
  simpa using h

theorem snorm_zero : S.snorm 0 = 0 := by
  have := snorm_C_mul S 0 (hasRep_zero S)
  rwa [mul_zero, norm_zero, zero_mul] at this

theorem hasRestrictedRepresentative_sum_and_snorm_le {ι : Type*} (s : Finset ι) (x : ι → S.Ainf)
    (hx : ∀ i ∈ s, hasRestrictedRepresentative S (x i)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, S.snorm (x i) ≤ B) :
    hasRestrictedRepresentative S (∑ i ∈ s, x i) ∧ S.snorm (∑ i ∈ s, x i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨hasRep_zero S, by rw [snorm_zero]; exact hB⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h2 := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha' := hx a (Finset.mem_insert_self a s)
    exact ⟨hasRep_add S ha' h2.1, (snorm_add' S ha' h2.1).trans
      (max_le (h a (Finset.mem_insert_self a s)) h2.2)⟩

def additiveCharValue {V : Type} [AddCommGroup V] (ζ : V →+ Additive Cpˣ) (v : V) : Cp :=
  ((Additive.toMul (ζ v) : Cpˣ) : Cp)

theorem additiveCharValue_add {V : Type} [AddCommGroup V] (ζ : V →+ Additive Cpˣ) (a b : V) :
    additiveCharValue ζ (a + b) = additiveCharValue ζ a * additiveCharValue ζ b := by
  simp [additiveCharValue]

theorem additiveCharValue_eq_one {V : Type} [AddCommGroup V] (ζ : V →+ Additive Cpˣ) {v : V}
    (h : ζ v = 0) : additiveCharValue ζ v = 1 := by
  simp [additiveCharValue, h]

theorem additiveCharValue_zero {V : Type} [AddCommGroup V] (ζ : V →+ Additive Cpˣ) :
    additiveCharValue ζ 0 = 1 :=
  additiveCharValue_eq_one ζ (map_zero ζ)

theorem additiveCharValue_neg_mul {V : Type} [AddCommGroup V] (ζ : V →+ Additive Cpˣ) (v : V) :
    additiveCharValue (-ζ) v * additiveCharValue ζ v = 1 := by
  simp [additiveCharValue]

theorem additiveCharValue_sub {V : Type} [AddCommGroup V] (ζ : V →+ Additive Cpˣ) (a b : V) :
    additiveCharValue ζ (a - b) = (additiveCharValue ζ b)⁻¹ * additiveCharValue ζ a := by
  simp [additiveCharValue, sub_eq_add_neg, mul_comm]

theorem additiveCharValue_norm {V : Type} [AddCommGroup V] (ζ : V →+ Additive Cpˣ) {v : V}
    (h : ∃ m : ℕ, 0 < m ∧ additiveCharValue ζ v ^ m = 1) : ‖additiveCharValue ζ v‖ = 1 := by
  obtain ⟨m, hm, hv⟩ := h
  have : ‖additiveCharValue ζ v‖ ^ m = 1 := by rw [← norm_pow, hv, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this

def charTwistMonoidHom (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) :
    Multiplicative (padicRationalSpace p S.h) →* AddMonoidAlgebra S.PS (padicRationalSpace p S.h) where
  toFun g := AddMonoidAlgebra.single g.toAdd (C (additiveCharValue ζ g.toAdd))
  map_one' := by rw [toAdd_one, additiveCharValue_zero, map_one]; rfl
  map_mul' g g' := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, additiveCharValue_add, map_mul]

def charTwistAlgHom (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) :
    AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →ₐ[S.PS] AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
  AddMonoidAlgebra.lift S.PS (AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (padicRationalSpace p S.h)
    (charTwistMonoidHom S ζ)

theorem charTwistAlgHom_single (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (a : padicRationalSpace p S.h) (f : S.PS) :
    charTwistAlgHom S ζ (AddMonoidAlgebra.single a f) =
      AddMonoidAlgebra.single a (C (additiveCharValue ζ a) * f) := by
  rw [charTwistAlgHom, AddMonoidAlgebra.lift_single]
  show f • AddMonoidAlgebra.single a (C (additiveCharValue ζ a)) = _
  rw [AddMonoidAlgebra.smul_single', mul_comm]

theorem charTwistAlgHom_coeff (ζ : padicRationalSpace p S.h →+ Additive Cpˣ)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h) :
    (charTwistAlgHom S ζ y).coeff a = C (additiveCharValue ζ a) * y.coeff a := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single b f =>
    rw [charTwistAlgHom_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]

theorem charTwistAlgHom_rel (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    {r : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hr : r ∈ S.rel) : charTwistAlgHom S ζ r = r := by
  obtain ⟨t, ht, rfl⟩ := hr
  rw [map_sub, charTwistAlgHom_single, charTwistAlgHom_single, additiveCharValue_eq_one ζ (hζ t ht),
    additiveCharValue_zero, map_one, one_mul, one_mul]

theorem charTwistAlgHom_span (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0) :
    Ideal.span S.rel ≤ (Ideal.span S.rel).comap (charTwistAlgHom S ζ).toRingHom := by
  rw [Ideal.span_le]
  intro r hr
  rw [SetLike.mem_coe, Ideal.mem_comap]
  show charTwistAlgHom S ζ r ∈ _
  rw [charTwistAlgHom_rel S ζ hζ hr]
  exact Ideal.subset_span hr

def charTwistQuotientHom (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0) :
    S.Ainf →+* S.Ainf :=
  Ideal.quotientMap (R := AddMonoidAlgebra S.PS (padicRationalSpace p S.h))
    (S := AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (Ideal.span S.rel) (charTwistAlgHom S ζ).toRingHom
    (charTwistAlgHom_span S ζ hζ)

theorem charTwistQuotientHom_mk (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    charTwistQuotientHom S ζ hζ (Ideal.Quotient.mk (Ideal.span S.rel) y) =
      Ideal.Quotient.mk (Ideal.span S.rel) (charTwistAlgHom S ζ y) :=
  Ideal.quotientMap_mk

theorem charTwistQuotientHom_mono (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (a : padicRationalSpace p S.h) (f : S.PS) :
    charTwistQuotientHom S ζ hζ (S.mono a f) = S.mono a (C (additiveCharValue ζ a) * f) := by
  unfold W4Base.mono
  rw [charTwistQuotientHom_mk, charTwistAlgHom_single]

theorem neg_triv (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0) :
    ∀ t ∈ S.T, (-ζ) t = 0 := by
  intro t ht
  rw [AddMonoidHom.neg_apply, hζ t ht, neg_zero]

theorem charTwistAlgHom_neg_tw (ζ : padicRationalSpace p S.h →+ Additive Cpˣ)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    charTwistAlgHom S (-ζ) (charTwistAlgHom S ζ y) = y := by
  apply AddMonoidAlgebra.coeff_injective
  ext a
  rw [charTwistAlgHom_coeff, charTwistAlgHom_coeff, ← mul_assoc, ← map_mul, additiveCharValue_neg_mul, map_one,
    one_mul]

theorem charTwistQuotientHom_neg_twQ (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (x : S.Ainf) :
    charTwistQuotientHom S (-ζ) (neg_triv S ζ hζ) (charTwistQuotientHom S ζ hζ x) = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [charTwistQuotientHom_mk, charTwistQuotientHom_mk, charTwistAlgHom_neg_tw]

theorem isRestrictedRepresentative_charTwistAlgHom (ζ : padicRationalSpace p S.h →+ Additive Cpˣ)
    {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : isRestrictedRepresentative S y) :
    isRestrictedRepresentative S (charTwistAlgHom S ζ y) := by
  intro a
  rw [charTwistAlgHom_coeff]
  exact mul_mem (C_mem_restricted_top S _) (hy a)

theorem repNorm_tw (ζ : padicRationalSpace p S.h →+ Additive Cpˣ)
    (hn : ∀ v, ‖additiveCharValue ζ v‖ = 1) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    S.repNorm (charTwistAlgHom S ζ y) = S.repNorm y := by
  simp only [W4Base.repNorm, charTwistAlgHom_coeff, gauss_C_mul₂, hn, one_mul]

theorem hasRep_twQ (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    {x : S.Ainf} (hx : hasRestrictedRepresentative S x) : hasRestrictedRepresentative S (charTwistQuotientHom S ζ hζ x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, isRestrictedRepresentative_charTwistAlgHom S ζ hy, (charTwistQuotientHom_mk S ζ hζ y).symm⟩

theorem qnorm_twQ_le (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (hn : ∀ v, ‖additiveCharValue ζ v‖ = 1) {x : S.Ainf} (hx : hasRestrictedRepresentative S x) :
    S.qnorm (charTwistQuotientHom S ζ hζ x) ≤ S.qnorm x := by
  have := le_mul_qnorm S hx zero_le_one (B := S.qnorm (charTwistQuotientHom S ζ hζ x))
    (fun y hy hyx => by
      rw [one_mul, ← repNorm_tw S ζ hn]
      exact qnorm_le_repNorm S (isRestrictedRepresentative_charTwistAlgHom S ζ hy) (by rw [← hyx, charTwistQuotientHom_mk]))
  rwa [one_mul] at this

theorem qnorm_twQ (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (hn : ∀ v, ‖additiveCharValue ζ v‖ = 1) {x : S.Ainf} (hx : hasRestrictedRepresentative S x) :
    S.qnorm (charTwistQuotientHom S ζ hζ x) = S.qnorm x := by
  refine le_antisymm (qnorm_twQ_le S ζ hζ hn hx) ?_
  have hn' : ∀ v, ‖additiveCharValue (-ζ) v‖ = 1 := by
    intro v
    have h := additiveCharValue_neg_mul ζ v
    have h2 := congrArg norm h
    rw [norm_mul, hn, mul_one, norm_one] at h2
    exact h2
  have := qnorm_twQ_le S (-ζ) (neg_triv S ζ hζ) hn'
    (hasRep_twQ S ζ hζ hx)
  rwa [charTwistQuotientHom_neg_twQ] at this

theorem snorm_twQ (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (hn : ∀ v, ‖additiveCharValue ζ v‖ = 1) {x : S.Ainf} (hx : hasRestrictedRepresentative S x) :
    S.snorm (charTwistQuotientHom S ζ hζ x) = S.snorm x := by
  unfold W4Base.snorm
  congr 1
  funext k
  rw [← map_pow, qnorm_twQ S ζ hζ hn (hasRep_pow S hx _)]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
