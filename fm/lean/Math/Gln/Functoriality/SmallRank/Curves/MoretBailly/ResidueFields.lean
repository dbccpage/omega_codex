import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceEvaluation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceExtensions.ComapValuationSubring
import Gln.Functoriality.SmallRank.Curves.MoretBailly.Defs
section
open TensorProduct
noncomputable section
namespace MoretBaillyTheory.IntegralExtensionResidueFields

theorem quot_int (K B R : Type) [Field K] [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [Algebra B R]
    [IsScalarTower K B R] [Algebra.FiniteType K B] [Algebra.IsIntegral B R] (m : Ideal R) [m.IsMaximal] :
    Algebra.IsIntegral K (R ⧸ m) := by
  have hn : (m.comap (algebraMap B R)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  let g : B →ₐ[K] R ⧸ m := (Ideal.Quotient.mkₐ K m).comp (IsScalarTower.toAlgHom K B R)
  have hk : m.comap (algebraMap B R) ≤ RingHom.ker g := by
    intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 hb
  let n := m.comap (algebraMap B R)
  let _ := Ideal.Quotient.field n
  have hfin : Module.Finite K (B ⧸ n) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ n)
  let g' : (B ⧸ n) →ₐ[K] R ⧸ m := Ideal.Quotient.liftₐ n g (fun b hb => hk hb)
  have hb : ∀ b : B, IsIntegral K (g b) := by
    intro b
    have h1 : IsIntegral K (Ideal.Quotient.mk n b) := Algebra.IsIntegral.isIntegral _
    have h2 := h1.map g'
    have e : g' (Ideal.Quotient.mk n b) = g b := rfl
    rwa [e] at h2
  refine ⟨fun x => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  let G := (integralClosure K (R ⧸ m))
  have hr : IsIntegral B r := Algebra.IsIntegral.isIntegral r
  let _ : Algebra G.toSubring (R ⧸ m) := inferInstance
  have h3 : IsIntegral G (Ideal.Quotient.mk m r) := by
    refine IsIntegral.map_of_comp_eq (R := B) (S := R) (T := G) (U := R ⧸ m)
      ((g.codRestrict G (fun b => hb b)) : B →+* G) (Ideal.Quotient.mk m) ?_ hr
    ext b
    rfl
  exact isIntegral_trans (A := G) _ h3

theorem exists_psi (K Kb B R : Type) [Field K] [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra K R] [Algebra B R] [IsScalarTower K B R] [Algebra.FiniteType K B] [Algebra.IsIntegral B R]
    (f : R) (hf : ¬ IsUnit f) : ∃ ψ : R →ₐ[K] Kb, ψ f = 0 := by
  have hne : Ideal.span {f} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have := quot_int K B R m
  let _ := Ideal.Quotient.field m
  have : Algebra.IsAlgebraic K (R ⧸ m) := inferInstance
  haveI : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  let l : (R ⧸ m) →ₐ[K] Kb := IsAlgClosed.lift
  refine ⟨l.comp (Ideal.Quotient.mkₐ K m), ?_⟩
  have : Ideal.Quotient.mk m f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self f))
  simp [this]

section core
variable {K k M' R : Type} [Field K] [Field k] [Algebra K k] [Field M'] [Algebra k M'] [Algebra K M']
  [IsScalarTower K k M'] [CommRing R] [Algebra K R]

theorem theta_inj (a : R →ₐ[K] M')
    (hind : ∀ (J : Type) [Fintype J] (e : J → k) (f : J → R), LinearIndependent K e →
      ∑ j, algebraMap k M' (e j) * a (f j) = 0 → ∀ j, f j = 0) :
    Function.Injective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k M') a) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  let b := Module.Basis.ofVectorSpace K k
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  have h1 : ∑ j : c.support, algebraMap k M' (b j) * a (c j) = 0 := by
    rw [Finset.sum_coe_sort c.support (fun j => algebraMap k M' (b j) * a (c j))]
    rw [Finsupp.sum, map_sum] at hx
    simpa [Algebra.ofId_apply] using hx
  have h0 := hind c.support (fun j => b j) (fun j => c j) (b.linearIndependent.comp _ Subtype.val_injective) h1
  have hc : c = 0 := by
    ext j
    by_contra hj
    exact (Finsupp.mem_support_iff.1 (show j ∈ c.support from Finsupp.mem_support_iff.2 hj)) (h0 ⟨j, Finsupp.mem_support_iff.2 hj⟩)
  simp [hc]

theorem chi_max (c : R →ₐ[K] M') (hint : ∀ r, IsIntegral k (c r)) :
    (RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k M') c).toRingHom).IsMaximal := by
  set χ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k M') c with hχ
  have hi : ∀ x, IsIntegral k (χ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simpa using isIntegral_zero
    | tmul e r =>
      have : χ (e ⊗ₜ r) = e • c r := by simp [hχ, Algebra.ofId_apply, Algebra.smul_def]
      rw [this]
      exact (hint r).smul e
    | add x y hx hy => simpa using hx.add hy
  have hI : Algebra.IsIntegral k χ.range := ⟨fun y => by
    obtain ⟨_, x, rfl⟩ := y
    exact (isIntegral_algHom_iff χ.range.val Subtype.val_injective).1 (hi x)⟩
  have hF : IsField χ.range := isField_of_isIntegral_of_isField' (Field.toIsField k)
  have hs : Function.Surjective χ.rangeRestrict.toRingHom := χ.rangeRestrict_surjective
  have hk : RingHom.ker χ.toRingHom = RingHom.ker χ.rangeRestrict.toRingHom := by
    ext x
    simp only [RingHom.mem_ker]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hk]
  exact Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField hF (RingHom.quotientKerEquivOfSurjective hs).toMulEquiv)
end core

section core2
variable {K k L' M' R : Type} [Field K] [Field k] [Algebra K k] [Field L'] [Algebra k L'] [Algebra K L']
  [IsScalarTower K k L'] [Field M'] [Algebra k M'] [Algebra K M'] [IsScalarTower K k M'] [CommRing R] [Algebra K R]

theorem exists_O (a : R →ₐ[K] L') (c : R →ₐ[K] M') (hint : ∀ r, IsIntegral k (c r))
    (hinj : Function.Injective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k L') a)) :
    ∃ O : ValuationSubring L',
      (∀ x, Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k L') a x ∈ O) ∧
      ∀ x, Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k L') a x ∈ O.nonunits ↔
        Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k M') c x = 0 := by
  have hmax := chi_max (k := k) c hint
  set χ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k M') c with hχ
  set θ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k L') a with hθ
  let θr : k ⊗[K] R →+* L' := θ.toRingHom
  let q := θr.rangeRestrict
  have qs : Function.Surjective q := θr.rangeRestrict_surjective
  have qinj : Function.Injective q := fun x y h => hinj (congrArg Subtype.val h)
  let J : Ideal θr.range := (RingHom.ker χ.toRingHom).map q
  have hJ : J ≠ ⊤ := by
    intro h
    have h1 : (1 : θr.range) ∈ J := h ▸ Submodule.mem_top
    obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective q qs).1 h1
    have : x = 1 := qinj (hx1.trans (map_one q).symm)
    subst this
    simp [RingHom.mem_ker] at hx
  obtain ⟨O, hS, hN⟩ := Ideal.image_subset_nonunits_valuationSubring J hJ
  have hO : ∀ x, θ x ∈ O := fun x => hS ⟨x, rfl⟩
  have hker : ∀ x, χ x = 0 → θ x ∈ O.nonunits := fun x hx =>
    hN ⟨q x, Ideal.mem_map_of_mem q (by simpa [RingHom.mem_ker] using hx), rfl⟩
  let u : k ⊗[K] R →+* O := θr.codRestrict O.toSubring hO
  let P : Ideal (k ⊗[K] R) := (IsLocalRing.maximalIdeal O).comap u
  have hP : P ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal O).ne_top
  have hle : RingHom.ker χ.toRingHom = P := hmax.eq_of_le hP (fun x hx => by
    have h2 := hker x (by simpa [RingHom.mem_ker] using hx)
    exact (ValuationSubring.coe_mem_nonunits_iff (a := u x)).1 h2)
  refine ⟨O, hO, fun x => ⟨fun h => ?_, hker x⟩⟩
  have h3 : x ∈ P := (ValuationSubring.coe_mem_nonunits_iff (a := u x)).1 h
  rw [← hle] at h3
  simpa [RingHom.mem_ker] using h3
end core2
end MoretBaillyTheory.IntegralExtensionResidueFields
end
end
section
open AlgebraicCurve TensorProduct IsLocalRing
noncomputable section
namespace MoretBaillyTheory.IntegralExtensionResidueFields
section pl
variable {k L' : Type} [Field k] [Field L'] [Algebra k L'] (Q : Place k L')

theorem ord_pos {x : L'} (hx0 : x ≠ 0) (hx : x ∈ Q.toValuationSubring.nonunits) : 0 < Q.ord x := by
  obtain ⟨h, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hx
  have h1 : Q.adicValuation x < 1 := by
    have h2 := Q.adicValuation_coe ⟨x, h⟩
    simp only at h2
    rw [h2]
    exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).2 hm
  have h0 := Q.adicValuation_ne_zero hx0
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero] at h1
  have h3 := WithZero.exp_lt_exp.1 h1
  unfold Place.ord
  omega

theorem rational (h : Q.deg = 1) : Q.IsRational := by
  intro w
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Q.ResidueField) one_ne_zero).1 h w
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩

theorem sub_eval (hv : Q.IsRational) {x : L'} (hx : x ∈ Q.toValuationSubring) :
    x - algebraMap k L' (Q.evalAt x) ∈ Q.toValuationSubring.nonunits := by
  have h := Q.algebraMap_evalAt hv hx
  let y : Q.toValuationSubring := ⟨x, hx⟩ - algebraMap k Q.toValuationSubring (Q.evalAt x)
  have hy : residue Q.toValuationSubring y = 0 := by
    simp only [y, map_sub]
    rw [← h]
    exact sub_eq_zero.2 rfl
  exact (ValuationSubring.coe_mem_nonunits_iff (a := y)).2 ((residue_eq_zero_iff y).1 hy)
end pl
end MoretBaillyTheory.IntegralExtensionResidueFields

namespace MoretBaillyTheory
theorem gp : MoretBaillyTheory.T.GlobalFunctionZeros := by
  intro K Kb L _ _ _ _ _ _ _ t f hF hf0 hfi hfn
  let B := Algebra.adjoin K ({t} : Set L)
  let R := integralClosure B L
  have hu : ¬ IsUnit (⟨f, hfi⟩ : R) := by
    intro h
    obtain ⟨v, hv⟩ := h.exists_right_inv
    have h1 : f * (v : L) = 1 := congrArg Subtype.val hv
    have h2 : f⁻¹ = (v : L) := inv_eq_of_mul_eq_one_right h1
    exact hfn (h2 ▸ v.2)
  have hft : Algebra.FiniteType K B := (Subalgebra.fg_iff_finiteType _).1 ⟨{t}, by simp [B]⟩
  have hint0 : Algebra.IsIntegral B R := inferInstance
  obtain ⟨ψ, hψ⟩ := IntegralExtensionResidueFields.exists_psi K Kb B R ⟨f, hfi⟩ hu
  refine ⟨ψ.toRingHom, fun x h => ψ.commutes x, fun h => hψ, ?_⟩
  intro k L' M _ _ _ _ _ _ ι σ hLD hFk hσ
  let aL : Algebra K L' := ((algebraMap k L').comp (algebraMap K k)).toAlgebra
  have tL : IsScalarTower K k L' := .of_algebraMap_eq' rfl
  let aM : Algebra K M := ((algebraMap k M).comp (algebraMap K k)).toAlgebra
  have tM : IsScalarTower K k M := .of_algebraMap_eq' rfl
  let a : R →ₐ[K] L' := { toRingHom := ι.comp (algebraMap R L), commutes' := fun x => hLD.comm x }
  have hc : ∀ x, σ (ψ (algebraMap K R x)) = algebraMap K M x := fun x => by
    rw [ψ.commutes, hσ]
    rfl
  let c : R →ₐ[K] M := { toRingHom := σ.comp ψ.toRingHom, commutes' := hc }
  have hint : ∀ r, IsIntegral k (c r) := fun r => by
    have h1 : IsIntegral K (ψ r) := Algebra.IsIntegral.isIntegral _
    exact IsIntegral.map_of_comp_eq (algebraMap K k) σ (by ext x; exact (hσ x).symm) h1
  have hind : ∀ (J : Type) [Fintype J] (e : J → k) (g : J → R), LinearIndependent K e →
      ∑ j, algebraMap k L' (e j) * a (g j) = 0 → ∀ j, g j = 0 := fun J _ e g he h j =>
    Subtype.ext (hLD.ind J e (fun j => (g j).1) he h j)
  obtain ⟨O, hO, hN⟩ := IntegralExtensionResidueFields.exists_O a c hint (IntegralExtensionResidueFields.theta_inj a hind)
  have h1 : ∀ r, Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k L') a ((1 : k) ⊗ₜ[K] r) = a r := by
    intro r; simp
  have h2 : ∀ e : k, Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k L') a (e ⊗ₜ[K] (1 : R)) = algebraMap k L' e := by
    intro e; simp [Algebra.ofId_apply]
  have h3 : ∀ r, Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k M) c ((1 : k) ⊗ₜ[K] r) = c r := by
    intro r; simp
  have h4 : ∀ e : k, Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k M) c (e ⊗ₜ[K] (1 : R)) = algebraMap k M e := by
    intro e; simp [Algebra.ofId_apply]
  have hRO : ∀ r : R, ι r.1 ∈ O := fun r => (h1 r) ▸ hO _
  have hkO : ∀ e, algebraMap k L' e ∈ O := fun e => (h2 e) ▸ hO _
  have hne : ι f ≠ 0 := (map_ne_zero ι).2 hf0
  have hfN : ι f ∈ O.nonunits := by
    have h5 := (hN ((1 : k) ⊗ₜ[K] (⟨f, hfi⟩ : R))).2 (by
      rw [h3]
      change σ (ψ _) = 0
      rw [hψ, map_zero])
    rwa [h1] at h5
  have hinv : (ι f)⁻¹ ∉ O := fun h => by
    obtain ⟨hm, hmm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hfN
    exact (mem_maximalIdeal _).1 hmm (IsUnit.of_mul_eq_one (⟨_, h⟩ : O) (Subtype.ext (mul_inv_cancel₀ hne)))
  have c0 : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have c1 : CharZero (IntermediateField.adjoin k ({ι t} : Set L')) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have fd : FiniteDimensional (IntermediateField.adjoin k ({ι t} : Set L')) L' := hFk.fd
  obtain ⟨Q, hQ⟩ := Place.exists_toValuationSubring_eq_comap_ringHom_of_isSeparable (K := k) (ι t) (RingHom.id L') O
    hkO ⟨_, hinv⟩
  have hQO : Q.toValuationSubring = O := by
    rw [hQ]; ext x; simp [ValuationSubring.mem_comap]
  refine ⟨Q, IntegralExtensionResidueFields.ord_pos Q hne (hQO ▸ hfN), fun z => ⟨hQO ▸ hRO z, fun hd => ?_⟩⟩
  have h6 := IntegralExtensionResidueFields.sub_eval Q (IntegralExtensionResidueFields.rational Q hd) (hQO ▸ hRO z : ι z.1 ∈ Q.toValuationSubring)
  rw [hQO] at h6
  set e := Q.evalAt (ι z.1)
  have h7 := (hN ((1 : k) ⊗ₜ[K] z - e ⊗ₜ[K] (1 : R))).1 (by
    rw [map_sub, h1, h2]
    exact h6)
  rw [map_sub, h3, h4] at h7
  exact sub_eq_zero.1 h7
end MoretBaillyTheory
end
end
section
open Polynomial Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace MoretBaillyTheory.FunctionFieldBaseChange

theorem alg_of_trans (K L : Type) [Field K] [Field L] [Algebra K L] (x y : L) (hx : Transcendental K x)
    (hal : Algebra.IsAlgebraic (Algebra.adjoin K ({x} : Set L)) L) (hy : Transcendental K y) :
    Algebra.IsAlgebraic (IntermediateField.adjoin K ({y} : Set L)) L := by
  have bx : IsTranscendenceBasis K (fun _ : Unit => x) := by
    refine (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    have : Set.range (fun _ : Unit => x) = {x} := Set.range_const
    rw [this]; exact hal
  have hs : AlgebraicIndepOn K id ({y} : Set L) := by
    show AlgebraicIndependent K (fun i : ({y} : Set L) => (i : L))
    exact (algebraicIndependent_singleton_iff (⟨y, rfl⟩ : ({y} : Set L))).2 hy
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  have hc : #t = #Unit := ht.cardinalMk_eq bx
  have hc1 : #t = 1 := by simpa using hc
  obtain ⟨sub, -⟩ := Cardinal.eq_one_iff_unique.1 hc1
  have hty : t = {y} := Set.Subset.antisymm
    (fun a ha => congrArg Subtype.val (sub.elim ⟨a, ha⟩ ⟨y, hst rfl⟩)) hst
  subst hty
  have h1 := ht.isAlgebraic
  rw [Subtype.range_coe] at h1
  exact (IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin K ({y} : Set L))
    (K := IntermediateField.adjoin K ({y} : Set L)) (C := L)).1 h1

theorem resid_alg (K L : Type) [Field K] [Field L] [Algebra K L] (x : L) (hx : Transcendental K x)
    (hal : Algebra.IsAlgebraic (Algebra.adjoin K ({x} : Set L)) L) (O : ValuationSubring L) (hO : O ≠ ⊤)
    [Algebra K O] [IsScalarTower K O L] : Algebra.IsAlgebraic K (IsLocalRing.ResidueField O) := by
  constructor
  intro c
  by_contra hc
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective c
  have hres : ∀ p : K[X], p ≠ 0 → IsUnit (aeval y p) := by
    intro p hp
    have h : aeval (IsLocalRing.residue O y) p ≠ 0 := fun h0 => hc ⟨p, hp, h0⟩
    have h2 : IsLocalRing.residue O (aeval y p) = aeval (IsLocalRing.residue O y) p :=
      (aeval_algHom_apply (IsScalarTower.toAlgHom K O (IsLocalRing.ResidueField O)) y p).symm
    rw [← h2] at h
    by_contra hu
    exact h ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hu))
  have hco : ∀ p : K[X], aeval (y : L) p = ((aeval y p : O) : L) := fun p =>
    (aeval_algHom_apply (IsScalarTower.toAlgHom K O L) y p)
  have hy : Transcendental K (y : L) := by
    rintro ⟨p, hp, h0⟩
    have u := hres p hp
    have hz : aeval y p = 0 := Subtype.ext (by rw [← hco, h0]; rfl)
    rw [hz] at u
    exact not_isUnit_zero u
  have hE : ∀ a ∈ IntermediateField.adjoin K ({(y : L)} : Set L), a ∈ O := by
    intro a ha
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 ha
    by_cases hs : s = 0
    · simp [hs, zero_mem]
    · obtain ⟨v, hv⟩ := hres s hs
      have h1 : (aeval (y : L) s)⁻¹ = ((v⁻¹ : Oˣ) : O) := by
        rw [hco, ← hv]
        symm
        apply eq_inv_of_mul_eq_one_left
        exact congrArg Subtype.val v.inv_mul
      rw [div_eq_mul_inv, h1, hco]
      exact O.mul_mem _ _ (Subtype.property _) (Subtype.property _)
  have hEalg := alg_of_trans K L x y hx hal hy
  apply hO
  rw [eq_top_iff]
  intro t _
  let E := IntermediateField.adjoin K ({(y : L)} : Set L)
  let φ : E →+* O := (algebraMap E L).codRestrict O (fun a => hE a.1 a.2)
  let _ : Algebra E O := φ.toAlgebra
  have : IsScalarTower E O L := .of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral E t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have h2 : IsIntegral O t := h1.tower_top
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact w.2

end MoretBaillyTheory.FunctionFieldBaseChange
end
end
section
open Polynomial TensorProduct
noncomputable section
namespace MoretBaillyTheory.FunctionFieldBaseChange

theorem red_fin (K k E : Type) [Field K] [CharZero K] [Field k] [Algebra K k] [Field E] [Algebra K E]
    [FiniteDimensional K E] : IsReduced (k ⊗[K] E) := by
  have h1 : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have h2 : Algebra.FormallyUnramified K E := inferInstance
  have h3 : Algebra.FormallyUnramified k (k ⊗[K] E) := inferInstance
  have h4 : Module.Finite k (k ⊗[K] E) := inferInstance
  have h5 : Algebra.FiniteType k (k ⊗[K] E) := inferInstance
  have h6 : Algebra.EssFiniteType k (k ⊗[K] E) := inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field k (k ⊗[K] E)

theorem red_equiv {R C A A' : Type} [CommSemiring R] [CommSemiring C] [Semiring A] [Semiring A']
    [Algebra R C] [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') (h : IsReduced (C ⊗[R] A')) :
    IsReduced (C ⊗[R] A) := by
  let m : C ⊗[R] A ≃ₐ[R] C ⊗[R] A' := Algebra.TensorProduct.congr AlgEquiv.refl e
  constructor
  intro x hx
  obtain ⟨n, hn⟩ := hx
  apply m.injective
  rw [map_zero]
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩

theorem red (K k κ : Type) [Field K] [CharZero K] [Field k] [Algebra K k] [Field κ] [Algebra K κ]
    [Algebra.IsAlgebraic K κ] : IsReduced (k ⊗[K] κ) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have hf : IsField B := Subalgebra.isField_of_algebraic B
  let E : IntermediateField K κ := B.toIntermediateField' hf
  have hBE : B = E.toSubalgebra := by simp [E]
  have hfg : Algebra.FiniteType K B := (Subalgebra.fg_iff_finiteType B).1 hB
  have hint : Algebra.IsIntegral K B := Algebra.IsIntegral.of_injective B.val Subtype.val_injective
  have hfin : Module.Finite K B := Algebra.IsIntegral.finite
  let eq : B ≃ₐ[K] E := Subalgebra.equivOfEq B E.toSubalgebra hBE
  have hfinE : FiniteDimensional K E := Module.Finite.equiv eq.toLinearEquiv
  exact red_equiv eq (red_fin K k E)

theorem nil {R R' T : Type} [CommRing R] [CommRing R'] [CommRing T] (θ : R →+* T)
    (hθ : Function.Injective θ) (φ : R →+* R') (P F : R) (z : T) (hz : θ.IsIntegralElem z)
    (hF : θ F = θ P * z) (hP : φ P = 0) : IsNilpotent (φ F) := by
  obtain ⟨p, hp, h0⟩ := hz
  have h1 : eval₂ θ (θ F) (scaleRoots p P) = 0 := by
    rw [hF]; exact scaleRoots_eval₂_eq_zero θ h0
  have h2 : eval₂ (RingHom.id R) F (scaleRoots p P) = 0 := by
    apply hθ
    rw [map_zero, ← h1, hom_eval₂]; simp
  have h3 := congrArg φ h2
  rw [hom_eval₂, map_zero, eval₂_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ,
    Finset.sum_eq_zero] at h3
  · refine ⟨p.natDegree, ?_⟩
    have hc : (scaleRoots p P).coeff p.natDegree = 1 := by
      rw [coeff_scaleRoots_natDegree, hp.leadingCoeff]
    simpa [hc] using h3
  · intro i hi
    have hi' : 0 < p.natDegree - i := Nat.sub_pos_of_lt (Finset.mem_range.1 hi)
    simp [coeff_scaleRoots, hP, zero_pow hi'.ne']

section theta
variable {K k O T : Type} [Field K] [Field k] [Algebra K k] [CommRing O] [Algebra K O] [Field T]
  [Algebra k T] [Algebra K T] [IsScalarTower K k T]

def th (g : O →ₐ[K] T) : k ⊗[K] O →ₐ[k] T := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k T) g

theorem th_tmul (g : O →ₐ[K] T) (a : k) (b : O) : th g (a ⊗ₜ[K] b) = algebraMap k T a * g b := by
  simp [th, Algebra.ofId_apply]

theorem th_inj (g : O →ₐ[K] T)
    (hind : ∀ (J : Type) [Fintype J] (e : J → k) (f : J → O), LinearIndependent K e →
      ∑ j, algebraMap k T (e j) * g (f j) = 0 → ∀ j, f j = 0) :
    Function.Injective (th (k := k) g) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Basis.ofVectorSpace K k
  obtain ⟨m, rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft (N := O) b).symm.surjective t
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum] at ht
  have h := hind m.support (fun i => b i.1) (fun i => m i.1)
    (b.linearIndependent.comp _ Subtype.val_injective)
    (by rw [Finset.sum_coe_sort m.support (fun i => algebraMap k T (b i) * g (m i))]
        simpa only [th_tmul] using ht)
  have : m = 0 := by
    ext i
    by_cases hi : i ∈ m.support
    · exact h ⟨i, hi⟩
    · simpa using hi
  simp [this]

end theta

theorem indep_tmul {K k κ : Type} [Field K] [Field k] [Algebra K k] [Field κ] [Algebra K κ]
    {n : ℕ} (e : Fin n → k) (he : LinearIndependent K e) (c : Fin n → κ)
    (h : ∑ j, e j ⊗ₜ[K] c j = 0) (j₀ : Fin n) : c j₀ = 0 := by
  classical
  have hker : LinearMap.ker (Fintype.linearCombination K e) = ⊥ :=
    LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 he)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  let φ : k →ₗ[K] K := LinearMap.proj j₀ ∘ₗ g
  have hφ : ∀ j, φ (e j) = if j = j₀ then 1 else 0 := by
    intro j
    have := LinearMap.congr_fun hg (Pi.single j 1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Fintype.linearCombination_apply_single, one_smul] at this
    simp only [φ, LinearMap.comp_apply, LinearMap.proj_apply, this, Pi.single_apply]
    simp [eq_comm]
  have h2 := congrArg (fun t => TensorProduct.lid K κ (LinearMap.rTensor κ φ t)) h
  simpa [map_sum, hφ] using h2

end MoretBaillyTheory.FunctionFieldBaseChange
end
end
section
open Polynomial TensorProduct
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace MoretBaillyTheory
namespace FunctionFieldBaseChange

theorem core {K k O κ T : Type} [Field K] [Field k] [Algebra K k] [CommRing O] [Algebra K O] [Field κ]
    [Algebra K κ] [Field T] [Algebra k T] [Algebra K T] [IsScalarTower K k T]
    (hr : IsReduced (k ⊗[K] κ)) (g : O →ₐ[K] T)
    (hind : ∀ (J : Type) [Fintype J] (e : J → k) (f : J → O), LinearIndependent K e →
      ∑ j, algebraMap k T (e j) * g (f j) = 0 → ∀ j, f j = 0)
    (r : O →ₐ[K] κ) {n : ℕ} (e : Fin n → k) (he : LinearIndependent K e) (u : Fin n → O) (j₀ : Fin n)
    (hu : r (u j₀) = 1) (π : O) (hπ : r π = 0) (z : T)
    (hz : (th (k := k) g).toRingHom.IsIntegralElem z)
    (hF : ∑ j, algebraMap k T (e j) * g (u j) = g π * z) : False := by
  let φ : k ⊗[K] O →+* k ⊗[K] κ := (Algebra.TensorProduct.map (AlgHom.id K k) r).toRingHom
  have hφ : ∀ (a : k) (b : O), φ (a ⊗ₜ[K] b) = a ⊗ₜ[K] r b := fun a b => by simp [φ]
  have hn := nil (th (k := k) g).toRingHom (th_inj g hind) φ ((1 : k) ⊗ₜ[K] π) (∑ j, e j ⊗ₜ[K] u j) z hz
    (by
      show th g (∑ j, e j ⊗ₜ[K] u j) = th g ((1 : k) ⊗ₜ[K] π) * z
      rw [map_sum, th_tmul, map_one, one_mul, ← hF]
      exact Finset.sum_congr rfl fun j _ => th_tmul g _ _)
    (by rw [hφ, hπ, TensorProduct.tmul_zero])
  have h0 : φ (∑ j, e j ⊗ₜ[K] u j) = 0 := hn.eq_zero
  rw [map_sum] at h0
  simp only [hφ] at h0
  have := indep_tmul e he (fun j => r (u j)) h0 j₀
  simp only [hu] at this
  exact one_ne_zero this

theorem mem_valuationSubring_of_isIntegral_sum {K k L L' : Type} [Field K] [CharZero K] [Field k] [Algebra K k] [Field L] [Algebra K L]
    [Field L'] [Algebra k L'] (ι : L →+* L') (h : T.LinearlyDisjointExtension K k ι) (x : L) (htr : Transcendental K x)
    (hal : Algebra.IsAlgebraic (Algebra.adjoin K ({x} : Set L)) L) (O : ValuationSubring L)
    (hK : ∀ a, algebraMap K L a ∈ O) (hxO : x ∈ O) {n : ℕ} (e : Fin n → k) (f : Fin n → L)
    (he : LinearIndependent K e)
    (hint : IsIntegral (Algebra.adjoin k ({ι x} : Set L')) (∑ j, algebraMap k L' (e j) * ι (f j))) :
    ∀ j, f j ∈ O := by
  by_cases hO : O = ⊤
  · intro j; rw [hO]; exact ValuationSubring.mem_top _
  by_contra hne
  push Not at hne
  obtain ⟨j₁, hj₁⟩ := hne
  let _ : Algebra K O := ((algebraMap K L).codRestrict O hK).toAlgebra
  have : IsScalarTower K O L := .of_algebraMap_eq (fun _ => rfl)
  have halg := resid_alg K L x htr hal O hO
  have hred := red K k (IsLocalRing.ResidueField O)
  let _ : Algebra K L' := ((algebraMap k L').comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k L' := .of_algebraMap_eq (fun _ => rfl)
  let g : O →ₐ[K] L' := { ι.comp O.subtype with commutes' := fun a => h.comm a }
  have hg : ∀ a : O, g a = ι a := fun _ => rfl
  let r : O →ₐ[K] IsLocalRing.ResidueField O := IsScalarTower.toAlgHom K O _
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (f j))
    ⟨j₁, Finset.mem_univ _⟩
  have hw1 : 1 < O.valuation (f j₀) := lt_of_lt_of_le
    (not_le.1 (fun hh => hj₁ ((ValuationSubring.valuation_le_one_iff O _).1 hh)))
    (hmax j₁ (Finset.mem_univ _))
  have hvpos : 0 < O.valuation (f j₀) := lt_trans zero_lt_one hw1
  have hw0 : f j₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact not_lt_of_ge zero_le hw1
  have hum : ∀ j, f j / f j₀ ∈ O := fun j => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ hvpos).2 (hmax j (Finset.mem_univ _))
  have hπv : O.valuation (f j₀)⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
  have hπm : (f j₀)⁻¹ ∈ O := (ValuationSubring.valuation_le_one_iff O _).1 hπv.le
  let u : Fin n → O := fun j => ⟨f j / f j₀, hum j⟩
  let π : O := ⟨(f j₀)⁻¹, hπm⟩
  have hu : r (u j₀) = 1 := by
    have : u j₀ = 1 := Subtype.ext (div_self hw0)
    rw [this, map_one]
  have hπ : r π = 0 := by
    show IsLocalRing.residue O π = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff O π).2 hπv
  have hxr : ∀ a ∈ Algebra.adjoin k ({ι x} : Set L'), a ∈ (th (k := k) g).range := by
    have : Algebra.adjoin k ({ι x} : Set L') ≤ (th (k := k) g).range := by
      refine Algebra.adjoin_le ?_
      rintro _ rfl
      refine ⟨(1 : k) ⊗ₜ[K] (⟨x, hxO⟩ : O), ?_⟩
      show th g _ = _
      rw [th_tmul, map_one, one_mul]; rfl
    exact fun a ha => this ha
  have hz : (th (k := k) g).toRingHom.IsIntegralElem (∑ j, algebraMap k L' (e j) * ι (f j)) := by
    obtain ⟨p, hp, h0⟩ := hint
    have hl : p.map (algebraMap (Algebra.adjoin k ({ι x} : Set L')) L') ∈
        Polynomial.lifts (th (k := k) g).toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      rw [coeff_map]
      obtain ⟨b, hb⟩ := hxr _ (p.coeff i).2
      exact ⟨b, hb⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
    refine ⟨q, hqm, ?_⟩
    rw [eval₂_eq_eval_map, hq, ← eval₂_eq_eval_map]
    exact h0
  refine core hred g (fun J _ e' f' he' h0 j => Subtype.ext (h.ind J e' (fun j => (f' j : L)) he' h0 j))
    r e he u j₀ hu π hπ _ hz ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg, hg]
  show algebraMap k L' (e j) * ι (f j / f j₀) = ι (f j₀)⁻¹ * (algebraMap k L' (e j) * ι (f j))
  rw [div_eq_mul_inv, map_mul]
  ring

theorem int_of_le {K L : Type} [Field K] [Field L] [Algebra K L] {S : Subring L} {A : Subalgebra K L}
    (h : S ≤ A.toSubring) {t : L} (ht : IsIntegral S t) : IsIntegral A t := by
  let _ : Algebra S A := (Subring.inclusion h).toAlgebra
  have : IsScalarTower S A L := .of_algebraMap_eq (fun _ => rfl)
  exact ht.tower_top

theorem map_mem {K k L L' : Type} [Field K] [Field k] [Algebra K k] [Field L] [Algebra K L]
    [Field L'] [Algebra k L'] (ι : L →+* L')
    (hc : ∀ a, ι (algebraMap K L a) = algebraMap k L' (algebraMap K k a)) (x a : L)
    (ha : a ∈ Algebra.adjoin K ({x} : Set L)) : ι a ∈ Algebra.adjoin k ({ι x} : Set L') := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact Algebra.subset_adjoin rfl
  | algebraMap c => rw [hc]; exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul a b _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

end FunctionFieldBaseChange

open FunctionFieldBaseChange in
theorem baseChangeInput : T.IntegralityDescendsConstantExtension := by
  intro K k L L' _ _ _ _ _ _ _ _ ι hLD x hx
  refine ⟨fun f hf => ?_, fun n e f he hint j => ?_⟩
  · obtain ⟨p, hp, h0⟩ := hf
    let ψ : Algebra.adjoin K ({x} : Set L) →+* Algebra.adjoin k ({ι x} : Set L') :=
      (ι.comp (algebraMap (Algebra.adjoin K ({x} : Set L)) L)).codRestrict _
        (fun a => map_mem ι hLD.comm x a.1 a.2)
    refine ⟨p.map ψ, hp.map ψ, ?_⟩
    rw [eval₂_map]
    have := congrArg ι h0
    rw [hom_eval₂, map_zero] at this
    exact this
  · have hal : Algebra.IsAlgebraic (Algebra.adjoin K ({x} : Set L)) L := by
      have := hx.fd
      have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set L)) L :=
        Algebra.IsAlgebraic.of_finite _ _
      exact IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin K ({x} : Set L))
        (K := IntermediateField.adjoin K ({x} : Set L)) (C := L) |>.2 this
    let s : Set L := Set.range (algebraMap K L) ∪ {x}
    have hmem : f j ∈ (⨅ V : {V : ValuationSubring L // s ⊆ V.toSubring}, V.1.toSubring) := by
      refine (Subring.mem_iInf).2 fun V => ?_
      exact mem_valuationSubring_of_isIntegral_sum ι hLD x hx.tr hal V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) (V.2 (Or.inr rfl)) e f he hint j
    rw [iInf_valuationSubring_superset] at hmem
    have hle : Subring.closure s ≤ (Algebra.adjoin K ({x} : Set L)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure]
    exact int_of_le hle hmem

end MoretBaillyTheory
end
end
