import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.FinitelyGenerated.FaithfullyFlatDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.FiniteTypeApproximation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_Algebra_FinitePresentation_of_faithfullyFlat_of_finitePresentation

set_option autoImplicit false

universe u v w

open TensorProduct PrimeSpectrum

noncomputable section

namespace FinitePresentationFlatDescent

section FF

variable {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀]

lemma exists_ideal_range_comap [Module.Flat A₀ B₀] [Algebra.FinitePresentation A₀ B₀] :
    ∃ 𝔞 : Ideal A₀, ∀ p : PrimeSpectrum A₀,
      p ∈ Set.range (comap (algebraMap A₀ B₀)) ↔ ¬ 𝔞 ≤ p.asIdeal := by
  have hopen : IsOpen (Set.range (comap (algebraMap A₀ B₀))) :=
    (isOpenMap_comap_of_hasGoingDown_of_finitePresentation).isOpen_range
  obtain ⟨𝔞, h𝔞⟩ := (isClosed_iff_zeroLocus_ideal _).mp hopen.isClosed_compl
  refine ⟨𝔞, fun p ↦ ?_⟩
  have : p ∈ (Set.range (comap (algebraMap A₀ B₀)))ᶜ ↔ 𝔞 ≤ p.asIdeal := by
    rw [h𝔞, mem_zeroLocus, SetLike.coe_subset_coe]
  rw [← this, Set.mem_compl_iff, not_not]

lemma nontrivial_tensor_of_field {k K C : Type*} [Field k] [Field K] [Algebra k K] [CommRing C] [Algebra k C]
    [Nontrivial C] : Nontrivial (K ⊗[k] C) :=
  (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right (R := k) (M := K) (N := C)).mpr ‹_›

lemma faithfullyFlat_baseChange_of_map_eq_top [Module.Flat A₀ B₀] (𝔞 : Ideal A₀)
    (h𝔞 : ∀ p : PrimeSpectrum A₀, ¬ 𝔞 ≤ p.asIdeal → p ∈ Set.range (comap (algebraMap A₀ B₀)))
    (A' : Type*) [CommRing A'] [Algebra A₀ A'] (htop : 𝔞.map (algebraMap A₀ A') = ⊤) :
    Module.FaithfullyFlat A' (A' ⊗[A₀] B₀) := by
  refine Module.FaithfullyFlat.of_comap_surjective fun q ↦ ?_
  set p : PrimeSpectrum A₀ := comap (algebraMap A₀ A') q with hpdef
  have hp : p ∈ Set.range (comap (algebraMap A₀ B₀)) := by
    refine h𝔞 p fun hle ↦ q.2.ne_top ?_
    rw [eq_top_iff, ← htop, Ideal.map_le_iff_le_comap]
    exact hle
  rw [← nontrivial_iff_mem_rangeComap] at hp
  rw [← Set.mem_range, ← nontrivial_iff_mem_rangeComap]
  let k := p.asIdeal.ResidueField
  let K := q.asIdeal.ResidueField
  let φ : k →ₐ[A₀] K := Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId A₀ A') (by
    simp [hpdef])
  letI : Algebra k K := φ.toRingHom.toAlgebra
  haveI : IsScalarTower A₀ k K := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let e₁ : K ⊗[A'] (A' ⊗[A₀] B₀) ≃ₗ[K] K ⊗[A₀] B₀ :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ A' K K B₀
  let e₂ : K ⊗[k] (k ⊗[A₀] B₀) ≃ₗ[K] K ⊗[A₀] B₀ :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ k K K B₀
  haveI : Nontrivial (K ⊗[k] (k ⊗[A₀] B₀)) := nontrivial_tensor_of_field
  exact (e₂.toEquiv.trans e₁.symm.toEquiv).symm.nontrivial

end FF

section EndGame

variable {A' A B' : Type*} [CommRing A'] [CommRing A] [CommRing B'] [Algebra A' A] [Algebra A' B']

lemma includeRight_surjective_of_surjective (h : Function.Surjective (algebraMap A' A)) :
    Function.Surjective (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B') := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a b =>
    obtain ⟨a, rfl⟩ := h a
    exact ⟨a • b, by rw [Algebra.TensorProduct.includeRight_apply, ← TensorProduct.smul_tmul, Algebra.smul_def,
      mul_one]⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; exact ⟨x + y, map_add _ _ _⟩

lemma ker_includeRight_le_map (h : Function.Surjective (algebraMap A' A)) :
    RingHom.ker (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom ≤
      (RingHom.ker (algebraMap A' A)).map (algebraMap A' B') := by
  intro b hb
  rw [RingHom.mem_ker] at hb
  change (1 : A) ⊗ₜ[A'] b = 0 at hb
  let g : A' →ₗ[A'] A := Algebra.linearMap A' A
  have hex := rTensor_exact B' (LinearMap.exact_subtype_ker_map g) h
  have h1 : (LinearMap.rTensor B' g) ((1 : A') ⊗ₜ b) = 0 := by
    rw [LinearMap.rTensor_tmul]; simpa [g] using hb
  obtain ⟨y, hy⟩ := (hex ((1 : A') ⊗ₜ b)).mp h1
  have hlid : b = TensorProduct.lid A' B' ((LinearMap.rTensor B' (LinearMap.ker g).subtype) y) := by
    rw [hy, TensorProduct.lid_tmul, one_smul]
  rw [hlid]
  clear hlid hy h1 hb
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul q b' =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Submodule.subtype_apply, Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    simpa [g, RingHom.mem_ker] using q.2
  | add x y hx hy => rw [map_add, map_add]; exact Ideal.add_mem _ hx hy

lemma exists_fg_le_of_le_map {S : Type*} [CommRing S] (φ : A' →+* S) (I : Ideal A') (N : Ideal S)
    (hN : N.FG) (h : N ≤ I.map φ) : ∃ I₀ : Ideal A', I₀ ≤ I ∧ I₀.FG ∧ N ≤ I₀.map φ := by
  classical
  obtain ⟨s, rfl⟩ := hN
  have key : ∀ x ∈ s, ∃ U : Finset A', (↑U : Set A') ⊆ I ∧ x ∈ (Ideal.span (↑U : Set A')).map φ := by
    intro x hx
    have hx' : x ∈ Submodule.span S (φ '' (I : Set A')) := h (Ideal.subset_span hx)
    obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx'
    obtain ⟨U, hU, rfl⟩ := Finset.subset_set_image_iff.mp hT
    refine ⟨U, hU, ?_⟩
    rw [Ideal.map_span, ← Finset.coe_image]
    exact hxT
  choose U hUI hxU using key
  refine ⟨Ideal.span (↑(s.attach.biUnion fun x ↦ U x.1 x.2) : Set A'), ?_, ⟨_, rfl⟩, ?_⟩
  · refine Ideal.span_le.mpr fun a ha ↦ ?_
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.iUnion_true, Set.mem_iUnion] at ha
    obtain ⟨x, hx⟩ := ha
    exact hUI x.1 x.2 hx
  · refine Ideal.span_le.mpr fun x hx ↦ ?_
    refine Ideal.map_mono ?_ (hxU x hx)
    refine Ideal.span_mono fun a ha ↦ ?_
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, ha⟩

variable (A B') in

def θ (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) :
    (A' ⧸ J) ⊗[A'] B' →ₐ[A'] A ⊗[A'] B' :=
  Algebra.TensorProduct.map (Ideal.Quotient.liftₐ J (Algebra.ofId A' A) fun a ha ↦ hJ ha) (AlgHom.id A' B')

lemma θ_tmul (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) (a : A') (b : B') :
    θ A B' J hJ (Ideal.Quotient.mk J a ⊗ₜ b) = algebraMap A' A a ⊗ₜ b := by
  simp [θ]

lemma θ_includeRight (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) (b : B') :
    θ A B' J hJ (Algebra.TensorProduct.includeRight b) = (1 : A) ⊗ₜ b := by
  rw [Algebra.TensorProduct.includeRight_apply, ← map_one (Ideal.Quotient.mk J), θ_tmul, map_one]

lemma θ_injective (h : Function.Surjective (algebraMap A' A)) (J : Ideal A')
    (hJ : J ≤ RingHom.ker (algebraMap A' A))
    (hker : RingHom.ker (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom ≤
      J.map (algebraMap A' B')) :
    Function.Injective (θ A B' J hJ) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨b, rfl⟩ := includeRight_surjective_of_surjective (A := A' ⧸ J) (B' := B') Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker] at hx
  change θ A B' J hJ (Algebra.TensorProduct.includeRight b) = 0 at hx
  rw [θ_includeRight] at hx
  have hb : b ∈ J.map (algebraMap A' B') := hker (by
    rw [RingHom.mem_ker]; exact hx)

  have : J.map (algebraMap A' B') ≤
      RingHom.ker (Algebra.TensorProduct.includeRight : B' →ₐ[A'] (A' ⧸ J) ⊗[A'] B').toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (1 : A' ⧸ J) ⊗ₜ[A'] (algebraMap A' B' a) = 0
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul]
  simpa [RingHom.mem_ker] using this hb

lemma θ_smul_eq_zero (J : Ideal A') (hJ : J ≤ RingHom.ker (algebraMap A' A)) (a : A')
    (ha : algebraMap A' A a = 0) (x : (A' ⧸ J) ⊗[A'] B') :
    θ A B' J hJ (Ideal.Quotient.mk J a • x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c b =>
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, θ_tmul, map_mul, ha, zero_mul,
      TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]

theorem ker_fg_of_faithfullyFlat_baseChange (h : Function.Surjective (algebraMap A' A))
    [Module.Flat A' B'] [Algebra.FinitePresentation A' B']
    [Module.FaithfullyFlat A (A ⊗[A'] B')] [Algebra.FinitePresentation A' (A ⊗[A'] B')] :
    (RingHom.ker (algebraMap A' A)).FG := by
  classical
  set Q := RingHom.ker (algebraMap A' A) with hQdef

  have hkfg : (RingHom.ker (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective _ (includeRight_surjective_of_surjective h)
  obtain ⟨J₁, hJ₁Q, hJ₁fg, hkerJ₁⟩ :=
    exists_fg_le_of_le_map (algebraMap A' B') Q _ hkfg (ker_includeRight_le_map h)

  obtain ⟨𝔞, h𝔞⟩ := exists_ideal_range_comap (A₀ := A') (B₀ := B')
  have hland : ∀ 𝔭 : PrimeSpectrum A, comap (algebraMap A' A) 𝔭 ∈ Set.range (comap (algebraMap A' B')) := by
    intro 𝔭
    obtain ⟨𝔔, h𝔔⟩ := comap_surjective_of_faithfullyFlat (A := A) (B := A ⊗[A'] B') 𝔭
    refine ⟨comap (Algebra.TensorProduct.includeRight : B' →ₐ[A'] A ⊗[A'] B').toRingHom 𝔔, ?_⟩
    apply PrimeSpectrum.ext
    rw [← h𝔔]
    simp only [comap_asIdeal, Ideal.comap_comap]
    congr 1
    ext b
    simp [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have h𝔞A : 𝔞.map (algebraMap A' A) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmem := hland ⟨𝔪, h𝔪.isPrime⟩
    rw [h𝔞] at hmem
    exact hmem (Ideal.map_le_iff_le_comap.mp hle)
  obtain ⟨a₀, ha₀𝔞, ha₀⟩ : ∃ a₀ ∈ 𝔞, algebraMap A' A a₀ = 1 :=
    (Ideal.mem_map_iff_of_surjective _ h).mp (h𝔞A ▸ Submodule.mem_top)
  set y := a₀ - 1 with hydef
  have hyQ : y ∈ Q := by rw [hQdef, RingHom.mem_ker, hydef, map_sub, ha₀, map_one, sub_self]

  set J : Ideal A' := J₁ ⊔ Ideal.span {y} with hJdef
  have hJQ : J ≤ Q := sup_le hJ₁Q ((Ideal.span_singleton_le_iff_mem _).mpr hyQ)
  have hJfg : J.FG := Submodule.FG.sup hJ₁fg ⟨{y}, by simp [J]⟩
  haveI : Module.FaithfullyFlat (A' ⧸ J) ((A' ⧸ J) ⊗[A'] B') := by
    refine faithfullyFlat_baseChange_of_map_eq_top 𝔞 (fun p hp ↦ (h𝔞 p).mpr hp) (A' ⧸ J) ?_
    rw [Ideal.eq_top_iff_one]
    have : Ideal.Quotient.mk J a₀ = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact le_sup_right (b := Ideal.span {y}) (Ideal.mem_span_singleton_self _)
    rw [← this]
    exact Ideal.mem_map_of_mem _ ha₀𝔞

  have hθ : Function.Injective (θ A B' J hJQ) :=
    θ_injective h J hJQ (hkerJ₁.trans (Ideal.map_mono le_sup_left))
  let πJ : (A' ⧸ J) →ₐ[A'] A := Ideal.Quotient.liftₐ J (Algebra.ofId A' A) fun a ha ↦ hJQ ha
  let QJ : Ideal (A' ⧸ J) := RingHom.ker πJ.toRingHom
  have hQJ : Subsingleton (QJ ⊗[A' ⧸ J] ((A' ⧸ J) ⊗[A'] B')) := by
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    have hinj : Function.Injective
        (LinearMap.rTensor ((A' ⧸ J) ⊗[A'] B') (Submodule.subtype QJ)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hzero : ∀ z : QJ ⊗[A' ⧸ J] ((A' ⧸ J) ⊗[A'] B'),
        (TensorProduct.lid _ _ (LinearMap.rTensor _ (Submodule.subtype QJ) z)) = 0 := by
      intro z
      apply hθ
      rw [map_zero (θ A B' J hJQ)]
      induction z using TensorProduct.induction_on with
      | zero => rw [LinearMap.map_zero, LinearEquiv.map_zero]; exact map_zero (θ A B' J hJQ)
      | tmul q x =>
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (q : A' ⧸ J)
        have ha0 : algebraMap A' A a = 0 := by
          have := q.2
          rw [RingHom.mem_ker] at this
          rw [← ha] at this
          simpa [πJ] using this
        rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, TensorProduct.lid_tmul, ← ha]
        exact θ_smul_eq_zero J hJQ a ha0 x
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
    apply hinj
    apply (TensorProduct.lid _ _).injective
    rw [hzero, hzero]
  haveI := hQJ
  have hQJ0 : Subsingleton QJ :=
    Module.FaithfullyFlat.rTensor_reflects_triviality (A' ⧸ J) ((A' ⧸ J) ⊗[A'] B') QJ
  have hQJ : Q ≤ J := by
    intro q hq
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmem : Ideal.Quotient.mk J q ∈ QJ := by
      rw [RingHom.mem_ker]
      rw [hQdef, RingHom.mem_ker] at hq
      simpa [πJ, RingHom.mem_ker] using hq
    have := hQJ0.elim ⟨_, hmem⟩ ⟨0, QJ.zero_mem⟩
    exact congrArg Subtype.val this
  rw [le_antisymm hQJ hJQ] at *
  exact hJfg

end EndGame

section Lift

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {σ : Type*}

theorem exists_map_eq_of_coeff_mem (E : Subalgebra R A) (g : MvPolynomial σ A)
    (hg : ∀ m, g.coeff m ∈ E) :
    ∃ g₀ : MvPolynomial σ E, MvPolynomial.map (algebraMap E A) g₀ = g := by
  classical
  refine ⟨∑ m ∈ g.support, MvPolynomial.monomial m ⟨g.coeff m, hg m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

open scoped Classical in

def coeffSet (g : MvPolynomial σ A) : Finset A := g.support.image fun m => g.coeff m

theorem coeff_mem_of_coeffSet_subset (E : Subalgebra R A) (g : MvPolynomial σ A)
    (h : ↑(coeffSet g) ⊆ (E : Set A)) (m : σ →₀ ℕ) : g.coeff m ∈ E := by
  classical
  by_cases hm : m ∈ g.support
  · apply h
    simp only [coeffSet, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨m, hm, rfl⟩
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact zero_mem E

end Lift

section Model

variable {R₀ A B : Type*} [CommRing R₀] [CommRing A] [CommRing B]
  [Algebra R₀ A] [Algebra A B] {n : ℕ}
  (J₀ : Ideal (MvPolynomial (Fin n) R₀)) (f : MvPolynomial (Fin n) A →ₐ[A] B)

theorem algebraTensorAlgEquiv_comp_includeRight :
    ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A : _ ≃ₐ[A] _) :
        A ⊗[R₀] MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin n) A).comp
      (Algebra.TensorProduct.includeRight (R := R₀) (A := A) (B := MvPolynomial (Fin n) R₀) :
        MvPolynomial (Fin n) R₀ →+* A ⊗[R₀] MvPolynomial (Fin n) R₀)
      = MvPolynomial.map (algebraMap R₀ A) := by
  apply RingHom.ext
  intro p
  simp [Algebra.TensorProduct.includeRight_apply]

theorem ker_eq_map_map (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f) :
    RingHom.ker f = (J₀.map (Algebra.TensorProduct.includeRight (R := R₀) (A := A))).map
      ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A : _ ≃ₐ[A] _) :
        A ⊗[R₀] MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin n) A) := by
  rw [← hJ, ← algebraTensorAlgEquiv_comp_includeRight (R₀ := R₀) (A := A) (n := n),
    ← Ideal.map_map]
  rfl

def modelEquiv (hf : Function.Surjective f)
    (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f) :
    A ⊗[R₀] (MvPolynomial (Fin n) R₀ ⧸ J₀) ≃ₐ[A] B :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R₀) A (MvPolynomial (Fin n) R₀) A J₀).trans
    ((Ideal.quotientEquivAlg (J₀.map (Algebra.TensorProduct.includeRight (R := R₀) (A := A)))
        (RingHom.ker f) (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A)
        (ker_eq_map_map J₀ f hJ)).trans
      (Ideal.quotientKerAlgEquivOfSurjective hf))

theorem modelEquiv_tmul_mk (hf : Function.Surjective f)
    (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f)
    (a : A) (g₀ : MvPolynomial (Fin n) R₀) :
    modelEquiv J₀ f hf hJ (a ⊗ₜ Ideal.Quotient.mk J₀ g₀)
      = algebraMap A B a * f (MvPolynomial.map (algebraMap R₀ A) g₀) := by
  change Ideal.quotientKerAlgEquivOfSurjective hf
      (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A)
        (ker_eq_map_map J₀ f hJ)
        (Algebra.TensorProduct.tensorQuotientEquiv (R := R₀) A (MvPolynomial (Fin n) R₀) A J₀
          (a ⊗ₜ Ideal.Quotient.mk J₀ g₀))) = _
  rw [Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  change Ideal.quotientKerAlgEquivOfSurjective hf
      (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A)
        (ker_eq_map_map J₀ f hJ) (Ideal.Quotient.mk _ (a ⊗ₜ g₀))) = _
  rw [Ideal.quotientEquivAlg_mk, Ideal.quotientKerAlgEquivOfSurjective_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul, map_smul, Algebra.smul_def]

theorem modelEquiv_one_tmul_mk (hf : Function.Surjective f)
    (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f)
    (g₀ : MvPolynomial (Fin n) R₀) :
    modelEquiv J₀ f hf hJ (1 ⊗ₜ Ideal.Quotient.mk J₀ g₀)
      = f (MvPolynomial.map (algebraMap R₀ A) g₀) := by
  rw [modelEquiv_tmul_mk, map_one, one_mul]

end Model

section MapSpan

variable {R₀ A : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]

theorem map_span_range_lift {n : ℕ} (tk : Finset (MvPolynomial (Fin n) A))
    (g₀ : tk → MvPolynomial (Fin n) R₀)
    (hg₀ : ∀ g, MvPolynomial.map (algebraMap R₀ A) (g₀ g) = g) :
    (Ideal.span (Set.range g₀)).map (MvPolynomial.map (algebraMap R₀ A))
      = Ideal.span (↑tk : Set (MvPolynomial (Fin n) A)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  congr 1
  ext g
  simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe]
  constructor
  · rintro ⟨g', rfl⟩
    rw [hg₀]
    exact g'.2
  · intro hg
    exact ⟨⟨g, hg⟩, hg₀ ⟨g, hg⟩⟩

end MapSpan

section Assembly

lemma fg_comap_of_surjective {P A' : Type*} [CommRing P] [CommRing A'] (f : P →+* A') (hf : Function.Surjective f)
    (hk : (RingHom.ker f).FG) (Q : Ideal A') (hQ : Q.FG) : (Q.comap f).FG := by
  classical
  obtain ⟨T, rfl⟩ := hQ
  have hT : (↑T : Set A') ⊆ f '' Set.univ := by rw [Set.image_univ, hf.range_eq]; exact Set.subset_univ _
  obtain ⟨T', -, rfl⟩ := Finset.subset_set_image_iff.mp hT
  have : Ideal.comap f (Ideal.span (↑(T'.image f) : Set A')) = Ideal.span (↑T' : Set P) ⊔ RingHom.ker f := by
    rw [Finset.coe_image, ← Ideal.map_span, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot]
  rw [this]
  exact Submodule.FG.sup ⟨T', rfl⟩ hk

theorem ker_fg_of_descent (P : Type*) (A : Type*) (B : Type*) [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation P B]
    (A₁ : Type*) [CommRing A₁] [Algebra A₁ A] (B₁ : Type*) [CommRing B₁] [Algebra A₁ B₁]
    [Module.Flat A₁ B₁] [Algebra.FinitePresentation A₁ B₁]
    (e : A ⊗[A₁] B₁ ≃ₐ[A] B)
    (R₁ : Type*) [CommRing R₁] [Algebra R₁ P] [Algebra R₁ A₁] [IsNoetherianRing R₁]
    (hρ : Function.Surjective (algebraMap R₁ A₁))
    (hcompat : ∀ r : R₁, algebraMap A₁ A (algebraMap R₁ A₁ r) = algebraMap P A (algebraMap R₁ P r)) :
    (RingHom.ker (algebraMap P A)).FG := by
  classical
  have hK₁ : (RingHom.ker (algebraMap R₁ A₁)).FG := IsNoetherian.noetherian _
  let I₁ : Ideal P := (RingHom.ker (algebraMap R₁ A₁)).map (algebraMap R₁ P)
  have hI₁fg : I₁.FG := hK₁.map _
  have hI₁ : I₁ ≤ RingHom.ker (algebraMap P A) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [RingHom.mem_ker] at hr
    rw [Ideal.mem_comap, RingHom.mem_ker, ← hcompat, hr, map_zero]
  let A' := P ⧸ I₁
  have hkerσ : RingHom.ker (algebraMap R₁ A₁) ≤ RingHom.ker ((Ideal.Quotient.mk I₁).comp (algebraMap R₁ P)) := by
    intro r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr
  let σ : A₁ →+* A' := ((algebraMap R₁ A₁).liftOfSurjective hρ) ⟨_, hkerσ⟩
  have hσ : ∀ r : R₁, σ (algebraMap R₁ A₁ r) = Ideal.Quotient.mk I₁ (algebraMap R₁ P r) := fun r ↦
    RingHom.liftOfSurjective_comp_apply (algebraMap R₁ A₁) hρ ⟨_, hkerσ⟩ r
  letI algA₁A' : Algebra A₁ A' := σ.toAlgebra
  let τ : A' →ₐ[P] A := Ideal.Quotient.liftₐ I₁ (Algebra.ofId P A) fun a ha ↦ hI₁ ha
  letI algA'A : Algebra A' A := τ.toRingHom.toAlgebra
  haveI : IsScalarTower P A' A := IsScalarTower.of_algebraMap_eq fun p ↦ (τ.commutes p).symm
  have hτ : Function.Surjective (algebraMap A' A) := fun a ↦ by
    obtain ⟨p, rfl⟩ := hπ a
    exact ⟨Ideal.Quotient.mk I₁ p, τ.commutes p⟩
  haveI : IsScalarTower A₁ A' A := IsScalarTower.of_algebraMap_eq fun x ↦ by
    obtain ⟨r, rfl⟩ := hρ x
    change algebraMap A₁ A (algebraMap R₁ A₁ r) = τ (σ (algebraMap R₁ A₁ r))
    rw [hσ, hcompat]
    exact (τ.commutes (algebraMap R₁ P r)).symm
  letI algA'B : Algebra A' B := ((algebraMap A B).comp (algebraMap A' A)).toAlgebra
  haveI : IsScalarTower A' A B := IsScalarTower.of_algebraMap_eq fun r ↦ rfl
  haveI : IsScalarTower P A' B := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change algebraMap P B p = algebraMap A B (algebraMap A' A (algebraMap P A' p))
    rw [← IsScalarTower.algebraMap_apply P A' A, ← IsScalarTower.algebraMap_apply P A B]
  haveI : Algebra.FiniteType P A' := inferInstance
  haveI : Algebra.FinitePresentation A' B := Algebra.FinitePresentation.of_restrict_scalars_finitePresentation P A' B

  let Ξ : A ⊗[A'] (A' ⊗[A₁] B₁) ≃ₐ[A] B := (Algebra.TensorProduct.cancelBaseChange A₁ A' A A B₁).trans e
  haveI : Module.FaithfullyFlat A (A ⊗[A'] (A' ⊗[A₁] B₁)) :=
    Module.FaithfullyFlat.of_linearEquiv (R := A) (M := B) Ξ.toLinearEquiv
  let Ξ' : B ≃ₐ[A'] A ⊗[A'] (A' ⊗[A₁] B₁) := (Ξ.restrictScalars A').symm
  haveI : Algebra.FinitePresentation A' (A ⊗[A'] (A' ⊗[A₁] B₁)) :=
    Algebra.FinitePresentation.equiv (R := A') (A := B) (B := A ⊗[A'] (A' ⊗[A₁] B₁)) Ξ'

  have hQ : (RingHom.ker (algebraMap A' A)).FG :=
    ker_fg_of_faithfullyFlat_baseChange (A' := A') (A := A) (B' := A' ⊗[A₁] B₁) hτ
  have hker : RingHom.ker (algebraMap P A) = (RingHom.ker (algebraMap A' A)).comap (Ideal.Quotient.mk I₁) := by
    rw [RingHom.comap_ker, IsScalarTower.algebraMap_eq P A' A]; rfl
  rw [hker]
  exact fg_comap_of_surjective _ Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]) _ hQ

theorem ker_fg_of_model (P : Type*) (A : Type*) (B : Type*) [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation P B]
    (R₀ : Type*) [CommRing R₀] [Algebra R₀ P] [Algebra R₀ A] [IsScalarTower R₀ P A] [IsNoetherianRing R₀]
    (Bq : Type*) [CommRing Bq] [Algebra R₀ Bq] [Algebra.FinitePresentation R₀ Bq]
    (Φ : A ⊗[R₀] Bq ≃ₐ[A] B) :
    (RingHom.ker (algebraMap P A)).FG := by
  classical

  haveI : Module.Flat A (A ⊗[R₀] Bq) := Module.Flat.of_linearEquiv Φ.toLinearEquiv
  obtain ⟨A₁, hA₁fg, -, hA₁flat⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := R₀) (R := A) (B₀ := Bq) ∅
  haveI := hA₁flat

  obtain ⟨s₁, hs₁⟩ := hA₁fg
  have hπ2 : ∀ a : A, ∃ p : P, algebraMap P A p = a := hπ
  choose ℓ hℓ using hπ2
  let R₁ : Subalgebra R₀ P := Algebra.adjoin R₀ (↑(s₁.image ℓ) : Set P)
  let πR₀ : P →ₐ[R₀] A := IsScalarTower.toAlgHom R₀ P A
  have hrange : (πR₀.comp R₁.val).range = A₁ := by
    rw [AlgHom.range_comp, Subalgebra.range_val, AlgHom.map_adjoin, ← hs₁, Finset.coe_image, ← Set.image_comp]
    congr 1
    ext a
    simp [πR₀, hℓ]
  let ρ : R₁ →ₐ[R₀] A₁ := (πR₀.comp R₁.val).codRestrict A₁ fun r ↦ hrange.le ⟨r, rfl⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨a, ha⟩
    obtain ⟨r, hr⟩ := hrange.ge ha
    exact ⟨r, Subtype.ext hr⟩
  letI algR₁A₁ : Algebra R₁ A₁ := ρ.toRingHom.toAlgebra
  haveI : Algebra.FiniteType R₀ R₁ := ⟨(Subalgebra.fg_top R₁).mpr (Subalgebra.fg_adjoin_finset _)⟩
  haveI : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing R₀ R₁
  exact ker_fg_of_descent P A B hπ A₁ (A₁ ⊗[R₀] Bq)
    ((Algebra.TensorProduct.cancelBaseChange R₀ A₁ A A Bq).trans Φ) R₁ hρ fun r ↦ rfl

theorem ker_fg_of_lifts (P : Type*) (A : Type*) (B : Type*) [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation P B]
    (R₀ : Type*) [CommRing R₀] [Algebra R₀ P] [Algebra R₀ A] [IsScalarTower R₀ P A] [IsNoetherianRing R₀]
    {k : ℕ} (ψ : MvPolynomial (Fin k) A →ₐ[A] B) (hψ : Function.Surjective ψ)
    (tk : Finset (MvPolynomial (Fin k) A)) (htk : Ideal.span (↑tk : Set (MvPolynomial (Fin k) A)) = RingHom.ker ψ)
    (g₀ : tk → MvPolynomial (Fin k) R₀) (hg₀ : ∀ g, MvPolynomial.map (algebraMap R₀ A) (g₀ g) = g) :
    (RingHom.ker (algebraMap P A)).FG := by
  classical
  let J₀ : Ideal (MvPolynomial (Fin k) R₀) := Ideal.span (Set.range g₀)
  have hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker ψ := by
    rw [← htk]; exact map_span_range_lift tk g₀ hg₀
  haveI : Algebra.FinitePresentation R₀ (MvPolynomial (Fin k) R₀ ⧸ J₀) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range g₀))
  exact ker_fg_of_model P A B hπ R₀ (MvPolynomial (Fin k) R₀ ⧸ J₀) (modelEquiv J₀ ψ hψ hJ)

theorem ker_fg_of_surjective (P : Type*) (A : Type*) (B : Type*) [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    (hπ : Function.Surjective (algebraMap P A))
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation P B] :
    (RingHom.ker (algebraMap P A)).FG := by
  classical
  obtain ⟨k, ψ, hψ, hkerψ⟩ := (‹Algebra.FinitePresentation A B›).out
  obtain ⟨tk, htk⟩ := hkerψ
  have htk' : Ideal.span (↑tk : Set (MvPolynomial (Fin k) A)) = RingHom.ker ψ := htk
  choose gl hgl using fun g : tk ↦ MvPolynomial.map_surjective (algebraMap P A) hπ (g : MvPolynomial (Fin k) A)
  let c : Finset P := Finset.univ.biUnion fun g : tk ↦ coeffSet (gl g)
  let R₀ : Subalgebra ℤ P := Algebra.adjoin ℤ (↑c : Set P)
  haveI : Algebra.FiniteType ℤ R₀ := ⟨(Subalgebra.fg_top R₀).mpr (Subalgebra.fg_adjoin_finset c)⟩
  haveI : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing ℤ R₀
  have hcoef : ∀ g : tk, ∀ m, (gl g).coeff m ∈ R₀ := fun g ↦
    coeff_mem_of_coeffSet_subset R₀ (gl g) fun a ha ↦ Algebra.subset_adjoin (by
      simp only [c, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
        Finset.mem_coe]
      exact ⟨g, ha⟩)
  choose g₀ hg₀ using fun g : tk ↦ exists_map_eq_of_coeff_mem R₀ (gl g) (hcoef g)
  have hg₀A : ∀ g : tk, MvPolynomial.map (algebraMap R₀ A) (g₀ g) = g := fun g ↦ by
    rw [IsScalarTower.algebraMap_eq R₀ P A, ← MvPolynomial.map_map, hg₀, hgl]
  exact ker_fg_of_lifts P A B hπ R₀ ψ hψ tk htk' g₀ hg₀A

theorem main (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A := by
  classical
  haveI : Algebra.FiniteType R B := inferInstance
  have hft : Algebra.FiniteType R A := Algebra.FiniteType.of_faithfullyFlat_of_finitePresentation R A B
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  letI algPA : Algebra (MvPolynomial (Fin n) R) A := π.toRingHom.toAlgebra
  haveI : IsScalarTower R (MvPolynomial (Fin n) R) A := IsScalarTower.of_algebraMap_eq fun r ↦ (π.commutes r).symm
  letI algPB : Algebra (MvPolynomial (Fin n) R) B := ((algebraMap A B).comp π.toRingHom).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) R) A B := IsScalarTower.of_algebraMap_eq fun p ↦ rfl
  haveI : IsScalarTower R (MvPolynomial (Fin n) R) B := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R B r = algebraMap A B (π (algebraMap R (MvPolynomial (Fin n) R) r))
    rw [π.commutes, ← IsScalarTower.algebraMap_apply]
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin n) R) B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R (MvPolynomial (Fin n) R) B
  have hπ' : Function.Surjective (Algebra.ofId (MvPolynomial (Fin n) R) A) := hπ
  have hI : (RingHom.ker (Algebra.ofId (MvPolynomial (Fin n) R) A)).FG :=
    ker_fg_of_surjective (MvPolynomial (Fin n) R) A B hπ
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin n) R)
      (MvPolynomial (Fin n) R ⧸ RingHom.ker (Algebra.ofId (MvPolynomial (Fin n) R) A)) :=
    Algebra.FinitePresentation.quotient hI
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin n) R) A :=
    Algebra.FinitePresentation.equiv (Ideal.quotientKerAlgEquivOfSurjective hπ')
  exact Algebra.FinitePresentation.trans (R := R) (A := MvPolynomial (Fin n) R) (B := A)

end Assembly

end FinitePresentationFlatDescent

end

theorem solution
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A :=
  FinitePresentationFlatDescent.main R A B

end S_Algebra_FinitePresentation_of_faithfullyFlat_of_finitePresentation
end FermatProofs
end
section

set_option autoImplicit false

universe u v w

open TensorProduct

theorem Algebra.FinitePresentation.of_faithfullyFlat_of_finitePresentation
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_FinitePresentation_of_faithfullyFlat_of_finitePresentation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_flat_of_surjective

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace FlatAffineCover

theorem exists_affine_cover (W : Scheme.{u}) [CompactSpace W] :
    ∃ (T : Scheme.{u}) (p : T ⟶ W), Surjective p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ IsAffine T := by
  let 𝒰 := W.affineCover.finiteSubcover
  let p : ∐ (fun i : 𝒰.I₀ ↦ 𝒰.X i) ⟶ W := Sigma.desc (fun i ↦ 𝒰.f i)
  have hι : ∀ i, Sigma.ι (fun i : 𝒰.I₀ ↦ 𝒰.X i) i ≫ p = 𝒰.f i := fun i ↦ Sigma.ι_desc _ _
  refine ⟨_, p, ⟨fun x ↦ ?_⟩, ?_, ?_, inferInstance⟩
  · obtain ⟨i, x, rfl⟩ := W.affineCover.finiteSubcover.exists_eq x
    use Sigma.ι W.affineCover.finiteSubcover.X i x
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (sigmaOpenCover _)]
    intro i
    change Flat (Sigma.ι (fun i : 𝒰.I₀ ↦ 𝒰.X i) i ≫ p)
    rw [hι]; infer_instance
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation) (sigmaOpenCover _)]
    intro i
    change LocallyOfFinitePresentation (Sigma.ι (fun i : 𝒰.I₀ ↦ 𝒰.X i) i ≫ p)
    rw [hι]; infer_instance

end FlatAffineCover

open FlatAffineCover in
theorem solution
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [LocallyOfFinitePresentation f] [Surjective f]
    [QuasiCompact f] [LocallyOfFinitePresentation (f ≫ g)] : LocallyOfFinitePresentation g := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation)]
  intro U V e
  have hU : IsAffineOpen (U : Z.Opens) := U.2
  have hV : IsAffineOpen (V : Y.Opens) := V.2

  set W : X.Opens := f ⁻¹ᵁ (V : Y.Opens) with hWdef
  have hWc : IsCompact (W : Set X) :=
    QuasiCompact.isCompact_preimage (f := f) _ (V : Y.Opens).isOpen hV.isCompact
  haveI : CompactSpace (W : X.Opens) := isCompact_iff_compactSpace.mp hWc
  obtain ⟨T, p, hp, hpflat, hplfp, hT⟩ := exists_affine_cover (W : X.Opens)

  let q : T ⟶ Y := p ≫ W.ι ≫ f
  have hT' : IsAffineOpen (⊤ : T.Opens) := isAffineOpen_top T
  have hqapp : ∀ t : T, q t = f (p t).val := fun t ↦ by
    simp only [q, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  have eq : (⊤ : T.Opens) ≤ q ⁻¹ᵁ (V : Y.Opens) := by
    rintro t -
    rw [Scheme.Hom.mem_preimage, hqapp]
    exact (p t).2
  have eqU : (⊤ : T.Opens) ≤ (q ≫ g) ⁻¹ᵁ (U : Z.Opens) := by
    rw [Scheme.Hom.comp_preimage]; exact eq.trans (Scheme.Hom.preimage_mono q e)
  let Tt : T.affineOpens := ⟨⊤, hT'⟩

  set φRA : (Γ(Z, U) : Type u) →+* Γ(Y, V) := (g.appLE U V e).hom with hφRA
  set φAB : (Γ(Y, V) : Type u) →+* Γ(T, ⊤) := (q.appLE V ⊤ eq).hom with hφAB
  have hcomp : φAB.comp φRA = ((q ≫ g).appLE U ⊤ eqU).hom := by
    rw [hφRA, hφAB, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]

  haveI : Flat q := by simp only [q]; infer_instance
  haveI : LocallyOfFinitePresentation q := by simp only [q]; infer_instance
  haveI : LocallyOfFinitePresentation (q ≫ g) := by
    have : q ≫ g = p ≫ W.ι ≫ (f ≫ g) := by simp only [q, Category.assoc]
    rw [this]; infer_instance

  have hflat : φAB.Flat := by
    rw [hφAB]; exact HasRingHomProperty.appLE (P := @Flat) (f := q) inferInstance V Tt eq
  have hfpAB : φAB.FinitePresentation := by
    rw [hφAB]; exact HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) (f := q) inferInstance V Tt eq
  have hfpRB : (φAB.comp φRA).FinitePresentation := by
    rw [hcomp]; exact HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) (f := q ≫ g) inferInstance U Tt eqU

  have hsurj : Function.Surjective (PrimeSpectrum.comap φAB) := by
    intro 𝔭
    have hy : hV.fromSpec 𝔭 ∈ (V : Y.Opens) := by
      have : hV.fromSpec 𝔭 ∈ Set.range hV.fromSpec := ⟨𝔭, rfl⟩
      rwa [hV.range_fromSpec] at this
    obtain ⟨x, hx⟩ := f.surjective (hV.fromSpec 𝔭)
    have hxW : x ∈ W := by rw [hWdef, Scheme.Hom.mem_preimage, hx]; exact hy
    obtain ⟨t, ht⟩ := hp.surj ⟨x, hxW⟩
    have hqt : q t = hV.fromSpec 𝔭 := by rw [hqapp, ht, ← hx]
    have htr : t ∈ Set.range hT'.fromSpec := by rw [hT'.range_fromSpec]; trivial
    obtain ⟨𝔮, rfl⟩ := htr
    refine ⟨𝔮, ?_⟩
    apply hV.fromSpec.isOpenEmbedding.injective
    have hnat := IsAffineOpen.SpecMap_appLE_fromSpec q hV hT' eq
    have h1 : hV.fromSpec ((Spec.map (q.appLE V ⊤ eq)) 𝔮) = q (hT'.fromSpec 𝔮) := by
      rw [← Scheme.Hom.comp_apply, hnat, Scheme.Hom.comp_apply]
    rw [← hqt, ← h1, hφAB]
    rfl

  algebraize [φRA, φAB, φAB.comp φRA]
  haveI : Module.FaithfullyFlat (Γ(Y, V) : Type u) (Γ(T, ⊤) : Type u) :=
    Module.FaithfullyFlat.of_comap_surjective hsurj
  exact Algebra.FinitePresentation.of_faithfullyFlat_of_finitePresentation (Γ(Z, U) : Type u) (Γ(Y, V) : Type u) (Γ(T, ⊤) : Type u)

end S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_flat_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_flat_of_surjective
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [LocallyOfFinitePresentation f] [Surjective f]
    [QuasiCompact f] [LocallyOfFinitePresentation (f ≫ g)] : LocallyOfFinitePresentation g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_flat_of_surjective.solution
end
section
namespace FermatProofs.S_Algebra_injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w w'

open scoped Pointwise

namespace KoszulSyzygyH1Cotangent

section Alt

variable {A : Type*} [CommRing A]

def IsAlt {n : ℕ} {M : Type*} [AddCommGroup M] (d : Fin n → Fin n → M) : Prop :=
  (∀ j, d j j = 0) ∧ ∀ j l, d j l = - d l j

theorem sum_sum_smul_eq_zero_of_isAlt {n : ℕ} {M : Type*} [AddCommGroup M] [Module A M]
    (a : Fin n → A) (d : Fin n → Fin n → M) (hd : IsAlt d) :
    ∑ j, ∑ l, (a j * a l) • d j l = 0 := by
  classical
  rw [← Finset.sum_product' Finset.univ Finset.univ (fun j l => (a j * a l) • d j l)]
  refine Finset.sum_ninvolution (fun p => p.swap) ?_ ?_ (fun p => Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun p => Prod.swap_swap p)
  · rintro ⟨j, l⟩
    simp only [Prod.swap_prod_mk]
    rw [hd.2 l j, mul_comm (a l) (a j), smul_neg, add_neg_cancel]
  · rintro ⟨j, l⟩ hne heq
    apply hne
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp only [hd.1, smul_zero]

theorem exists_isAlt_lift {n : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (π : M →+ N) (hπ : Function.Surjective π) (d : Fin n → Fin n → N) (hd : IsAlt d) :
    ∃ D : Fin n → Fin n → M, IsAlt D ∧ ∀ j l, π (D j l) = d j l := by
  classical
  choose L hL using hπ
  refine ⟨fun j l => if j < l then L (d j l) else if l < j then - L (d l j) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j; simp
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp [h, hL]
    · simp [hd.1 j]
    · simp [h, not_lt.mpr h.le, hL, ← hd.2 j l]

def HasKoszulSyzygies {n : ℕ} (r : Fin n → A) : Prop :=
  ∀ m : Fin n → A, ∑ j, r j * m j = 0 →
    ∃ d : Fin n → Fin n → A, IsAlt d ∧ ∀ j, m j = ∑ l, r l * d j l

end Alt

end KoszulSyzygyH1Cotangent

namespace KoszulSyzygyH1Cotangent

section KerSq

variable {A B : Type*} [CommRing A] [CommRing B]

theorem exists_sum_eq_of_mem_span_range_mul {n : ℕ} (v : Fin n → A) (N : Ideal A) {x : A}
    (hx : x ∈ Ideal.span (Set.range v) * N) : ∃ m : Fin n → N, x = ∑ j, v j * m j := by
  classical
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp ha
    refine ⟨fun j => ⟨c j * b, N.mul_mem_left _ hb⟩, ?_⟩
    simp only [Finset.sum_mul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rintro x y ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    refine ⟨fun j => m₁ j + m₂ j, ?_⟩
    simp only [Submodule.coe_add, mul_add, Finset.sum_add_distrib]

theorem ker_inf_sq_le_ker_mul (φ : A →+* B) (hφ : Function.Surjective φ) {n : ℕ} (r : Fin n → B)
    (hsyz : HasKoszulSyzygies r) :
    RingHom.ker φ ⊓ (Ideal.comap φ (Ideal.span (Set.range r))) ^ 2 ≤
      RingHom.ker φ * Ideal.comap φ (Ideal.span (Set.range r)) := by
  classical

  choose rt hrt using fun j => hφ (r j)
  set I' := RingHom.ker φ with hI'
  set F : Ideal A := Ideal.span (Set.range rt) with hF
  have hmapF : F.map φ = Ideal.span (Set.range r) := by
    rw [hF, Ideal.map_span, ← Set.range_comp]
    have : (⇑φ ∘ rt) = r := funext fun j => hrt j
    rw [this]
  have hJ : Ideal.comap φ (Ideal.span (Set.range r)) = F ⊔ I' := by
    rw [← hmapF, Ideal.comap_map_of_surjective φ hφ, hI', ← RingHom.ker_eq_comap_bot]
  set J := Ideal.comap φ (Ideal.span (Set.range r)) with hJdef
  have hI'J : I' ≤ J := by rw [hJ]; exact le_sup_right
  have hFJ : F ≤ J := by rw [hJ]; exact le_sup_left

  have hsq : J ^ 2 ≤ I' * J ⊔ F ^ 2 := by
    rw [pow_two, pow_two]
    conv_lhs => rw [hJ]
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact le_sup_right
    · rw [mul_comm]; exact le_sup_of_le_left (Ideal.mul_mono_right hFJ)
    · exact le_sup_of_le_left (Ideal.mul_mono_right hFJ)
    · exact le_sup_of_le_left (Ideal.mul_mono_right hI'J)

  rintro x ⟨hxI, hxJ⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hsq hxJ)
  have hzI : z ∈ I' := by
    have : y ∈ I' := Ideal.mul_le_left hy
    simpa using (Submodule.sub_mem _ hxI this)
  refine Submodule.add_mem _ hy ?_

  rw [pow_two, hF] at hz
  obtain ⟨m, rfl⟩ := exists_sum_eq_of_mem_span_range_mul rt (Ideal.span (Set.range rt)) hz

  have hrel : ∑ j, r j * φ (m j) = 0 := by
    have := (RingHom.mem_ker).mp (hI' ▸ hzI)
    simpa only [map_sum, map_mul, hrt] using this
  obtain ⟨dB, hdB, hmdB⟩ := hsyz (fun j => φ (m j)) hrel
  obtain ⟨D, hD, hDD⟩ := exists_isAlt_lift φ.toAddMonoidHom hφ dB hdB

  have he : ∀ j, (m j : A) - ∑ l, rt l * D j l ∈ I' := by
    intro j
    rw [hI', RingHom.mem_ker, map_sub, map_sum]
    simp only [map_mul, hrt]
    change φ (m j) - ∑ l, r l * φ.toAddMonoidHom (D j l) = 0
    simp only [hDD, hmdB j, sub_self]
  have hsplit : ∑ j, rt j * (m j : A) =
      ∑ j, rt j * ((m j : A) - ∑ l, rt l * D j l) + ∑ j, ∑ l, (rt j * rt l) • D j l := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, smul_eq_mul, mul_assoc]
    abel
  rw [hsplit, sum_sum_smul_eq_zero_of_isAlt rt D hD, add_zero]
  refine Ideal.sum_mem _ fun j _ => ?_
  exact Ideal.mul_mem_mul_rev (he j) (hFJ (Ideal.subset_span ⟨j, rfl⟩))

end KerSq

end KoszulSyzygyH1Cotangent

namespace KoszulSyzygyH1Cotangent

section Comp

p2m_open "Algebra Algebra.Generators MvPolynomial TensorProduct Algebra.TensorProduct"

universe w₁ w₂ u₁ u₂ u₃

variable {R : Type u₁} {S : Type u₂} {T : Type u₃} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  {ι : Type w₁} {σ : Type w₂} (Q : Generators S T ι) (P : Generators R S σ)

@[reducible] noncomputable def compAlgebra : Algebra P.Ring (Q.comp P).Ring :=
  ((Q.toComp P).toAlgHom : P.Ring →+* (Q.comp P).Ring).toAlgebra

attribute [local instance] compAlgebra

lemma compAlgebra_algebraMap_apply (p : P.Ring) :
    algebraMap P.Ring (Q.comp P).Ring p = rename Sum.inr p := by
  change (Q.toComp P).toAlgHom p = _
  rw [Generators.toComp_toAlgHom]

lemma compAlgebra_smul_def (p : P.Ring) (q : (Q.comp P).Ring) :
    p • q = rename Sum.inr p * q := by
  rw [Algebra.smul_def, compAlgebra_algebraMap_apply]

noncomputable def compLinearEquiv : MvPolynomial ι P.Ring ≃ₗ[P.Ring] (Q.comp P).Ring where
  toFun := (sumRingEquiv R ι σ).symm
  invFun := sumRingEquiv R ι σ
  map_add' := map_add _
  map_smul' p f := by
    rw [RingHom.id_apply, compAlgebra_smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq]
    congr 1
    change (((sumRingEquiv R ι σ).symm : MvPolynomial ι P.Ring →+* (Q.comp P).Ring).comp
        (C : P.Ring →+* MvPolynomial ι P.Ring)) p = rename Sum.inr p
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun s => ?_)
    · rw [RingHom.comp_apply, RingHom.coe_coe, sumRingEquiv_symm_C_C]
      exact (rename_C (Sum.inr (β := σ) (α := ι)) r).symm
    · rw [RingHom.comp_apply, RingHom.coe_coe, sumRingEquiv_symm_C_X]
      exact (rename_X (Sum.inr (β := σ) (α := ι)) s).symm
  left_inv p := (sumRingEquiv R ι σ).apply_symm_apply p
  right_inv p := (sumRingEquiv R ι σ).symm_apply_apply p

scoped instance compAlgebra_free : Module.Free P.Ring (Q.comp P).Ring :=
  Module.Free.of_equiv (compLinearEquiv Q P)

scoped instance compAlgebra_flat : Module.Flat P.Ring (Q.comp P).Ring := inferInstance

noncomputable def nu : (Q.comp P).Ring ⊗[P.Ring] P.ker →ₗ[P.Ring] (Q.comp P).Ring :=
  (TensorProduct.rid P.Ring (Q.comp P).Ring).toLinearMap ∘ₗ (P.ker.subtype.lTensor (Q.comp P).Ring)

lemma nu_tmul (q : (Q.comp P).Ring) (a : P.ker) :
    nu Q P (q ⊗ₜ a) = rename Sum.inr (a : P.Ring) * q := by
  simp only [nu, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, Submodule.coe_subtype, TensorProduct.rid_tmul, compAlgebra_smul_def]

lemma nu_injective : Function.Injective (nu Q P) := by
  refine (TensorProduct.rid P.Ring (Q.comp P).Ring).injective.comp ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap _ P.ker.injective_subtype

lemma map_toComp_le_ker : P.ker.map (Q.toComp P).toAlgHom ≤ (Q.comp P).ker := by
  rw [Q.ker_comp_eq_sup P]
  exact le_sup_left

lemma nu_mem_map (y : (Q.comp P).Ring ⊗[P.Ring] P.ker) :
    nu Q P y ∈ P.ker.map (Q.toComp P).toAlgHom := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | tmul q a =>
    rw [nu_tmul]
    rw [← Generators.toComp_toAlgHom Q P]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (Q.toComp P).toAlgHom a.2)
  | add x y hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy

lemma nu_mem_ker (y : (Q.comp P).Ring ⊗[P.Ring] P.ker) : nu Q P y ∈ (Q.comp P).ker :=
  map_toComp_le_ker Q P (nu_mem_map Q P y)

lemma algebraMap_rename_inr (p : P.Ring) :
    algebraMap (Q.comp P).Ring T (rename Sum.inr p) = algebraMap S T (algebraMap P.Ring S p) := by
  rw [Generators.algebraMap_apply, Generators.algebraMap_apply, ← toComp_toAlgHom Q P,
    Hom.algebraMap_toAlgHom]

noncomputable def thetaAux (q : (Q.comp P).Ring) :
    P.toExtension.ker →+ T ⊗[S] P.toExtension.Cotangent :=
  ((TensorProduct.mk S T P.toExtension.Cotangent)
      (algebraMap (Q.comp P).Ring T q)).toAddMonoidHom.comp
    (Extension.Cotangent.mk (P := P.toExtension)).toAddMonoidHom

lemma thetaAux_apply (q : (Q.comp P).Ring) (a : P.toExtension.ker) :
    thetaAux Q P q a = algebraMap (Q.comp P).Ring T q ⊗ₜ[S] Extension.Cotangent.mk a := rfl

noncomputable def theta : (Q.comp P).Ring ⊗[P.Ring] P.ker →+ T ⊗[S] P.toExtension.Cotangent :=
  TensorProduct.liftAddHom
    { toFun := thetaAux Q P
      map_zero' := by
        ext a
        rw [thetaAux_apply, map_zero, TensorProduct.zero_tmul, AddMonoidHom.zero_apply]
      map_add' := fun q q' => by
        ext a
        rw [thetaAux_apply, map_add, TensorProduct.add_tmul, AddMonoidHom.add_apply,
          thetaAux_apply, thetaAux_apply] }
    (fun p q a => by
      change thetaAux Q P (p • q) a = thetaAux Q P q (p • a)
      rw [thetaAux_apply, thetaAux_apply, compAlgebra_smul_def, map_mul, algebraMap_rename_inr,
        (Extension.Cotangent.mk (P := P.toExtension)).map_smul p a,
        ← algebraMap_smul S p (Extension.Cotangent.mk (P := P.toExtension) a),
        ← TensorProduct.smul_tmul, Algebra.smul_def])

lemma theta_tmul (q : (Q.comp P).Ring) (a : P.ker) :
    theta Q P (q ⊗ₜ a) = algebraMap (Q.comp P).Ring T q ⊗ₜ[S] Extension.Cotangent.mk a := rfl

lemma theta_surjective : Function.Surjective (theta Q P) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul t m =>
    obtain ⟨q, rfl⟩ := (Q.comp P).algebraMap_surjective t
    obtain ⟨a, rfl⟩ := Extension.Cotangent.mk_surjective m
    exact ⟨q ⊗ₜ a, theta_tmul Q P q a⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

noncomputable abbrev alpha :
    T ⊗[S] P.toExtension.Cotangent →ₗ[T] (Q.comp P).toExtension.Cotangent :=
  (Extension.Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T

lemma alpha_theta (y : (Q.comp P).Ring ⊗[P.Ring] P.ker) :
    alpha Q P (theta Q P y) = Extension.Cotangent.mk ⟨nu Q P y, nu_mem_ker Q P y⟩ := by
  induction y using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, eq_comm, Extension.Cotangent.mk_eq_zero_iff]
    simp only [map_zero]
    exact Ideal.zero_mem _
  | tmul q a =>
    rw [theta_tmul, LinearMap.liftBaseChange_tmul, Extension.Cotangent.map_mk, algebraMap_smul]
    apply Extension.Cotangent.ext
    rw [Extension.Cotangent.val_smul', Extension.Cotangent.val_mk, Extension.Cotangent.val_mk,
      ← LinearMap.map_smul]
    congr 1
    ext
    simp only [SetLike.val_smul, smul_eq_mul, Hom.toExtensionHom_toAlgHom_apply, nu_tmul,
      toComp_toAlgHom, mul_comm q]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add]
    congr 1
    ext
    simp only [Submodule.coe_add, map_add]

lemma exists_nu_eq_and_theta_eq_zero {w : (Q.comp P).Ring}
    (hw : w ∈ P.ker.map (Q.toComp P).toAlgHom * (Q.comp P).ker) :
    ∃ z, nu Q P z = w ∧ theta Q P z = 0 := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro i hi j hj
    have key : ∀ j ∈ (Q.comp P).ker, ∃ z, nu Q P z = i * j ∧ theta Q P z = 0 := by
      rw [Ideal.map] at hi
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hi
      · rintro _ ⟨a, ha, rfl⟩ j hj
        refine ⟨j ⊗ₜ ⟨a, ha⟩, ?_, ?_⟩
        · rw [nu_tmul, ← Generators.toComp_toAlgHom Q P]
        · rw [theta_tmul]
          have : algebraMap (Q.comp P).Ring T j = 0 := by
            rwa [Generators.algebraMap_apply, ← RingHom.mem_ker, ← Generators.ker_eq_ker_aeval_val]
          rw [this, TensorProduct.zero_tmul]
      · intro j _
        exact ⟨0, by rw [map_zero, zero_mul], by rw [map_zero]⟩
      · intro x y _ _ hx hy j hj
        obtain ⟨z₁, h₁, h₁'⟩ := hx j hj
        obtain ⟨z₂, h₂, h₂'⟩ := hy j hj
        exact ⟨z₁ + z₂, by rw [map_add, h₁, h₂, add_mul], by rw [map_add, h₁', h₂', add_zero]⟩
      · intro c x _ hx j hj
        obtain ⟨z, h, h'⟩ := hx (c * j) (Ideal.mul_mem_left _ c hj)
        exact ⟨z, by rw [h, smul_eq_mul]; ring, h'⟩
    exact key j hj
  · rintro x y ⟨z₁, h₁, h₁'⟩ ⟨z₂, h₂, h₂'⟩
    exact ⟨z₁ + z₂, by rw [map_add, h₁, h₂], by rw [map_add, h₁', h₂', add_zero]⟩

lemma map_ker_inf_sq_le {n : ℕ} (rs : Fin n → Q.Ring) (hrs : Q.ker = Ideal.span (Set.range rs))
    (hreg : HasKoszulSyzygies rs) :
    P.ker.map (Q.toComp P).toAlgHom ⊓ (Q.comp P).ker ^ 2 ≤
      P.ker.map (Q.toComp P).toAlgHom * (Q.comp P).ker := by
  have hker : P.ker.map (Q.toComp P).toAlgHom = RingHom.ker (Q.ofComp P).toAlgHom :=
    map_toComp_ker Q P
  have hJ : (Q.comp P).ker = Ideal.comap (Q.ofComp P).toAlgHom (Ideal.span (Set.range rs)) := by
    ext x
    rw [Ideal.mem_comap, ← hrs, Generators.ker_eq_ker_aeval_val, Generators.ker_eq_ker_aeval_val,
      RingHom.mem_ker, RingHom.mem_ker, Hom.algebraMap_toAlgHom, algebraMap_self_apply]
  rw [hker, hJ]
  exact ker_inf_sq_le_ker_mul ((Q.ofComp P).toAlgHom : (Q.comp P).Ring →+* Q.Ring)
    (toAlgHom_ofComp_surjective Q P) rs hreg

theorem alpha_injective {n : ℕ} (rs : Fin n → Q.Ring)
    (hrs : Q.ker = Ideal.span (Set.range rs)) (hreg : HasKoszulSyzygies rs) :
    Function.Injective (alpha Q P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := theta_surjective Q P x
  rw [alpha_theta, Extension.Cotangent.mk_eq_zero_iff] at hx
  have hmem : nu Q P y ∈ P.ker.map (Q.toComp P).toAlgHom ⊓ (Q.comp P).ker ^ 2 :=
    ⟨nu_mem_map Q P y, hx⟩
  obtain ⟨z, hz, hz'⟩ :=
    exists_nu_eq_and_theta_eq_zero Q P (map_ker_inf_sq_le Q P rs hrs hreg hmem)
  have hyz : y = z := nu_injective Q P (by rw [hz])
  rw [hyz, hz']

theorem h1_liftBaseChange_injective [Module.Flat S T] {n : ℕ} (rs : Fin n → Q.Ring)
    (hrs : Q.ker = Ideal.span (Set.range rs)) (hreg : HasKoszulSyzygies rs) :
    Function.Injective
      ((Extension.H1Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T) := by
  set L := (Extension.H1Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T with hL
  have hcomm : ∀ x, (Q.comp P).toExtension.h1Cotangentι (L x) =
      alpha Q P ((P.toExtension.h1Cotangentι).lTensor T x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul t x =>
      rw [hL, LinearMap.liftBaseChange_tmul, map_smul, LinearMap.lTensor_tmul,
        LinearMap.liftBaseChange_tmul]
      congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  have hflat : Function.Injective ((P.toExtension.h1Cotangentι).lTensor T) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Extension.h1Cotangentι_injective
  intro x y hxy
  have h1 : alpha Q P ((P.toExtension.h1Cotangentι).lTensor T x) =
      alpha Q P ((P.toExtension.h1Cotangentι).lTensor T y) := by
    rw [← hcomm, ← hcomm, hxy]
  exact hflat (alpha_injective Q P rs hrs hreg h1)

end Comp

section Main

p2m_open "Algebra Algebra.Generators MvPolynomial TensorProduct Algebra.TensorProduct"

universe w₁ u₁ u₂ u₃

attribute [local instance] compAlgebra

theorem main {R : Type u₁} {S : Type u₂} {T : Type u₃} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Module.Flat S T]
    {ι : Type w₁} (val : ι → T)
    (hval : Function.Surjective (MvPolynomial.aeval val : MvPolynomial ι S →ₐ[S] T))
    {n : ℕ} (rs : Fin n → MvPolynomial ι S)
    (hker : RingHom.ker (MvPolynomial.aeval val : MvPolynomial ι S →ₐ[S] T) =
      Ideal.span (Set.range rs))
    (hreg : HasKoszulSyzygies rs) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  let Q : Generators S T ι := Generators.ofSurjective val hval
  let P : Generators R S S := Generators.self R S
  have hrs : Q.ker = Ideal.span (Set.range rs) := by
    rw [Generators.ker_eq_ker_aeval_val]
    exact hker
  have hinj := h1_liftBaseChange_injective Q P rs hrs hreg

  let d : ((Q.comp P).toExtension).Hom (Generators.self R T).toExtension :=
    (Generators.defaultHom (Q.comp P) (Generators.self R T)).toExtensionHom
  let d' : (Generators.self R T).toExtension.Hom (Q.comp P).toExtension :=
    (Generators.defaultHom (Generators.self R T) (Q.comp P)).toExtensionHom
  have hfac : Algebra.H1Cotangent.map R R S T =
      (Extension.H1Cotangent.map d).restrictScalars S ∘ₗ
        Extension.H1Cotangent.map (Q.toComp P).toExtensionHom := by
    rw [Algebra.H1Cotangent.map, ← Extension.H1Cotangent.map_comp]
    exact Extension.H1Cotangent.map_eq _ _
  have hfac' : ∀ x, (Algebra.H1Cotangent.map R R S T).liftBaseChange T x =
      Extension.H1Cotangent.map d
        (((Extension.H1Cotangent.map (Q.toComp P).toExtensionHom).liftBaseChange T) x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul t x =>
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, map_smul, hfac]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hd : Function.Injective (Extension.H1Cotangent.map d) :=
    (Extension.H1Cotangent.equiv d d').injective
  intro x y hxy
  have := congrArg id hxy
  rw [hfac', hfac'] at hxy
  exact hinj (hd hxy)

end Main

end KoszulSyzygyH1Cotangent
p2m_reactivate "FermatProofs.S_Algebra_injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating.KoszulSyzygyH1Cotangent"

theorem solution
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    {ι : Type w'} (x : ι → T)
    (hx : Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T))
    {n : ℕ} (f : Fin n → MvPolynomial ι S)
    (hf : RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T) =
      Ideal.span (Set.range f))
    (hsyz : ∀ c : Fin n → MvPolynomial ι S, ∑ j, c j * f j = 0 →
      ∃ d : Fin n → Fin n → MvPolynomial ι S,
        (∀ j, d j j = 0) ∧ (∀ j l, d j l = -d l j) ∧ ∀ j, c j = ∑ l, f l * d j l) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) :=
  KoszulSyzygyH1Cotangent.main x hx f hf fun m hm => by
    obtain ⟨d, h1, h2, h3⟩ := hsyz m (by simpa only [mul_comm] using hm)
    exact ⟨d, ⟨h1, h2⟩, h3⟩
end S_Algebra_injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating
end FermatProofs
end
section

set_option autoImplicit false

universe u v w w'

open scoped TensorProduct

theorem Algebra.injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    {ι : Type w'} (x : ι → T)
    (hx : Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T))
    {n : ℕ} (f : Fin n → MvPolynomial ι S)
    (hf : RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T) =
      Ideal.span (Set.range f))
    (hsyz : ∀ c : Fin n → MvPolynomial ι S, ∑ j, c j * f j = 0 →
      ∃ d : Fin n → Fin n → MvPolynomial ι S,
        (∀ j, d j j = 0) ∧ (∀ j l, d j l = -d l j) ∧ ∀ j, c j = ∑ l, f l * d j l) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating.solution
end
section
namespace FermatProofs.S_Algebra_injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular

set_option autoImplicit false

universe u v w w'

open scoped TensorProduct Pointwise
open RingTheory.Sequence

namespace WeaklyRegularH1Cotangent

section Alt

variable {A : Type*} [CommRing A]

def IsAlt {n : ℕ} {M : Type*} [AddCommGroup M] (d : Fin n → Fin n → M) : Prop :=
  (∀ j, d j j = 0) ∧ ∀ j l, d j l = - d l j

theorem sum_sum_smul_eq_zero_of_isAlt {n : ℕ} {M : Type*} [AddCommGroup M] [Module A M]
    (a : Fin n → A) (d : Fin n → Fin n → M) (hd : IsAlt d) :
    ∑ j, ∑ l, (a j * a l) • d j l = 0 := by
  classical
  rw [← Finset.sum_product' Finset.univ Finset.univ (fun j l => (a j * a l) • d j l)]
  refine Finset.sum_ninvolution (fun p => p.swap) ?_ ?_ (fun p => Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun p => Prod.swap_swap p)
  · rintro ⟨j, l⟩
    simp only [Prod.swap_prod_mk]
    rw [hd.2 l j, mul_comm (a l) (a j), smul_neg, add_neg_cancel]
  · rintro ⟨j, l⟩ hne heq
    apply hne
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp only [hd.1, smul_zero]

theorem exists_isAlt_lift {n : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (π : M →+ N) (hπ : Function.Surjective π) (d : Fin n → Fin n → N) (hd : IsAlt d) :
    ∃ D : Fin n → Fin n → M, IsAlt D ∧ ∀ j l, π (D j l) = d j l := by
  classical
  choose L hL using hπ
  refine ⟨fun j l => if j < l then L (d j l) else if l < j then - L (d l j) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j; simp
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp [h, hL]
    · simp [hd.1 j]
    · simp [h, not_lt.mpr h.le, hL, ← hd.2 j l]

theorem exists_eq_smul_of_mem_smul_top {M : Type*} [AddCommGroup M] [Module A M]
    (r : A) {x : M} (hx : x ∈ r • (⊤ : Submodule A M)) : ∃ u : M, x = r • u := by
  obtain ⟨u, -, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists x r ⊤).mp hx
  exact ⟨u, hu.symm⟩

theorem exists_isAlt_of_sum_smul_eq_zero (n : ℕ) :
    ∀ {M : Type*} [AddCommGroup M] [Module A M] (r : Fin n → A)
      (_ : IsWeaklyRegular M (List.ofFn r)) (m : Fin n → M)
      (_ : ∑ j, r j • m j = 0),
      ∃ d : Fin n → Fin n → M, IsAlt d ∧ ∀ j, m j = ∑ l, r l • d j l := by
  induction n with
  | zero =>
    intro M _ _ r _ m _
    exact ⟨fun _ _ => 0, ⟨fun j => rfl, fun j l => by simp⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro M _ _ r hr m hm
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff] at hr
    obtain ⟨hreg, hrest⟩ := hr

    let π : M →ₗ[A] QuotSMulTop (r 0) M := Submodule.mkQ _
    have hπ0 : ∀ x : M, π (r 0 • x) = 0 := fun x => by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul x (r 0) ⊤ Submodule.mem_top
    have hm' : ∑ j : Fin n, r j.succ • π (m j.succ) = 0 := by
      have h1 : π (∑ j : Fin (n + 1), r j • m j) = 0 := by rw [hm, map_zero]
      rw [Fin.sum_univ_succ, map_add, hπ0, zero_add, map_sum] at h1
      simpa only [map_smul] using h1
    obtain ⟨d', hd', hmd'⟩ := ih (fun j => r j.succ) hrest (fun j => π (m j.succ)) hm'

    obtain ⟨d, hd, hdd⟩ := exists_isAlt_lift π.toAddMonoidHom (Submodule.mkQ_surjective _) d' hd'

    have hdef : ∀ j : Fin n, ∃ u : M, m j.succ - ∑ l, r l.succ • d j l = r 0 • u := by
      intro j
      apply exists_eq_smul_of_mem_smul_top
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      change π (m j.succ) - ∑ l, π (r l.succ • d j l) = 0
      simp only [map_smul]
      change π (m j.succ) - ∑ l, r l.succ • π.toAddMonoidHom (d j l) = 0
      simp only [hdd, ← hmd' j, sub_self]
    choose u hu using hdef

    have hm0 : m 0 = - ∑ j, r j.succ • u j := by
      have h1 : r 0 • (m 0 + ∑ j, r j.succ • u j) = 0 := by
        rw [Fin.sum_univ_succ] at hm
        have h2 : ∀ j : Fin n, m j.succ = ∑ l, r l.succ • d j l + r 0 • u j := fun j => by
          rw [← hu j, add_sub_cancel]
        simp only [h2, smul_add, Finset.sum_add_distrib, Finset.smul_sum, ← mul_smul] at hm
        rw [sum_sum_smul_eq_zero_of_isAlt (fun j => r j.succ) d hd, zero_add] at hm
        rw [smul_add, Finset.smul_sum]
        simpa only [← mul_smul, mul_comm (r 0)] using hm
      have h2 : r 0 • (m 0 + ∑ j, r j.succ • u j) = r 0 • 0 := by rw [h1, smul_zero]
      have h3 := hreg h2
      exact eq_neg_of_add_eq_zero_left h3

    refine ⟨fun j l => Fin.cases (Fin.cases 0 (fun l' => - u l') l)
      (fun j' => Fin.cases (u j') (fun l' => d j' l') l) j, ⟨?_, ?_⟩, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp [hd.1 j']
    · intro j l
      refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun l' => ?_) l
      · simp
      · simp
      · simp
      · simp [hd.2 j' l']
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]
        simp [hm0, Finset.sum_neg_distrib]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_succ, Fin.cases_zero]
        rw [← hu j']
        abel

end Alt

section SyzygyLocalization

variable {B : Type*} [CommRing B]

def HasKoszulSyzygies {n : ℕ} (r : Fin n → B) : Prop :=
  ∀ m : Fin n → B, ∑ j, r j * m j = 0 →
    ∃ d : Fin n → Fin n → B, IsAlt d ∧ ∀ j, m j = ∑ l, r l * d j l

def goodIdeal {n : ℕ} (r c : Fin n → B) : Ideal B where
  carrier := {u | ∃ d : Fin n → Fin n → B, IsAlt d ∧ ∀ j, u * c j = ∑ l, r l * d j l}
  zero_mem' := ⟨fun _ _ => 0, ⟨fun _ => rfl, fun _ _ => by simp⟩, fun j => by simp⟩
  add_mem' := by
    rintro u u' ⟨d, hd, hu⟩ ⟨d', hd', hu'⟩
    refine ⟨fun j l => d j l + d' j l, ⟨fun j => by simp [hd.1, hd'.1], fun j l => ?_⟩, fun j => ?_⟩
    · dsimp only; rw [hd.2 j l, hd'.2 j l]; abel
    · simp only [add_mul, hu, hu', mul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro a u ⟨d, hd, hu⟩
    refine ⟨fun j l => a * d j l, ⟨fun j => by simp [hd.1], fun j l => ?_⟩, fun j => ?_⟩
    · dsimp only; rw [hd.2 j l]; ring
    · simp only [smul_eq_mul, mul_assoc, hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring

lemma mem_goodIdeal_iff {n : ℕ} (r c : Fin n → B) (u : B) :
    u ∈ goodIdeal r c ↔ ∃ d : Fin n → Fin n → B, IsAlt d ∧ ∀ j, u * c j = ∑ l, r l * d j l :=
  Iff.rfl

lemma self_mem_goodIdeal {n : ℕ} (r c : Fin n → B) (hc : ∑ j, r j * c j = 0) (l : Fin n) :
    r l ∈ goodIdeal r c := by
  classical
  refine ⟨fun j i => (if i = l then c j else 0) - (if j = l then c i else 0), ⟨fun j => ?_,
    fun j i => ?_⟩, fun j => ?_⟩
  · exact sub_self _
  · ring
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    split_ifs with h
    · rw [hc, sub_zero, mul_comm]
    · rw [Finset.sum_const_zero, sub_zero, mul_comm]

lemma exists_isAlt_integer {n : ℕ} (M : Submonoid B) (L : Type*) [CommRing L] [Algebra B L]
    [IsLocalization M L] (D : Fin n → Fin n → L) (hD : IsAlt D) :
    ∃ (b : M) (d : Fin n → Fin n → B), IsAlt d ∧
      ∀ j l, algebraMap B L (d j l) = (b : B) • D j l := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M (fun p : Fin n × Fin n => D p.1 p.2)
  choose e he using hb
  refine ⟨b, fun j l => if j < l then e (j, l) else if l < j then - e (l, j) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j; simp
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]
  · intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp [h, he]
    · simp [hD.1 j]
    · simp only [h, not_lt.mpr h.le, if_false, if_true, map_neg, he]
      rw [hD.2 j l, smul_neg]

theorem hasKoszulSyzygies_of_forall_isWeaklyRegular {n : ℕ} (r : Fin n → B)
    (H : ∀ (m : Ideal B) [m.IsMaximal], Ideal.span (Set.range r) ≤ m →
      IsWeaklyRegular (Localization.AtPrime m)
        (List.ofFn fun j => algebraMap B (Localization.AtPrime m) (r j))) :
    HasKoszulSyzygies r := by
  classical
  intro c hc
  suffices htop : goodIdeal r c = ⊤ by
    have h1 : (1 : B) ∈ goodIdeal r c := by rw [htop]; exact Submodule.mem_top
    obtain ⟨d, hd, hd'⟩ := h1
    exact ⟨d, hd, fun j => by simpa using hd' j⟩
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  by_cases hrm : Ideal.span (Set.range r) ≤ m
  ·
    set L := Localization.AtPrime m
    have hreg := H m hrm
    have hrel : ∑ j, algebraMap B L (r j) • algebraMap B L (c j) = 0 := by
      simp only [smul_eq_mul, ← map_mul, ← map_sum, hc, map_zero]
    obtain ⟨D, hD, hcD⟩ := exists_isAlt_of_sum_smul_eq_zero n (fun j => algebraMap B L (r j)) hreg
      (fun j => algebraMap B L (c j)) hrel
    obtain ⟨b, d, hd, hdD⟩ := exists_isAlt_integer m.primeCompl L D hD

    have heq : ∀ j, ∃ t : m.primeCompl, (t : B) * ((b : B) * c j) = (t : B) * ∑ l, r l * d j l := by
      intro j
      apply (IsLocalization.eq_iff_exists m.primeCompl L).mp
      rw [map_mul, map_sum, ← Algebra.smul_def, hcD j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hdD]
      simp only [smul_eq_mul, Algebra.smul_def]
      ring
    choose t ht using heq
    set τ : B := ∏ j, (t j : B) with hτ
    have hτm : τ ∈ m.primeCompl := by
      rw [hτ]
      exact prod_mem fun j _ => (t j).2
    have hgood : τ * (b : B) ∈ goodIdeal r c := by
      refine ⟨fun j l => τ * d j l,
        ⟨fun j => by simp [hd.1], fun j l => by dsimp only; rw [hd.2 j l]; ring⟩, fun j => ?_⟩
      have hsplit : τ = (∏ i ∈ Finset.univ.erase j, (t i : B)) * (t j : B) :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
      calc τ * (b : B) * c j = (∏ i ∈ Finset.univ.erase j, (t i : B)) * ((t j : B) * ((b : B) * c j)) := by
              rw [hsplit]; ring
        _ = (∏ i ∈ Finset.univ.erase j, (t i : B)) * ((t j : B) * ∑ l, r l * d j l) := by rw [ht j]
        _ = ∑ l, r l * (τ * d j l) := by
              rw [hsplit, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
    have : τ * (b : B) ∈ m := hle hgood
    rcases hm.isPrime.mem_or_mem this with h | h
    · exact hτm h
    · exact b.2 h
  ·
    apply hrm
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hle (self_mem_goodIdeal r c hc l)

theorem hasKoszulSyzygies_get_of_forall_isWeaklyRegular (f : List B)
    (H : ∀ (m : Ideal B) [m.IsMaximal], Ideal.ofList f ≤ m →
      IsWeaklyRegular (Localization.AtPrime m)
        (f.map (algebraMap B (Localization.AtPrime m)))) :
    HasKoszulSyzygies f.get := by
  have hspan : Ideal.span (Set.range f.get) = Ideal.ofList f := by
    rw [Ideal.ofList]
    congr 1
    ext b
    simp only [Set.mem_range, Set.mem_setOf_eq, List.mem_iff_get]
  have hmap : ∀ (L : Type _) [CommRing L] [Algebra B L],
      f.map (algebraMap B L) = List.ofFn fun j => algebraMap B L (f.get j) := by
    intro L _ _
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp
  refine hasKoszulSyzygies_of_forall_isWeaklyRegular f.get fun m _ hm => ?_
  have := H m (hspan ▸ hm)
  rwa [hmap] at this

end SyzygyLocalization

section Functorial

p2m_open "Algebra TensorProduct.Algebra TensorProduct Algebra.TensorProduct"

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {T' : Type*} [CommRing T'] [Algebra R T'] [Algebra S T'] [Algebra T T']
    [IsScalarTower R S T'] [IsScalarTower R T T'] [IsScalarTower S T T']

lemma map_map (h : Algebra.H1Cotangent R S) :
    Algebra.H1Cotangent.map R R T T' (Algebra.H1Cotangent.map R R S T h) =
      Algebra.H1Cotangent.map R R S T' h := by
  rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
    ← (Extension.H1Cotangent.map
      (Generators.defaultHom (Generators.self R T) (Generators.self R T')).toExtensionHom
        ).coe_restrictScalars S,
    ← LinearMap.comp_apply, ← Extension.H1Cotangent.map_comp, Extension.H1Cotangent.map_eq]

variable (R S T T') in

noncomputable def phi (M : Type*) [AddCommGroup M] [Module S M] :
    T ⊗[S] M →ₗ[T] T' ⊗[S] M :=
  AlgebraTensorModule.map (Algebra.linearMap T T') LinearMap.id

lemma phi_tmul {M : Type*} [AddCommGroup M] [Module S M] (t : T) (m : M) :
    phi S T T' M (t ⊗ₜ m) = algebraMap T T' t ⊗ₜ m := rfl

lemma square (x : T ⊗[S] Algebra.H1Cotangent R S) :
    Algebra.H1Cotangent.map R R T T' ((Algebra.H1Cotangent.map R R S T).liftBaseChange T x) =
      (Algebra.H1Cotangent.map R R S T').liftBaseChange T'
        (phi S T T' (Algebra.H1Cotangent R S) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul t h =>
    rw [LinearMap.liftBaseChange_tmul, map_smul, map_map, phi_tmul,
      LinearMap.liftBaseChange_tmul, algebraMap_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma isBaseChange_phi (M : Type*) [AddCommGroup M] [Module S M] :
    IsBaseChange T' (phi S T T' M) := by
  refine IsBaseChange.of_comp (S := T) (f := (TensorProduct.mk S T M 1))
    (TensorProduct.isBaseChange S M T) ?_
  have : ((phi S T T' M : T ⊗[S] M →ₗ[S] T' ⊗[S] M) ∘ₗ TensorProduct.mk S T M 1) =
      TensorProduct.mk S T' M 1 := by
    ext m
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      LinearMap.coe_restrictScalars, phi_tmul, map_one]
  rw [this]
  exact TensorProduct.isBaseChange S M T'

end Functorial

section Main

p2m_open "Algebra TensorProduct.Algebra TensorProduct Algebra.TensorProduct"

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

scoped instance isLocalizedModule_phi (g : T) (M : Type*) [AddCommGroup M] [Module S M] :
    IsLocalizedModule (Submonoid.powers g) (phi S T (Localization.Away g) M) :=
  (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) (Localization.Away g) _).mpr
    (isBaseChange_phi M)

theorem chart {T' : Type w} [CommRing T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T']
    [Module.Flat S T'] {ι : Type w'} (x : ι → T') (f : List (MvPolynomial ι S))
    (hx : Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T'))
    (hf : RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T') = Ideal.ofList f)
    (hreg : ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T').liftBaseChange T') := by
  have hsyz := hasKoszulSyzygies_get_of_forall_isWeaklyRegular f hreg
  have hspan : Ideal.ofList f = Ideal.span (Set.range f.get) := by
    rw [Ideal.ofList]
    congr 1
    ext b
    simp only [Set.mem_range, Set.mem_setOf_eq, List.mem_iff_get]
  refine Algebra.injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating
    x hx f.get (hf.trans hspan) fun c hc => ?_
  obtain ⟨d, hd, hcd⟩ := hsyz c (by simpa only [mul_comm] using hc)
  exact ⟨d, hd.1, hd.2, hcd⟩

theorem main [Module.Flat S T]
    (s : Set T) (hs : Ideal.span s = ⊤)
    (H : ∀ g ∈ s, ∃ (ι : Type w') (x : ι → Localization.Away g) (f : List (MvPolynomial ι S)),
      Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) ∧
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) =
        Ideal.ofList f ∧
      ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Module.eq_zero_of_isLocalized_span s hs
    (fun g : s => Localization.Away (g : T) ⊗[S] Algebra.H1Cotangent R S)
    (fun g : s => phi S T (Localization.Away (g : T)) (Algebra.H1Cotangent R S)) x ?_
  rintro ⟨g, hg⟩
  obtain ⟨ι, y, f, hy, hf, hreg⟩ := H g hg
  haveI : Module.Flat S (Localization.Away g) := Module.Flat.trans S T (Localization.Away g)
  have hinj := chart (R := R) (S := S) (T' := Localization.Away g) y f hy hf hreg
  rw [injective_iff_map_eq_zero] at hinj
  refine hinj _ ?_
  rw [← square, hx, map_zero]

end Main

end WeaklyRegularH1Cotangent
p2m_reactivate "FermatProofs.S_Algebra_injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular.WeaklyRegularH1Cotangent"

theorem solution
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    (s : Set T) (hs : Ideal.span s = ⊤)
    (H : ∀ g ∈ s, ∃ (ι : Type w') (x : ι → Localization.Away g) (f : List (MvPolynomial ι S)),
      Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) ∧
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) =
        Ideal.ofList f ∧
      ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) :=
  WeaklyRegularH1Cotangent.main s hs H
end S_Algebra_injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular
end FermatProofs
end
section

set_option autoImplicit false

universe u v w w'

open scoped TensorProduct

theorem Algebra.injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    (s : Set T) (hs : Ideal.span s = ⊤)
    (H : ∀ g ∈ s, ∃ (ι : Type w') (x : ι → Localization.Away g) (f : List (MvPolynomial ι S)),
      Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) ∧
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) =
        Ideal.ofList f ∧
      ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular.solution
end
section
namespace FermatProofs.S_Algebra_H1Cotangent_liftBaseChange_map_injective_of_etale

set_option autoImplicit false

universe u

open TensorProduct

namespace StandardEtaleWeaklyRegularPair

open Polynomial RingTheory.Sequence

theorem isWeaklyRegular_pair {B : Type*} [CommRing B] (f g : B) (hf : f ∈ nonZeroDivisors B) :
    IsWeaklyRegular B[X] [C g * X - 1, C f] := by
  classical
  refine IsWeaklyRegular.cons ?_ ((isWeaklyRegular_singleton_iff _ _).mpr ?_)
  ·
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro h hh
    rw [smul_eq_mul, sub_mul, one_mul, sub_eq_zero] at hh
    have key : ∀ n, h.coeff n = 0 := by
      intro n
      induction n with
      | zero => rw [← hh, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
      | succ n ih => rw [← hh, mul_assoc, coeff_C_mul, coeff_X_mul, ih, mul_zero]
    ext n
    rw [key, coeff_zero]
  ·
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro x hx
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [smul_eq_mul, smul_eq_mul] at hy
    haveI := IsLocalization.adjoin_inv g
    have hfA : algebraMap B (AdjoinRoot (C g * X - 1)) f ∈ nonZeroDivisors (AdjoinRoot (C g * X - 1)) :=
      IsLocalization.map_nonZeroDivisors_le (Submonoid.powers g) (AdjoinRoot (C g * X - 1)) ⟨f, hf, rfl⟩
    have h0 : AdjoinRoot.mk (C g * X - 1) (C f * x) = 0 := by
      rw [← hy, AdjoinRoot.mk_eq_zero]
      exact dvd_mul_right _ y
    rw [map_mul, AdjoinRoot.mk_C] at h0
    rw [AdjoinRoot.algebraMap_eq] at hfA
    have hx0 : AdjoinRoot.mk (C g * X - 1) x = 0 := (mem_nonZeroDivisors_iff_left.mp hfA) _ h0
    obtain ⟨z, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hx0
    exact Submodule.smul_mem_pointwise_smul z (C g * X - 1) ⊤ trivial

theorem isWeaklyRegular_pair_mv {D : Type*} [CommRing D] (f g : D[X]) (hf : f.Monic) :
    IsWeaklyRegular (MvPolynomial (Fin 2) D)
      [Bivariate.equivMvPolynomial D (C g * X - 1), Bivariate.equivMvPolynomial D (C f)] := by
  have h := isWeaklyRegular_pair f g hf.mem_nonZeroDivisors
  refine ((Bivariate.equivMvPolynomial D).toRingEquiv.toAddEquiv.isWeaklyRegular_congr ?_).mp h
  refine List.Forall₂.cons (fun x => ?_) (List.Forall₂.cons (fun x => ?_) List.Forall₂.nil)
  · change Bivariate.equivMvPolynomial D ((C g * X - 1) * x) = _ * Bivariate.equivMvPolynomial D x
    rw [map_mul]
  · change Bivariate.equivMvPolynomial D (C f * x) = _ * Bivariate.equivMvPolynomial D x
    rw [map_mul]

end StandardEtaleWeaklyRegularPair

open StandardEtaleWeaklyRegularPair in
theorem solution (R D T : Type u)
    [CommRing R] [CommRing D] [CommRing T] [Algebra R D] [Algebra D T] [Algebra R T] [IsScalarTower R D T]
    [Algebra.Etale D T] :
    Function.Injective ((Algebra.H1Cotangent.map R R D T).liftBaseChange T) := by
  classical

  let s : Set T := {t | Algebra.IsStandardEtale D (Localization.Away t)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    haveI := hm.isPrime
    obtain ⟨t, htm, ht⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := D) m
    exact htm (hle (Ideal.subset_span ht))
  refine Algebra.injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular
    s hs ?_
  intro t ht
  haveI : Algebra.IsStandardEtale D (Localization.Away t) := ht
  obtain ⟨Pr⟩ := (Algebra.IsStandardEtale.nonempty_standardEtalePresentation :
    Nonempty (StandardEtalePresentation D (Localization.Away t)))
  let Q := Pr.toPresentation
  let F : List (MvPolynomial (Fin 2) D) :=
    [Polynomial.Bivariate.equivMvPolynomial D (Polynomial.C Pr.g * Polynomial.X - 1),
      Polynomial.Bivariate.equivMvPolynomial D (Polynomial.C Pr.f)]
  have hF : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) D) F := isWeaklyRegular_pair_mv Pr.f Pr.g Pr.monic_f
  refine ⟨Fin 2, Q.val, F, ?_, ?_, ?_⟩
  ·
    intro y
    obtain ⟨x, hx⟩ := Q.algebraMap_surjective y
    exact ⟨x, by rw [← Q.algebraMap_apply]; exact hx⟩
  ·
    rw [← Q.ker_eq_ker_aeval_val, ← Q.span_range_relation_eq_ker]
    have hrel : Q.relation = ![Polynomial.Bivariate.equivMvPolynomial D (Polynomial.C Pr.f),
        Polynomial.Bivariate.equivMvPolynomial D (Polynomial.X * Polynomial.C Pr.g - 1)] := rfl
    rw [hrel, Ideal.ofList, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, mul_comm (Polynomial.X) (Polynomial.C Pr.g)]
    congr 1
    ext p
    simp only [F, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto
  ·
    intro m _ hm
    haveI : Module.Flat (MvPolynomial (Fin 2) D) (Localization.AtPrime m) :=
      IsLocalization.flat (Localization.AtPrime m) m.primeCompl
    have h2 := hF.isWeaklyRegular_lTensor (M₂ := Localization.AtPrime m)
    have h3 := ((TensorProduct.rid (MvPolynomial (Fin 2) D) (Localization.AtPrime m)).isWeaklyRegular_congr
      F).mp h2
    exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (Localization.AtPrime m)
      (Localization.AtPrime m) F).mpr h3
end S_Algebra_H1Cotangent_liftBaseChange_map_injective_of_etale
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Algebra.H1Cotangent.liftBaseChange_map_injective_of_etale (R D T : Type u)
    [CommRing R] [CommRing D] [CommRing T] [Algebra R D] [Algebra D T] [Algebra R T] [IsScalarTower R D T]
    [Algebra.Etale D T] :
    Function.Injective ((Algebra.H1Cotangent.map R R D T).liftBaseChange T) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_H1Cotangent_liftBaseChange_map_injective_of_etale.solution
end
section
namespace FermatProofs.S_Algebra_H1Cotangent_liftBaseChange_map_injective_of_smooth

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 800000

universe u

open TensorProduct

namespace JacobiZariskiInjective

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

noncomputable def algPoly : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) :=
  (MvPolynomial.map (σ := Fin n) (algebraMap R S)).toAlgebra

attribute [local instance] algPoly

scoped instance isScalarTower_poly : IsScalarTower R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R (MvPolynomial (Fin n) S) r = MvPolynomial.map (algebraMap R S) (algebraMap R _ r)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    rfl

noncomputable def polyEquiv :
    MvPolynomial (Fin n) R ⊗[R] S ≃ₐ[MvPolynomial (Fin n) R] MvPolynomial (Fin n) S :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R (MvPolynomial (Fin n) R) S).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R S).toRingEquiv) (by
    intro p
    simp only [RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl)

theorem polyEquiv_tmul (p : MvPolynomial (Fin n) R) (s : S) :
    polyEquiv R S n (p ⊗ₜ s) = s • MvPolynomial.map (algebraMap R S) p := by
  simp only [polyEquiv, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe,
    AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option maxHeartbeats 1600000 in

theorem poly_step :
    Function.Injective ((Algebra.H1Cotangent.map R R S (MvPolynomial (Fin n) S)).liftBaseChange
      (MvPolynomial (Fin n) S)) := by

  let R' := MvPolynomial (Fin n) R
  let D := MvPolynomial (Fin n) S
  let H := Algebra.H1Cotangent R S
  let e₀ : R' ⊗[R] S ≃ₐ[R'] D := polyEquiv R S n
  letI algD : Algebra (R' ⊗[R] S) D := e₀.toRingHom.toAlgebra
  have he₀ : ∀ y : R' ⊗[R] S, algebraMap (R' ⊗[R] S) D y = e₀ y := fun _ => rfl
  have he₁ : ∀ s : S, e₀ (algebraMap S (R' ⊗[R] S) s) = algebraMap S D s := by
    intro s
    change e₀ ((1 : R') ⊗ₜ[R] s) = algebraMap S D s
    rw [polyEquiv_tmul, map_one, Algebra.smul_def, mul_one]
  haveI : IsScalarTower R' (R' ⊗[R] S) D := ⟨fun p y d => by
    change e₀ (p • y) * d = p • (e₀ y * d)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, mul_assoc]⟩
  haveI : IsScalarTower S (R' ⊗[R] S) D := ⟨fun s y d => by
    change e₀ (s • y) * d = s • (e₀ y * d)
    rw [Algebra.smul_def, map_mul, he₁, Algebra.smul_def, mul_assoc]⟩
  haveI : IsScalarTower R (R' ⊗[R] S) D := ⟨fun r y d => by
    rw [← algebraMap_smul S r y, ← algebraMap_smul S r, smul_assoc]⟩

  let c₀ : D ⊗[S] H →ₗ[D] Algebra.H1Cotangent R D := (Algebra.H1Cotangent.map R R S D).liftBaseChange D
  let g : Algebra.H1Cotangent R D →ₗ[D] Algebra.H1Cotangent R' D := Algebra.H1Cotangent.map R R' D D
  let Φ : R' ⊗[R] H ≃ₗ[R'] Algebra.H1Cotangent R' (R' ⊗[R] S) := Algebra.tensorH1CotangentOfFlat R S R'
  let ψ : Algebra.H1Cotangent R' (R' ⊗[R] S) →ₗ[R' ⊗[R] S] Algebra.H1Cotangent R' D :=
    Algebra.H1Cotangent.map R' R' (R' ⊗[R] S) D
  have hψ : Function.Injective ψ := (Algebra.H1Cotangent.mapEquiv R' (R' ⊗[R] S) D e₀).injective

  have key₁ : ∀ x : H, g (Algebra.H1Cotangent.map R R S D x) = Algebra.H1Cotangent.map R R' S D x := by
    intro x
    simp only [g]
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  have key₂ : ∀ x : H, ψ (Algebra.H1Cotangent.map R R' S (R' ⊗[R] S) x) = Algebra.H1Cotangent.map R R' S D x := by
    intro x
    simp only [ψ]
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]

  let θ' : R' ⊗[R] H →ₗ[R] D ⊗[S] H :=
    TensorProduct.lift (LinearMap.mk₂ R (fun (p : R') (x : H) => algebraMap R' D p ⊗ₜ[S] x)
      (fun p q x => by simp only [map_add, TensorProduct.add_tmul])
      (fun r p x => by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
          TensorProduct.smul_tmul'])
      (fun p x y => by simp only [TensorProduct.tmul_add])
      (fun r p x => by simp only [TensorProduct.tmul_smul]))
  have hθ' : ∀ (p : R') (x : H), θ' (p ⊗ₜ x) = algebraMap R' D p ⊗ₜ[S] x := fun p x => rfl

  have hsq : ∀ y : R' ⊗[R] H, g (c₀ (θ' y)) = ψ (Φ y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul p x =>
      rw [hθ']
      simp only [c₀, Φ, LinearMap.liftBaseChange_tmul, map_smul, key₁]
      have htm := Algebra.tensorH1CotangentOfFlat_tmul R S R' p x
      have i1 : IsScalarTower (R' ⊗[R] S) D (Algebra.H1Cotangent R' D) := inferInstance
      have i2 : IsScalarTower R' D (Algebra.H1Cotangent R' D) := inferInstance
      rw [htm, ← algebraMap_smul (R' ⊗[R] S) p, map_smul, key₂]
      calc algebraMap R' D p • Algebra.H1Cotangent.map R R' S D x
          = algebraMap (R' ⊗[R] S) D (algebraMap R' (R' ⊗[R] S) p) •
              Algebra.H1Cotangent.map R R' S D x := by
            rw [← IsScalarTower.algebraMap_apply]
        _ = algebraMap R' (R' ⊗[R] S) p • Algebra.H1Cotangent.map R R' S D x :=
            IsScalarTower.algebraMap_smul D _ _

  have hθ's : Function.Surjective θ' := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add z w hz hw =>
      obtain ⟨y, rfl⟩ := hz; obtain ⟨y', rfl⟩ := hw
      exact ⟨y + y', map_add _ _ _⟩
    | tmul d x =>
      induction d using MvPolynomial.induction_on with
      | C s =>
        refine ⟨1 ⊗ₜ (s • x), ?_⟩
        rw [hθ', map_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
          MvPolynomial.algebraMap_eq]
      | add p q hp hq =>
        obtain ⟨y, hy⟩ := hp; obtain ⟨y', hy'⟩ := hq
        exact ⟨y + y', by rw [map_add, hy, hy', TensorProduct.add_tmul]⟩
      | mul_X p i hp =>
        obtain ⟨y, hy⟩ := hp
        refine ⟨(MvPolynomial.X i : R') • y, ?_⟩
        have hsm : ∀ y : R' ⊗[R] H, θ' ((MvPolynomial.X i : R') • y) = algebraMap R' D (MvPolynomial.X i) • θ' y := by
          intro y
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y z hy hz => simp only [smul_add, map_add, hy, hz]
          | tmul q x' =>
            rw [TensorProduct.smul_tmul', hθ', hθ', smul_eq_mul, map_mul, TensorProduct.smul_tmul',
              smul_eq_mul]
        rw [hsm, hy, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        congr 1
        change p * MvPolynomial.map (algebraMap R S) (MvPolynomial.X i) = _
        rw [MvPolynomial.map_X]

  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := hθ's z₁
  obtain ⟨y₂, rfl⟩ := hθ's z₂
  have : ψ (Φ y₁) = ψ (Φ y₂) := by rw [← hsq, ← hsq]; exact congrArg g hz
  rw [Φ.injective (hψ this)]

set_option maxHeartbeats 1600000 in

theorem chart_step (R S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] (m : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension m S T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial m S T
  let D := MvPolynomial (Fin m) S
  letI algDT : Algebra D T := g.toRingHom.toAlgebra
  haveI : IsScalarTower S D T := IsScalarTower.of_algebraMap_eq fun s => (g.commutes s).symm
  haveI : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R S D, IsScalarTower.algebraMap_apply R S T,
      IsScalarTower.algebraMap_apply S D T]
  haveI : Algebra.Etale D T := by
    have : (algebraMap D T).Etale := hg
    exact RingHom.etale_algebraMap.mp this
  haveI : Module.Flat D T := inferInstance
  let H := Algebra.H1Cotangent R S
  let cD : D ⊗[S] H →ₗ[D] Algebra.H1Cotangent R D := (Algebra.H1Cotangent.map R R S D).liftBaseChange D
  let E : T ⊗[D] Algebra.H1Cotangent R D →ₗ[T] Algebra.H1Cotangent R T :=
    (Algebra.H1Cotangent.map R R D T).liftBaseChange T
  let PB : T ⊗[S] H →ₗ[T] T ⊗[D] Algebra.H1Cotangent R D :=
    (cD.baseChange T) ∘ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange S D T T H).symm.toLinearMap
  have hfun : ∀ x : H, Algebra.H1Cotangent.map R R D T (Algebra.H1Cotangent.map R R S D x) =
      Algebra.H1Cotangent.map R R S T x := by
    intro x
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  have hfac : ∀ y : T ⊗[S] H, (Algebra.H1Cotangent.map R R S T).liftBaseChange T y = E (PB y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t x =>
      simp only [E, PB, cD, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [show (TensorProduct.AlgebraTensorModule.cancelBaseChange S D T T H).symm (t ⊗ₜ x) = t ⊗ₜ ((1 : D) ⊗ₜ x)
        from by rw [LinearEquiv.symm_apply_eq, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]]
      rw [LinearMap.baseChange_tmul]
      simp only [LinearMap.liftBaseChange_tmul, one_smul, hfun]
  intro y₁ y₂ h
  rw [hfac, hfac] at h
  have hPB : Function.Injective PB :=
    (Module.Flat.lTensor_preserves_injective_linearMap _ (poly_step R S m)).comp
      (TensorProduct.AlgebraTensorModule.cancelBaseChange S D T T H).symm.injective
  exact hPB (Algebra.H1Cotangent.liftBaseChange_map_injective_of_etale R D T h)

set_option maxHeartbeats 3200000 in

theorem main (R S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Algebra.Smooth S T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  classical
  let H := Algebra.H1Cotangent R S
  let c : T ⊗[S] H →ₗ[T] Algebra.H1Cotangent R T := (Algebra.H1Cotangent.map R R S T).liftBaseChange T

  have hloc : RingHom.Locally RingHom.IsStandardSmooth (algebraMap S T) := by
    rw [← RingHom.smooth_iff_locally_isStandardSmooth, RingHom.smooth_algebraMap]; infer_instance
  obtain ⟨s, hs, hstd⟩ := hloc

  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine Module.eq_zero_of_isLocalized_span s hs (fun r => Localization.Away r.1 ⊗[T] (T ⊗[S] H))
    (fun r => TensorProduct.mk T (Localization.Away r.1) (T ⊗[S] H) 1) x fun r => ?_

  let Tr := Localization.Away r.1
  haveI : Algebra.IsStandardSmooth S Tr := by
    have := hstd r.1 r.2
    rwa [← IsScalarTower.algebraMap_eq (R := S) (S := T) (A := Tr), RingHom.isStandardSmooth_algebraMap] at this
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth S Tr)
  haveI : Algebra.IsStandardSmoothOfRelativeDimension P.dimension S Tr := P.isStandardSmoothOfRelativeDimension rfl
  have comp_eq_chart := chart_step R S Tr P.dimension

  let e : Tr ⊗[T] (T ⊗[S] H) ≃ₗ[Tr] Tr ⊗[S] H := TensorProduct.AlgebraTensorModule.cancelBaseChange S T Tr Tr H
  let cr : Tr ⊗[S] H →ₗ[Tr] Algebra.H1Cotangent R Tr := (Algebra.H1Cotangent.map R R S Tr).liftBaseChange Tr
  let ℓ : Algebra.H1Cotangent R T →ₗ[T] Algebra.H1Cotangent R Tr := Algebra.H1Cotangent.map R R T Tr
  have hfun : ∀ y : H, ℓ (Algebra.H1Cotangent.map R R S T y) = Algebra.H1Cotangent.map R R S Tr y := by
    intro y
    simp only [ℓ]
    rw [Algebra.H1Cotangent.map, Algebra.H1Cotangent.map, Algebra.H1Cotangent.map,
      ← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  have hsq : ∀ y : T ⊗[S] H, cr (e ((1 : Tr) ⊗ₜ[T] y)) = ℓ (c y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul t y =>
      simp only [e, cr, c, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul,
        LinearMap.map_smul_of_tower, hfun]
      rw [smul_assoc, one_smul]
  have h0 : cr (e ((1 : Tr) ⊗ₜ[T] x)) = 0 := by rw [hsq]; change ℓ (c x) = 0; rw [hx, map_zero]
  have h1 : e ((1 : Tr) ⊗ₜ[T] x) = 0 := comp_eq_chart (by rw [h0, map_zero])
  simpa using h1

end JacobiZariskiInjective
p2m_reactivate "FermatProofs.S_Algebra_H1Cotangent_liftBaseChange_map_injective_of_smooth.JacobiZariskiInjective"

theorem solution (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.Smooth S T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) :=
  JacobiZariskiInjective.main R S T

end S_Algebra_H1Cotangent_liftBaseChange_map_injective_of_smooth
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Algebra.H1Cotangent.liftBaseChange_map_injective_of_smooth (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.Smooth S T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_H1Cotangent_liftBaseChange_map_injective_of_smooth.solution
end
section
namespace FermatProofs.S_Algebra_IsSmoothAt_of_isSmoothAt_of_smooth

set_option autoImplicit false

universe u

open TensorProduct

namespace SrcSmoothDescent

theorem projective_kaehlerDifferential_of_faithfullyFlat (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Module.FinitePresentation A Ω[A⁄R]] [Module.FaithfullyFlat A B]
    [Algebra.FormallySmooth A B] [Algebra.FormallySmooth R B] :
    Module.Projective A Ω[A⁄R] := by
  have hex : Function.Exact (KaehlerDifferential.mapBaseChange R A B) (KaehlerDifferential.map R A B B) :=
    KaehlerDifferential.exact_mapBaseChange_map R A B
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B x).mp hx
    haveI : Subsingleton (Algebra.H1Cotangent A B) := Algebra.FormallySmooth.subsingleton_h1Cotangent
    rw [Subsingleton.elim y 0, map_zero]
  have hsurj : Function.Surjective (KaehlerDifferential.map R A B B) := KaehlerDifferential.map_surjective R A B
  haveI : Module.Projective B Ω[B⁄A] := (Algebra.formallySmooth_iff A B).mp inferInstance |>.1
  haveI : Module.Projective B Ω[B⁄R] := (Algebra.formallySmooth_iff R B).mp inferInstance |>.1
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (KaehlerDifferential.map R A B B) LinearMap.id hsurj
  obtain ⟨e, he₁, -⟩ := hex.splitSurjectiveEquiv hinj ⟨l, hl⟩
  haveI : Module.Projective B (B ⊗[A] Ω[A⁄R]) := by
    refine Module.Projective.of_split (KaehlerDifferential.mapBaseChange R A B)
      ((LinearMap.fst B _ _).comp e.toLinearMap) ?_
    rw [he₁]
    ext x
    simp
  haveI : Module.Flat A Ω[A⁄R] := Module.Flat.of_flat_tensorProduct A Ω[A⁄R] B
  exact Module.Flat.projective_of_finitePresentation

end SrcSmoothDescent

theorem solution (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.FinitePresentation R S] [Algebra.Smooth S T] (𝔓 : Ideal T) [𝔓.IsPrime]
    (h : Algebra.IsSmoothAt R 𝔓) (𝔭 : Ideal S) [𝔭.IsPrime] (h𝔭 : 𝔓.under S = 𝔭) :
    Algebra.IsSmoothAt R 𝔭 := by
  subst h𝔭
  haveI : 𝔓.LiesOver (𝔓.under S) := ⟨rfl⟩
  letI algAB : Algebra (Localization.AtPrime (𝔓.under S)) (Localization.AtPrime 𝔓) :=
    Localization.AtPrime.algebraOfLiesOver (𝔓.under S) 𝔓

  let A := Localization.AtPrime (𝔓.under S)
  let B := Localization.AtPrime 𝔓

  haveI : Algebra.FormallySmooth R B := h
  haveI : Module.Flat A B := inferInstance
  haveI : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom (𝔓.under S) 𝔓 (algebraMap S T) Ideal.LiesOver.over))
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI : Algebra.FormallySmooth S B := inferInstance
  haveI : Algebra.FormallySmooth A B := Algebra.FormallySmooth.localization_base (𝔓.under S).primeCompl

  haveI : Algebra.FormallyEtale S A := Algebra.FormallyEtale.of_isLocalization (𝔓.under S).primeCompl
  haveI : Module.FinitePresentation A Ω[A⁄R] :=
    Module.FinitePresentation.of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S A)
  show Algebra.FormallySmooth R A
  rw [Algebra.formallySmooth_iff]
  refine ⟨SrcSmoothDescent.projective_kaehlerDifferential_of_faithfullyFlat R A B, ?_⟩

  have eA : A ⊗[S] Algebra.H1Cotangent R S ≃ₗ[A] Algebra.H1Cotangent R A :=
    Algebra.tensorH1CotangentOfIsLocalization R A (𝔓.under S).primeCompl
  rw [← eA.toEquiv.subsingleton_congr]

  have e1 : B ⊗[A] (A ⊗[S] Algebra.H1Cotangent R S) ≃ₗ[B] B ⊗[T] (T ⊗[S] Algebra.H1Cotangent R S) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange S A B B (Algebra.H1Cotangent R S)
      ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange S T B B (Algebra.H1Cotangent R S)).symm
  have eB : B ⊗[T] Algebra.H1Cotangent R T ≃ₗ[B] Algebra.H1Cotangent R B :=
    Algebra.tensorH1CotangentOfIsLocalization R B 𝔓.primeCompl
  haveI : Subsingleton (Algebra.H1Cotangent R B) := Algebra.FormallySmooth.subsingleton_h1Cotangent
  haveI : Module.Flat T B := inferInstance
  have hinj : Function.Injective
      (((Algebra.H1Cotangent.map R R S T).liftBaseChange T).baseChange B :
        B ⊗[T] (T ⊗[S] Algebra.H1Cotangent R S) →ₗ[B] B ⊗[T] Algebra.H1Cotangent R T) :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (Algebra.H1Cotangent.liftBaseChange_map_injective_of_smooth R S T)
  haveI : Subsingleton (B ⊗[A] (A ⊗[S] Algebra.H1Cotangent R S)) := by
    rw [e1.toEquiv.subsingleton_congr]
    exact (eB.toEquiv.injective.comp hinj).subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality A B (A ⊗[S] Algebra.H1Cotangent R S)

end S_Algebra_IsSmoothAt_of_isSmoothAt_of_smooth
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Algebra.IsSmoothAt.of_isSmoothAt_of_smooth (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.FinitePresentation R S] [Algebra.Smooth S T] (𝔓 : Ideal T) [𝔓.IsPrime]
    (h : Algebra.IsSmoothAt R 𝔓) (𝔭 : Ideal S) [𝔭.IsPrime] (h𝔭 : 𝔓.under S = 𝔭) :
    Algebra.IsSmoothAt R 𝔭 := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_IsSmoothAt_of_isSmoothAt_of_smooth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_of_comp_of_smooth_of_surjective_of_locallyOfFinitePresentation

set_option autoImplicit false

universe u

open TensorProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [Surjective f] [QuasiCompact f]
    [Smooth (f ≫ g)] [LocallyOfFinitePresentation g] : Smooth g := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := f.surjective y

  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (f x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (U.2.preimage g.continuous)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hyV)
      (V.2.preimage f.continuous)
  have hWU : W ≤ (f ≫ g) ⁻¹ᵁ U := fun w hw => hVU (hWV hw)

  have hfp := g.finitePresentation_appLE hU hV hVU
  have hsm := f.smooth_appLE hV hW hWV
  letI algRS := (g.appLE U V hVU).hom.toAlgebra
  letI algST := (f.appLE V W hWV).hom.toAlgebra
  letI algRT := ((f ≫ g).appLE U W hWU).hom.toAlgebra
  haveI : IsScalarTower Γ(Z, U) Γ(Y, V) Γ(X, W) := IsScalarTower.of_algebraMap_eq fun r => by
    simp only [RingHom.algebraMap_toAlgebra]
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE f g U V W hVU hWV]
  haveI : Algebra.FinitePresentation Γ(Z, U) Γ(Y, V) := hfp
  haveI : Algebra.Smooth Γ(Y, V) Γ(X, W) := hsm

  have hx' : Algebra.IsSmoothAt Γ(Z, U) (hW.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have H : ((f ≫ g).stalkMap x).hom.FormallySmooth :=
      (Scheme.Hom.mem_smoothLocus (f := f ≫ g)).mp (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)
    exact (formallySmooth_stalkMap_iff U hU W hW hWU hxW).mp H

  rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVU hyV]

  have hunder : (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.under Γ(Y, V) = (hV.primeIdealOf ⟨f x, hyV⟩).asIdeal := by
    rw [Ideal.under_def]
    exact congr($(IsAffineOpen.comap_primeIdealOf_appLE V hV W hW hWV hxW).1)
  exact Algebra.IsSmoothAt.of_isSmoothAt_of_smooth Γ(Z, U) Γ(Y, V) Γ(X, W) _ hx' _ hunder

end S_AlgebraicGeometry_Smooth_of_comp_of_smooth_of_surjective_of_locallyOfFinitePresentation
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Smooth.of_comp_of_smooth_of_surjective_of_locallyOfFinitePresentation
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [Surjective f] [QuasiCompact f]
    [Smooth (f ≫ g)] [LocallyOfFinitePresentation g] : Smooth g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Smooth_of_comp_of_smooth_of_surjective_of_locallyOfFinitePresentation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_of_comp_of_smooth_of_surjective

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [Surjective f] [QuasiCompact f]
    [Smooth (f ≫ g)] : Smooth g := by
  haveI : LocallyOfFinitePresentation g :=
    AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_flat_of_surjective f g
  exact AlgebraicGeometry.Smooth.of_comp_of_smooth_of_surjective_of_locallyOfFinitePresentation f g

end S_AlgebraicGeometry_Smooth_of_comp_of_smooth_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Smooth.of_comp_of_smooth_of_surjective
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [Surjective f] [QuasiCompact f]
    [Smooth (f ≫ g)] : Smooth g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Smooth_of_comp_of_smooth_of_surjective.solution
end
