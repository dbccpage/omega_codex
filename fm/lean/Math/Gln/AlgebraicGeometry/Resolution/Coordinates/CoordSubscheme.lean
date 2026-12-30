import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartRing
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem isAffineOpen_preimage_subschemeι {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem card_compl_eq (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def complEmb (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (card_compl_eq m S)

theorem complEmb_notMem (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    complEmb m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (card_compl_eq m S) i)

theorem exists_complEmb (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), complEmb m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (card_compl_eq m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def polyCoordIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem polyCoordIdeal_eq (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    polyCoordIdeal k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem X_mem_polyCoordIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ polyCoordIdeal k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def polyEmb (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (complEmb m S i.down))

@[simp] theorem polyEmb_X (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    polyEmb k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (complEmb m S i)) :=
  MvPolynomial.aeval_X _ _

theorem polyEmb_C (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    polyEmb k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (complEmb m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def killFun (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complEmb m S h)))

def polyKill (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (killFun k m S)

theorem polyKill_X_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : polyKill k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : polyKill k m S (MvPolynomial.X (ULift.up.{u} j)) = killFun k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem polyKill_X_complEmb (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    polyKill k m S (MvPolynomial.X (ULift.up.{u} (complEmb m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : complEmb m S i ∉ S := complEmb_notMem m S i
  have h1 : polyKill k m S (MvPolynomial.X (ULift.up.{u} (complEmb m S i)))
      = killFun k m S (ULift.up.{u} (complEmb m S i)) := MvPolynomial.aeval_X _ _
  have h2 : killFun k m S (ULift.up.{u} (complEmb m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complEmb m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (exists_complEmb m S hnot) = i :=
    (complEmb m S).injective (Classical.choose_spec (exists_complEmb m S hnot))
  rw [h1, h2, h3]

theorem polyKill_C (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    polyKill k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (killFun k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem polyKill_eq_zero_of_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ polyCoordIdeal k m S) :
    polyKill k m S q = 0 := by
  have hker : polyCoordIdeal k m S ≤ RingHom.ker ((polyKill k m S).toRingHom) := by
    rw [polyCoordIdeal_eq, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (polyKill k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      polyKill_X_mem k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((polyKill k m S).toRingHom) := hker hq
  have h2 : (polyKill k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem etale_quotientMap {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let instPA : Algebra P A := f.toAlgebra
  have hfA : Algebra.Etale P A := hf
  let instQuot : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hqm : ∀ x : P, algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk (Ideal.map f I) (f x) := by
    intro x
    show Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map (Ideal.Quotient.mk I x) = _
    rw [Ideal.quotientMap_mk]
  have hst : IsScalarTower P (P ⧸ I) (A ⧸ Ideal.map f I) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show Ideal.Quotient.mk (Ideal.map f I) (f x)
      = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (algebraMap P (P ⧸ I) x)
    rw [Ideal.Quotient.algebraMap_eq, hqm x]
  have hcomm : ∀ x : P, (1 : P ⧸ I) ⊗ₜ[P] (f x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := by
    intro x
    have h1 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h2 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h3 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x) := rfl
    have h4 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := rfl
    rw [← h3, ← h4, h1, h2]
  have hb : ∀ (x : P) (a : A),
      (1 : P ⧸ I) ⊗ₜ[P] (f x * a) = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
    intro x a
    have e1 : ((1 : P ⧸ I) ⊗ₜ[P] (f x)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x * a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e1, ← e2, hcomm]
  obtain ⟨φ, hφ⟩ : ∃ φ : ((P ⧸ I) ⊗[P] A) →ₐ[P ⧸ I] (A ⧸ Ideal.map f I),
      ∀ (q : P ⧸ I) (a : A), φ (q ⊗ₜ[P] a)
        = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) q * Ideal.Quotient.mk (Ideal.map f I) a :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId (P ⧸ I) (A ⧸ Ideal.map f I))
        (Ideal.Quotient.mkₐ P (Ideal.map f I)) (fun _ _ => Commute.all _ _),
      fun q a => by
        simp [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A ⧸ Ideal.map f I) →+* ((P ⧸ I) ⊗[P] A),
      ∀ a : A, ψ (Ideal.Quotient.mk (Ideal.map f I) a) = (1 : P ⧸ I) ⊗ₜ[P] a := by
    have hzero : ∀ a ∈ Ideal.map f I,
        (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom a = 0 := by
      have hle : Ideal.map f I ≤ RingHom.ker
          (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show (1 : P ⧸ I) ⊗ₜ[P] (f x) = 0
        rw [hcomm, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
    exact ⟨Ideal.Quotient.lift (Ideal.map f I)
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom hzero,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu hv
      rw [map_add, map_add, hu, hv]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(1 : P ⧸ I) ⊗ₜ[P] a, by rw [hφ, map_one, one_mul]⟩
  have e : ((P ⧸ I) ⊗[P] A) ≃ₐ[P ⧸ I] (A ⧸ Ideal.map f I) :=
    AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩
  have hbc : Algebra.Etale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := inferInstance
  have hfe : Algebra.FormallyEtale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.formallyEtale
  have hfp : Algebra.FinitePresentation (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.finitePresentation
  show Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I)
  exact ⟨Algebra.FormallyEtale.of_equiv e, hfp.equiv e⟩

private theorem polyKill_polyEmb_apply (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    polyKill k m S (polyEmb k m S q) = q := by
  have h : (polyKill k m S).comp (polyEmb k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, polyEmb_X, polyKill_X_complEmb, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem quotientMk_polyEmb_polyKill (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (polyCoordIdeal k m S) (polyEmb k m S (polyKill k m S p))
      = Ideal.Quotient.mk (polyCoordIdeal k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (polyCoordIdeal k m S)).comp
        ((polyEmb k m S).comp (polyKill k m S))
      = Ideal.Quotient.mkₐ k (polyCoordIdeal k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, polyKill_X_mem k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact X_mem_polyCoordIdeal k m S hj
    · obtain ⟨i, rfl⟩ := exists_complEmb m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, polyKill_X_complEmb, polyEmb_X]
  exact DFunLike.congr_fun h p

private theorem bijective_quotientMk_comp_polyEmb (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (polyCoordIdeal k m S)).comp (polyEmb k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : polyEmb k m S q ∈ polyCoordIdeal k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := polyKill_eq_zero_of_mem k m S hq'
    rwa [polyKill_polyEmb_apply] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨polyKill k m S p, ?_⟩
    show Ideal.Quotient.mk (polyCoordIdeal k m S) (polyEmb k m S (polyKill k m S p))
        = Ideal.Quotient.mk (polyCoordIdeal k m S) p
    exact quotientMk_polyEmb_polyKill k m S p

theorem polyEmb_quotient_etale (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (hJ : J = Ideal.map f (polyCoordIdeal k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (polyEmb k m S).toRingHom).Etale := by
  subst hJ
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (polyCoordIdeal k m S))).comp f).comp
        (polyEmb k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (polyCoordIdeal k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (polyCoordIdeal k m S)).comp (polyEmb k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact bijective_quotientMk_comp_polyEmb k m S
  · exact etale_quotientMap hf (polyCoordIdeal k m S)

private theorem map_derivation_eq_of_formallyEtale {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (hρC : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let instPA : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let instAB : Algebra A B := ρ.toAlgebra
  let instPB : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfe' : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
  have hfu : Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin n)) k) A := inferInstance
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (ULift.{u} (Fin n)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential ..
  have key : ∀ a y : A, ρ (D (a * y)) - D' (ρ (a * y))
      = ρ a * (ρ (D y) - D' (ρ y)) + ρ y * (ρ (D a) - D' (ρ a)) := by
    intro a y
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
    ring
  have hP : ∀ q : MvPolynomial (ULift.{u} (Fin n)) k, ρ (D (f q)) = D' (ρ (f q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [hC a, hρC a]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q j hq =>
        have hk := key (f q) (f (MvPolynomial.X j))
        rw [hq, hX j, sub_self, sub_self, mul_zero, mul_zero, add_zero, ← map_mul f] at hk
        exact sub_eq_zero.mp hk
  let G : Derivation (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    { toFun := fun y => ρ (D y) - D' (ρ y)
      map_add' := by
        intro a b
        show ρ (D (a + b)) - D' (ρ (a + b))
            = (ρ (D a) - D' (ρ a)) + (ρ (D b) - D' (ρ b))
        simp only [map_add]
        ring
      map_smul' := by
        intro r y
        show ρ (D (r • y)) - D' (ρ (r • y)) = r • (ρ (D y) - D' (ρ y))
        have hsA : r • y = f r * y := rfl
        have hsB : ∀ b : B, r • b = ρ (f r) * b := fun _ => rfl
        rw [hsA, hsB, key, hP r]
        ring
      map_one_eq_zero' := by
        show ρ (D 1) - D' (ρ 1) = 0
        simp
      leibniz' := by
        intro a b
        show ρ (D (a * b)) - D' (ρ (a * b))
            = a • (ρ (D b) - D' (ρ b)) + b • (ρ (D a) - D' (ρ a))
        have hsA : ∀ (a : A) (b : B), a • b = ρ a * b := fun _ _ => rfl
        rw [hsA, hsA]
        exact key a b }
  have hfin : ρ (D x) - D' (ρ x) = 0 := by
    have hzeroD : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [hzeroD, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem EtaleChart.coord_restrict {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.restrict hVU).coord j = (X.presheaf.map (homOfLE hVU).op).hom (c.coord j) := by
  have key : ∀ {A B C D : (Opens ↥X)ᵒᵖ} {R : CommRingCat.{u}} (f : R ⟶ X.presheaf.obj A)
      (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D) (z : R),
      (X.presheaf.map β).hom ((f ≫ X.presheaf.map α).hom z)
        = (X.presheaf.map δ).hom ((X.presheaf.map γ).hom (f.hom z)) := by
    intro A B C D R f α β γ δ z
    have h : X.presheaf.map α ≫ X.presheaf.map β = X.presheaf.map γ ≫ X.presheaf.map δ :=
      (X.presheaf.map_comp α β).symm.trans
        ((congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (X.presheaf.map_comp γ δ))
    exact congrArg (fun g : X.presheaf.obj A ⟶ X.presheaf.obj D => g.hom (f.hom z)) h
  simp [EtaleChart.restrict, EtaleChart.coord]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem EtaleChart.map_polyCoordIdeal (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S) :
    Ideal.map c.chartRingHom (polyCoordIdeal k m S) = Z.ideal ⟨U, hU⟩ := by
  have hfun : (fun j : Fin m => c.chartRingHom (MvPolynomial.X (ULift.up.{u} j))) = c.coord :=
    funext fun j => c.chartRingHom_X j
  rw [c.ideal_eq_span_coord hU Z S h, polyCoordIdeal_eq, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) hfun

def EtaleChart.restrictToSubschemeCoords (c : EtaleChart p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord (complEmb m S i.down)))

private theorem appTop_comp_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem commRingCatIso_inv_hom_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem commRingCatIso_hom_inv_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem bijective_commRingCatIso_inv {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [commRingCatIso_hom_inv_apply, commRingCatIso_hom_inv_apply] at h
  · intro x
    exact ⟨e.hom.hom x, commRingCatIso_inv_hom_apply e x⟩

private theorem schemeIso_appTop_inv_hom_apply {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [appTop_comp_apply] at h1
  rw [h1]
  simp

private theorem affineSpaceGammaHom_apply_eq (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    affineSpaceGammaHom K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem affineSpaceGammaHom_X_eq (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    affineSpaceGammaHom K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [affineSpaceGammaHom_apply_eq, ← h]
  exact schemeIso_appTop_inv_hom_apply
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem affineSpaceGammaHom_C_eq (K : Type u) [Field K] (n : ℕ) (a : K) :
    affineSpaceGammaHom K n (MvPolynomial.C a) =
      ((affineSpaceStruct K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have hov : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      affineSpaceStruct K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have hmor : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = affineSpaceStruct K n := by
    rw [← hov, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have hnat := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [hnat]
    rfl
  rw [affineSpaceGammaHom_apply_eq, h1, ← appTop_comp_apply, hmor]

private theorem etale_specMap_of_etale {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem etale_homOfVector_of_appTop_etale {Wsch : Scheme.{u}} [IsAffine Wsch]
    {K : Type u} [Field K]
    {n : ℕ} (q : Wsch ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(Wsch, ⊤))
    (hv : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have hφe : φ.hom.Etale := hv
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = Wsch.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = Wsch.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (Wsch.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = Wsch.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := etale_specMap_of_etale φ hφe
  rw [key]
  infer_instance

private theorem specIso_appTop_apply {Wsch : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : Wsch ⟶ affineSpaceOver K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (affineSpaceGammaHom K n x) := by
  rw [affineSpaceGammaHom_apply_eq]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [appTop_comp_apply]

private theorem subschemeι_appLE_apply (Zd : X.IdealSheafData) (Uo : X.Opens)
    (hUo : IsAffineOpen Uo) (z : Γ(X, Uo)) :
    (Zd.subschemeι.appLE Uo (Zd.subschemeι ⁻¹ᵁ Uo) le_rfl).hom z
      = (Zd.subschemeObjIso ⟨Uo, hUo⟩).inv.hom
          (Ideal.Quotient.mk (Zd.ideal ⟨Uo, hUo⟩) z) := by
  have hh : Zd.subschemeι.app Uo
      = CommRingCat.ofHom (Ideal.Quotient.mk (Zd.ideal ⟨Uo, hUo⟩)) ≫
        (Zd.subschemeObjIso ⟨Uo, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app Zd ⟨Uo, hUo⟩
  have h2 : Zd.subschemeι.appLE Uo (Zd.subschemeι ⁻¹ᵁ Uo) le_rfl = Zd.subschemeι.app Uo := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem chartRingHom_apply_eq (c : EtaleChart p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.chartRingHom x = U.topIso.hom.hom (c.map.appTop.hom (affineSpaceGammaHom k m x)) :=
  rfl

private theorem restrict_appTop_compat {Wsch Ysch : Scheme.{u}} (q : Wsch ⟶ Ysch)
    (Zd : Wsch.IdealSheafData) (Uo : Wsch.Opens) (x : Γ(Ysch, ⊤)) :
    (Zd.subschemeι ⁻¹ᵁ Uo).topIso.inv.hom
        ((Zd.subschemeι.appLE Uo (Zd.subschemeι ⁻¹ᵁ Uo) le_rfl).hom
          (Uo.topIso.hom.hom (((Uo.ι ≫ q).appTop).hom x)))
      = (((Zd.subschemeι ⁻¹ᵁ Uo).ι ≫ (Zd.subschemeι ≫ q)).appTop).hom x := by
  have htop1 : q ⁻¹ᵁ (⊤ : Ysch.Opens) = ⊤ := by simp
  have htop2 : (Zd.subschemeι ≫ q) ⁻¹ᵁ (⊤ : Ysch.Opens) = ⊤ := by simp
  have e1 : Uo ≤ q ⁻¹ᵁ (⊤ : Ysch.Opens) := le_top.trans htop1.ge
  have e2 : (Zd.subschemeι ⁻¹ᵁ Uo) ≤ (Zd.subschemeι ≫ q) ⁻¹ᵁ (⊤ : Ysch.Opens) :=
    le_top.trans htop2.ge
  have hq : (Uo.ι ≫ q).appTop = q.appLE ⊤ Uo e1 ≫ Uo.topIso.inv :=
    (appLE_top_comp_topIso_inv q Uo e1).symm
  have hq2 : (Zd.subschemeι ≫ q).appLE ⊤ (Zd.subschemeι ⁻¹ᵁ Uo) e2 ≫
        (Zd.subschemeι ⁻¹ᵁ Uo).topIso.inv
      = ((Zd.subschemeι ⁻¹ᵁ Uo).ι ≫ (Zd.subschemeι ≫ q)).appTop :=
    appLE_top_comp_topIso_inv (Zd.subschemeι ≫ q) (Zd.subschemeι ⁻¹ᵁ Uo) e2
  have key : (Uo.ι ≫ q).appTop ≫ Uo.topIso.hom ≫
        Zd.subschemeι.appLE Uo (Zd.subschemeι ⁻¹ᵁ Uo) le_rfl ≫
          (Zd.subschemeι ⁻¹ᵁ Uo).topIso.inv
      = ((Zd.subschemeι ⁻¹ᵁ Uo).ι ≫ (Zd.subschemeι ≫ q)).appTop := by
    rw [hq, ← hq2, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((Uo.ι ≫ q).appTop ≫ Uo.topIso.hom ≫
      Zd.subschemeι.appLE Uo (Zd.subschemeι ⁻¹ᵁ Uo) le_rfl ≫
        (Zd.subschemeι ⁻¹ᵁ Uo).topIso.inv).hom x = _
  rw [key]

private theorem appTop_homOfVector_restrictToSubscheme_eq (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.restrictToSubschemeCoords Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.chartRingHom).comp
            (polyEmb k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have hover : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restrictToSubschemeCoords Z S) ≫ affineSpaceStruct k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [specIso_appTop_apply, affineSpaceGammaHom_C_eq, ← appTop_comp_apply, hover]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.chartRingHom (polyEmb k m S (MvPolynomial.C a)))))
    rw [polyEmb_C, chartRingHom_apply_eq, affineSpaceGammaHom_C_eq, ← appTop_comp_apply,
      c.comp_struct, ← subschemeι_appLE_apply Z U hU, restrict_appTop_compat]
  · obtain ⟨i⟩ := i
    rw [specIso_appTop_apply, affineSpaceGammaHom_X_eq, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord (complEmb m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.chartRingHom (polyEmb k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [polyEmb_X, EtaleChart.chartRingHom_X, ← subschemeι_appLE_apply Z U hU]

theorem EtaleChart.etale_homOfVector_restrictToSubscheme (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal Z U = c.coordIdeal S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.restrictToSubschemeCoords Z S)) := by
  have hVa : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := isAffineOpen_preimage_subschemeι Z hU
  refine etale_homOfVector_of_appTop_etale _ _ ?_
  rw [appTop_homOfVector_restrictToSubscheme_eq c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact polyEmb_quotient_etale k m S c.chartRingHom (c.chartRingHom_etale hU) (Z.ideal ⟨U, hU⟩)
      (c.map_polyCoordIdeal hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (bijective_commRingCatIso_inv (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (bijective_commRingCatIso_inv (Z.subschemeObjIso ⟨U, hU⟩))

def EtaleChart.restrictToSubscheme (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S) :
    EtaleChart (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  EtaleChart.ofCoords (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.restrictToSubschemeCoords Z S)
    (c.etale_homOfVector_restrictToSubscheme hU Z S h)

theorem EtaleChart.restrictToSubscheme_coord (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S)
    (i : Fin (m - S.card)) :
    (c.restrictToSubscheme hU Z S h).coord i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord (complEmb m S i)) := by
  have hmapeq : (c.restrictToSubscheme hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restrictToSubschemeCoords Z S) :=
    EtaleChart.ofCoords_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.restrictToSubschemeCoords Z S) (c.etale_homOfVector_restrictToSubscheme hU Z S h)
  have hcoord : ((c.restrictToSubscheme hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.coord (complEmb m S i))) := by
    rw [hmapeq]
    apply AffineSpace.homOfVector_appTop_coord
  rw [EtaleChart.coord_def (c.restrictToSubscheme hU Z S h) i, hcoord]
  exact commRingCatIso_hom_inv_apply _ _

private theorem chartRingHom_restrictToSubscheme (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.restrictToSubscheme hU Z S h).chartRingHom x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.chartRingHom (polyEmb k m S x)) := by
  have hmapeq : (c.restrictToSubscheme hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restrictToSubschemeCoords Z S) :=
    EtaleChart.ofCoords_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.restrictToSubschemeCoords Z S) (c.etale_homOfVector_restrictToSubscheme hU Z S h)
  have hψ := DFunLike.congr_fun (appTop_homOfVector_restrictToSubscheme_eq c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [chartRingHom_apply_eq (c.restrictToSubscheme hU Z S h) x, hmapeq, ← specIso_appTop_apply, hψ,
    commRingCatIso_hom_inv_apply]
  exact (subschemeι_appLE_apply Z U hU _).symm

private theorem presheaf_map_comp_eq {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem opens_ι_appLE_top {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact presheaf_map_comp_eq _ _ _

private theorem restrictToSubscheme_map_appTop_coord (c : EtaleChart p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S)
    (i : Fin (m - S.card)) :
    ((c.restrictToSubscheme hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord (complEmb m S i))) := by
  simp [EtaleChart.restrictToSubscheme, EtaleChart.ofCoords_map,
    EtaleChart.restrictToSubschemeCoords]

theorem EtaleChart.restrictToSubscheme_coordIdeal_singleton (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal Z U = c.coordIdeal S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : restrictIdeal E U = c.coordIdeal {complEmb m S i}) :
    restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.restrictToSubscheme hU Z S h).coordIdeal {i} := by
  have hVaff : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := isAffineOpen_preimage_subschemeι Z hU
  have hVa : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := hVaff
  have hAa : IsAffine (affineSpaceOver k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have hL1 : (restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩ le_rfl
  have hL3 : E.ideal ⟨U, hU⟩ = Ideal.span {c.coord (complEmb m S i)} := by
    rw [c.ideal_eq_span_coord hU E {complEmb m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.restrictToSubscheme hU Z S h).coordIdeal {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.restrictToSubscheme hU Z S h).map.appTop).hom
        ((coordSubspaceIdeal k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [EtaleChart.coordIdeal_eq]
    exact Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop _ _
  have hR2 : (coordSubspaceIdeal k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [coordSubspaceIdeal_eq, Scheme.IdealSheafData.ofIdealTop_ideal_top, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.restrictToSubscheme hU Z S h).coordIdeal {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [hL1, hL2, hL3, hR1, hR2]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [restrictToSubscheme_map_appTop_coord, opens_ι_appLE_top]

theorem restrictIdeal_comap_subschemeι_eq_top {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : restrictIdeal E U = ⊤) :
    restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [restrictIdeal_eq] at hE
  rw [restrictIdeal_eq, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem surjective_appLE_subschemeι {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [subschemeι_appLE_apply Z U hU, hz]
  exact commRingCatIso_inv_hom_apply _ y

theorem EtaleChart.exists_derivation_basis [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = sectionsAlgebraMap k p U)
    (c : EtaleChart p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.coord j) = if j = i then 1 else 0 := by
  classical
  let instPoly : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (EtaleChart.chartRingHom_C c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.algebra_formallyEtale hU
  refine ⟨(EtaleCoordinates.basisDerivation k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((EtaleCoordinates.basisDerivation k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = EtaleCoordinates.partialDeriv k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, EtaleCoordinates.basisDerivation_apply]
    rfl
  have hcoord : c.coord j
      = EtaleCoordinates.coord k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (EtaleChart.coordinates_coord c j).symm
  rw [hB, hcoord, EtaleCoordinates.partialDeriv_coord]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem EtaleChart.restrictToSubscheme_derivation_descend (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal Z U = c.coordIdeal S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = sectionsAlgebraMap k p U)
    (halg' : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      sectionsAlgebraMap k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.coord j) = if j = complEmb m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.restrictToSubscheme hU Z S h).coord j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have hcoord : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.coord j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord j)) := by
    intro j
    by_cases hj : j ∈ S
    · have hmemI : c.coord j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.ideal_eq_span_coord hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have hzero : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord j) = 0 := by
        rw [subschemeι_appLE_apply Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr hmemI, map_zero]
      have hne : j ≠ complEmb m S i := fun hh => complEmb_notMem m S i (hh ▸ hj)
      rw [hD j, if_neg hne, hzero]
      simp
    · obtain ⟨l, rfl⟩ := exists_complEmb m S hj
      have hcl : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.coord (complEmb m S l)) = (c.restrictToSubscheme hU Z S h).coord l :=
        (EtaleChart.restrictToSubscheme_coord c hU Z S h l).symm
      rw [hD (complEmb m S l), hcl, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : complEmb m S l = complEmb m S i =>
          hli ((complEmb m S).injective hh))]
        exact map_zero _
  refine map_derivation_eq_of_formallyEtale c.chartRingHom (c.algebra_formallyEtale hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.chartRingHom_C a
  · intro a
    rw [halg, halg', ← EtaleChart.chartRingHom_C c a,
      ← EtaleChart.chartRingHom_C (c.restrictToSubscheme hU Z S h) a,
      chartRingHom_restrictToSubscheme c hU Z S h, polyEmb_C]
  · rintro ⟨j⟩
    rw [EtaleChart.chartRingHom_X]
    exact hcoord j

end Hironaka
