module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.GeometricallyIntegral
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ReductionModuloPrimes
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs
public import Gln.AbcConjecture.NumberFields.Preliminaries.SpreadingOut.IntegralFibres
public import Gln.AbcConjecture.NumberFields.Preliminaries.SpreadingOut.GenericRegular
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

private theorem isPrime_ideal : P.ideal.IsPrime := RingHom.ker_isPrime _

attribute [local instance] isPrime_ideal

private def toField : P.quot →ₐ[ℤ] BaseField g :=
  Ideal.Quotient.liftₐ P.ideal (aeval P.allGen) fun G hG => (P.mem_ideal_iff G).1 hG

private theorem toField_mk (G : MvPolynomial P.Index ℤ) :
    P.toField (Ideal.Quotient.mk P.ideal G) = aeval P.allGen G := rfl

private theorem toField_injective : Function.Injective P.toField :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.mem_ideal_iff G).2 hx)

private instance charZero_baseField : CharZero (BaseField g) := algebraRat.charZero _

private instance charZero_quot : CharZero P.quot :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.toField h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.quot := Ideal.Quotient.mk P.ideal (X (Sum.inr P.root))

private theorem toField_zeta : P.toField P.zeta = algebraMap ℂ (BaseField g) (levelRoot M) := by
  rw [toField_mk, aeval_X, allGen, Sum.elim_inr, P.gen_root]

private theorem isPrimitiveRoot_toField_zeta (hM : M ≠ 0) :
    IsPrimitiveRoot (P.toField P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [toField_zeta, levelRoot]
  exact h.map_of_injective (algebraMap ℂ (BaseField g)).injective

private theorem isIntegral_zeta (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.toField P.toField_injective).1
    ((P.isPrimitiveRoot_toField_zeta hM).isIntegral (by positivity))

private theorem minpoly_zeta (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.toField P.toField_injective]
  exact (Polynomial.cyclotomic_eq_minpoly (P.isPrimitiveRoot_toField_zeta hM) (by positivity)).symm

private abbrev rootRingGenerator : P.rootRing := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def pb (hM : M ≠ 0) : PowerBasis ℤ P.rootRing := Algebra.adjoin.powerBasis' (P.isIntegral_zeta hM)

private theorem powerBasis_gen_eq_rootRingGenerator (hM : M ≠ 0) : (P.pb hM).gen = P.rootRingGenerator := by
  rw [pb, Algebra.adjoin.powerBasis'_gen]

private theorem minpoly_powerBasis_gen_eq_cyclotomic (hM : M ≠ 0) :
    minpoly ℤ (P.pb hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [pb, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.minpoly_zeta hM]

private def toFibre (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.rootRing →ₐ[ℤ] k :=
  (P.pb hM).lift ω (by rw [P.minpoly_powerBasis_gen_eq_cyclotomic hM]; exact hω)

private theorem toFibre_rootRingGenerator (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.toFibre hM ω hω P.rootRingGenerator = ω := by
  rw [← P.powerBasis_gen_eq_rootRingGenerator hM, toFibre, PowerBasis.lift_gen]

private theorem exists_int_dvd (hM : M ≠ 0) {f : P.rootRing} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.rootRing) := by
  have := (P.pb hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, hn0, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem intCast_ne_zero {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem isUnit_of_dvd_int {k : Type} [Field k] [Algebra P.rootRing k] {f : P.rootRing} {n : ℤ}
    (hfn : f ∣ (n : P.rootRing)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.rootRing k f) := by
  have h := map_dvd (algebraMap P.rootRing k) hfn
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

private theorem ringHom_ext_rootRing {S : Type*} [Ring S] {f₁ f₂ : P.rootRing →+* S}
    (h : f₁ P.rootRingGenerator = f₂ P.rootRingGenerator) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.rootRing r) = f₂ (algebraMap ℤ P.rootRing r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

private def fibreIdeal (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.Index k) :=
  P.ideal.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section Fibre

variable {k : Type} [Field k] [Algebra P.rootRing k]

private def quotToFibre (ω : k) : P.quot →+* MvPolynomial P.Index k ⧸ P.fibreIdeal k ω :=
  Ideal.Quotient.lift P.ideal ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem quotToFibre_algebraMap (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) (d : P.rootRing) :
    P.quotToFibre ω (algebraMap P.rootRing P.quot d) = algebraMap P.rootRing _ d := by
  have h := P.ringHom_ext_rootRing (f₁ := (P.quotToFibre ω).comp (algebraMap P.rootRing P.quot))
    (f₂ := algebraMap P.rootRing (MvPolynomial P.Index k ⧸ P.fibreIdeal k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.rootRing k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def tensorToFibre (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) :
    k ⊗[P.rootRing] P.quot →ₐ[k] MvPolynomial P.Index k ⧸ P.fibreIdeal k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.quotToFibre ω with commutes' := P.quotToFibre_algebraMap ω hω } fun _ _ => Commute.all _ _

private abbrev tensorGen (i : P.Index) : k ⊗[P.rootRing] P.quot := (1 : k) ⊗ₜ Ideal.Quotient.mk P.ideal (X i)

private theorem aeval_tensorGen_map (G : MvPolynomial P.Index ℤ) :
    aeval (P.tensorGen (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.ideal G := by
  set f := (aeval (P.tensorGen (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.rootRing) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.ideal)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem fibreIdeal_le_ker (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) :
    P.fibreIdeal k ω ≤ RingHom.ker (aeval (P.tensorGen (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.aeval_tensorGen_map,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.aeval_tensorGen_map, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.ideal (X (Sum.inr P.root)) = algebraMap P.rootRing P.quot P.rootRingGenerator := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.rootRing] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def fibreToTensor (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) :
    MvPolynomial P.Index k ⧸ P.fibreIdeal k ω →ₐ[k] k ⊗[P.rootRing] P.quot :=
  Ideal.Quotient.liftₐ _ (aeval (P.tensorGen (k := k))) fun _ hG => P.fibreIdeal_le_ker ω hω hG

private theorem fibreToTensor_mk (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) (F : MvPolynomial P.Index k) :
    P.fibreToTensor ω hω (Ideal.Quotient.mk _ F) = aeval (P.tensorGen (k := k)) F := rfl

private theorem tensorToFibre_tmul (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) (a : k)
    (G : MvPolynomial P.Index ℤ) : P.tensorToFibre ω hω (a ⊗ₜ Ideal.Quotient.mk P.ideal G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def fibreEquiv (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) :
    k ⊗[P.rootRing] P.quot ≃ₐ[k] MvPolynomial P.Index k ⧸ P.fibreIdeal k ω :=
  AlgEquiv.ofAlgHom (P.tensorToFibre ω hω) (P.fibreToTensor ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.tensorToFibre_tmul ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [fibreToTensor_mk, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [tensorToFibre_tmul, fibreToTensor_mk, P.aeval_tensorGen_map, Algebra.TensorProduct.tmul_mul_tmul])

private theorem fibreEquiv_tmul (ω : k) (hω : algebraMap P.rootRing k P.rootRingGenerator = ω) (G : MvPolynomial P.Index ℤ) :
    P.fibreEquiv ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.ideal G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [fibreEquiv, tensorToFibre_tmul]

end Fibre

private theorem aeval_weightZero {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have hi0 : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 hi0).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem isFraction_allGen (s : P.Index) : IsFractionOfDegree (P.weight s) (P.allGen s) := by
  cases s with
  | inl a => exact isFractionOfDegree_algebraMap (isFormOfDegree_thetaNull M a)
  | inr y => exact P.isFraction y

private def killPos (R : Type) [CommRing R] : MvPolynomial P.Index R →ₐ[R] MvPolynomial P.Index R :=
  aeval fun i => if P.weight i = 0 then X i else 0

private theorem killPos_mem_ideal {G : MvPolynomial P.Index ℤ} (hG : G ∈ P.ideal) : P.killPos ℤ G ∈ P.ideal := by
  rw [killPos, aeval_weightZero, P.mem_ideal_iff]
  exact weightedHomogeneousComponent_mem_ker P.isFraction_allGen ((P.mem_ideal_iff G).1 hG) 0

private theorem killPos_of_pos {G : MvPolynomial P.Index ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.weight d) : P.killPos ℤ G = 0 := by
  classical
  rw [killPos, aeval_weightZero, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem killPos_map (k : Type) [CommRing k] (G : MvPolynomial P.Index ℤ) :
    P.killPos k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.killPos ℤ G) := by
  set f := (P.killPos k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.killPos ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', killPos, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem not_dvd_int {G : MvPolynomial P.Index ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.weight d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.ideal G ∣ (n : P.quot) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.ideal (P.killPos ℤ).toRingHom fun _ h => P.killPos_mem_ideal h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.killPos_of_pos hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem fibreIdeal_le_comap_killPos {k : Type} [Field k] (ω : k) :
    P.fibreIdeal k ω ≤ (P.fibreIdeal k ω).comap (P.killPos k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.killPos_map]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.killPos_mem_ideal hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.killPos k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [killPos, weight, P.wt_root]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem span_ne_top {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.Index k ⧸ P.fibreIdeal k ω)]
    {G₁ G₂ : MvPolynomial P.Index ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.weight d₁ ∧
      G₂.IsWeightedHomogeneous P.weight d₂) :
    Ideal.span {Ideal.Quotient.mk (P.fibreIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.fibreIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.fibreIdeal k ω) (P.killPos k).toRingHom (P.fibreIdeal_le_comap_killPos ω)
  have hker : ∀ (G : MvPolynomial P.Index ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.weight d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.killPos_map,
      P.killPos_of_pos hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.fibreIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.fibreIdeal k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact hker G₁ d₁ h₁ hG₁; exact hker G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.Index k ⧸ P.fibreIdeal k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def toRing : P.quot →+* P.ring :=
  (P.toField : P.quot →+* BaseField g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.aeval_mem_ring G

private theorem toRing_injective : Function.Injective P.toRing := fun _ _ h =>
  P.toField_injective (congrArg Subtype.val h)

theorem exists_int_mul_mem {z : BaseField g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.Index ℤ, (n : BaseField g) * z = aeval P.allGen G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem exists_tensorEquiv (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.rootRing K]
    [IsFractionRing P.rootRing K] :
    ∃ e : K ⊗[P.rootRing] P.quot ≃+* P.ring, ∀ a : P.quot, e ((1 : K) ⊗ₜ a) = P.toRing a := by
  let : Algebra P.quot P.ring := P.toRing.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.quot (nonZeroDivisors P.rootRing)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.exists_int_dvd hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.quot P.ring (algebraMap P.rootRing P.quot d) *
          algebraMap P.quot P.ring (algebraMap P.rootRing P.quot c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.exists_int_mul_mem z.2
      have hnD : (n : P.rootRing) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.rootRing P.quot) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.rootRing), mem_nonZeroDivisors_of_ne_zero hnD, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : BaseField g) * P.toField (algebraMap P.rootRing P.quot (n : P.rootRing)) =
        P.toField (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.toRing_injective h]⟩
  let : Algebra P.quot (K ⊗[P.rootRing] P.quot) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.rootRing] P.quot) := IsLocalization.tensorRight K (nonZeroDivisors P.rootRing)
  let e := IsLocalization.algEquiv S (K ⊗[P.rootRing] P.quot) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem isRegular_pair {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have hspan : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ hspan).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem isSMulRegular_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem isSMulRegular_quot_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem map_span_singleton {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem isSMulRegular_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem isDomain_complex (hrat : ModularRational g M) [inst : Algebra P.rootRing ℂ] :
    IsDomain (ℂ ⊗[P.rootRing] P.quot) := by
  have h := P.isDomain_complex_tensor hrat (algebraMap P.rootRing ℂ)
  rwa [show (algebraMap P.rootRing ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem exists_regular (hM : M ≠ 0) (hRP : Ring.RegularPairModP) (K : Type) [Field K]
    [Algebra P.rootRing K] [IsFractionRing P.rootRing K] {G₁ G₂ : MvPolynomial P.Index ℤ}
    (hG₁ : G₁ ∉ P.ideal)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : BaseField g) = aeval P.allGen G₁ → (x₂ : BaseField g) = aeval P.allGen G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (hG₁h : G₁.IsWeightedHomogeneous P.weight d₁) :
    ∃ f : P.rootRing, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.rootRing F],
      IsUnit (algebraMap P.rootRing F f) →
        IsSMulRegular (F ⊗[P.rootRing] P.quot) ((1 : F) ⊗ₜ[P.rootRing] Ideal.Quotient.mk P.ideal G₁) ∧
        IsSMulRegular (F ⊗[P.rootRing] P.quot) ((1 : F) ⊗ₜ[P.rootRing] Ideal.Quotient.mk P.ideal G₂) ∧
        IsSMulRegular ((F ⊗[P.rootRing] P.quot) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.rootRing] Ideal.Quotient.mk P.ideal G₁})
          ((1 : F) ⊗ₜ[P.rootRing] Ideal.Quotient.mk P.ideal G₂) := by
  have := (P.pb hM).finite
  have : Algebra.FiniteType P.rootRing P.quot := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.rootRing := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.exists_tensorEquiv hM K
  have hE' : ∀ a, E.symm (P.toRing a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have hreg' := hreg (P.toRing (Ideal.Quotient.mk _ G₁)) (P.toRing (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.toRing (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.toRing_injective (h.trans (map_zero _).symm)))
  have hx₂ : P.toRing (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at hreg'
    have h10 : (1 : P.ring ⧸ Ideal.span {P.toRing (Ideal.Quotient.mk _ G₁)}) = 0 :=
      hreg' (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h10
    obtain ⟨v, hv⟩ := h10
    obtain ⟨n, hn, H, hH⟩ := P.exists_int_mul_mem v.2
    refine P.not_dvd_int hd₁ hG₁h hn ⟨Ideal.Quotient.mk _ H, P.toField_injective ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : BaseField g) * (w : BaseField g)) hv
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.toField_mk H, ← hH]
    change (n : BaseField g) * (P.toField (Ideal.Quotient.mk _ G₁) * v) =
      P.toField (Ideal.Quotient.mk _ G₁) * ((n : BaseField g) * v)
    ring
  have r₁ := isSMulRegular_map E.symm (isSMulRegular_of_ne_zero hx₁)
  have r₂ := isSMulRegular_map E.symm (isSMulRegular_of_ne_zero hx₂)
  have r₃ := isSMulRegular_quot_map E.symm _ hreg'
  rw [map_span_singleton, hE'] at r₃
  rw [hE'] at r₁ r₂ r₃
  exact hRP P.rootRing K P.quot _ _ r₁ r₂ r₃

end ThetaPresentation

theorem ThetaPresentation.exists_fibre (hRP : Ring.RegularPairModP) (hrat : ModularRational g M)
    (P : ThetaPresentation g M) (s : Finset (MvPolynomial P.Index ℤ)) (hs : ∀ G ∈ s, G ∉ P.ideal)
    (G₁ G₂ : MvPolynomial P.Index ℤ) (hG₁ : G₁ ∉ P.ideal)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : BaseField g) = aeval P.allGen G₁ → (x₂ : BaseField g) = aeval P.allGen G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.weight d₁ ∧
      G₂.IsWeightedHomogeneous P.weight d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.Index k) := P.ideal.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.Index k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.isPrime_ideal
  have := (P.pb hM).finite
  have : Algebra.FiniteType P.rootRing P.quot := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := SmoothFamily.exists_forall_isDomain_fibre.{0, 0, 0, 0, 0} ℤ P.rootRing P.quot ℂ
    fun {_} _ => P.isDomain_complex hrat
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.rootRing k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.rootRing] Ideal.Quotient.mk P.ideal G ∈ nonZeroDivisors (k ⊗[P.rootRing] P.quot) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.ideal G ∈ nonZeroDivisors P.quot :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := SmoothFamily.exists_forall_tmul_mem_nonZeroDivisors (A := P.rootRing) hnz
    obtain ⟨n, hn, hfn⟩ := P.exists_int_dvd hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.isUnit_of_dvd_int hfn hk)⟩
  choose! nG hnG HG using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, hG₁h, hG₂h⟩ := hpos
  obtain ⟨f, hf, HR⟩ := P.exists_regular hM hRP (FractionRing P.rootRing) hG₁ hreg hd₁ hG₁h
  obtain ⟨nf, hnf, hfnf⟩ := P.exists_int_dvd hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (nG G).natAbs) * nf.natAbs, ?_, fun p hp hpN => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, hnf, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => hnG G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => hpN (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => hpN (((h.mul_left _).mul_right _).mul_right _)
  have hpG : ∀ G ∈ s, ¬p ∣ (nG G).natAbs := fun G hG h =>
    hpN (((h.trans (Finset.dvd_prod_of_mem (fun G => (nG G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ nf.natAbs := fun h => hpN (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.rootRing k := (P.toFibre hM ω hω).toRingHom.toAlgebra
  have hωD : algebraMap P.rootRing k P.rootRingGenerator = ω := P.toFibre_rootRingGenerator hM ω hω
  let e := (P.fibreEquiv ω hωD).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.ideal G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.fibreEquiv_tmul ω hωD
  have hT : IsDomain (k ⊗[P.rootRing] P.quot) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact ThetaPresentation.intCast_ne_zero hpa)
  have : Nontrivial (k ⊗[P.rootRing] P.quot) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.Index k ⧸ P.fibreIdeal k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.fibreIdeal k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.ideal G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (HG G hG k (ThetaPresentation.intCast_ne_zero (hpG G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := HR k (P.isUnit_of_dvd_int hfnf (ThetaPresentation.intCast_ne_zero hpf))
    refine isRegular_pair ?_ ?_ (P.span_ne_top ω ⟨d₁, d₂, hd₁, hd₂, hG₁h, hG₂h⟩)
    · rw [← he]
      exact isSMulRegular_map e s₁
    · have h := isSMulRegular_quot_map e _ s₃
      rwa [map_span_singleton, he, he] at h

end AbcNumberFields.ThetaHeights
