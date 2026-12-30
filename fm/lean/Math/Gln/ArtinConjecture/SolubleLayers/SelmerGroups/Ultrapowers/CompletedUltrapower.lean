import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.Global
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Basic
noncomputable section
namespace ArtinSoluble
open Filter IsLocalRing
variable (A : Type) [CommRing A]

def UltraRing.null [IsLocalRing A] : Ideal (ℕ → A) where
  carrier := {a | ∀ n : ℕ, ∀ᶠ m in NatHyperfilter, a m ∈ maximalIdeal A ^ n}
  zero_mem' _ := .of_forall fun _ => zero_mem _
  add_mem' h k n := ((h n).and (k n)).mono fun _ h => add_mem h.1 h.2
  smul_mem' _ _ h n := (h n).mono fun _ h => Ideal.mul_mem_left _ _ h

def UltraRing [IsLocalRing A] : Type := (ℕ → A) ⧸ UltraRing.null A

namespace UltraRing
variable {A} {a b : ℕ → A}
section
variable [IsLocalRing A]
instance instCommRing : CommRing (UltraRing A) := inferInstanceAs (CommRing (_ ⧸ _))
def mk : (ℕ → A) →+* UltraRing A := Ideal.Quotient.mk (null A)
instance instAlgebra : Algebra A (UltraRing A) := (mk.comp (Pi.constRingHom ℕ A)).toAlgebra
theorem algebraMap_eq (x : A) : algebraMap A (UltraRing A) x = mk fun _ => x := rfl
theorem mk_surjective : Function.Surjective (mk (A := A)) := Ideal.Quotient.mk_surjective
theorem mk_eq_zero : mk a = 0 ↔ ∀ n : ℕ, ∀ᶠ m in NatHyperfilter, a m ∈ maximalIdeal A ^ n :=
  Ideal.Quotient.eq_zero_iff_mem
theorem mk_congr (h : ∀ᶠ m in NatHyperfilter, a m = b m) : mk a = mk b := by
  rw [← sub_eq_zero, ← map_sub]; exact mk_eq_zero.2 fun n => h.mono fun m hm => by simp [hm]

theorem isUnit_mk : IsUnit (mk a) ↔ ∀ᶠ m in NatHyperfilter, IsUnit (a m) := by
  refine ⟨fun h => ?_, fun h => .of_mul_eq_one (mk fun m => Ring.inverse (a m)) ?_⟩
  · obtain ⟨b, hb⟩ := h.exists_right_inv
    obtain ⟨b, rfl⟩ := mk_surjective b
    refine ((mk_eq_zero (a := 1 - a * b)).1 (by simp [hb]) 1).mono fun m hm => ?_
    rw [pow_one] at hm
    exact isUnit_of_mul_isUnit_left (isUnit_of_mem_nonunits_one_sub_self (a m * b m) hm)
  · rw [← map_mul, ← map_one mk]; exact mk_congr (h.mono fun m => Ring.mul_inverse_cancel _)

instance instNontrivial : Nontrivial (UltraRing A) := ⟨0, 1, fun h => by
  simpa using ((isUnit_mk (a := (0 : ℕ → A))).1 (by simp [h])).exists⟩
instance instIsLocalRing : IsLocalRing (UltraRing A) := .of_isUnit_or_isUnit_one_sub_self fun x => by
  obtain ⟨a, rfl⟩ := mk_surjective x
  rw [← map_one mk, ← map_sub, isUnit_mk, isUnit_mk, ← Ultrafilter.eventually_or]
  exact .of_forall fun m => isUnit_or_isUnit_one_sub_self _
instance : IsLocalHom (algebraMap A (UltraRing A)) := ⟨fun _ h => (isUnit_mk.1 h).exists.choose_spec⟩

theorem mk_mem_maximalIdeal : mk a ∈ maximalIdeal _ ↔ ∀ᶠ m in NatHyperfilter, a m ∈ maximalIdeal A :=
  isUnit_mk.not.trans Ultrafilter.eventually_not.symm

open Polynomial in
instance instIsAlgClosedResidueField [IsAlgClosed (ResidueField A)] : IsAlgClosed (ResidueField (UltraRing A)) := by
  refine .of_exists_root _ fun f hf hi => ?_
  choose c hc using fun i => (residue_surjective.comp mk_surjective) (f.coeff i)
  have : ∀ m, ∃ x : A, x ^ f.natDegree + ∑ i : Fin f.natDegree, c i m * x ^ i.1 ∈ maximalIdeal A := fun m => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ f.natDegree + ∑ i : Fin f.natDegree, C (residue A (c i m)) * X ^ i.1) (by
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _), degree_X_pow]
      exact_mod_cast hi.natDegree_pos.ne')
    obtain ⟨x, rfl⟩ := residue_surjective x
    exact ⟨x, (residue_eq_zero_iff _).1 (by simpa [eval_finset_sum] using hx)⟩
  choose x hx using this
  have := (residue_eq_zero_iff _).2 ((mk_mem_maximalIdeal (a := x ^ f.natDegree + ∑ i : Fin f.natDegree, c i * x ^ i.1)).2
    (.of_forall fun m => by simpa using hx m))
  refine ⟨residue _ (mk x), ?_⟩
  rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, add_comm, Finset.sum_range]
  simpa [← hc] using this

variable [IsNoetherianRing A]

theorem mk_mem_map {I : Ideal A} {n : ℕ} (hI : maximalIdeal A ^ n ≤ I) :
    mk a ∈ I.map (algebraMap A _) ↔ ∀ᶠ m in NatHyperfilter, a m ∈ I := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective mk mk_surjective (I := Ideal.pi fun _ => I)).1
      (Ideal.map_le_iff_le_comap.2 (by exact fun x hx => Ideal.mem_map_of_mem mk (I := Ideal.pi fun _ => I) (x := fun _ => x) fun _ => hx) h)
    exact ((mk_eq_zero (a := a - b)).1 (by simp [e]) n).mono fun m hm => by simpa using add_mem (hI hm) (hb m)
  · obtain ⟨k, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain ⟨c, hc⟩ := (h.mono fun m => (Submodule.mem_span_range_iff_exists_fun A).1).choice
    rw [← mk_congr (b := a) (a := ∑ i, (fun m => c m i) * fun _ => x i) (by simpa using hc), map_sum]
    exact sum_mem fun i _ => by
      rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (algebraMap A _) (Submodule.subset_span ⟨i, rfl⟩))

theorem maximalIdeal_eq : maximalIdeal (UltraRing A) = (maximalIdeal A).map (algebraMap A _) :=
  Ideal.ext <| mk_surjective.forall.2 fun _ => mk_mem_maximalIdeal.trans (mk_mem_map (pow_one _).le).symm

theorem mk_mem_pow {n : ℕ} : mk a ∈ maximalIdeal (UltraRing A) ^ n ↔ ∀ᶠ m in NatHyperfilter, a m ∈ maximalIdeal A ^ n := by
  rw [maximalIdeal_eq, ← Ideal.map_pow, mk_mem_map le_rfl]

theorem eq_zero {x : UltraRing A} (h : ∀ n : ℕ, x ∈ maximalIdeal (UltraRing A) ^ n) : x = 0 := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact mk_eq_zero.2 fun n => mk_mem_pow.1 (h n)

instance instIsAdicCompleteMaximalIdeal : IsAdicComplete (maximalIdeal (UltraRing A)) (UltraRing A) where
  haus' x h := eq_zero (by simpa [SModEq.zero] using h)
  prec' f h := by
    obtain ⟨a, rfl⟩ := mk_surjective.comp_left f
    simp only [mk_surjective.exists, Function.comp, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub, mk_mem_pow] at h ⊢
    exact Cheb.saturation (fun i m x => a i m - x ∈ maximalIdeal A ^ i) fun n =>
      ((Set.finite_Iio n).eventually_all.2 fun i hi => h (le_of_lt hi)).mono fun m hm => ⟨a n m, hm⟩

instance instFaithfulSMul : FaithfulSMul A (UltraRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
  (injective_iff_map_eq_zero _).2 fun _ h =>
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le
      (Ideal.mem_iInf.2 fun n => (mk_eq_zero.1 h n).exists.choose_spec)
end

section DVR
variable [IsDomain A] [IsDiscreteValuationRing A] {ϖ : A}

theorem exists_associated (h : Irreducible ϖ) {x : UltraRing A} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated (algebraMap A _ ϖ ^ n) x := by
  by_contra! H
  refine hx (eq_zero fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    have e : maximalIdeal (UltraRing A) ^ n = Ideal.span {algebraMap A _ ϖ ^ n} := by
      rw [maximalIdeal_eq, h.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (e.le ih)
    rw [pow_succ]
    exact Ideal.mul_mem_mul (e.ge (Ideal.mem_span_singleton_self _)) fun hy => H n ⟨hy.unit, rfl⟩

instance instIsDomain : IsDomain (UltraRing A) := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible A
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} e => ?_⟩
  by_contra! H
  obtain ⟨i, hi⟩ := exists_associated h H.1
  obtain ⟨j, hj⟩ := exists_associated h H.2
  rw [← (hi.mul_mul hj).eq_zero_iff, ← pow_add, ← map_pow, FaithfulSMul.algebraMap_eq_zero_iff] at e
  exact pow_ne_zero _ h.ne_zero e

theorem irreducible (h : Irreducible ϖ) : Irreducible (algebraMap A (UltraRing A) ϖ) :=
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (by simpa using h.ne_zero)
    (by rw [maximalIdeal_eq, h.maximalIdeal_eq, Ideal.map_span, Set.image_singleton])

instance : IsDiscreteValuationRing (UltraRing A) :=
  let ⟨_, h⟩ := IsDiscreteValuationRing.exists_irreducible A
  .ofHasUnitMulPowIrreducibleFactorization ⟨_, irreducible h, exists_associated h⟩

instance : Module.FaithfullyFlat A (UltraRing A) := .of_flat_of_isLocalHom
end DVR

section Measure
variable [IsLocalRing A] {Q Q' G H : Type} [CommGroup Q] [Finite Q] [CommGroup Q'] [Finite Q']
open MonoidAlgebra

def mkGroupRing : (ℕ → MonoidAlgebra A Q) →+* MonoidAlgebra (UltraRing A) Q :=
  (mapRingHom Q mk).comp (RingEquiv.ofBijective (RingHom.pi fun m => mapRingHom Q (Pi.evalRingHom (fun _ : ℕ => A) m))
    ⟨fun x y e => by ext g m; simpa using congrArg (fun z : ℕ → MonoidAlgebra A Q => (z m).coeff g) e,
      fun x => ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun g m => (x m).coeff g), by ext; simp⟩⟩).symm.toRingHom

theorem coeff_mkGroupRing (x : ℕ → MonoidAlgebra A Q) (g : Q) : (mkGroupRing x).coeff g = mk fun m => (x m).coeff g := by
  rw [mkGroupRing, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    (RingEquiv.symm_apply_eq _ (y := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g m => (x m).coeff g))).2
      (funext fun m => show x m = mapRingHom Q (Pi.evalRingHom (fun _ : ℕ => A) m) _ by ext; simp)]
  simp

theorem mkGroupRing_push (f : Q →* Q') {x : ℕ → MonoidAlgebra A Q} {y : ℕ → MonoidAlgebra A Q'}
    (h : ∀ᶠ m in NatHyperfilter, mapDomainAlgHom A A f (x m) = y m) :
    mapDomainAlgHom (UltraRing A) _ f (mkGroupRing x) = mkGroupRing y := by
  classical
  have := Fintype.ofFinite Q
  have key : ∀ (R : Type) [CommRing R] (z : MonoidAlgebra R Q) (g : Q'),
      (mapDomainAlgHom R R f z).coeff g = ∑ q with f q = g, z.coeff q := fun R _ z g => by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, coeff_add, Finsupp.add_apply, hx, hy]; simp [Finset.sum_add_distrib]
    | single q r => simp [Finsupp.single_apply]
  ext g
  simp only [key, coeff_mkGroupRing, ← map_sum]
  exact mk_congr (h.mono fun m hm => by rw [← hm, key, Finset.sum_apply])

variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {B : ℕ → Type} [∀ m, CommRing (B m)]

def limMeasure (F : ∀ (U : OpenSubgroup G) m, B m →+* Iwasawa.Level A U)
    (hF : ∀ U V (h : U ≤ V), ∀ᶠ m in NatHyperfilter, ∀ x, Iwasawa.transition A h (F U m x) = F V m x) :
    (∀ m, B m) →+* Iwasawa (UltraRing A) G :=
  Iwasawa.limitHom (fun U => mkGroupRing.comp (RingHom.pi fun m => (F U m).comp (Pi.evalRingHom B m)))
    fun θ U V h => mkGroupRing_push _ ((hF U V h).mono fun m hm => hm (θ m))

theorem proj_limMeasure (F : ∀ (U : OpenSubgroup G) m, B m →+* Iwasawa.Level A U) (hF) (θ : ∀ m, B m) (U) :
    Iwasawa.proj U (limMeasure F hF θ) = mkGroupRing fun m => F U m (θ m) := rfl
end Measure
end UltraRing
end ArtinSoluble
