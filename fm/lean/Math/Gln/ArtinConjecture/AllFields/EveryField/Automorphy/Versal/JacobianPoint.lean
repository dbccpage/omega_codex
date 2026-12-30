import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.Flat
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.VerticalConstants.FlatAlgebras
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.VersalSolution
open IsLocalRing ArtinSoluble.CA Function TensorProduct
variable {L U R O : Type} [CommRing L] [IsCNL L] [CommRing U] [CommRing R] [CommRing O]

open MvPowerSeries Smo in
theorem jac_of_surj {f : L →+* U} {g : O →+* R} (α : L →+* O) (ρ : U →+* R) (sα : Surjective α) (sρ : Surjective ρ) (c : ∀ a, ρ (f a) = g (α a))
    (k : RingHom.ker ρ = (RingHom.ker α).map f) {𝔭 : Ideal R} [𝔭.IsPrime] (h : Jacobian f (𝔭.comap ρ)) : Jacobian g 𝔭 := by
  obtain ⟨a, r, π, e, d, su, rfl, z, le, det⟩ := h
  have sm := map_surj (n := a) sα
  have km (x : PS a L) (h : MvPowerSeries.map α x = 0) : x ∈ (RingHom.ker α).map C := mem_map_C fun d => congrArg (coeff d) h
  have mk : (RingHom.ker α).map C ≤ RingHom.ker (MvPowerSeries.map (σ := Fin a) α) := Ideal.map_le_iff_le_comap.2 fun x (h : α x = 0) => by simp [h]
  rw [← Ideal.map_map] at k
  obtain ⟨π', hπ⟩ : ∃ π' : PS a O →+* R, ∀ x, π' (MvPowerSeries.map α x) = ρ (π x) :=
    ⟨RingHom.liftOfSurjective _ sm ⟨ρ.comp π, fun x h => k.ge (Ideal.mem_map_of_mem _ (km x h))⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  have der (i : Fin r) : ∃ E : Derivation O (PS a O) (PS a O), ∀ x, E (MvPowerSeries.map α x) = MvPowerSeries.map α (d i x) := by
    obtain ⟨E, D, hE⟩ := (der_of (d i) (MvPowerSeries.map α)).desc (φ := .id _) _ sm (fun _ => rfl) fun x h => by
      replace h := km x h
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨x, -, rfl⟩ := h; exact (congrArg _ ((d i).map_algebraMap x)).trans (map_zero _)
      | zero => simp
      | add _ _ _ _ a b => simp [a, b]
      | smul _ _ m a => simp [a, RingHom.mem_ker.1 (mk m)]
    have : ∀ x, E (C x) = 0 := sα.forall.2 fun x => by rw [← map_C, hE]; exact (congrArg _ ((d i).map_algebraMap x)).trans (map_zero _)
    exact ⟨.mk' ⟨⟨E, D.add⟩, by simp [smul_eq_C_mul, D.mul, this]⟩ (by simp [D.mul]), hE⟩
  choose E hE using der
  refine ⟨a, r, π', fun i => MvPowerSeries.map α (e i), E, (sρ.comp su).forall.2 fun x => ⟨_, hπ x⟩,
    RingHom.ext (sα.forall.2 fun x => by rw [RingHom.comp_apply, ← map_C, hπ, ← c]; rfl), by simp [hπ, z], fun x m => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := sm x
    obtain ⟨y, my, eq⟩ := (Ideal.mem_map_iff_of_surjective _ su).1 (k.le ((hπ x).symm.trans m))
    obtain ⟨u, nu, mu⟩ := sat_iff.1 (le ((RingHom.sub_mem_ker_iff π).2 eq.symm))
    have := Ideal.mem_map_of_mem (MvPowerSeries.map α) mu
    rw [map_mul, map_sub, RingHom.mem_ker.1 (mk my), sub_zero, Ideal.map_span, ← Set.range_comp] at this
    exact sat_iff.2 ⟨_, by rwa [Ideal.mem_comap, hπ], this⟩
  · rw [Ideal.mem_comap, ← hπ, RingHom.map_det] at det
    simp only [hE]; exact det

theorem jac_quot {f : L →+* U} {𝔮 : Ideal U} [𝔮.IsPrime] (h : Jacobian f 𝔮) {J} (l : J ≤ 𝔮.comap f) :
    ∃ 𝔭 : Ideal (U ⧸ J.map f), 𝔭.IsPrime ∧ 𝔮 = 𝔭.comap (Ideal.Quotient.mk _) ∧ Jacobian (Ideal.quotientMap (I := J) _ f Ideal.le_comap_map) 𝔭 := by
  rw [← Ideal.map_le_iff_le_comap] at l
  have pr := Ideal.isPrime_map_quotientMk_of_isPrime l
  exact ⟨_, pr, (Ideal.comap_map_mk l).symm, jac_of_surj (f := f) _ _ Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (fun _ => rfl) (by simp) (by rwa [Ideal.comap_map_mk l])⟩

variable (L R) in
structure Fib [Algebra L R] : Prop where
  col : ∀ (J : Ideal L) (a : L) (x : R), algebraMap L R a * x ∈ J.map (algebraMap L R) → x ∈ Ideal.map (algebraMap L R) (J.colon {a})
  reg : IsRegularLocalRing (R ⧸ (maximalIdeal L).map (algebraMap L R))

theorem fib_of [Algebra L U] {𝔮 : Ideal U} [𝔮.IsPrime] (h : Jacobian (algebraMap L U) 𝔮) (l : maximalIdeal L ≤ 𝔮.comap (algebraMap L U)) : Fib L (Localization.AtPrime 𝔮) := by
  constructor <;> rw [IsScalarTower.algebraMap_eq L U]
  · intro J a x m
    obtain rfl | ne := eq_or_ne J ⊤
    · simp [Ideal.map_top]
    have := Ideal.Quotient.nontrivial_iff.2 ne
    have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := J))
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl x
    rw [RingHom.comp_apply, IsLocalization.mul_mk'_eq_mk'_of_mul] at m
    rw [← Ideal.map_map, IsLocalization.mk'_mem_map_algebraMap_iff] at m ⊢
    obtain ⟨t, nt, m⟩ := m
    obtain ⟨𝔭, _, e, j⟩ := jac_quot h ((le_maximalIdeal ne).trans l)
    obtain ⟨v, nv, k⟩ := Smo.flat j (a := Ideal.Quotient.mk _ a) (r := Ideal.Quotient.mk _ (t * x)) (𝔞 := Ideal.map (Ideal.Quotient.mk J) (J.colon {a}))
      (Ideal.Quotient.mk_surjective.forall.2 fun y z => Ideal.mem_map_of_mem _ (Submodule.mem_colon_singleton.2 (Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [mul_comm] at z))))
      (by rwa [Ideal.quotientMap_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_left_comm])
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map, Ideal.mem_quotient_iff_mem (Ideal.map_mono Ideal.le_colon), ← mul_assoc] at k
    exact ⟨_, mul_mem (fun m => nv (e.le m)) nt, k⟩
  · obtain ⟨𝔭, _, e, j⟩ := jac_quot h l
    have : IsRegularLocalRing (L ⧸ maximalIdeal L) := inferInstanceAs (IsRegularLocalRing (ResidueField L))
    have := Smo.regular j
    obtain ⟨i⟩ := Smo.loc_equiv _ Ideal.Quotient.mk_surjective e Ideal.mk_ker.ge fun x m => Smo.sat_iff.2 ⟨1, 𝔮.primeCompl.one_mem, by simpa using m⟩
    rw [← Ideal.map_map]; exact .of_ringEquiv i.symm

open Polynomial in
theorem tensor_field {k k' A : Type} [Field k] [Field k'] [Algebra k k'] [Module.Finite k k'] [PerfectField k] [CommRing A] [IsRegularLocalRing A] [Algebra k A]
    (ψ : A →ₐ[k] FractionRing (PowerSeries k)) : IsDomain (k' ⊗[k] A) := by
  have := RegularLocalRings.isDomain A; have := RegularLocalRings.ufd A
  have b := Field.powerBasisOfFiniteOfSeparable k k'
  have mo := minpoly.monic b.isIntegral_gen
  have i := ((mo.map (algebraMap k (PowerSeries k))).irreducible_iff_irreducible_map_fraction_map (K := FractionRing (PowerSeries k))).1
    ((mo.map _).irreducible_of_irreducible_map PowerSeries.constantCoeff _ (by simpa [Polynomial.map_map] using minpoly.irreducible b.isIntegral_gen))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← ψ.comp_algebraMap, ← Polynomial.map_map] at i
  let g := (minpoly k b.gen).map (algebraMap k A)
  have : IsDomain (AdjoinRoot g) := AdjoinRoot.isDomain_of_prime ((mo.map _).irreducible_of_irreducible_map _ _ i).prime
  let χ := Algebra.TensorProduct.productMap (b.lift (AdjoinRoot.root g) (by rw [← aeval_map_algebraMap A, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])) (IsScalarTower.toAlgHom k A _)
  let β : AdjoinRoot g →ₐ[k] k' ⊗[k] A := AdjoinRoot.liftAlgHom g Algebra.TensorProduct.includeRight (Algebra.TensorProduct.includeLeft (S := k) b.gen) (by
    rw [eval₂_map, AlgHom.comp_algebraMap, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero])
  have : β.comp χ = .id _ _ := Algebra.TensorProduct.ext (b.algHom_ext (by simp [β, χ])) (AlgHom.ext (by simp [β, χ]))
  exact (LeftInverse.injective (g := β) (f := χ) (AlgHom.congr_fun this)).isDomain χ

theorem dom_of_prime [IsNoetherianRing R] {a : R} (pr : (Ideal.span {a}).IsPrime) (reg : a ∈ nonZeroDivisors R) (j : a ∈ Ideal.jacobson ⊥) : IsDomain R := by
  obtain ⟨P, mi, le⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {a}))
  obtain rfl : P = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ P (IsNoetherian.noetherian _) (fun x m => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (le m)
    exact Ideal.mul_mem_mul j ((mi.1.1.2 m).resolve_left fun h => Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes mi) h reg)) le_rfl
  have := mi.1.1
  exact .of_bot_isPrime R

variable [Finite (ResidueField L)] [IsDomain O] [IsDiscreteValuationRing O] [Algebra L O] [Module.Finite L O] [IsLocalHom (algebraMap L O)]

namespace Fib
variable [Algebra L R] [IsNoetherianRing R] [IsLocalRing R] (h : Fib L R)
include h

theorem prime : ((maximalIdeal L).map (algebraMap L R)).IsPrime := have := h.reg; (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)
theorem flat : Module.Flat L R := VerticalConstants.flat_of_colon fun J a x => by rw [Ideal.smul_top_eq_map, Ideal.smul_top_eq_map, Algebra.smul_def]; exact h.col J a x

theorem content (x : R) : ∃ c : Ideal L, x ∈ c.map (algebraMap L R) ∧ ∀ s ∉ (maximalIdeal L).map (algebraMap L R), ∀ I : Ideal L, s * x ∈ I.map (algebraMap L R) → c ≤ I := by
  obtain ⟨c, mi⟩ := VerticalConstants.exists_content (F := (⊥ : Submodule L R)) (fun J y m => by
    simp only [bot_sup_eq, ← Submodule.sup_smul] at m ⊢
    simp only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_sup, Ideal.map_pow] at m ⊢
    refine (Submodule.Quotient.mk_eq_zero _).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J.map (algebraMap L R)) _ h.prime.ne_top).le ((Submodule.mem_iInf _).2 fun k => ?_))
    rw [Ideal.smul_top_eq_map]; exact Ideal.mem_quotient_iff_mem_sup.2 (by rw [sup_comm]; exact m k)) x
  simp only [bot_sup_eq, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at mi
  refine ⟨c, mi.1, fun s ns I => ?_⟩
  induction I using WellFoundedGT.induction with | _ I ih => ?_
  refine fun m a ma => by_contra fun na => ?_
  have ac := (Ideal.span_singleton_le_iff_mem _).2 ma
  have le := le_inf (ih (.span {a} ⊔ I) (right_lt_sup.2 (by rwa [Ideal.span_singleton_le_iff_mem])) (Ideal.map_mono le_sup_right m)) le_rfl
  have := Ideal.map_mono le mi.1
  rw [sup_inf_assoc_of_le _ ac, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at this
  obtain ⟨y, z, mz, rfl⟩ := this
  have my := (h.prime.2 (Ideal.map_mono (le_maximalIdeal (by simpa)) (h.col I a (s * y) (by
    convert sub_mem m (Ideal.mul_mem_left _ s (Ideal.map_mono inf_le_left mz)) using 1; ring)))).resolve_left ns
  refine na (Submodule.le_of_le_smul_of_le_jacobson_bot (N := I ⊓ c) (IsNoetherian.noetherian c) (maximalIdeal_le_jacobson _) (mi.2 ?_ (sup_le inf_le_right Submodule.smul_le_right)) ma).1
  beta_reduce
  rw [Ideal.map_sup, smul_eq_mul, Ideal.map_mul, add_comm]
  exact Submodule.add_mem_sup mz (Ideal.mul_mem_mul my (Ideal.mem_map_of_mem _ ma))

variable (O) in
theorem isDomain (ψ : R →ₐ[L] FractionRing (PowerSeries (ResidueField L))) : IsDomain (R ⊗[L] O) := by
  have := h.flat; have := h.reg
  have : IsRegularLocalRing (ResidueField L ⊗[L] R) := .of_ringEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R (maximalIdeal L)).toRingEquiv
  have := tensor_field (k' := ResidueField O) (Algebra.TensorProduct.lift (Algebra.ofId (ResidueField L) _) ψ fun _ _ => .all _ _)
  have : IsDomain (R ⊗[L] (O ⧸ maximalIdeal O)) := ((Algebra.TensorProduct.comm L R (ResidueField O)).toMulEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange L (ResidueField L) (ResidueField L) (ResidueField O) R).symm.toMulEquiv).isDomain
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 (Algebra.TensorProduct.tensorQuotientEquiv (R := L) L O R (maximalIdeal O)).symm.toMulEquiv.isDomain
  obtain ⟨a, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [ir.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at pr
  have : IsNoetherianRing (R ⊗[L] O) := .of_finite R _
  refine dom_of_prime pr (mem_nonZeroDivisors_iff_left.2 fun x z => Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mulLeft L a) (mul_right_injective₀ ir.ne_zero) ?_)
    (Ideal.mem_sInf.2 fun M ⟨_, mx⟩ => ?_)
  · rw [map_zero, ← z]; clear z
    induction x with
    | add _ _ a b => rw [map_add, a, b, mul_add]
    | _ => simp
  · let P := M.comap (Algebra.TensorProduct.includeRight : O →ₐ[L] R ⊗[L] O)
    refine (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := L) P ?_)).ge ir.not_isUnit
    rw [← (maximalIdeal.isMaximal L).eq_of_le (J := P.comap (algebraMap L O)) Ideal.IsPrime.ne_top' fun x m => ?_]
    · infer_instance
    rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
    exact (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) M)).ge (le_maximalIdeal h.prime.ne_top (Ideal.mem_map_of_mem _ m))

theorem mem_of_tmul {x : R} (z : x ⊗ₜ[L] (1 : O) = 0) : x ∈ (RingHom.ker (algebraMap L O)).map (algebraMap L R) := by
  have := h.flat
  obtain ⟨y, e⟩ := (Module.Flat.lTensor_exact R (Algebra.linearMap L O).exact_subtype_ker_map (x ⊗ₜ 1)).1 (by simpa)
  rw [show x = TensorProduct.rid L R (x ⊗ₜ 1) by simp, ← e]; clear e
  induction y with
  | zero => simp
  | tmul r a => simpa [Algebra.smul_def] using Ideal.mul_mem_right r _ (Ideal.mem_map_of_mem (I := RingHom.ker (algebraMap L O)) (algebraMap L R) a.2)
  | add _ _ a b => simpa using add_mem a b

end Fib

variable (O R) in
theorem exists_branch [Algebra L U] (f : U →ₐ[L] PowerSeries (ResidueField L)) (M : Submonoid U) (hM : ∀ s ∈ M, f s ≠ 0) [Algebra U R] [Algebra L R] [IsScalarTower L U R] [IsLocalization M R]
    [IsNoetherianRing R] [IsLocalRing R] (h : Fib L R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (u : U →+* B) (o : O →+* B) (F : B →+* PowerSeries (ResidueField O)), u.Finite ∧ Injective o ∧
      (∀ a, u (algebraMap L U a) = o (algebraMap L O a)) ∧ (∀ a, F (u a) = (f a).map (algebraMap _ _)) ∧ (∀ a, algebraMap U R a = 0 → u a = 0) ∧
      ∀ a, u a = 0 → algebraMap U R a ∈ (RingHom.ker (algebraMap L O)).map (algebraMap L R) := by
  have up {C : Type} [CommRing C] [IsDomain C] [Algebra L C] (f : U →ₐ[L] C) (h : ∀ s ∈ M, f s ≠ 0) : ∃ ψ : R →ₐ[L] FractionRing C, ∀ a, ψ (algebraMap U R a) = algebraMap _ _ (f a) :=
    ⟨IsLocalization.liftAlgHom (M := M) (f := (IsScalarTower.toAlgHom L C _).comp f) (by simpa using h), by simp⟩
  have := h.isDomain O (up f hM).choose
  let f' := (PowerSeries.mapAlgHom (IsScalarTower.toAlgHom L (ResidueField L) (ResidueField O))).comp f
  obtain ⟨ψ, hψ⟩ := up f' fun s m z => hM s m (PowerSeries.map_injective (algebraMap (ResidueField L) (ResidueField O)) (RingHom.injective _) (z.trans (map_zero _).symm))
  let m := Algebra.TensorProduct.map (IsScalarTower.toAlgHom L U R) (.id L O)
  let F := Algebra.TensorProduct.productMap f' (IsScalarTower.toAlgHom L O _)
  have e : (Algebra.TensorProduct.productMap ψ (IsScalarTower.toAlgHom L O _)).comp m = (IsScalarTower.toAlgHom L _ _).comp F :=
    Algebra.TensorProduct.ext' fun a b => by simp [m, F, hψ, ← IsScalarTower.algebraMap_apply]
  have := RingHom.ker_isPrime m
  have k (a) : Ideal.Quotient.mk (RingHom.ker m) (algebraMap U _ a) = 0 ↔ algebraMap U R a ⊗ₜ[L] (1 : O) = 0 := Ideal.Quotient.eq_zero_iff_mem
  have := h.flat
  have : IsLocalHom (algebraMap L R) := ⟨fun a u => by_contra fun n => le_maximalIdeal h.prime.ne_top (Ideal.mem_map_of_mem _ n) u⟩
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := L) (B := R)
  refine ⟨_ ⧸ RingHom.ker m, inferInstance, inferInstance, (Ideal.Quotient.mk _).comp (algebraMap U _), (Ideal.Quotient.mk _).comp Algebra.TensorProduct.includeRight.toRingHom,
    Ideal.Quotient.lift _ F.toRingHom fun x (z : m x = 0) => by simpa [z] using (AlgHom.congr_fun e x).symm,
    .comp (.of_surjective _ Ideal.Quotient.mk_surjective) (RingHom.finite_algebraMap.2 inferInstance), (injective_iff_map_eq_zero _).2 fun a z => ?_,
    fun a => congrArg (Ideal.Quotient.mk _) (Algebra.TensorProduct.includeRight.commutes a).symm, Algebra.TensorProduct.productMap_left_apply f' _,
    fun a z => (k a).2 (by simp [z]), fun a z => h.mem_of_tmul ((k a).1 z)⟩
  have : m (1 ⊗ₜ a) = 0 := Ideal.Quotient.eq_zero_iff_mem.1 z
  simpa [m] using this

end ArtinAllFields.EF.EveryFieldAutomorphy.VersalSolution
