import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Smooth.NormalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.SmoothnessDefect
section
namespace FermatProofs.S_Algebra_isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace JacobianCriterionRank

theorem finrank_tensor_kaehler_eq_finrank_range_add
    {R P S : Type u} [CommRing R] [CommRing P] [CommRing S]
    [Algebra R P] [Algebra P S] [Algebra R S] [IsScalarTower R P S]
    (hsurj : Function.Surjective (algebraMap P S)) [Module.Finite P Ω[P⁄R]]
    (k : Type u) [Field k] [Algebra S k] [Algebra P k] [IsScalarTower P S k] :
    Module.finrank k (k ⊗[P] Ω[P⁄R]) =
      Module.finrank k (LinearMap.range (cotangentComplexBaseChange R S P k)) +
        Module.finrank k (k ⊗[S] Ω[S⁄R]) := by
  let P' : Algebra.Extension R S := { Ring := P, σ := _, algebraMap_σ := Function.surjInv_eq hsurj }
  have hex : Function.Exact (P'.cotangentComplex.baseChange k) (P'.toKaehler.baseChange k) := by
    have h := lTensor_exact k P'.exact_cotangentComplex_toKaehler P'.toKaehler_surjective
    intro y
    have h1 : (P'.toKaehler.baseChange k) y = (P'.toKaehler.lTensor k) y :=
      congrFun (LinearMap.baseChange_eq_ltensor _) y
    rw [h1, h y, Set.mem_range, Set.mem_range]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, (congrFun (LinearMap.baseChange_eq_ltensor _) z).symm.trans hz⟩,
      fun ⟨z, hz⟩ => ⟨z, (congrFun (LinearMap.baseChange_eq_ltensor _) z).trans hz⟩⟩
  have hsurj' : Function.Surjective (P'.toKaehler.baseChange k) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective k P'.toKaehler_surjective
  have hrn := (P'.toKaehler.baseChange k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj', finrank_top, LinearMap.exact_iff.mp hex] at hrn
  have e0 : k ⊗[S] P'.CotangentSpace ≃ₗ[k] k ⊗[P] Ω[P⁄R] :=
    AlgebraTensorModule.cancelBaseChange P S k k Ω[P⁄R]
  rw [← e0.finrank_eq, ← hrn, add_comm]
  congr 1
  rw [P'.cotangentComplexBaseChange_eq_lTensor_cotangentComplex k, LinearMap.range_comp,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]

section LocSurj

variable {B A : Type u} [CommRing B] [CommRing A] (g : B →+* A) (hg : Function.Surjective g)
  (p : Ideal A) [p.IsPrime] (I : Ideal B) [I.IsPrime] (hI : I = Ideal.comap g p)

include hg in
theorem map_primeCompl_comap_eq :
    Submonoid.map g (Ideal.comap g p).primeCompl = p.primeCompl := by
  ext a
  simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hb
  · intro ha; obtain ⟨b, rfl⟩ := hg a; exact ⟨b, ha, rfl⟩

include hg in

theorem localRingHom_surjective : Function.Surjective (Localization.localRingHom I p g hI) := by
  subst hI
  haveI : IsLocalization (Submonoid.map g (Ideal.comap g p).primeCompl) (Localization.AtPrime p) := by
    rw [map_primeCompl_comap_eq g hg p]; infer_instance
  exact IsLocalization.map_surjective_of_surjective (Ideal.comap g p).primeCompl
    (Localization.AtPrime (Ideal.comap g p)) (Localization.AtPrime p) hg

include hg in

theorem ker_localRingHom :
    RingHom.ker (Localization.localRingHom I p g hI) =
      (RingHom.ker g).map (algebraMap B (Localization.AtPrime I)) := by
  subst hI
  exact IsLocalization.ker_map (Localization.AtPrime p) g (map_primeCompl_comap_eq g hg p)

end LocSurj

section Tower

variable {R B A : Type u} [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
  (g : B →ₐ[R] A) (p : Ideal A) [p.IsPrime] (I : Ideal B) [I.IsPrime]
  (hI : I = Ideal.comap g.toRingHom p)

theorem localRingHom_algebraMap (r : R) :
    Localization.localRingHom I p g.toRingHom hI (algebraMap R _ r) =
      algebraMap R (Localization.AtPrime p) r := by
  rw [IsScalarTower.algebraMap_apply R B (Localization.AtPrime I),
    Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply R A (Localization.AtPrime p)]
  simp

end Tower

theorem linearIndependent_one_tmul_of_map
    {P : Type u} [CommRing P] {k₁ k₂ : Type u} [Field k₁] [Field k₂] [Algebra P k₁] [Algebra P k₂]
    (σ : k₁ →+* k₂) (hσ : σ.comp (algebraMap P k₁) = algebraMap P k₂)
    {M : Type u} [AddCommGroup M] [Module P M] {ι : Type*} (m : ι → M)
    (h : LinearIndependent k₂ (fun i => (1 : k₂) ⊗ₜ[P] m i)) :
    LinearIndependent k₁ (fun i => (1 : k₁) ⊗ₜ[P] m i) := by
  classical
  let σₗ : k₁ →ₗ[P] k₂ :=
    { toFun := σ, map_add' := σ.map_add, map_smul' := fun p c => by
        simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
        rw [← hσ]; rfl }
  let θ : k₁ ⊗[P] M →ₗ[P] k₂ ⊗[P] M := TensorProduct.map σₗ LinearMap.id
  have hθ : ∀ (c : k₁) (x : M), θ (c • ((1 : k₁) ⊗ₜ[P] x)) = σ c • ((1 : k₂) ⊗ₜ[P] x) := by
    intro c x
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul,
      mul_one]
    rfl
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  have := congrArg θ hc
  rw [map_sum, map_zero] at this
  simp only [hθ] at this
  have := h s (fun j => σ (c j)) this i hi
  exact (map_eq_zero σ).mp this

theorem injective_of_linearIndependent_of_span
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (T : V →ₗ[k] W) {ι : Type*} [Fintype ι] (u : ι → V)
    (hu : ∀ v : V, ∃ c : ι → k, ∑ i, c i • u i = v)
    (hT : LinearIndependent k (fun i => T (u i))) : Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨c, rfl⟩ := hu v
  rw [LinearMap.mem_ker, map_sum] at hv
  simp only [map_smul] at hv
  have hc := Fintype.linearIndependent_iff.mp hT c hv
  simp [hc]

theorem exists_sum_smul_one_tmul
    {P : Type u} [CommRing P] (k : Type u) [CommRing k] [Algebra P k]
    {ι : Type*} [Fintype ι] (w : ι → P) (K : Ideal P) (hK : K = Ideal.span (Set.range w))
    (v : k ⊗[P] K) :
    ∃ c : ι → k, ∑ i, c i • ((1 : k) ⊗ₜ[P] (⟨w i, hK ▸ Ideal.subset_span ⟨i, rfl⟩⟩ : K)) = v := by
  induction v using CompatibilityTheory.TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c z =>
    obtain ⟨z, hz⟩ := z
    have hz' : z ∈ Submodule.span P (Set.range w) := by rw [hK] at hz; exact hz
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp hz'
    refine ⟨fun i => c * algebraMap P k (d i), ?_⟩
    have : (⟨z, hz⟩ : K) = ∑ i, d i • (⟨w i, hK ▸ Ideal.subset_span ⟨i, rfl⟩⟩ : K) := by
      apply Subtype.ext
      simp [← hd]
    rw [this, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_one, ← smul_tmul, Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩

theorem eq_bot_of_finrank_tensor_eq_zero
    {T : Type u} [CommRing T] [IsLocalRing T] (K : Ideal T) (hK : K.FG)
    (k : Type u) [Field k] [Algebra T k]
    [Algebra (IsLocalRing.ResidueField T) k] [IsScalarTower T (IsLocalRing.ResidueField T) k]
    (h : Module.finrank k (k ⊗[T] K) = 0) : K = ⊥ := by
  haveI : Module.Finite T K := Module.Finite.iff_fg.mpr hK
  have e : k ⊗[T] K ≃ₗ[k] k ⊗[IsLocalRing.ResidueField T] (IsLocalRing.ResidueField T ⊗[T] K) :=
    (AlgebraTensorModule.cancelBaseChange T (IsLocalRing.ResidueField T) k k K).symm
  have h0 : Module.finrank (IsLocalRing.ResidueField T) (IsLocalRing.ResidueField T ⊗[T] K) = 0 := by
    rw [← Module.finrank_baseChange (R := k), ← e.finrank_eq, h]
  have : Subsingleton (IsLocalRing.ResidueField T ⊗[T] K) := Module.finrank_zero_iff.mp h0
  rw [IsLocalRing.subsingleton_tensorProduct] at this
  exact Submodule.eq_bot_iff _ |>.mpr fun x hx =>
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 0)

theorem finrank_residueField_tensor_kaehler_localization
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (p : Ideal A) [p.IsPrime] :
    Module.finrank p.ResidueField
        (p.ResidueField ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄R]) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄R]) := by
  haveI : Algebra.FormallyEtale A (Localization.AtPrime p) :=
    Algebra.FormallyEtale.of_isLocalization (M := p.primeCompl)
  have eΩ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (Localization.AtPrime p)
  exact ((eΩ.symm.baseChange (Localization.AtPrime p) p.ResidueField _ _) ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p) p.ResidueField p.ResidueField
      Ω[A⁄R])).finrank_eq

theorem isDomain_localization_of_isSmoothAt
    {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {C : Type u} [CommRing C] [Algebra R C] [Algebra.FinitePresentation R C]
    (P : Ideal C) [P.IsPrime] [Algebra.IsSmoothAt R P] :
    IsDomain (Localization.AtPrime P) := by
  obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R P
  have hdisj : Disjoint (↑(Submonoid.powers f) : Set C) ↑P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hf (‹P.IsPrime›.mem_of_pow_mem n hn)
  haveI hP' : (P.map (algebraMap C (Localization.Away f))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ P ‹_› hdisj
  have hcomap : (P.map (algebraMap C (Localization.Away f))).comap
      (algebraMap C (Localization.Away f)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) _ ‹_› hdisj
  haveI : IsDomain (Localization.AtPrime (P.map (algebraMap C (Localization.Away f)))) :=
    (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R (Localization.Away f)
      (P.map (algebraMap C (Localization.Away f))) _).1
  have hloc : IsLocalization.AtPrime (Localization.AtPrime (P.map (algebraMap C (Localization.Away f))))
      ((P.map (algebraMap C (Localization.Away f))).comap (algebraMap C (Localization.Away f))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers f) _ _
  have hS : ((P.map (algebraMap C (Localization.Away f))).comap
      (algebraMap C (Localization.Away f))).primeCompl = P.primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  change IsLocalization _ _ at hloc
  rw [hS] at hloc
  exact (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime (P.map (algebraMap C (Localization.Away f))))).toMulEquiv.isDomain

section Main

variable {R B A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing B] [Nontrivial B] [Algebra R B] [IsNoetherianRing B] [Algebra.FinitePresentation R B]
  [Algebra.FormallySmooth R B] [Module.Free B Ω[B⁄R]] [Module.Finite B Ω[B⁄R]]
  [CommRing A] [Algebra R A]

set_option maxHeartbeats 6400000 in

set_option backward.isDefEq.respectTransparency false in
theorem isSmoothAt_of_relations (g : B →ₐ[R] A) (hg : Function.Surjective g)
    (p q : Ideal A) [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) [Algebra.IsSmoothAt R q]
    {ι : Type*} [Fintype ι] (z : ι → B) (hz : ∀ i, g (z i) = 0)
    (hli : letI := ((algebraMap (Localization.AtPrime p) p.ResidueField).comp
        (Localization.localRingHom (Ideal.comap g.toRingHom p) p g.toRingHom rfl)).toAlgebra
      LinearIndependent p.ResidueField (fun i => (1 : p.ResidueField)
        ⊗ₜ[Localization.AtPrime (Ideal.comap g.toRingHom p)]
          D R (Localization.AtPrime (Ideal.comap g.toRingHom p))
            (algebraMap B (Localization.AtPrime (Ideal.comap g.toRingHom p)) (z i))))
    (hcount : Module.finrank B Ω[B⁄R] =
      Fintype.card ι + Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R])) :
    Algebra.IsSmoothAt R p := by
  classical

  set J₀ : Ideal B := Ideal.span (Set.range z) with hJ₀
  have hJ₀le : ∀ b ∈ J₀, g b = 0 := by
    intro b hb
    rw [← RingHom.mem_ker]
    revert b hb
    change J₀ ≤ RingHom.ker g
    rw [hJ₀, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hz i
  haveI : Algebra.FinitePresentation R (B ⧸ J₀) :=
    Algebra.FinitePresentation.quotient ⟨(Set.finite_range z).toFinset, by simp [hJ₀]⟩
  set π : B ⧸ J₀ →ₐ[R] A := Ideal.Quotient.liftₐ J₀ g hJ₀le with hπdef
  have hπmk : ∀ b : B, π (Ideal.Quotient.mk J₀ b) = g b := fun b => rfl
  have hπsurj : Function.Surjective π :=
    Ideal.Quotient.lift_surjective_of_surjective J₀ hJ₀le hg
  have hπcomp : π.toRingHom.comp (Ideal.Quotient.mk J₀) = g.toRingHom := RingHom.ext fun b => rfl

  set 𝔓 : Ideal B := Ideal.comap g.toRingHom p with h𝔓
  set 𝔓C : Ideal (B ⧸ J₀) := Ideal.comap π.toRingHom p with h𝔓C
  set 𝔮C : Ideal (B ⧸ J₀) := Ideal.comap π.toRingHom q with h𝔮C
  have h𝔮𝔓 : 𝔮C ≤ 𝔓C := Ideal.comap_mono hqp
  have h𝔓' : 𝔓 = Ideal.comap (Ideal.Quotient.mk J₀) 𝔓C := by
    rw [h𝔓C, Ideal.comap_comap, hπcomp]

  set φ : Localization.AtPrime 𝔓 →+* Localization.AtPrime p :=
    Localization.localRingHom 𝔓 p g.toRingHom rfl with hφ
  set χ : Localization.AtPrime 𝔓 →+* Localization.AtPrime 𝔓C :=
    Localization.localRingHom 𝔓 𝔓C (Ideal.Quotient.mk J₀) h𝔓' with hχ
  set φ' : Localization.AtPrime 𝔓C →+* Localization.AtPrime p :=
    Localization.localRingHom 𝔓C p π.toRingHom rfl with hφ'
  set φq : Localization.AtPrime 𝔮C →+* Localization.AtPrime q :=
    Localization.localRingHom 𝔮C q π.toRingHom rfl with hφq
  have hφsurj : Function.Surjective φ := localRingHom_surjective g.toRingHom hg p 𝔓 rfl
  have hχsurj : Function.Surjective χ :=
    localRingHom_surjective (Ideal.Quotient.mk J₀) Ideal.Quotient.mk_surjective 𝔓C 𝔓 h𝔓'
  have hφ'surj : Function.Surjective φ' := localRingHom_surjective π.toRingHom hπsurj p 𝔓C rfl
  have hφqsurj : Function.Surjective φq := localRingHom_surjective π.toRingHom hπsurj q 𝔮C rfl
  have hχker : RingHom.ker χ = J₀.map (algebraMap B (Localization.AtPrime 𝔓)) := by
    rw [hχ, ker_localRingHom (Ideal.Quotient.mk J₀) Ideal.Quotient.mk_surjective 𝔓C 𝔓 h𝔓',
      Ideal.mk_ker]
  have hφ'ker : RingHom.ker φ' = (RingHom.ker π).map (algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C)) :=
    ker_localRingHom π.toRingHom hπsurj p 𝔓C rfl
  have hφqker : RingHom.ker φq = (RingHom.ker π).map (algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔮C)) :=
    ker_localRingHom π.toRingHom hπsurj q 𝔮C rfl
  have hφ'χ : φ'.comp χ = φ := by
    refine IsLocalization.ringHom_ext 𝔓.primeCompl (RingHom.ext fun b => ?_)
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hχ, Localization.localRingHom_to_map, hφ', Localization.localRingHom_to_map, hφ,
      Localization.localRingHom_to_map]
    rfl

  letI iPS : Algebra (Localization.AtPrime 𝔓) (Localization.AtPrime p) := φ.toAlgebra
  letI iPS' : Algebra (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) := χ.toAlgebra
  letI iS'S : Algebra (Localization.AtPrime 𝔓C) (Localization.AtPrime p) := φ'.toAlgebra
  letI iTU : Algebra (Localization.AtPrime 𝔮C) (Localization.AtPrime q) := φq.toAlgebra
  haveI : IsScalarTower R (Localization.AtPrime 𝔓) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap g p 𝔓 rfl r).symm
  haveI : IsScalarTower R (Localization.AtPrime 𝔓C) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap π p 𝔓C rfl r).symm
  haveI : IsScalarTower R (Localization.AtPrime 𝔮C) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap π q 𝔮C rfl r).symm
  haveI : IsScalarTower R (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change _ = χ _
      rw [hχ, IsScalarTower.algebraMap_apply R B (Localization.AtPrime 𝔓),
        Localization.localRingHom_to_map,
        IsScalarTower.algebraMap_apply R (B ⧸ J₀) (Localization.AtPrime 𝔓C)]
      rfl
  haveI : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hφ'χ x).symm

  letI iPκ : Algebra (Localization.AtPrime 𝔓) p.ResidueField :=
    ((algebraMap (Localization.AtPrime p) p.ResidueField).comp φ).toAlgebra
  haveI : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime p) p.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI iPκ' : Algebra (Localization.AtPrime 𝔓) 𝔓C.ResidueField :=
    ((algebraMap (Localization.AtPrime 𝔓C) 𝔓C.ResidueField).comp χ).toAlgebra
  haveI : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) 𝔓C.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI iTκU : Algebra (Localization.AtPrime 𝔮C) q.ResidueField :=
    ((algebraMap (Localization.AtPrime q) q.ResidueField).comp φq).toAlgebra
  haveI : IsScalarTower (Localization.AtPrime 𝔮C) (Localization.AtPrime q) q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl

  haveI : Algebra.FormallyEtale B (Localization.AtPrime 𝔓) :=
    Algebra.FormallyEtale.of_isLocalization (M := 𝔓.primeCompl)
  haveI : Algebra.FormallySmooth R (Localization.AtPrime 𝔓) :=
    Algebra.FormallySmooth.comp R B (Localization.AtPrime 𝔓)
  have eΩP : Localization.AtPrime 𝔓 ⊗[B] Ω[B⁄R] ≃ₗ[Localization.AtPrime 𝔓]
      Ω[Localization.AtPrime 𝔓⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B (Localization.AtPrime 𝔓)
  haveI : Module.Free (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] := Module.Free.of_equiv eΩP
  haveI : Module.Finite (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] :=
    Module.Finite.equiv eΩP
  have hrankP : Module.finrank (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] =
      Module.finrank B Ω[B⁄R] := by
    rw [← eΩP.finrank_eq, Module.finrank_baseChange]

  have hzker : ∀ i, algebraMap B (Localization.AtPrime 𝔓) (z i) ∈ RingHom.ker χ := fun i => by
    rw [hχker]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  have hkerspan : RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C)) =
      Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime 𝔓) (z i))) := by
    change RingHom.ker χ = _
    rw [hχker, hJ₀, Ideal.map_span, ← Set.range_comp]
    rfl

  have hli' : LinearIndependent 𝔓C.ResidueField (fun i => (1 : 𝔓C.ResidueField)
      ⊗ₜ[Localization.AtPrime 𝔓] D R (Localization.AtPrime 𝔓)
        (algebraMap B (Localization.AtPrime 𝔓) (z i))) := by
    haveI : IsLocalHom φ' := Localization.isLocalHom_localRingHom 𝔓C p π.toRingHom rfl
    refine linearIndependent_one_tmul_of_map (IsLocalRing.ResidueField.map φ') ?_ _ hli
    refine RingHom.ext fun x => ?_
    change IsLocalRing.ResidueField.map φ' (IsLocalRing.residue _ (χ x)) =
      IsLocalRing.residue _ (φ x)
    rw [IsLocalRing.ResidueField.map_residue, ← hφ'χ]
    rfl
  have hinj' : Function.Injective (cotangentComplexBaseChange R (Localization.AtPrime 𝔓C)
      (Localization.AtPrime 𝔓) 𝔓C.ResidueField) := by
    refine injective_of_linearIndependent_of_span _
      (fun i => (1 : 𝔓C.ResidueField) ⊗ₜ[Localization.AtPrime 𝔓]
        (⟨algebraMap B (Localization.AtPrime 𝔓) (z i), hkerspan ▸ Ideal.subset_span ⟨i, rfl⟩⟩ :
          RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C))))
      (exists_sum_smul_one_tmul 𝔓C.ResidueField _ _ hkerspan) ?_
    convert hli' using 2 with i
    rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply]
  haveI hS'sm : Algebra.IsSmoothAt R 𝔓C :=
    (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField (R := R)
      (S := Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔓) hχsurj
        (IsNoetherian.noetherian _)).mpr hinj'

  haveI : Module.Finite (Localization.AtPrime 𝔓C) Ω[Localization.AtPrime 𝔓C⁄R] := inferInstance
  haveI : Module.Free (Localization.AtPrime 𝔓C) Ω[Localization.AtPrime 𝔓C⁄R] :=
    Module.free_of_flat_of_isLocalRing
  have hcountS' := finrank_tensor_kaehler_eq_finrank_range_add (R := R) hχsurj 𝔓C.ResidueField
  have hrange' : Module.finrank 𝔓C.ResidueField (LinearMap.range (cotangentComplexBaseChange R
      (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔓) 𝔓C.ResidueField)) = Fintype.card ι := by
    rw [LinearMap.finrank_range_of_inj hinj']
    apply le_antisymm
    ·
      have hspan : Submodule.span 𝔓C.ResidueField (Set.range (fun i => (1 : 𝔓C.ResidueField)
          ⊗ₜ[Localization.AtPrime 𝔓] (⟨algebraMap B (Localization.AtPrime 𝔓) (z i),
            hkerspan ▸ Ideal.subset_span ⟨i, rfl⟩⟩ :
          RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C))))) = ⊤ := by
        rw [eq_top_iff]
        rintro v -
        obtain ⟨c, rfl⟩ := exists_sum_smul_one_tmul 𝔓C.ResidueField _ _ hkerspan v
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [← finrank_top, ← hspan]
      exact finrank_range_le_card _
    ·
      haveI : Module.Finite (Localization.AtPrime 𝔓)
          (RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C))) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      refine LinearIndependent.fintype_card_le_finrank (b := fun i => (1 : 𝔓C.ResidueField)
          ⊗ₜ[Localization.AtPrime 𝔓] (⟨algebraMap B (Localization.AtPrime 𝔓) (z i),
            hkerspan ▸ Ideal.subset_span ⟨i, rfl⟩⟩ :
          RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C)))) ?_
      refine LinearIndependent.of_comp (cotangentComplexBaseChange R (Localization.AtPrime 𝔓C)
        (Localization.AtPrime 𝔓) 𝔓C.ResidueField) ?_
      convert hli' using 2 with i
      simp only [Function.comp_apply]
      rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply]
  have hrankS' : Module.finrank (Localization.AtPrime 𝔓C) Ω[Localization.AtPrime 𝔓C⁄R] =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R]) := by
    rw [← Module.finrank_baseChange (R := 𝔓C.ResidueField)]
    rw [hrange', Module.finrank_baseChange, hrankP, hcount] at hcountS'
    omega

  haveI : IsDomain (Localization.AtPrime 𝔓C) := isDomain_localization_of_isSmoothAt (R := R) 𝔓C

  haveI hTsm : Algebra.IsSmoothAt R 𝔮C := by
    have hmem : (⟨𝔓C, inferInstance⟩ : PrimeSpectrum (B ⧸ J₀)) ∈ Algebra.smoothLocus R (B ⧸ J₀) :=
      hS'sm
    have hspec : (⟨𝔮C, inferInstance⟩ : PrimeSpectrum (B ⧸ J₀)) ⤳ ⟨𝔓C, inferInstance⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp h𝔮𝔓
    exact hspec.mem_open Algebra.isOpen_smoothLocus hmem

  letI iS'T : Algebra (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime 𝔓C)
      (Localization.AtPrime 𝔮C) 𝔓C.primeCompl 𝔮C.primeCompl
      (fun x hx h => hx (h𝔮𝔓 h))
  haveI : IsScalarTower (B ⧸ J₀) (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _
  haveI : IsScalarTower R (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply R (B ⧸ J₀) (Localization.AtPrime 𝔮C),
        IsScalarTower.algebraMap_apply R (B ⧸ J₀) (Localization.AtPrime 𝔓C),
        ← IsScalarTower.algebraMap_apply (B ⧸ J₀)]
  haveI : IsLocalization (𝔮C.primeCompl.map (algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C)))
      (Localization.AtPrime 𝔮C) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ 𝔓C.primeCompl 𝔮C.primeCompl
      (fun x hx h => hx (h𝔮𝔓 h))
  haveI : Algebra.FormallyEtale (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    Algebra.FormallyEtale.of_isLocalization
      (M := 𝔮C.primeCompl.map (algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C)))
  have eΩT : Localization.AtPrime 𝔮C ⊗[Localization.AtPrime 𝔓C] Ω[Localization.AtPrime 𝔓C⁄R]
      ≃ₗ[Localization.AtPrime 𝔮C] Ω[Localization.AtPrime 𝔮C⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R _ _
  haveI : Module.Free (Localization.AtPrime 𝔮C) Ω[Localization.AtPrime 𝔮C⁄R] :=
    Module.Free.of_equiv eΩT
  haveI : Module.Finite (Localization.AtPrime 𝔮C) Ω[Localization.AtPrime 𝔮C⁄R] :=
    Module.Finite.equiv eΩT
  have hrankT : Module.finrank (Localization.AtPrime 𝔮C) Ω[Localization.AtPrime 𝔮C⁄R] =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R]) := by
    rw [← eΩT.finrank_eq, Module.finrank_baseChange, hrankS']

  have hinjU : Function.Injective (cotangentComplexBaseChange R (Localization.AtPrime q)
      (Localization.AtPrime 𝔮C) q.ResidueField) :=
    (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField (R := R)
      (S := Localization.AtPrime q) (Localization.AtPrime 𝔮C) hφqsurj
        (IsNoetherian.noetherian _)).mp ‹Algebra.IsSmoothAt R q›
  have hcountU := finrank_tensor_kaehler_eq_finrank_range_add (R := R) hφqsurj q.ResidueField
  rw [Module.finrank_baseChange, hrankT, finrank_residueField_tensor_kaehler_localization,
    LinearMap.finrank_range_of_inj hinjU] at hcountU
  have hkerU : RingHom.ker φq = ⊥ := by
    haveI : IsLocalHom φq := Localization.isLocalHom_localRingHom 𝔮C q π.toRingHom rfl
    letI : Algebra (IsLocalRing.ResidueField (Localization.AtPrime 𝔮C)) q.ResidueField :=
      (IsLocalRing.ResidueField.map φq).toAlgebra
    haveI : IsScalarTower (Localization.AtPrime 𝔮C)
        (IsLocalRing.ResidueField (Localization.AtPrime 𝔮C)) q.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun x => by
        change IsLocalRing.residue _ (φq x) = IsLocalRing.ResidueField.map φq (IsLocalRing.residue _ x)
        rw [IsLocalRing.ResidueField.map_residue]
    have h0 : Module.finrank q.ResidueField (q.ResidueField ⊗[Localization.AtPrime 𝔮C]
        (RingHom.ker (algebraMap (Localization.AtPrime 𝔮C) (Localization.AtPrime q)))) = 0 := by
      omega
    exact eq_bot_of_finrank_tensor_eq_zero _ (IsNoetherian.noetherian _) q.ResidueField h0

  have hkerS' : RingHom.ker φ' = ⊥ := by
    rw [hφ'ker, Ideal.map_eq_bot_iff_le_ker]
    intro c hc
    rw [RingHom.mem_ker]

    have hcT : algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔮C) c = 0 := by
      have hmem : algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔮C) c ∈ RingHom.ker φq := by
        rw [hφqker]; exact Ideal.mem_map_of_mem _ hc
      rwa [hkerU, Ideal.mem_bot] at hmem
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff 𝔮C.primeCompl _ c).mp hcT
    have hmul : algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C) t *
        algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C) c = 0 := by
      rw [← map_mul, htc, map_zero]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exfalso
      obtain ⟨⟨s, hs⟩, hst⟩ := (IsLocalization.map_eq_zero_iff 𝔓C.primeCompl _ t).mp h0
      have : s * t ∈ 𝔮C := by rw [hst]; exact 𝔮C.zero_mem
      rcases (inferInstance : 𝔮C.IsPrime).mem_or_mem this with h1 | h1
      · exact hs (h𝔮𝔓 h1)
      · exact ht h1
    · exact h0

  have hφ'inj : Function.Injective φ' := (RingHom.injective_iff_ker_eq_bot φ').mpr hkerS'
  let φ'ₐ : Localization.AtPrime 𝔓C →ₐ[R] Localization.AtPrime p :=
    { φ' with commutes' := fun r => localRingHom_algebraMap π p 𝔓C rfl r }
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective φ'ₐ ⟨hφ'inj, hφ'surj⟩)

end Main

end JacobianCriterionRank

open JacobianCriterionRank

set_option backward.isDefEq.respectTransparency false in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (p q : Ideal A) [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) [Algebra.IsSmoothAt R q]
    (h : Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄R]) =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R])) :
    Algebra.IsSmoothAt R p := by
  classical

  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R A›

  set 𝔓 : Ideal (MvPolynomial (Fin n) R) := Ideal.comap g.toRingHom p with h𝔓
  set φ : Localization.AtPrime 𝔓 →+* Localization.AtPrime p :=
    Localization.localRingHom 𝔓 p g.toRingHom rfl with hφ
  have hφsurj : Function.Surjective φ := localRingHom_surjective g.toRingHom hg p 𝔓 rfl
  letI iPS : Algebra (Localization.AtPrime 𝔓) (Localization.AtPrime p) := φ.toAlgebra
  haveI : IsScalarTower R (Localization.AtPrime 𝔓) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap g p 𝔓 rfl r).symm
  letI iPκ : Algebra (Localization.AtPrime 𝔓) p.ResidueField :=
    ((algebraMap (Localization.AtPrime p) p.ResidueField).comp
      (Localization.localRingHom (Ideal.comap g.toRingHom p) p g.toRingHom rfl)).toAlgebra
  haveI : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime p) p.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl

  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) :=
    Algebra.FormallyEtale.of_isLocalization (M := 𝔓.primeCompl)
  have eΩP : Localization.AtPrime 𝔓 ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R]
      ≃ₗ[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial (Fin n) R) _
  haveI : Module.Free (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] := Module.Free.of_equiv eΩP
  haveI : Module.Finite (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] :=
    Module.Finite.equiv eΩP
  have hrankP : Module.finrank (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] =
      Module.finrank (MvPolynomial (Fin n) R) Ω[MvPolynomial (Fin n) R⁄R] := by
    rw [← eΩP.finrank_eq, Module.finrank_baseChange]

  have hcount := finrank_tensor_kaehler_eq_finrank_range_add (R := R) hφsurj p.ResidueField
  rw [Module.finrank_baseChange, hrankP, finrank_residueField_tensor_kaehler_localization, h]
    at hcount

  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker g.toRingHom) : (RingHom.ker g.toRingHom).FG)
  have hkerφ : RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime p)) =
      Ideal.span (Set.range (fun j : s =>
        algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (j : MvPolynomial (Fin n) R))) := by
    change RingHom.ker φ = _
    rw [hφ, ker_localRingHom g.toRingHom hg p 𝔓 rfl, ← hs, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists, exists_prop]

  set u : s → p.ResidueField ⊗[Localization.AtPrime 𝔓]
      RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime p)) :=
    fun j => (1 : p.ResidueField) ⊗ₜ[Localization.AtPrime 𝔓]
      (⟨algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (j : MvPolynomial (Fin n) R),
        hkerφ ▸ Ideal.subset_span ⟨j, rfl⟩⟩ :
        RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime p))) with hu
  set v : s → p.ResidueField ⊗[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R] :=
    fun j => cotangentComplexBaseChange R (Localization.AtPrime p) (Localization.AtPrime 𝔓)
      p.ResidueField (u j) with hv
  have hW : LinearMap.range (cotangentComplexBaseChange R (Localization.AtPrime p)
      (Localization.AtPrime 𝔓) p.ResidueField) = Submodule.span p.ResidueField (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := exists_sum_smul_one_tmul p.ResidueField _ _ hkerφ x
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨u j, rfl⟩

  obtain ⟨ι, a, hainj, hspan, hli⟩ := exists_linearIndependent' (K := p.ResidueField) v
  haveI : Finite ι := Finite.of_injective a hainj
  letI : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = Module.finrank p.ResidueField (LinearMap.range
      (cotangentComplexBaseChange R (Localization.AtPrime p) (Localization.AtPrime 𝔓)
        p.ResidueField)) := by
    rw [← finrank_span_eq_card hli, hspan, hW]

  set z : ι → MvPolynomial (Fin n) R := fun i => (a i : MvPolynomial (Fin n) R) with hzdef
  have hz : ∀ i, g (z i) = 0 := fun i => by
    have : (a i : MvPolynomial (Fin n) R) ∈ RingHom.ker g.toRingHom := by
      rw [← hs]; exact Ideal.subset_span (a i).2
    exact this
  have hli' : LinearIndependent p.ResidueField (fun i => (1 : p.ResidueField)
      ⊗ₜ[Localization.AtPrime 𝔓] D R (Localization.AtPrime 𝔓)
        (algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (z i))) := by
    convert hli using 2 with i
    simp only [Function.comp_apply, hv, hu, hzdef]
    rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply]
  refine isSmoothAt_of_relations g hg p q hqp z hz hli' ?_
  rw [hcard]
  exact hcount
end S_Algebra_isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct

universe u

theorem Algebra.isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (p q : Ideal A) [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) [Algebra.IsSmoothAt R q]
    (h : Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄R]) =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R])) :
    Algebra.IsSmoothAt R p := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq.solution
end
section
namespace FermatProofs.SmoothnessDefectZero

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct NeronModelInfra

universe u

namespace SmoothnessDefectVanishing

section SmoothLocus

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

theorem stalkMap_toStalk (x : X) (r : R) :
    (f.stalkMap x).hom ((StructureSheaf.toStalk R (f x)).hom r) = stalkAlgebraMap f x r := by
  rw [stalkAlgebraMap_apply]
  have h := Scheme.Hom.germ_stalkMap f ⊤ x trivial
  have h2 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) h
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

theorem mem_smoothLocus_iff [LocallyOfFinitePresentation f] (x : X) :
    x ∈ f.smoothLocus ↔
      @Algebra.FormallySmooth R (X.presheaf.stalk x) _ _ (stalkAlgebra f x) := by
  rw [Scheme.Hom.mem_smoothLocus]
  letI : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  letI iRL : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) :=
    StructureSheaf.stalkAlgebra R (f x)
  haveI : IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) (f x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R (f x)
  letI : Algebra ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  haveI : IsScalarTower R ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun r => (stalkMap_toStalk f x r).symm
  haveI : Algebra.FormallyEtale R ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) :=
    Algebra.FormallyEtale.of_isLocalization (M := (f x).asIdeal.primeCompl)
  change Algebra.FormallySmooth ((Spec (CommRingCat.of R)).presheaf.stalk (f x))
    (X.presheaf.stalk x) ↔ _
  exact (Algebra.FormallySmooth.iff_restrictScalars (R := R)
    (A := (Spec (CommRingCat.of R)).presheaf.stalk (f x)) (B := X.presheaf.stalk x)).symm

noncomputable abbrev sectionsAlgebra (V : X.Opens) : Algebra R Γ(X, V) :=
  ((f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra

theorem sectionsAlgebra_isScalarTower (V : X.Opens) (x : X) (hxV : x ∈ V) :
    letI := sectionsAlgebra f V
    letI := stalkAlgebra f x
    letI := X.presheaf.algebra_section_stalk (⟨x, hxV⟩ : V)
    IsScalarTower R Γ(X, V) (X.presheaf.stalk x) := by
  letI := sectionsAlgebra f V
  letI := stalkAlgebra f x
  letI := X.presheaf.algebra_section_stalk (⟨x, hxV⟩ : V)
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  change stalkAlgebraMap f x r = (X.presheaf.germ V x hxV).hom
    ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
  rw [stalkAlgebraMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  change _ = (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.germ V x hxV).hom _
  rw [TopCat.Presheaf.germ_res]
  rfl

theorem finiteType_sectionsAlgebra [LocallyOfFiniteType f] (V : X.Opens) (hV : IsAffineOpen V) :
    letI := sectionsAlgebra f V
    Algebra.FiniteType R Γ(X, V) := by
  have h1 : (f.appLE ⊤ V le_top).hom.FiniteType :=
    f.finiteType_appLE (isAffineOpen_top _) hV le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.surjective
  exact h1.comp h2

end SmoothLocus

section Chart

variable {X : Scheme.{u}} {R' : Type u} [CommRing R'] [IsLocalRing R']
  (a : Spec (CommRingCat.of R') ⟶ X) {V : X.Opens} (hV : IsAffineOpen V)
  (hxV : a (IsLocalRing.closedPoint R') ∈ V)

noncomputable def pointHom : Γ(X, V) →+* R' :=
  (Scheme.stalkClosedPointTo a).hom.comp (X.presheaf.germ V _ hxV).hom

theorem eq_specMap_pointHom_comp_fromSpec :
    a = Spec.map (CommRingCat.ofHom (pointHom a hxV)) ≫ hV.fromSpec := by
  rw [pointHom, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
    CommRingCat.ofHom_hom]
  change a = Spec.map (Scheme.stalkClosedPointTo a) ≫ hV.fromSpecStalk hxV
  rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

theorem primeIdealOf_apply (P : PrimeSpectrum R') (hP : a P ∈ V) :
    hV.primeIdealOf ⟨a P, hP⟩ = PrimeSpectrum.comap (pointHom a hxV) P := by
  apply hV.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]
  change a P = (Spec.map (CommRingCat.ofHom (pointHom a hxV)) ≫ hV.fromSpec) P
  rw [← eq_specMap_pointHom_comp_fromSpec]

end Chart

section Ranks

theorem finrank_tensor_eq_finrank_residueField_tensor
    {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]
    (p : Ideal A) [p.IsPrime] (F : Type*) [Field F] [Algebra A F]
    (hker : RingHom.ker (algebraMap A F) = p) :
    Module.finrank F (F ⊗[A] M) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[A] M) := by
  have hinj : Function.Injective (Ideal.Quotient.lift p (algebraMap A F)
      (fun a ha => by rw [← RingHom.mem_ker, hker]; exact ha)) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.lift_mk] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ ha)
  let g : p.ResidueField →+* F := IsFractionRing.lift (K := p.ResidueField) hinj
  letI : Algebra p.ResidueField F := g.toAlgebra
  haveI : IsScalarTower A p.ResidueField F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A F a = g (algebraMap A p.ResidueField a)
    rw [← Ideal.algebraMap_quotient_residueField_mk (I := p)]
    change _ = IsFractionRing.lift hinj _
    rw [IsFractionRing.lift_algebraMap, Ideal.Quotient.lift_mk]
  have e : F ⊗[A] M ≃ₗ[F] F ⊗[p.ResidueField] (p.ResidueField ⊗[A] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A p.ResidueField F F M).symm
  rw [e.finrank_eq, Module.finrank_baseChange]

theorem finrank_tensor_kaehler_eq_of_free
    {R A B R' : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing R'] [Nontrivial R']
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
    [Algebra B R'] [Algebra A R'] [IsScalarTower A B R']
    [Module.Free R' (R' ⊗[B] Ω[B⁄R])]
    (F : Type u) [Field F] [Algebra R' F] [Algebra B F] [Algebra A F]
    [IsScalarTower B R' F] [IsScalarTower A B F] :
    Module.finrank F (F ⊗[A] Ω[A⁄R]) = Module.finrank R' (R' ⊗[B] Ω[B⁄R]) := by
  have eΩ : B ⊗[A] Ω[A⁄R] ≃ₗ[B] Ω[B⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  have e1 : F ⊗[R'] (R' ⊗[B] Ω[B⁄R]) ≃ₗ[F] F ⊗[B] Ω[B⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange B R' F F Ω[B⁄R]
  have e2 : F ⊗[B] Ω[B⁄R] ≃ₗ[F] F ⊗[B] (B ⊗[A] Ω[A⁄R]) := eΩ.symm.baseChange B F _ _
  have e3 : F ⊗[B] (B ⊗[A] Ω[A⁄R]) ≃ₗ[F] F ⊗[A] Ω[A⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A B F F Ω[A⁄R]
  rw [← (e1 ≪≫ₗ e2 ≪≫ₗ e3).finrank_eq, Module.finrank_baseChange]

end Ranks

end SmoothnessDefectVanishing

open SmoothnessDefectVanishing

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (a : Spec (CommRingCat.of R') ⟶ X)
    (hgen : a (⊥ : PrimeSpectrum R') ∈ f.smoothLocus) :
    smoothnessDefect f a = 0 ↔ a (IsLocalRing.closedPoint R') ∈ f.smoothLocus := by

  set x : X := a (IsLocalRing.closedPoint R') with hx
  letI iRS : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  letI iSR' : Algebra (X.presheaf.stalk x) R' := pointAlgebra a
  rw [smoothnessDefect_def, Module.length_eq_zero_iff, mem_smoothLocus_iff]
  change Subsingleton (Submodule.torsion R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R])) ↔
    Algebra.FormallySmooth R (X.presheaf.stalk x)
  constructor
  swap
  ·
    intro hsm
    haveI : Module.Flat R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := inferInstance
    haveI : Module.IsTorsionFree R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) :=
      inferInstance
    rw [(Submodule.isTorsionFree_iff_torsion_eq_bot).mp this]
    infer_instance
  · intro hδ

    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    set y : X := a (⊥ : PrimeSpectrum R') with hy
    have hyx : y ⤳ x :=
      ((PrimeSpectrum.le_iff_specializes ⊥ (IsLocalRing.closedPoint R')).mp bot_le).map a.continuous
    have hyV : y ∈ V := hyx.mem_open V.2 hxV

    letI iRA : Algebra R Γ(X, V) := sectionsAlgebra f V
    letI iAS : Algebra Γ(X, V) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk (⟨x, hxV⟩ : V)
    haveI : IsScalarTower R Γ(X, V) (X.presheaf.stalk x) := sectionsAlgebra_isScalarTower f V x hxV
    haveI : Algebra.FiniteType R Γ(X, V) := finiteType_sectionsAlgebra f V hV
    letI iAR' : Algebra Γ(X, V) R' :=
      ((algebraMap (X.presheaf.stalk x) R').comp (algebraMap Γ(X, V) (X.presheaf.stalk x))).toAlgebra
    haveI : IsScalarTower Γ(X, V) (X.presheaf.stalk x) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hψ : algebraMap Γ(X, V) R' = pointHom a hxV := rfl

    set p : Ideal Γ(X, V) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal with hp
    set q : Ideal Γ(X, V) := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal with hq
    have hp' : p = Ideal.comap (algebraMap Γ(X, V) R') (IsLocalRing.maximalIdeal R') := by
      change (hV.primeIdealOf ⟨a (IsLocalRing.closedPoint R'), hxV⟩).asIdeal = _
      rw [primeIdealOf_apply a hV hxV (IsLocalRing.closedPoint R') hxV]; rfl
    have hq' : q = RingHom.ker (algebraMap Γ(X, V) R') := by
      change (hV.primeIdealOf ⟨a (⊥ : PrimeSpectrum R'), hyV⟩).asIdeal = _
      rw [primeIdealOf_apply a hV hxV (⊥ : PrimeSpectrum R') hyV]; rfl
    have hqp : q ≤ p := by
      rw [hp', hq']
      exact fun b hb => by
        rw [RingHom.mem_ker] at hb
        simp [Ideal.mem_comap, hb]
    haveI : IsLocalization.AtPrime (X.presheaf.stalk x) p := hV.isLocalization_stalk ⟨x, hxV⟩
    haveI : Algebra.FormallyEtale Γ(X, V) (X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (M := p.primeCompl)

    haveI : Algebra.IsSmoothAt R q := by
      letI iRSy : Algebra R (X.presheaf.stalk y) := stalkAlgebra f y
      letI iASy : Algebra Γ(X, V) (X.presheaf.stalk y) :=
        X.presheaf.algebra_section_stalk (⟨y, hyV⟩ : V)
      haveI : IsScalarTower R Γ(X, V) (X.presheaf.stalk y) := sectionsAlgebra_isScalarTower f V y hyV
      haveI : IsLocalization.AtPrime (X.presheaf.stalk y) q := hV.isLocalization_stalk ⟨y, hyV⟩
      have hsm : Algebra.FormallySmooth R (X.presheaf.stalk y) := (mem_smoothLocus_iff f y).mp hgen
      exact Algebra.FormallySmooth.of_equiv
        ((IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk y)
          (Localization.AtPrime q)).restrictScalars R)

    haveI : Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄R] :=
      Module.Finite.equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(X, V) _)
    haveI : Module.IsTorsionFree R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
      exact hδ
    haveI : Module.Free R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) :=
      Module.free_of_finite_type_torsion_free'
    have hrank : ∀ (F : Type u) [Field F] [Algebra R' F],
        Module.finrank F (letI := ((algebraMap R' F).comp (algebraMap Γ(X, V) R')).toAlgebra
          F ⊗[Γ(X, V)] Ω[Γ(X, V)⁄R]) =
        Module.finrank R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      intro F _ _
      letI : Algebra (X.presheaf.stalk x) F :=
        ((algebraMap R' F).comp (algebraMap (X.presheaf.stalk x) R')).toAlgebra
      letI : Algebra Γ(X, V) F := ((algebraMap R' F).comp (algebraMap Γ(X, V) R')).toAlgebra
      haveI : IsScalarTower (X.presheaf.stalk x) R' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : IsScalarTower Γ(X, V) (X.presheaf.stalk x) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact finrank_tensor_kaehler_eq_of_free F
    have h₁ : Module.finrank p.ResidueField (p.ResidueField ⊗[Γ(X, V)] Ω[Γ(X, V)⁄R]) =
        Module.finrank R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      letI : Algebra Γ(X, V) (IsLocalRing.ResidueField R') :=
        ((algebraMap R' (IsLocalRing.ResidueField R')).comp (algebraMap Γ(X, V) R')).toAlgebra
      have hker : RingHom.ker (algebraMap Γ(X, V) (IsLocalRing.ResidueField R')) = p := by
        have hres : RingHom.ker (algebraMap R' (IsLocalRing.ResidueField R')) =
            IsLocalRing.maximalIdeal R' := IsLocalRing.ker_residue (R := R')
        rw [RingHom.algebraMap_toAlgebra, hp', ← RingHom.comap_ker, hres]
      rw [← finrank_tensor_eq_finrank_residueField_tensor Ω[Γ(X, V)⁄R] p
        (IsLocalRing.ResidueField R') hker]
      exact hrank (IsLocalRing.ResidueField R')
    have h₂ : Module.finrank q.ResidueField (q.ResidueField ⊗[Γ(X, V)] Ω[Γ(X, V)⁄R]) =
        Module.finrank R' (R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R]) := by
      letI : Algebra Γ(X, V) (FractionRing R') :=
        ((algebraMap R' (FractionRing R')).comp (algebraMap Γ(X, V) R')).toAlgebra
      have hker : RingHom.ker (algebraMap Γ(X, V) (FractionRing R')) = q := by
        rw [RingHom.algebraMap_toAlgebra, hq', ← RingHom.comap_ker,
          (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R' (FractionRing R')),
          ← RingHom.ker_eq_comap_bot]
      rw [← finrank_tensor_eq_finrank_residueField_tensor Ω[Γ(X, V)⁄R] q (FractionRing R') hker]
      exact hrank (FractionRing R')

    haveI : Algebra.IsSmoothAt R p :=
      Algebra.isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq p q hqp (h₁.trans h₂.symm)
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (X.presheaf.stalk x)).restrictScalars R)
end SmoothnessDefectZero
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (a : Spec (CommRingCat.of R') ⟶ X)
    (hgen : a (⊥ : PrimeSpectrum R') ∈ f.smoothLocus) :
    smoothnessDefect f a = 0 ↔ a (IsLocalRing.closedPoint R') ∈ f.smoothLocus := by p2m_exact_reverting @_root_.FermatProofs.SmoothnessDefectZero.solution
end
