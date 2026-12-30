import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped TensorProduct Classical
namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)

variable {p : ℕ} [Fact p.Prime] {B H : Type} [CommRing B] [Algebra (Z2 p) B] [CommGroup H] [Finite H]

theorem finite_chars : Finite (H →* ℂ_[p]ˣ) := by
  have : NeZero (Monoid.exponent H : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H ℂ_[p]
  exact Finite.of_equiv _ e.toEquiv.symm

def chiHom (ξ : H →* ℂ_[p]ˣ) : H →* B ⊗[Z2 p] ℂ_[p] :=
  (Algebra.TensorProduct.includeRight : ℂ_[p] →ₐ[Z2 p] B ⊗[Z2 p] ℂ_[p]).toMonoidHom.comp ((Units.coeHom ℂ_[p]).comp ξ)

def chiMap (ξ : H →* ℂ_[p]ˣ) : MonoidAlgebra B H →ₐ[B] B ⊗[Z2 p] ℂ_[p] :=
  MonoidAlgebra.lift B (B ⊗[Z2 p] ℂ_[p]) H (chiHom ξ)

theorem chiMap_single (ξ : H →* ℂ_[p]ˣ) (c : H) (b : B) :
    chiMap ξ (MonoidAlgebra.single c b) = b ⊗ₜ[Z2 p] ((ξ c : ℂ_[p]ˣ) : ℂ_[p]) := by
  rw [chiMap, MonoidAlgebra.lift_single]
  simp [chiHom, TensorProduct.smul_tmul']

theorem chiMap_apply [Fintype H] (ξ : H →* ℂ_[p]ˣ) (u : MonoidAlgebra B H) :
    chiMap ξ u = ∑ c, u.coeff c ⊗ₜ[Z2 p] ((ξ c : ℂ_[p]ˣ) : ℂ_[p]) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single u]
  rw [Finsupp.sum_fintype _ _ (by simp), map_sum]
  exact Finset.sum_congr rfl fun c _ => chiMap_single ξ c _

theorem sum_chars [Fintype (H →* ℂ_[p]ˣ)] (h : H) :
    ∑ ξ : H →* ℂ_[p]ˣ, ((ξ h : ℂ_[p]ˣ) : ℂ_[p]) = if h = 1 then (Fintype.card (H →* ℂ_[p]ˣ) : ℂ_[p]) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · have : NeZero (Monoid.exponent H : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
    obtain ⟨ξ₀, hξ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H ℂ_[p] h1
    have e : ∑ ξ : H →* ℂ_[p]ˣ, ((ξ h : ℂ_[p]ˣ) : ℂ_[p]) = ((ξ₀ h : ℂ_[p]ˣ) : ℂ_[p]) * ∑ ξ : H →* ℂ_[p]ˣ, ((ξ h : ℂ_[p]ˣ) : ℂ_[p]) := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft ξ₀) _ _ fun ξ => by simp).symm
    have hne : ((ξ₀ h : ℂ_[p]ˣ) : ℂ_[p]) ≠ 1 := fun e => hξ₀ (Units.ext e)
    have := sub_eq_zero.2 e
    rw [← one_sub_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)

theorem tmul_one_injective [Module.Flat (Z2 p) B] : Function.Injective fun b : B => b ⊗ₜ[Z2 p] (1 : ℂ_[p]) := by
  have hi : Function.Injective (Algebra.linearMap (Z2 p) ℂ_[p]) :=
    (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := B) _ hi
  have h3 : (fun b : B => b ⊗ₜ[Z2 p] (1 : ℂ_[p])) = (LinearMap.lTensor B (Algebra.linearMap (Z2 p) ℂ_[p])) ∘ (TensorProduct.rid (Z2 p) B).symm := by
    funext b; simp
  rw [h3]; exact h2.comp (LinearEquiv.injective _)

theorem chi_sep [Module.Flat (Z2 p) B] (u : MonoidAlgebra B H) (h : ∀ ξ : H →* ℂ_[p]ˣ, chiMap ξ u = 0) : u = 0 := by
  classical
  haveI := Fintype.ofFinite H
  have := finite_chars (p := p) (H := H)
  haveI := Fintype.ofFinite (H →* ℂ_[p]ˣ)
  set N := (Fintype.card (H →* ℂ_[p]ˣ) : ℂ_[p])
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun d => ?_)
  have key : ∑ ξ : H →* ℂ_[p]ˣ, (1 ⊗ₜ[Z2 p] (((ξ d)⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * chiMap ξ u = u.coeff d ⊗ₜ[Z2 p] N := by
    simp_rw [chiMap_apply, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Finset.sum_comm]
    simp_rw [← TensorProduct.tmul_sum]
    have : ∀ c, ∑ ξ : H →* ℂ_[p]ˣ, (((ξ d)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * ((ξ c : ℂ_[p]ˣ) : ℂ_[p]) = if c = d then N else 0 := by
      intro c
      have e := sum_chars (p := p) (d⁻¹ * c)
      simp only [map_mul, map_inv, Units.val_mul] at e
      rw [e]; simp only [inv_mul_eq_one, eq_comm (a := d)]; rfl
    simp_rw [this]
    rw [Finset.sum_eq_single d (fun c _ hc => by rw [if_neg hc, TensorProduct.tmul_zero]) (by simp), if_pos rfl]
  simp only [h, mul_zero, Finset.sum_const_zero] at key
  have : u.coeff d ⊗ₜ[Z2 p] (1 : ℂ_[p]) = 0 := by
    have e2 : u.coeff d ⊗ₜ[Z2 p] (1 : ℂ_[p]) = (1 ⊗ₜ[Z2 p] N⁻¹) * (u.coeff d ⊗ₜ[Z2 p] N) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hN]
    rw [e2, ← key, mul_zero]
  exact tmul_one_injective (p := p) (this.trans (TensorProduct.zero_tmul _ _).symm)

end ArtinAllFieldsProofs.GroupRingCharacterSeparation

namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
variable {p : ℕ} [Fact p.Prime] {B H : Type} [CommRing B] [Algebra (Z2 p) B] [CommGroup H] [Finite H]

theorem p_mem_maximal [ArtinSoluble.PComplete p B] (𝔪 : Ideal (MonoidAlgebra B H)) [h𝔪 : 𝔪.IsMaximal] : (p : MonoidAlgebra B H) ∈ 𝔪 := by
  have : IsAdicComplete (Ideal.span {(p : B)}) B := (‹ArtinSoluble.PComplete p B›).out
  have hj := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : B)}) (Ideal.mem_span_singleton_self (p : B))
  have : Module.Finite B (MonoidAlgebra B H) := inferInstance
  have : Algebra.IsIntegral B (MonoidAlgebra B H) := Algebra.IsIntegral.of_finite B _
  have hc := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := B) 𝔪
  have hle : (⊥ : Ideal B).jacobson ≤ Ideal.comap (algebraMap B (MonoidAlgebra B H)) 𝔪 :=
    sInf_le (show Ideal.comap (algebraMap B (MonoidAlgebra B H)) 𝔪 ∈ {J : Ideal B | ⊥ ≤ J ∧ J.IsMaximal} from ⟨bot_le, hc⟩)
  have : (p : B) ∈ Ideal.comap (algebraMap B (MonoidAlgebra B H)) 𝔪 := hle hj
  simpa using this

omit [Finite H] in
theorem root_inj {k : Type} [Field k] [CharP k p] (τ : Z2 p →+* k) {n : ℕ} (hn : ¬ p ∣ n) {u v : Z2 p}
    (hu : u ^ n = 1) (hv : v ^ n = 1) (h : τ u = τ v) : u = v := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set ω := u * v ^ (n - 1) with hω
  have hωn : ω ^ n = 1 := by rw [hω, mul_pow, hu, one_mul, ← pow_mul, mul_comm, pow_mul, hv, one_pow]
  have hvn : v ^ (n - 1) * v = 1 := by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0), hv]
  have hτω : τ ω = 1 := by
    rw [hω, map_mul, h, map_pow, ← map_pow, ← map_mul, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0), hv, map_one]
  have hω1 : ω = 1 := by
    by_contra hne
    have hg : (∑ i ∈ Finset.range n, ω ^ i) * (ω - 1) = 0 := by rw [geom_sum_mul, hωn, sub_self]
    have hs : ∑ i ∈ Finset.range n, ω ^ i = 0 := (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hne)
    have := congrArg τ hs
    simp only [map_sum, map_pow, hτω, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at this
    exact hn ((CharP.cast_eq_zero_iff k p n).1 this)
  calc u = ω * v := by rw [hω, mul_assoc, hvn, mul_one]
    _ = v := by rw [hω1, one_mul]

end ArtinAllFieldsProofs.GroupRingCharacterSeparation

namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
variable {p : ℕ} [Fact p.Prime] {B Z : Type} [CommRing B] [Algebra (Z2 p) B] [CommGroup Z] [TopologicalSpace Z]
  [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z]

theorem not_dvd_sq_sub_one : ¬ p ∣ p ^ 2 - 1 := by
  have hpp : (p).Prime := Fact.out
  intro h
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hpp.pos
  have := Nat.dvd_sub (dvd_pow_self p two_ne_zero) h
  rw [Nat.sub_sub_self h1] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.1 this)

theorem exists_lift₂ [ArtinAllFields.EF.Op.IsCentre p Z] (Z' : OpenSubgroup Z) {k : Type} [Field k]
    (σ : MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z)) →+* k) (hp : σ (p : MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z))) = 0) :
    ∃ ψ : Z ⧸ (Z' : Subgroup Z) →* (Z2 p)ˣ, ψ ^ (p ^ 2 - 1) = 1 ∧
      ∀ c, σ (algebraMap B _ (algebraMap (Z2 p) B (ψ c : Z2 p))) = σ (MonoidAlgebra.single c 1) := by
  classical
  have hpp : (p).Prime := Fact.out
  have hpk : (p : k) = 0 := by simpa using hp
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hpp).2 hpk
  set τ : Z2 p →+* k := σ.comp ((algebraMap B (MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z)))).comp (algebraMap (Z2 p) B)) with hτ
  let ρ : Z ⧸ (Z' : Subgroup Z) →* k :=
    { toFun := fun c => σ (MonoidAlgebra.single c 1)
      map_one' := by simp only [← MonoidAlgebra.one_def, map_one]
      map_mul' := fun c d => by simp only [← map_mul, MonoidAlgebra.single_mul_single, one_mul] }
  let χk : Z →* k := ρ.comp (QuotientGroup.mk' (Z' : Subgroup Z))
  have hlc : IsLocallyConstant χk := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    refine ⟨(fun w => z⁻¹ * w) ⁻¹' (Z' : Set Z), Z'.isOpen.preimage (continuous_const.mul continuous_id), by simp, ?_⟩
    intro w hw
    simp only [χk, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    congr 1
    rw [QuotientGroup.eq]
    have hw' := (Z' : Subgroup Z).inv_mem hw
    simpa [mul_inv_rev] using hw'
  obtain ⟨θ, -, hθpow, hθ⟩ := ArtinAllFields.EF.Op.LocalMeasure.exists_tame τ hlc
  have hθpow' : ∀ z, ((θ z : (Z2 p)ˣ) : Z2 p) ^ (p ^ 2 - 1) = 1 := fun z => by
    have := congrArg (fun φ => ((φ z : (Z2 p)ˣ) : Z2 p)) hθpow
    simpa using this
  have hker : (Z' : Subgroup Z) ≤ θ.ker := fun z hz => by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    refine root_inj τ not_dvd_sq_sub_one (hθpow' z) (one_pow _) ?_
    rw [hθ z, Units.val_one, map_one]
    simp only [χk, ρ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz,
      map_one]
  refine ⟨QuotientGroup.lift _ θ hker, ?_, ?_⟩
  · refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun z => ?_)
    have := congrArg (fun φ => φ z) hθpow
    simpa using this
  · intro c
    induction c using QuotientGroup.induction_on with
    | H z =>
      rw [QuotientGroup.lift_mk]
      have := hθ z
      simpa [τ, χk, ρ] using this

end ArtinAllFieldsProofs.GroupRingCharacterSeparation
