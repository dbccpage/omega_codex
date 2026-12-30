import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.InvariantDivisors

noncomputable section

namespace PadicSections
namespace G
namespace TwistBijection

open B V Function FiniteOrbitPeriodicity ResidueTwist TwistRelation

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

attribute [local instance] Classical.propDecidable

def psiOf (N : ℤ) (D0 : HDiv kb F) : kb → F :=
  if h : D0 ∈ InvariantEffectiveDivisors X N ∧ 2 * (X.g : ℤ) - 2 < HDiv.deg D0 - X.T.card then
    Classical.choose (OrbitInterpolation.psi_exists X D0 h.1.2.1 h.1.2.2.1 h.2)
  else fun _ => 0

theorem psiOf_spec {N : ℤ} (hN : 2 * (X.g : ℤ) - 2 + X.T.card < N) {D0 : HDiv kb F}
    (hD0 : D0 ∈ InvariantEffectiveDivisors X N) : PsiProp X D0 (psiOf X N D0) := by
  have h : D0 ∈ InvariantEffectiveDivisors X N ∧ 2 * (X.g : ℤ) - 2 < HDiv.deg D0 - X.T.card :=
    ⟨hD0, by rw [hD0.2.2.2]; omega⟩
  unfold psiOf; rw [dif_pos h]
  exact Classical.choose_spec (OrbitInterpolation.psi_exists X D0 h.1.2.1 h.1.2.2.1 h.2)

def la : kb := Classical.choose (FiniteFieldGeneratorNonzeroTrace.exists_generator_norm_exact_order X.Q X.hQ2 X.hQ0 X.d X.d_pos)

theorem la_ne_zero_fixed_and_norm_order : la X ≠ 0 ∧ la X ^ (X.Q ^ X.d) = la X ∧
    ∀ e : ℤ, (la X ^ ((X.Q ^ X.d - 1) / (X.Q - 1))) ^ e = 1 → ((X.Q - 1 : ℕ) : ℤ) ∣ e :=
  Classical.choose_spec (FiniteFieldGeneratorNonzeroTrace.exists_generator_norm_exact_order X.Q X.hQ2 X.hQ0 X.d X.d_pos)

theorem la_inv_pow_Q_pow_d_eq : (la X)⁻¹ ^ (X.Q ^ X.d) = (la X)⁻¹ := by rw [inv_pow, (la_ne_zero_fixed_and_norm_order X).2.1]

def fE (N : ℤ) (Δ : HDiv kb F) : F :=
  if h : Δ ∈ InvariantEffectiveDivisors X N then Classical.choose (invariantDivisorRep_rel X h) else 1

theorem fE_ne_zero_fixed_isDivOf {N : ℤ} {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) :
    fE X N Δ ≠ 0 ∧ X.s.σ (fE X N Δ) = fE X N Δ ∧ IsDivOf kb F (fE X N Δ) (Δ - invariantDivisorRep X N Δ) := by
  unfold fE; rw [dif_pos h]; exact Classical.choose_spec (invariantDivisorRep_rel X h)

theorem good_repE_fE {N : ℤ} {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) : Good X (invariantDivisorRep X N Δ) (fE X N Δ) :=
  rel_good X (invariantDivisorRep_mem X h) h (fE_ne_zero_fixed_isDivOf X h).1 (fE_ne_zero_fixed_isDivOf X h).2.1 (fE_ne_zero_fixed_isDivOf X h).2.2

def tau (N : ℤ) (Δ : HDiv kb F) : HDiv kb F :=
  invariantDivisorRep X N Δ + divOf (kb := kb) (OrbitValueTwist X (psiOf X N (invariantDivisorRep X N Δ)) (la X) (fE X N Δ))

theorem const_mul_div {c : kb} (hc : c ≠ 0) {f : F} {D : HDiv kb F} (hD : IsDivOf kb F f D) :
    IsDivOf kb F (algebraMap kb F c * f) D := by
  have h0 : IsDivOf kb F (algebraMap kb F c) 0 := fun V t _ => by rw [place_valuation_nonzero_const V hc]; simp
  simpa using isDivOf_mul_add₄ h0 hD

variable {X}
variable {N : ℤ} (hN : 2 * (X.g : ℤ) - 2 + X.T.card < N)
include hN

theorem good_repE_Amap_fE {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) :
    Good X (invariantDivisorRep X N Δ) (OrbitValueTwist X (psiOf X N (invariantDivisorRep X N Δ)) (la X) (fE X N Δ)) :=
  A_good (psiOf_spec X hN (invariantDivisorRep_mem X h)) (good_repE_fE X h) (la_ne_zero_fixed_and_norm_order X).1 (la_ne_zero_fixed_and_norm_order X).2.1

theorem tau_mem {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) : tau X N Δ ∈ InvariantEffectiveDivisors X N :=
  good_add_mem X (invariantDivisorRep_mem X h) (good_repE_Amap_fE hN h) (divOf_spec X (good_repE_Amap_fE hN h).1)

theorem tau_rel {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) : Rel X (invariantDivisorRep X N Δ) (tau X N Δ) :=
  ⟨_, (good_repE_Amap_fE hN h).1, (good_repE_Amap_fE hN h).2.1, by
    unfold tau; rw [add_sub_cancel_left]; exact divOf_spec X (good_repE_Amap_fE hN h).1⟩

theorem tau_rep {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) : invariantDivisorRep X N (tau X N Δ) = invariantDivisorRep X N Δ := by
  rw [← invariantDivisorRep_eq_of_rel X (invariantDivisorRep_mem X h) (tau_mem hN h) (tau_rel hN h), invariantDivisorRep_idem X h]

theorem tau_inj : Set.InjOn (tau X N) (InvariantEffectiveDivisors X N) := by
  intro Δ hΔ Δ' hΔ' heq
  have hrep : invariantDivisorRep X N Δ = invariantDivisorRep X N Δ' := by rw [← tau_rep hN hΔ, heq, tau_rep hN hΔ']
  obtain ⟨-, hu, -, -, -, -, -⟩ := CBaseT_base kb F X.fin
  have hgood := good_repE_fE X hΔ
  have hgood' : Good X (invariantDivisorRep X N Δ) (fE X N Δ') := by rw [hrep]; exact good_repE_fE X hΔ'
  have hψ := psiOf_spec X hN (invariantDivisorRep_mem X hΔ)
  have hA := A_good hψ hgood (la_ne_zero_fixed_and_norm_order X).1 (la_ne_zero_fixed_and_norm_order X).2.1
  have hA' := A_good hψ hgood' (la_ne_zero_fixed_and_norm_order X).1 (la_ne_zero_fixed_and_norm_order X).2.1
  have hdiv : divOf (kb := kb) (OrbitValueTwist X (psiOf X N (invariantDivisorRep X N Δ)) (la X) (fE X N Δ)) =
      divOf (kb := kb) (OrbitValueTwist X (psiOf X N (invariantDivisorRep X N Δ)) (la X) (fE X N Δ')) := by
    have h1 := heq
    unfold tau at h1
    rw [← hrep] at h1
    exact add_left_cancel h1
  have hd' := divOf_spec X hA'.1
  rw [← hdiv] at hd'
  obtain ⟨c, hc0, hcQ, hce⟩ := good_same_div hA hA' (divOf_spec X hA.1) hd'
  rw [← A_smul hψ hgood _ hcQ] at hce
  have hcf := good_smul hgood hc0 hcQ
  have h2 : fE X N Δ' = algebraMap kb F c * fE X N Δ := by
    have e1 := A_inv hψ hgood' (la_ne_zero_fixed_and_norm_order X).1 (la_ne_zero_fixed_and_norm_order X).2.1
    have e2 := A_inv hψ hcf (la_ne_zero_fixed_and_norm_order X).1 (la_ne_zero_fixed_and_norm_order X).2.1
    rw [← e1, hce, e2]
  have hd1 := (fE_ne_zero_fixed_isDivOf X hΔ').2.2
  rw [← hrep] at hd1
  have hd2 := const_mul_div hc0 (fE_ne_zero_fixed_isDivOf X hΔ).2.2
  rw [← h2] at hd2
  have := ResidueValueDivisor.div_unique hu hd1 hd2
  exact (sub_left_inj.1 this).symm

theorem tau_surj : Set.SurjOn (tau X N) (InvariantEffectiveDivisors X N) (InvariantEffectiveDivisors X N) := by
  intro Δ' hΔ'
  obtain ⟨-, hu, -, -, -, -, -⟩ := CBaseT_base kb F X.fin
  have hD0 : invariantDivisorRep X N Δ' ∈ InvariantEffectiveDivisors X N := invariantDivisorRep_mem X hΔ'
  have hψ := psiOf_spec X hN hD0
  have hg' := good_repE_fE X hΔ'
  have hf := A_good hψ hg' (inv_ne_zero (la_ne_zero_fixed_and_norm_order X).1) (la_inv_pow_Q_pow_d_eq X)
  obtain ⟨f, hfdef⟩ : ∃ f, f = OrbitValueTwist X (psiOf X N (invariantDivisorRep X N Δ')) (la X)⁻¹ (fE X N Δ') := ⟨_, rfl⟩
  rw [← hfdef] at hf
  have hdf0 := divOf_spec X hf.1
  have hΔ : invariantDivisorRep X N Δ' + divOf (kb := kb) f ∈ InvariantEffectiveDivisors X N := good_add_mem X hD0 hf hdf0
  have hdf : IsDivOf kb F f (invariantDivisorRep X N Δ' + divOf (kb := kb) f - invariantDivisorRep X N Δ') := by
    rwa [add_sub_cancel_left]
  have hrel : Rel X (invariantDivisorRep X N Δ') (invariantDivisorRep X N Δ' + divOf (kb := kb) f) := ⟨f, hf.1, hf.2.1, hdf⟩
  have hrep : invariantDivisorRep X N (invariantDivisorRep X N Δ' + divOf (kb := kb) f) = invariantDivisorRep X N Δ' := by
    rw [← invariantDivisorRep_eq_of_rel X hD0 hΔ hrel, invariantDivisorRep_idem X hΔ']
  refine ⟨_, hΔ, ?_⟩
  have hgΔ := good_repE_fE X hΔ
  rw [hrep] at hgΔ
  have hdΔ := (fE_ne_zero_fixed_isDivOf X hΔ).2.2
  rw [hrep] at hdΔ
  obtain ⟨c, hc0, hcQ, hce⟩ := good_same_div hf hgΔ hdf hdΔ
  have e : OrbitValueTwist X (psiOf X N (invariantDivisorRep X N Δ')) (la X) f = fE X N Δ' := by
    have := A_inv hψ hg' (inv_ne_zero (la_ne_zero_fixed_and_norm_order X).1) (la_inv_pow_Q_pow_d_eq X)
    rw [inv_inv] at this
    rw [hfdef]; exact this
  have hd' := const_mul_div hc0 (fE_ne_zero_fixed_isDivOf X hΔ').2.2
  unfold tau
  rw [hrep, hce, A_smul hψ hf _ hcQ, e,
    ResidueValueDivisor.div_unique hu (divOf_spec X (mul_ne_zero ((map_ne_zero _).2 hc0) hg'.1)) hd']
  abel

end TwistBijection
end G
end PadicSections
