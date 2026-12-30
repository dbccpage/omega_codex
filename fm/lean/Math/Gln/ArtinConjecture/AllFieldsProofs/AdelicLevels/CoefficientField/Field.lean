import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.CongruenceSubgroupIndex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterValueField
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalLiftingRing (Cf OE)
open ArtinGaloisProofs.UnitaryCountDimensionReduction

theorem mem_integers_mono₃ {p : ℕ} [Fact p.Prime] {E E' : Cf p} (h : E ≤ E') {x : AutomorphyLiftingStatement.Ql p} (hx : x ∈ OE E) : x ∈ OE E' :=
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h (LocalLiftingRing.mem_coefficientRing_iff.1 hx).1, (LocalLiftingRing.mem_coefficientRing_iff.1 hx).2⟩

theorem chi_vals {K : Type} [Field K] [NumberField K] (w : Pl K) (N : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : (p : RingOfIntegers K) ∈ w.asIdeal) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (θ : GLv (Fin N) w → ℂ) (m m' : ℕ)
    (hm : 1 ≤ m) (hmm : m ≤ m')
    (hθ : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, θ (g * h) = θ g * θ h)
    (hθ' : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m', θ g = 1) :
    ∃ S : Set (AutomorphyLiftingStatement.Ql p), S.Finite ∧ ∀ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, ι.symm (θ u) ∈ S ∧ ‖ι.symm (θ u)‖ ≤ 1 := by
  obtain ⟨Q, hQK, hQ⟩ := fin_cosets (isCompact_congruenceSubgroup w N m) (isOpen_congruenceSubgroup₇ w N m')
  have hθ1 : θ 1 = 1 := hθ' 1 (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m').one_mem
  have hpow : ∀ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, ∀ e : ℕ, θ (u ^ e) = θ u ^ e := by
    intro u hu e
    induction e with
    | zero => simp [hθ1]
    | succ e ih => rw [pow_succ, hθ _ ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m).pow_mem hu e) _ hu, ih, pow_succ]
  refine ⟨(fun q => ι.symm (θ q)) '' (Q : Set (GLv (Fin N) w)), Q.finite_toSet.image _, fun u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨q, hq, hqu⟩ := hQ u hu
    refine ⟨q, hq, ?_⟩
    have e : u = q * (q⁻¹ * u) := by group
    show ι.symm (θ q) = ι.symm (θ u)
    rw [e, hθ q (hQK q hq) _ (congruenceSubgroup_antitone₅ w N hmm hqu), hθ' _ hqu, mul_one]
  · have h2 : u ^ (p ^ (m' - 1)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m' := by
      have := pow_prime_pow_mem_congruenceSubgroup₂ hp (congruenceSubgroup_antitone₅ w N hm hu) (m' - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m')] at this
    have h3 : ι.symm (θ u) ^ (p ^ (m' - 1)) = 1 := by
      rw [← map_pow, ← hpow u hu, hθ' _ h2, map_one]
    have h4 : ‖ι.symm (θ u)‖ ^ (p ^ (m' - 1)) = 1 := by rw [← norm_pow, h3, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h4).le

theorem tau_int {p : ℕ} [Fact p.Prime] {G Γ₁ : Type} [Group G] [Group Γ₁] {κ : Type} [Fintype κ] [DecidableEq κ]
    {E : Cf p} (j : Γ₁ →* G) (τ : G →* Matrix κ κ (AutomorphyLiftingStatement.Ql p)) (V : Subgroup Γ₁) (U' : Subgroup G)
    (hV : ∀ u ∈ V, ∀ r c, τ (j u) r c ∈ OE E) (hU : ∀ u ∈ U', ∀ r c, τ u r c ∈ OE E) :
    ∀ u ∈ V, ∀ u' ∈ U', ∀ r c, ‖τ (j u * u')⁻¹ r c‖ ≤ 1 := by
  intro u hu u' hu' r c
  refine (LocalLiftingRing.mem_coefficientRing_iff.1 (?_ : τ (j u * u')⁻¹ r c ∈ OE E)).2
  rw [mul_inv_rev, ← map_inv, map_mul, Matrix.mul_apply]
  exact sum_mem fun x _ => mul_mem (hU _ (inv_mem hu') r x) (hV _ (inv_mem hu) x c)

end ArtinAllFieldsProofs.CharacterValueField
