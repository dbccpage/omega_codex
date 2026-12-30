import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TestVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassTrace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassSupport
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TraceEstimate
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.VectorMap
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
namespace Lift
open CompactSupportDeRham
open Multivectors (EndValuedBanachSpace)
variable {N : ℕ} (F : Model 𝔈 K) (𝒱 : Weight N) {χ ϑ : Kˣ →ₜ* ℂ_[p]ˣ}

open Classical in
def classVectorLinearMap (w : Emb p K → ℤ) : CompactSupportDeRham (InvertibleLocus F N) (dimY F N) →ₗ[ℂ_[p]] EndValuedBanachSpace F 𝒱 :=
  if hw : ∀ σ, 1 ≤ high 𝒱 + w σ then CompactSupportDeRham.lift (vec F 𝒱 w) (fun _ _ _ _ => by apply vec_add <;> assumption)
    (fun _ _ _ => by apply vec_smul <;> assumption) (fun _ _ => by apply vec_exact <;> assumption) else 0
variable {F} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} (D : Data 𝔅 N) {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} (J : Proj ε)
theorem classVectorLinearMap_eq {w : Emb p K → ℤ} (hw : ∀ σ, 1 ≤ high 𝒱 + w σ) {φ a} (i : RepresentsClass₃ φ a) : classVectorLinearMap F 𝒱 w a = vec F 𝒱 w φ := by
  rw [classVectorLinearMap, dif_pos hw]; exact i.lift _ _ _ _

theorem classVectorLinearMap_equivariant (h : AllPos (high 𝒱) χ) (g a) : classVectorLinearMap F 𝒱 (integerWeights χ) ((D.Y h.1.smooth).ρ g a) = testVectorRep F 𝒱 χ g (classVectorLinearMap F 𝒱 (integerWeights χ) a) := by
  have c : deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) (AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F g.1⁻¹ g.2) a.out) := a.is_out.1.map (isProper_act (acts_invertibleLocus F N).stable g)
  have hw := h.2
  rw [classVectorLinearMap_eq 𝒱 h.2 (D.is_detChar_smul_map_rho _ a.is_out g), classVectorLinearMap_eq 𝒱 h.2 a.is_out, vec_smul]
  · exact funext₂ fun u v => (vec_act 𝒱 a.is_out.1 h _ _ u v).symm
  all_goals assumption

theorem shift (h : IsAlg χ) (m : ℤ) : (integerWeights (χ * algHom fun _ => m) = fun τ => integerWeights χ τ + m) ∧ sm (χ * algHom fun _ => m) = sm χ := by
  have e := (h.mul (isAlg_algHom fun _ => m).1).2
  rw [(isAlg_algHom _).2] at e
  have : algHom (integerWeights χ + fun _ => m) = algHom (integerWeights χ) * algHom fun _ => m := DFunLike.ext _ _ fun u => Units.ext (by
    change _ = (algHom (integerWeights χ) u : ℂ_[p]) * algHom (fun _ => m) u
    simp only [algHom_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => zpow_add₀ ((map_ne_zero _).2 u.ne_zero) _ _)
  exact ⟨e, by rw [sm, e, this, mul_div_mul_right_eq_div, sm]⟩

theorem prod_blockProd (u : LegIndex F N → Kˣ) : ∏ k, blockProd u k = ∏ j, u j := (Fintype.prod_prod_type u).symm
theorem blockProd_mul (u u' : LegIndex F N → Kˣ) : blockProd (u * u') = blockProd u * blockProd u' := funext fun _ => Finset.prod_mul_distrib

theorem radialConst_mul (w σ) (u u' : LegIndex F N → Kˣ) : radialConst Λ w σ (u * u') = algHom w (∏ j, u j) * radialConst Λ w σ u' := by
  rw [algHom_apply, radialConst, radialConst, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← mul_zpow, mul_left_comm, Units.coe_prod, map_prod, ← Finset.prod_mul_distrib]
  simp only [Pi.mul_apply, Units.val_mul, map_mul, mul_div_assoc]; rfl

namespace Data
variable (b : (Kˣ →ₜ* ℂ_[p]ˣ) → (LegIndex F N → Emb p K) → AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N)))

open Classical in
def h (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (σ : LegIndex F N → Emb p K) (a : Fin N → Kˣ) : CompactSupportDeRham (InvertibleLocus F N) (dimY F N) :=
  if hϑ : IsLocallyConstant ϑ then (vl true a⁻¹ * ϑ (∏ k, a k)) • (D.Y hϑ).can J ((D.Y hϑ).τ (a, 1) (cls _ _ (b ϑ σ))) else 0

theorem h_fixed (hϑ : IsLocallyConstant ϑ) (σ a) : ∀ g ∈ J.level.prod J.level, (D.Y hϑ).ρ g (D.h J b ϑ σ a) = D.h J b ϑ σ a := fun g m => by
  rw [h, dif_pos hϑ, map_smul, Res.can_fixed J _ _ g m]

theorem h_mul (hϑ : IsLocallyConstant ϑ) (σ a a') :
    D.h J b ϑ σ (a * a') = (vl true a⁻¹ * ϑ (∏ k, a k)) • J.P (D.Y hϑ).ρ ((D.Y hϑ).ρ (inc (a, 1)) (D.h J b ϑ σ a')) := by
  rw [h, h, dif_pos hϑ, dif_pos hϑ, map_smul, map_smul, ← Res.can_tor, ← Jacquet.rep_mul, Prod.mk_mul_mk, one_mul, smul_smul, mul_mul_mul_comm]
  simp only [mul_inv, Pi.mul_apply, Finset.prod_mul_distrib, map_mul, Units.val_mul]

def v (χ : Kˣ →ₜ* ℂ_[p]ˣ) (σ : LegIndex F N → Emb p K) (u : LegIndex F N → Kˣ) : EndValuedBanachSpace F 𝒱 :=
  radialConst Λ (integerWeights χ) σ u • classVectorLinearMap F 𝒱 (fun τ => integerWeights χ τ - high 𝒱) (D.h J b (sm χ) σ (blockProd u))

theorem v_shift (hχ : IsAlg χ) (σ u) : D.v 𝒱 J b (χ * algHom fun _ => high 𝒱) σ u =
    radialConst Λ (fun τ => integerWeights χ τ + high 𝒱) σ u • classVectorLinearMap F 𝒱 (integerWeights χ) (D.h J b (sm χ) σ (blockProd u)) := by
  simp only [v, shift hχ, add_sub_cancel_right]

theorem v_fixed (hχ : AllPos (high 𝒱) χ) (σ u) : ∀ g ∈ J.level.prod J.level,
    testVectorRep F 𝒱 χ g (D.v 𝒱 J b (χ * algHom fun _ => high 𝒱) σ u) = D.v 𝒱 J b (χ * algHom fun _ => high 𝒱) σ u := fun g m => by
  rw [v_shift _ _ _ _ hχ.1, map_smul, ← classVectorLinearMap_equivariant 𝒱 D hχ, h_fixed _ _ _ _ _ _ g m]

theorem v_mul (hχ : AllPos (high 𝒱) χ) {H : OpenSubgroup (GG K N)} (le : ∀ g ∈ H, g ∈ J.level.prod J.level) (σ) (u u' : LegIndex F N → Kˣ) {x : GG K N →₀ ℂ_[p]}
    (hx : ∀ {M : Type} [AddCommGroup M] [Module ℂ_[p] M] {ρ : Representation ℂ_[p] (GG K N) M}, Jacquet.Smooth ρ → ∀ v, (∀ g ∈ H, ρ g v = v) →
      J.P ρ (ρ (inc (blockProd u, 1)) v) = Finsupp.linearCombination ℂ_[p] (ρ · v) x) :
    D.v 𝒱 J b (χ * algHom fun _ => high 𝒱) σ (u * u') = (χ (∏ j, u j) : ℂ_[p]) • (vl true (blockProd u)⁻¹ * algHom (fun _ => high 𝒱) (∏ j, u j)) •
      Finsupp.linearCombination ℂ_[p] (testVectorRep F 𝒱 χ · (D.v 𝒱 J b (χ * algHom fun _ => high 𝒱) σ u')) x := by
  rw [v_shift _ _ _ _ hχ.1 σ u', ← map_smul (classVectorLinearMap F 𝒱 _), ← (Stable.graph _ (classVectorLinearMap_equivariant 𝒱 D hχ)).comb rfl,
    ← hx (D.Y _).smooth _ fun g m => by rw [map_smul, h_fixed _ _ _ _ _ _ g (le g m)],
    v_shift _ _ _ _ hχ.1, blockProd_mul, h_mul _ _ _ hχ.1.smooth, radialConst_mul, prod_blockProd]
  simp only [map_smul, smul_smul]
  refine congrArg₂ HSMul.hSMul ?_ rfl
  have e : sm χ * algHom (fun τ => integerWeights χ τ + high 𝒱) = χ * algHom fun _ => high 𝒱 := by
    rw [← (shift hχ.1 _).1, ← (shift hχ.1 (high 𝒱)).2, sm, div_mul_cancel]
  have (w : Kˣ) : (sm χ w : ℂ_[p]) * algHom (fun τ => integerWeights χ τ + high 𝒱) w = χ w * algHom (fun _ => high 𝒱) w := congrArg Units.val (DFunLike.congr_fun e w)
  linear_combination (vl true (blockProd u)⁻¹ * radialConst Λ (fun τ => integerWeights χ τ + high 𝒱) σ u') * this (∏ j, u j)

variable {b} {c : Bool → ℂ_[p]ˣ} (hb : ∀ ϑ : Kˣ →ₜ* ℂ_[p]ˣ, IsLocallyConstant ϑ → 𝔅.IsDiag ε ϑ c (b ϑ))
include hb

theorem v_swap (hχ : IsAlg χ) (σ u k i i') (n : i ≠ i') :
    D.v 𝒱 J b χ (σ ∘ Equiv.swap (k, i) (k, i')) (u ∘ Equiv.swap (k, i) (k, i')) = -D.v 𝒱 J b χ σ u := by
  have B := hb _ hχ.smooth
  have e1 : blockProd (u ∘ Equiv.swap (k, i) (k, i')) = blockProd u := funext fun l => by
    by_cases e : l = k
    · subst e
      exact Fintype.prod_equiv (Equiv.swap i i') _ _ fun j => congrArg u ((Prod.mk_right_injective l).swap_apply _ _ _)
    · exact Finset.prod_congr rfl fun j _ => congrArg u (Equiv.swap_apply_of_ne_of_ne (by simp [e]) (by simp [e]))
  have e2 (w : Equiv.Perm (LegIndex F N)) : radialConst Λ (integerWeights χ) (σ ∘ w) (u ∘ w) = radialConst Λ (integerWeights χ) σ u :=
    Finset.prod_congr rfl fun τ _ => by rw [← Equiv.prod_comp w fun j => cEmb τ (u j) / Λ.per (σ j) τ]; rfl
  simp only [v, h, dif_pos hχ.smooth, e1, e2, map_neg, smul_neg,
    eq_neg_of_add_eq_zero_left (((is (B.closed _)).add (is (B.closed _))).exact_iff.1 (B.swap σ k i i' n))]

theorem v_bounded [NeZero N] (hε : ∀ k, IsLocallyConstant (ε k)) : IsBounded Λ (fun j : LegIndex F N => ε j.1) (D.v 𝒱 J b) := by
  have := (D.isFamily hε J).isBounded (fun V a b => D.e_unit ⟨a, b⟩ hε J) 𝒱 hε (h := fun ϑ σ u => (D.h J b ϑ σ (blockProd u)).out) fun ϑ hϑ σ u o => by
    filter_upwards [(hb ϑ hϑ).push σ u o] with t ⟨U, V, hU, P⟩
    rw [h, dif_pos hϑ, ← map_smul]
    refine ⟨U, V, hU, D.push hϑ hU hε J ((D.is_detChar_smul_map_tau hϑ (is ((hb ϑ hϑ).closed σ)) _).smul _) ?_⟩
    have : (ϑ (∏ k, blockProd u k) : ℂ_[p]) * detChar ϑ (inc (blockProd u, 1)) = 1 := by
      simp only [detChar_apply, inc_apply, map_one, map_inv, det_diag, mul_one, Units.mul_inv]
    rwa [smul_smul, mul_assoc, this, mul_one, diag.map_one]
  obtain ⟨c, pos, n, H⟩ := this
  refine ⟨c, pos, n, fun I _ a χ σ u o hχ e => le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)) (H I a χ σ u o hχ e)⟩
  rw [v, classVectorLinearMap_eq 𝒱 (fun τ => by have := (hχ i).2 τ; omega) (is_out _)]
end Data
end ArtinSoluble.L.BerkovichSpaces.Lift
