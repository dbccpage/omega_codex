import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section
open Matrix Filter Topology
open scoped Real ComplexOrder

namespace ArtinSoluble.Z.K.Fr
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H : Matrix J J ℂ} {θ F : (J → ℂ) → ℂ} {M U : Set (J → ℂ)} {x l : J → ℂ}

theorem analyticAt_fderiv_theta (h : θ ∈ theta L H) (v x) : AnalyticAt ℂ (fderiv ℂ θ · v) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (h.1 x).fderiv

theorem analyticAt_of_mem_natAlg (hx : U ∈ 𝓝 x) (h : F ∈ natAlg M U) : AnalyticAt ℂ F x := by
  induction h using Algebra.adjoin_induction with
  | mem G h =>
    obtain ⟨L, -, h | ⟨H, -, θ, m, v, e⟩⟩ := h
    · exact h.analyticAt hx
    · exact ((analyticAt_fderiv_theta m v x).div (m.1 x) (e x (mem_of_mem_nhds hx)).1).congr (mem_of_superset hx fun z a => (e z a).2.symm)
  | algebraMap => exact analyticAt_const
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

theorem der_period (h : θ ∈ theta L H) (hl : l ∈ L) (z v) : fderiv ℂ θ (z + l) v =
    Complex.exp (π * herm H z l + π * herm H l l / 2) * (fderiv ℂ θ z v + π * herm H v l * θ z) := by
  have k : ∀ z, HasDerivAt (fun t : ℂ => θ (z + t • v)) (fderiv ℂ θ z v) 0 := fun z => (h.1 z).differentiableAt.hasFDerivAt.hasLineDerivAt v
  have a := k (z + l)
  simp only [add_right_comm z l, theta_add_period h hl, herm_add_left, herm_smul_left] at a
  rw [a.unique (((((hasDerivAt_mul_const _).const_add _).const_mul _).add_const _).cexp.fun_mul (k z))]
  simp; ring

theorem exists_zeta (h : IsAff L U) : ∃ ζ : J → natAlg (tors L) U, (∀ j, ∀ z ∈ U, ∀ l ∈ L, (ζ j).1 (z + l) = (ζ j).1 z + star (l j)) ∧
    ∀ F, ∃ L' ≤ L, tors L' = tors L ∧ ∃ P, MvPolynomial.eval ζ P = F ∧ ∀ m, IsReg L' U (P.coeff m).1 := by
  classical
  obtain ⟨H, pol, θ, m, eU⟩ := id h
  have ne : ∀ z ∈ U, θ z ≠ 0 := fun _ a => eU.subset a
  obtain ⟨v, hv⟩ : ∃ v : J → J → ℂ, ∀ j l, π * herm H (v j) l = star (l j) := ⟨fun j => (π : ℂ)⁻¹ • H⁻¹ j, fun j l => by
    rw [herm_smul_left, mul_inv_cancel_left₀ (by simp)]
    change (H⁻¹ *ᵥ H *ᵥ star l) j = _
    rw [mulVec_mulVec, nonsing_inv_mul _ pol.pos.det_pos.ne'.isUnit, one_mulVec]; rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : J → natAlg (tors L) U, ∀ j z, (ζ j).1 z = fderiv ℂ θ z (v j) / θ z :=
    ⟨fun j => ⟨_, Algebra.subset_adjoin ⟨L, rfl, .inr ⟨H, pol, θ, m, v j, fun z a => ⟨ne z a, rfl⟩⟩⟩⟩, fun _ _ => rfl⟩
  refine ⟨ζ, fun j z hz l hl => ?_, fun ⟨F, hF⟩ => ?_⟩
  · rw [hζ, hζ, der_period m hl, theta_add_period m hl, hv]; field_simp [ne z hz]
  let S (F) := ∃ L' ≤ L, tors L' = tors L ∧ ∃ P, MvPolynomial.eval ζ P = F ∧ ∀ m, IsReg L' U (P.coeff m).1
  have ti : ∀ {A B}, tors A = tors L → tors B = tors L → tors (A ⊓ B) = tors L := fun a b => by simp [tors_inf, a, b]
  have mo : ∀ {L'} (G : natAlg (tors L) U) k, tors L' = tors L → IsReg L' U G → S (MvPolynomial.eval ζ (.monomial k G)) := fun G k e r =>
    ⟨_, inf_le_left, ti rfl e, _, rfl, fun _ => by
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial]; split_ifs
      exacts [r.mono (pol.lat.inf e.symm) inf_le_right, (h.isReg_const 0).mono (pol.lat.inf e.symm) inf_le_left]⟩
  have op : ∀ F G, S F → S G → S (F + G) ∧ S (F * G) := by
    rintro _ _ ⟨A, le, a, P, rfl, p⟩ ⟨B, -, b, Q, rfl, q⟩
    have lat := (p 0).choose_spec.1.lat.inf (a.trans b.symm)
    replace p := fun m => (p m).mono lat inf_le_left
    replace q := fun m => (q m).mono lat inf_le_right
    refine ⟨⟨_, inf_le_left.trans le, ti a b, P + Q, by simp, fun m => (p m).add (q m)⟩, _, inf_le_left.trans le, ti a b, P * Q, by simp, fun m => ?_⟩
    rw [CompatibilityTheory.MvPolynomial.coeff_mul]
    exact Finset.sum_induction _ (fun G : natAlg (tors L) U => IsReg _ U G.1) (fun _ _ => .add)
      ((h.isReg_const 0).mono lat (inf_le_left.trans le)) fun _ _ => (p _).mul (q _)
  change S _
  induction hF using Algebra.adjoin_induction with
  | algebraMap c => change S (algebraMap ℂ _ c); simpa using mo ⟨_, Subalgebra.algebraMap_mem _ c⟩ 0 rfl (h.isReg_const c)
  | add _ _ _ _ a b => exact (op _ _ a b).1
  | mul _ _ _ _ a b => exact (op _ _ a b).2
  | mem G hG =>
    let G' : natAlg (tors L) U := ⟨G, Algebra.subset_adjoin hG⟩
    change S G'
    obtain ⟨L', e, r | ⟨H', pol', θ', m', v', k⟩⟩ := id hG
    · simpa using mo G' 0 e r
    obtain ⟨c, hc⟩ : ∃ c : J → ℂ, ∀ l, herm H (∑ j, c j • v j) l = herm H' v' l := ⟨fun j => (v' ᵥ* H') j * π, fun l => by
      rw [herm, sum_dotProduct, herm, dotProduct_mulVec v']
      exact Finset.sum_congr rfl fun j _ => (herm_smul_left _).trans (by rw [mul_assoc, hv]; rfl)⟩
    suffices r : IsReg (L ⊓ L') U (G' - ∑ j, c j • ζ j).1 by
      rw [← sub_add_cancel G' (∑ j, c j • ζ j)]
      exact (op _ _ (by simpa using mo _ 0 (ti rfl e) r) (Finset.sum_induction _ S (fun _ _ a b => (op _ _ a b).1)
        (by simpa using mo 0 0 rfl (h.isReg_const 0)) fun j _ => by
          simpa [MvPolynomial.eval_monomial, Algebra.smul_def] using mo (algebraMap ℂ _ (c j)) (.single j 1) rfl (h.isReg_const _))).1
    have lat := pol.lat.inf e.symm
    refine ⟨_, (pol.mono lat inf_le_left).add (pol'.mono lat inf_le_right), _,
      mul_mem_theta (theta_anti inf_le_left m) (theta_anti inf_le_right m'),
      fun z => θ z * fderiv ℂ θ' z v' - fderiv ℂ θ z (∑ j, c j • v j) * θ' z,
      ⟨fun z => ((m.1 z).mul (analyticAt_fderiv_theta m' _ z)).sub ((analyticAt_fderiv_theta m _ z).mul (m'.1 z)), fun l hl => funext fun z => ?_⟩,
      fun z hz => ⟨mul_ne_zero (ne z hz) (k z hz).1, ?_⟩⟩
    · simp only [shift_apply, der_period m hl.1, der_period m' hl.2, theta_add_period m hl.1, theta_add_period m' hl.2, hc,
        herm_add, mul_add, add_div, Complex.exp_neg, Complex.exp_add]
      field_simp; ring
    · simp only [Pi.mul_apply, sub_div, mul_div_mul_left _ _ (ne z hz), mul_div_mul_right _ _ (k z hz).1]
      simp [G', k z hz, hζ, Finset.sum_div, mul_div_assoc]

open MvPolynomial in
theorem poly_zero {B : Type} [CommRing B] [Algebra ℂ B] (h : IsLat L) (ζ : J → B) {P : MvPolynomial J B}
    (z : ∀ l ∈ L, eval (fun j => ζ j + algebraMap ℂ B (star (l j))) P = 0) : P = 0 := by
  classical
  have ev : ∀ {B σ : Type} [CommRing B] (f : σ → B) g (P : MvPolynomial J B), eval f (bind₁ g P) = eval (fun j => eval f (g j)) P :=
    fun _ _ _ => eval₂Hom_bind₁ ..
  have k : ∀ Q : MvPolynomial J ℂ, (∀ l ∈ L, eval (star l) Q = 0) → Q = 0 := fun Q z => MvPolynomial.funext fun v => by
    obtain ⟨n, c, b, e⟩ := Submodule.mem_span_set'.1 (h.span.ge (Submodule.mem_top (x := star v)))
    obtain ⟨R, hR⟩ : ∃ R, ∀ t : Fin n → ℂ, eval t R = eval (∑ i, t i • star (b i).1) Q :=
      ⟨bind₁ (fun j => ∑ i, X i * C (star ((b i).1 j))) Q, fun t => by rw [ev]; congr 2; ext; simp⟩
    obtain rfl : R = 0 := funext_set (fun _ => .range Nat.cast) (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun t ht => by
      choose m hm using Set.mem_univ_pi.1 ht
      simpa [hR, ← hm, Nat.cast_smul_eq_nsmul] using z (∑ i, m i • (b i).1) (sum_mem fun i _ => nsmul_mem (b i).2 _)
    rw [← star_star v, ← e]; simpa using (hR (c ·)).symm
  have e : ∀ a b : MvPolynomial J B, a + (b - a) = b := fun _ _ => by ring
  suffices bind₁ (fun j => C (ζ j) + X j) P = 0 by
    have := congrArg (bind₁ fun j => (X j - C (ζ j) : MvPolynomial J B)) this
    rwa [bind₁_bind₁, _root_.map_zero, show (fun i => bind₁ (fun j => (X j - C (ζ j) : MvPolynomial J B)) (C (ζ i) + X i)) = X from
      _root_.funext fun i => by rw [_root_.map_add, bind₁_C_right, bind₁_X_right]; exact e _ _, bind₁_X_left] at this
  replace z : ∀ l ∈ L, eval (fun j => algebraMap ℂ B (star (l j))) (bind₁ (fun j => C (ζ j) + X j) P) = 0 := by simpa [ev] using z
  generalize bind₁ (fun j => C (ζ j) + X j) P = Q at *
  ext m
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  by_cases n : Q.coeff m = 0; · simp [n]
  have := k (∑ m ∈ Q.support, monomial m (φ (Q.coeff m))) fun l hl => by
    rw [← φ.map_zero, ← z l hl, CompatibilityTheory.MvPolynomial.eval_eq' _ Q, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← _root_.map_pow, ← map_prod, ← Algebra.commutes, ← Algebra.smul_def]
    simp [eval_monomial, mul_comm]
  simpa [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial, n] using congrArg (coeff m) this

end ArtinSoluble.Z.K.Fr
