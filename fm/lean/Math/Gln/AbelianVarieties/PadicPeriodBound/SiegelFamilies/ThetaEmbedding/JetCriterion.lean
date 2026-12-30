import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.CuspLimit

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.H
open MvPolynomial
variable {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] {g : ℕ}

theorem loc_abs {T μ Λ : Type} (ev : T → R →+* ℂ) (lam : μ → Λ → R) {d : ℕ} (d0 : d ≠ 0)
    (h : ∀ y, Module.finrank ℂ (Submodule.span ℂ (Set.range fun m => ev y ∘ lam m)) = d) (z : T) :
    ∃ (Δ : R) (k : Fin d → μ) (b : μ → Fin d → R), ev z Δ ≠ 0 ∧ ∀ y, ev y Δ ≠ 0 → LinearIndependent ℂ (fun j => ev y ∘ lam (k j)) ∧
      ∀ m, ev y Δ • ev y ∘ lam m = ∑ j, ev y (b m j) • ev y ∘ lam (k j) := by
  have pick : ∀ {α V : Type} [AddCommGroup V] [Module ℂ V] (v : α → V), Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = d →
      ∃ k : Fin d → α, LinearIndependent ℂ (v ∘ k) := fun v hv => by
    obtain ⟨κ, a, -, e, i⟩ := exists_linearIndependent' ℂ v
    rw [← e] at hv
    have := Module.finite_of_finrank_pos (hv ▸ Nat.pos_of_ne_zero d0)
    have := Module.Finite.finite_basis (Module.Basis.span i)
    have := Fintype.ofFinite κ
    let q := (Fintype.equivFinOfCardEq ((finrank_span_eq_card i).symm.trans hv)).symm
    exact ⟨a ∘ q, i.comp q q.injective⟩
  obtain ⟨k, hk⟩ := pick _ (h z)
  obtain ⟨L, hL⟩ := pick _ ((congrArg (fun W : Submodule ℂ _ => Module.finrank ℂ W) (span_flip_eq_top_iff_linearIndependent.2 hk)).trans (by simp))
  let A : Mat R d := of fun j i => lam (k j) (L i)
  refine ⟨A.det, k, fun m => (fun i => lam m (L i)) ᵥ* A.adjugate, ?_, fun y hy => ?_⟩
  · rw [RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hL)).ne_zero
  rw [RingHom.map_det] at hy ⊢
  have i : LinearIndependent ℂ (fun j => ev y ∘ lam (k j)) :=
    .of_comp (LinearMap.funLeft ℂ ℂ L) (linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hy.isUnit))
  refine ⟨i, fun m => ?_⟩
  have := Module.finite_of_finrank_pos (h y ▸ Nat.pos_of_ne_zero d0)
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (R := ℂ) (Set.range_comp_subset_range k fun m => ev y ∘ lam m))
    ((finrank_span_eq_card i).trans (by rw [h, Fintype.card_fin]))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (Submodule.subset_span ⟨m, rfl⟩))
  have : (ev y ∘ fun i => lam m (L i)) = a ᵥ* (ev y).mapMatrix A := funext fun i => by
    simpa [vecMul, dotProduct, A] using (congrFun ha (L i)).symm
  rw [show ev y ∘ lam m = _ from ha.symm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.map_vecMul, this, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, vecMul_vecMul, mul_adjugate, smul_smul, vecMul_smul, vecMul_one]
  rfl

def DD (W : ι → MP ι R) : MP ι R →ₗ[R] MP ι R := ∑ j, LinearMap.mulRight R (W j) ∘ₗ (pderiv j).toLinearMap
theorem vectorFieldDerivation_apply (W : ι → MP ι R) (F) : DD W F = ∑ j, pderiv j F * W j := by simp [DD, LinearMap.sum_apply]
def DL (W : Fin g → ι → MP ι R) : List (Fin g) → MP ι R →ₗ[R] MP ι R
  | [] => LinearMap.id
  | k :: L => DL W L ∘ₗ DD (W k)
theorem map_iteratedDerivation (φ : R →+* S) (W : Fin g → ι → MP ι R) (L F) : map φ (DL W L F) = DL (fun k j => map φ (W k j)) L (map φ F) := by
  induction L generalizing F with
  | nil => rfl
  | cons k L ih => simp only [DL, LinearMap.comp_apply, ih, vectorFieldDerivation_apply, map_sum, map_mul, pderiv_map]

theorem ev_der {γ : ℂ → ι → ℂ} {γ' : ι → ℂ} {t : ℂ} (h : ∀ j, HasDerivAt (γ · j) (γ' j) t) (G : MP ι ℂ) :
    HasDerivAt (fun t => eval (γ t) G) (∑ j, eval (γ t) (pderiv j G) * γ' j) t := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, apply_ite (eval (γ t)), mul_assoc, mul_comm, add_comm, mul_left_comm, mul_add]

theorem jet_iff {θ : ι → (Fin g → ℂ) → ℂ} (d : ∀ i, Differentiable ℂ (θ i)) (r : ι → ℂ) (hr : ∑ i, r i * θ i 0 = 1) (W : Fin g → ι → MP ι ℂ)
    (h2 : ∀ k j, (W k j).IsHomogeneous 2) (hW : ∀ k j z, ∑ i, r i * (pd k (θ j) z * θ i z - θ j z * pd k (θ i) z) = eval (θ · z) (W k j))
    {e} {F : MP ι ℂ} (hF : F.IsHomogeneous e) : (∀ z, eval (θ · z) F = 0) ↔ ∀ L, eval (θ · 0) (DL W L F) = 0 := by
  let s := fun z => ∑ i, r i * θ i z
  let u := fun z => (s z)⁻¹ • (θ · z)
  have u0 : u 0 = (θ · 0) := by simp [u, s, hr]
  have l : ∀ z v t i, HasDerivAt (fun t : ℂ => θ i (z + t • v)) (∑ k, v k * pd k (θ i) (z + t • v)) t := fun z v t i => by
    refine ((d i _).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const v).const_add z)).congr_deriv ?_
    rw [one_smul]
    nth_rewrite 2 [pi_eq_sum_univ' v]
    simp [pd]
  have o : ∀ z v : Fin g → ℂ, IsOpen {t : ℂ | s (z + t • v) ≠ 0} := fun z v => isOpen_ne_fun
    (continuous_iff_continuousAt.2 fun t => (HasDerivAt.fun_sum fun i _ => (l z v t i).const_mul (r i)).continuousAt) continuous_const
  have D : ∀ z v t G, s (z + t • v) ≠ 0 → HasDerivAt (fun t : ℂ => eval (u (z + t • v)) G) (eval (u (z + t • v)) (∑ k, v k • DD (W k) G)) t := by
    intro z v t G n
    refine (ev_der (γ' := fun j => ∑ k, v k * eval (u (z + t • v)) (W k j)) (fun j => ?_) G).congr_deriv ?_
    · refine (((HasDerivAt.fun_sum fun i _ => (l z v t i).const_mul (r i)).fun_inv n).fun_mul (l z v t j)).congr_deriv ?_
      simp only [u, hom_smul (h2 _ _), ← hW, mul_sub, Finset.sum_sub_distrib, mul_left_comm (r _), ← Finset.mul_sum]
      change _ / s _ ^ 2 * _ + (s _)⁻¹ * _ = ∑ k, v k * (_ * (_ * s _)) - _
      simp only [Finset.mul_sum, neg_div, Finset.sum_div, neg_mul, Finset.sum_mul]
      rw [Finset.sum_comm, neg_add_eq_sub]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by field_simp
      · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by field_simp
    · simp only [map_sum, smul_eval, vectorFieldDerivation_apply, map_mul, Finset.mul_sum, mul_left_comm]
      exact Finset.sum_comm
  constructor
  · intro h L
    have : ∀ z, s z ≠ 0 → eval (u z) F = 0 := fun z _ => by rw [hom_smul hF, h, mul_zero]
    clear h hF
    induction L generalizing F with
    | nil => exact u0 ▸ this 0 (hr.trans_ne one_ne_zero)
    | cons k L ih =>
      refine ih fun z n => ?_
      have n' : s (z + (0 : ℂ) • Pi.single k 1) ≠ 0 := by simpa using n
      have := (D z (Pi.single k 1) 0 F n').unique ((hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq
        (mem_of_superset ((o _ _).mem_nhds n') fun t ht => this _ ht))
      simpa [Pi.single_apply] using this
  · intro h v
    have n : {t : ℂ | s (0 + t • v) ≠ 0} ∈ 𝓝 0 := (o 0 v).mem_nhds (by simp [s, hr])
    have it : ∀ m G, (∀ L, eval (θ · 0) (DL W L G) = 0) → iteratedDeriv m (fun t : ℂ => eval (u (0 + t • v)) G) 0 = 0 := fun m => by
      induction m with
      | zero => exact fun G hG => by simpa [u0, DL] using hG []
      | succ m ih =>
        intro G hG
        rw [iteratedDeriv_succ', EventuallyEq.iteratedDeriv_eq m (mem_of_superset n fun t ht => (D 0 v t G ht).deriv)]
        refine ih _ fun L => ?_
        simp only [map_sum, map_smul, smul_eval]
        exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hG (k :: L))
    have a : AnalyticAt ℂ (fun t : ℂ => eval (u (0 + t • v)) F) 0 :=
      DifferentiableOn.analyticAt (fun t ht => (D 0 v t F ht).differentiableAt.differentiableWithinAt) n
    have z := analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun m =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero a).2 fun i _ => it i F h)
    have a' : Differentiable ℂ fun t : ℂ => eval (θ · (0 + t • v)) F := fun t => (ev_der (l 0 v t) F).differentiableAt
    have := (a'.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (by
        filter_upwards [z, n] with t h1 h2
        rw [hom_smul hF] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (inv_ne_zero h2))) (Set.mem_univ 1)
    simpa using this

end MumfordTateTateForms.LG.LevelRing.H
