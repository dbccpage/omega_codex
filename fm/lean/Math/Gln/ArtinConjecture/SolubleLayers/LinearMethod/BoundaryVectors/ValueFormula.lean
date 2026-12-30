import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairingResidue
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {F : Model 𝔈 K}

namespace Val
open Res
variable (𝔉 : Frame N F) (j : ℕ) {𝒱 : Weight N} {Ψ : Mat K N × Mat K N → ℂ_[p]}

variable (F Ψ) in
def trPol (C : 𝒱.End K ℂ_[p]) (k : Emb p K → ℤ) : M p (Two N F) :=
  ∑ v, ∑ u, ∑ t, C v u • pol₂ F Ψ (entry 𝒱 t v) (entry 𝒱 u t) k

theorem pull_pol₂ (m : ℕ) (hΨ : IsCc Ψ) (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) (w : Emb p K → ℕ) (u t v) :
    𝔈.pull (𝔉.change m) (pol₂ F Ψ (entry 𝒱 t v) (entry 𝒱 u t) fun σ => (w σ + N : ℕ)) =
    (𝔈.disc (Two N F)).dfrac (fun l => (holomorphicDenominator 𝔉 m l).1) (𝔉.pt m) Ψ (num₂ F 𝒱 w u t v ∘ 𝔈.lin (𝔉.change m)) (diffOpProduct F 𝒱 w u t v) := by
  obtain ⟨d, hd, h⟩ := exists_Δ N F
  obtain ⟨n, hn⟩ := Eventually.exists (h 𝒱 w u t v)
  have ok : (𝔈.disc (Two N F)).IsRationalFractionData (den N F) (pt₂ F) Ψ (num₂ F 𝒱 w u t v) :=
    ⟨isZeros_den F, hΨ.1, hΨ.2, _, pow_mem d.2 n, Set.forall_mem_image.2 fun k hk => pow_ne_zero n (hd ▸ Δ_pt F (hu k hk)), hn⟩
  exact ok.pull_dfrac (s := id) _ (𝔈.isAdic_lin (𝔉.isUnit_change m)) (funext (𝔉.lin_pt m)) ⟨𝔉.isZeros m, hΨ.1, hΨ.2,
    Disc.ratOn_mono (by rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, (𝔉.lin_pt m k).symm⟩) ((isMor 𝔉 m).comp_mem_ratOn ok.rat)⟩

theorem value_aux {m M : ℕ} (hm : 1 ≤ m) {T : ℂ_[p]} (hT : ‖T‖ = cyc p m) {κ} (hκ : IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ)
    {h : (Two N F → ℕ) → ℂ_[p]} (per : ∀ k k', (∀ i, k i ≡ k' i [MOD p ^ M]) → h k = h k')
    (hW : ∀ i, ∀ k ∈ ord 𝔉, at' ((setting 𝔉 j hm hT).v k) ((setting 𝔉 j hm hT).W i) ^ p ^ M = 1)
    (hh : ∀ m, ‖mahlerCoefficient (centre 𝔉.o T) (fun k => h k) m‖ ≤ (‖T‖ ^ (p ^ 3 + 1)) ^ m.degree)
    (eΨ : (setting 𝔉 j hm hT).Ψ (fun ζ => avg (p ^ M) fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i) = Ψ) (hΨ : IsCc Ψ)
    (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) (w : Emb p K → ℕ) (C : 𝒱.End K ℂ_[p]) {c : ℂ_[p]}
    (hc : c * (jacobian (idx N F) (𝔉.b j)).det * ((p : ℂ_[p]) ^ (2 * (m + j)))⁻¹ ^ (Fintype.card (Two N F) + degree 𝒱 w) = 1) (a) :
    HasSum (fun m => mahlerCoefficient (centre 𝔉.o T) (fun k => h k * ∑ v, ∑ u, C v u * poly 𝒱 w (latPt (𝔉.b j) k) u v) m * κ m a)
      ((c • 𝔈.pull (𝔉.change m) (trPol F Ψ C fun σ => (w σ + N : ℕ))) a) := by
  have t0 := cyc_pos (p := p) m
  rw [IsWeilKernel, hT, show 𝔉.g j = ((setting 𝔉 j hm hT).W₀ * ∏ i, (setting 𝔉 j hm hT).W i).1 by
    rw [Subring.coe_mul, SubmonoidClass.coe_finsetProd]; rfl] at hκ
  rw [hT] at hh
  have := (setting 𝔉 j hm hT).residue_periodic hκ (by positivity) ?_ (x₀ := 𝔉.pt m (1, 1)) ?_ per
    (fun a ha i => hW i a ((pre_box 𝔉 m).le ha)) hh (T := (Emb p K → 𝒱.d) × (Emb p K → 𝒱.d) × (Emb p K → 𝒱.d))
    (g := fun t => num₂ F 𝒱 w t.2.1 t.2.2 t.1 ∘ 𝔈.lin (𝔉.change m)) (fun t => ?_) (fun t => c • C t.1 t.2.1 • diffOpProduct F 𝒱 w t.2.1 t.2.2 t.1)
    (fun k => ∑ v, ∑ u, C v u * poly 𝒱 w (latPt (𝔉.b j) k) u v) (fun x hx k => ?_) a
  · let ev : ArtinSoluble.C.Rec.M p (Two N F) →+ ℂ_[p] := .mk' (· a) fun _ _ => rfl
    rw [show ∀ α : ArtinSoluble.C.Rec.M p (Two N F), α a = ev α from fun _ => rfl]
    simp only [trPol, map_sum, map_smul, pull_pol₂ 𝔉 m hΨ hu, Finset.smul_sum]
    simp only [eΨ, Fintype.sum_prod_type, map_smul] at this
    exact this
  · change cyc p m ^ (p ^ 3 + 1) * _ < 1
    rw [pow_succ', mul_inv_cancel_right₀ (by positivity)]; exact cyc_lt m
  · rw [setting_det, 𝔉.lin_pt]
    exact mul_ne_zero (mul_ne_zero (by simp [NeZero.ne p]) (right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hc))) (Δ_pt F ⟨isUnit_one, isUnit_one⟩)
  · obtain ⟨d, hd, h⟩ := exists_Δ N F
    obtain ⟨c, hc⟩ : ∃ c, ∀ x, (setting 𝔉 j hm hT).A.det.1 x = c * Δ F (𝔈.lin (𝔉.change m) x) := ⟨_, setting_det 𝔉 j hm hT⟩
    refine Eventually.mono (h 𝒱 w t.2.1 t.2.2 t.1) fun n hn => ?_
    refine Set.mem_of_eq_of_mem (funext fun x => ?_) (Disc.ReciprocityFractions.smul_mem_hol (c ^ n) ((isMor 𝔉 m).comp_mem hn))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, comp_apply, hc, hd, smul_eq_mul]; ring
  · rw [setting_det] at hx ⊢
    rw [setting_vec, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e := mul_sum_num_mul_eval_dop_eq_poly F _ 𝒱 w (right_ne_zero_of_mul hx) (((p : ℚ_[p]) ^ (2 * (m + j)))⁻¹ • latPt (𝔉.b j) k) u v
    rw [poly_smul, map_inv₀, map_pow, map_natCast] at e
    simp only [MvPolynomial.smul_eval, comp_apply, mul_left_comm (num₂ F 𝒱 w _ _ _ _), ← Finset.mul_sum]
    generalize ((p : ℂ_[p]) ^ (2 * (m + j)))⁻¹ = q at e hc ⊢
    linear_combination -(C v u * poly 𝒱 w (latPt (𝔉.b j) k) u v) * hc - q ^ Fintype.card (Two N F) * (jacobian (idx N F) (𝔉.b j)).det * c * C v u * e

theorem smul_nt_prodFn_eq_smul_dil_trPol {x : Pt K} (hx : Pos F 𝒱 x) (hΨ : IsCc Ψ) (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) {U : Set (GG K N)} {c : ℂ_[p]}
    (e : ∀ k : GG K N, Ψ (k.1.1, (cen N F x.η₂ * k.2).1) * sm x.χ (k.1 * (cen N F x.η₂ * k.2)).det = c * U.indicator 1 k)
    (C : 𝒱.End K ℂ_[p]) :
    c • nt F 𝒱 x (prodFn 𝒱 U C) = fac F 𝒱 x • dil N F x.n (trPol F Ψ C fun σ => integerWeights x.χ σ + 𝒱.shift) := by
  simp only [trPol, map_sum, map_smul, Finset.smul_sum, smul_comm (fac F 𝒱 x), ← nt_eq_smul_dil_fraction hx hΨ hu, e]
  simp only [← LinearMap.map_smul, ← map_sum]
  refine congrArg _ (funext fun k => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prodFn]
  by_cases h : k ∈ U
  · simp only [Set.indicator_of_mem h, coef, mul_inv_rev, map_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
      Pi.one_apply, mul_one]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Set.indicator_of_notMem h, mul_zero, zero_mul, Finset.sum_const_zero]

theorem cen_mul (x : Pt K) (g : GL (Fin N) K) : (cen N F x.η₂ * g).1 = ((x.η : ℤ_[p]) : ℚ_[p]) • g.1 := by
  rw [← algebraMap_smul K, Algebra.smul_def]; rfl

end Val

open Val in
theorem Frame.value (𝔉 : Frame N F) : ∀ᶠ j : ℕ in atTop, ∃ c : (Z2 p)ˣ, ∀ᶠ x in far 𝔈 K, ∀ (T : ℂ_[p]) (κ),
    ‖T‖ = cyc p (x.n / 2 - j) → IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ →
    (∀ m, ‖mahlerCoefficient (centre 𝔉.o T) (fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt (𝔉.b j) k).det) m‖ ≤
      (‖T‖ ^ (p ^ 3 + 1)) ^ m.degree) → ∀ (𝒱 : Weight N) (C : 𝒱.End K ℂ_[p]), Pos F 𝒱 x → ∀ a,
    HasSum (fun m => mahlerCoefficient (centre 𝔉.o T) (katz 𝒱 (𝔉.b j) x.χ C) m * κ m a)
      (inc c.1 * 𝔈.pull (𝔉.change (-j)) (nt F 𝒱 x (prodFn 𝒱 (𝔉.U j) C)) a) := by
  filter_upwards [phase 𝔉.isThin.seven F (idx N F) 𝔉.linearIndependent, eventually_periodic 𝔉.b₀] with j ⟨c, hc⟩ per
  have ev : ∀ᶠ x in far 𝔈 K, ∃ m, 1 ≤ m ∧ x.n = 2 * (m + j) := eventually_far.2 fun _ => ⟨2 * (j + 1), fun x h k => by
    obtain ⟨r, e⟩ := k.even; exact ⟨r - j, by omega⟩⟩
  refine ⟨c, ?_⟩
  filter_upwards [hc, ev] with x hc ⟨m, hm, hn⟩ T κ hT hκ hh 𝒱 C hx a
  have n2 : x.n / 2 = m + j := by omega
  rw [n2, Nat.add_sub_cancel] at hT
  obtain ⟨M, ph, per, hW⟩ := (hc.and ((per (fun u => (sm x.χ u : ℂ_[p])) ((hx true).isAlg.smooth.comp Units.val)).and (setting_pow 𝔉 j hm hT))).exists
  rw [show (fun i => (p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i) = 𝔉.b j from rfl] at ph per
  obtain ⟨w, hw, hs⟩ := exists_nat_weights_of_pos hx
  have J0 := det_jacobian_ne_zero (idx N F) (b := 𝔉.b j)
    (𝔉.linearIndependent.units_smul fun _ => .mk0 ((p : ℚ_[p]) ^ (2 * j)) (pow_ne_zero _ (NeZero.ne _)))
  have p0 : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
  have g0 := (FarTwistSite.fin_gauss F (hx true).isAlg).isUnit.ne_zero
  have vΨ := setting_Ψ 𝔉 j hm hT (p ^ M) fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt (𝔉.b j) k).det
  generalize eΨ : (setting 𝔉 j hm hT).Ψ _ = Ψ at vΨ
  rw [← hn] at vΨ
  have hΨ : IsCc Ψ := eΨ ▸ ⟨Res.Setting.smooth _ _, (setting 𝔉 j hm hT).ok.compact.mul_left⟩
  have int {k} (h : k ∈ ord 𝔉) (r c) : ‖(k.1 * k.2) r c‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    (norm_mul_le_of_le (𝔉.norm_le_one h.1 r i) (𝔉.norm_le_one h.2 i c)).trans_eq (one_mul _)
  have hu (k) (h : Ψ k ≠ 0) : IsUnit k.1 ∧ IsUnit k.2 := by
    rw [vΨ] at h
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← IsUnit.mul_iff, ← Matrix.det_mul]
    by_contra e
    refine left_ne_zero_of_mul h ?_
    rw [ph _ (int (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h))), extendZero_of_not_isUnit _ e, div_zero, ite_self]
  have e := smul_nt_prodFn_eq_smul_dil_trPol hx hΨ hu (U := 𝔉.U j)
    (c := inc c.1 * (jacobian (idx N F) (𝔉.b j)).det * gauss F x ^ N / (p : ℂ_[p]) ^ (x.n / 2 * Fintype.card (Two N F))) (fun k => by
      have n1 : ‖((x.η : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.1 x.η.isUnit
      have mem : k ∈ 𝔉.U j ↔ (k.1.1, (cen N F x.η₂ * k.2).1) ∈ ord 𝔉 ∧
          ((x.η : ℤ_[p]) : ℚ_[p])⁻¹ • (k.1.1 * (cen N F x.η₂ * k.2).1) - 1 ∈ lattice (𝔉.b j) := by
        rw [Val.cen_mul, Matrix.mul_smul, inv_smul_smul₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one n1))]
        simp only [Frame.U, ord, Set.mem_setOf_eq, map_smul, Pi.smul_apply, norm_smul, n1, one_mul, and_assoc]
      rw [vΨ]
      by_cases h : (k.1.1, (cen N F x.η₂ * k.2).1) ∈ ord 𝔉
      · rw [ph _ (int h), Set.indicator_of_mem h, Pi.one_apply, mul_one]
        split_ifs with l
        · rw [Set.indicator_of_mem (mem.2 ⟨h, l⟩), Pi.one_apply, mul_one, show (k.1.1 * (cen N F x.η₂ * k.2).1).det =
            ((k.1 * (cen N F x.η₂ * k.2)).det : Kˣ) from rfl, Val.extendZero_val, div_mul_cancel₀ _ (Units.ne_zero _)]
        · rw [Set.indicator_of_notMem fun k => l (mem.1 k).2, zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun k => h (mem.1 k).1, mul_zero, zero_mul, mul_zero]) C
  have := value_aux 𝔉 j hm hT hκ per hW hh eΨ hΨ hu w C
    (c := ((p : ℂ_[p]) ^ (2 * (m + j))) ^ (Fintype.card (Two N F) + degree 𝒱 w) / (jacobian (idx N F) (𝔉.b j)).det)
    (by rw [div_mul_cancel₀ _ J0, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ p0), one_pow]) a
  simp only [hw] at e
  have q0 : (p : Q2 p) ≠ 0 := NeZero.ne _
  have ec : 𝔈.pull (𝔉.change m) = 𝔈.pull (𝔉.change (-j)) * dil N F x.n := by
    rw [dil, ← 𝔈.pull_mul (Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (pow_ne_zero _ q0).isUnit)) (𝔉.isUnit_change _),
      ← Matrix.smul_eq_diagonal_mul, Frame.change, Frame.change, smul_smul, ← zpow_natCast, ← zpow_add₀ q0, n2, Nat.cast_add, add_neg_cancel_right]
  rw [ec, ContinuousLinearMap.mul_apply, ← (inv_smul_eq_iff₀ (mul_ne_zero (pow_ne_zero _ g0) (zpow_ne_zero _ p0))).2 e, map_smul, map_smul,
    smul_smul, smul_smul, ← katz_eq w hw] at this
  refine (congrArg (fun c : ℂ_[p] => HasSum _ (c * 𝔈.pull (𝔉.change (-j)) (nt F 𝒱 x (prodFn 𝒱 (𝔉.U j) C)) a)) ?_).mp this
  rw [hs, ← Nat.cast_mul, zpow_natCast, n2, hn, Fintype.card_sum]
  generalize (jacobian (idx N F) (𝔉.b j)).det = J at J0
  field_simp; ring

end ArtinSoluble.L.Vec
