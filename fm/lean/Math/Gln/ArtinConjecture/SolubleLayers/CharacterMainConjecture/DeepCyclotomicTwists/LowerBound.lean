import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.UnramifiedOrbitMaps
import Gln.ForMathlib.Compatibility.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.GaussIntegral
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.DualExponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist Rec Loc10
open PadicHodge (Qp Γ epsL chi)
open scoped Nat
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) {H : Subgroup (Γ p)} {r : ℝ} {n : ℕ}

theorem IsCyc.inv {θ} (h : IsCyc H n θ) : IsCyc H n θ⁻¹ := ⟨P.DeRhamPeriods₂.char_inv h.char, by simpa using h.finite,
  let ⟨c, a, b⟩ := h.cyc; ⟨c⁻¹, by simpa [HasCond] using a, by simpa using b⟩⟩

theorem IsCyc.root {θ g} (h : IsCyc H n θ) (m : g ∈ H) : ∃ k, (θ g).1 ^ p ^ k = 1 :=
  h.finite.imp fun k e => by rw [← Units.val_pow_eq_pow_val, e g m]; rfl

theorem exists_far (hH : IsOpen (H : Set (Γ p))) : ∃ σ : H, ∀ r < 1, ∀ᶠ n in atTop, ∀ θ, IsCyc H n θ → r < ‖(θ σ).1 - 1‖ := by
  have hp : p.Prime := Fact.out
  obtain ⟨σ, m, d, ne⟩ := PhiModuleTheory.T.CyclotomicFixedFieldTower.ex_sigma _ (PhiModuleTheory.T.CyclotomicGenerator.Hmm_open hH 2)
  refine ⟨⟨σ, m.1⟩, fun r r1 => ?_⟩
  have p1 := PhiModuleTheory.T.CyclotomicGenerator.one_lt_p (p := p)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right r 0) (max_lt r1 one_pos)).eventually_lt_const (inv_pos.2 (one_pos.trans p1)))
  have ne := PadicHodge.pow_ne_one' ((PhiModuleTheory.T.CyclotomicGenerator.mem_cyclotomicLevelSubgroup.1 m.2).trans_lt (by
    rw [PadicInt.norm_p, ← zpow_neg_one]; exact zpow_lt_zpow_right₀ p1 (by simp))) ne (NeZero.ne (p ^ N))
  obtain ⟨l, hl⟩ := FiniteMultiplicity.of_prime_left PadicInt.prime_p (sub_ne_zero.2 ne)
  filter_upwards [eventually_gt_atTop l] with n hn θ h
  by_contra! le
  obtain ⟨c, hc, e⟩ := h.cyc
  have one : (θ σ).1 ^ p ^ N = 1 := by
    obtain ⟨k, -, o⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (h.root m.1).choose_spec)
    rw [← orderOf_dvd_iff_pow_eq_one, o]
    obtain _ | k := k
    · simp
    have := PadicHodge.norm_pi (o ▸ IsPrimitiveRoot.orderOf (θ σ).1)
    rw [norm_sub_rev, Nat.totient_prime_pow_succ hp] at this
    exact pow_dvd_pow _ (not_le.1 fun l => (this.ge.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_of_le_left le) _)).not_gt
      (hN _ ((l.trans (Nat.lt_pow_self hp.one_lt).le).trans (Nat.le_mul_of_pos_right _ hp.pred_pos))))
  rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, e σ m.1 d, ← map_pow, hc] at one
  · exact hl ((pow_dvd_pow _ hn).trans one)
  · exact ((dvd_pow_self _ two_ne_zero).trans (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).1
      (PhiModuleTheory.T.CyclotomicGenerator.mem_cyclotomicLevelSubgroup.1 m.2)))).trans (sub_one_dvd_pow_sub_one _ _)

def IsDeep (n : ℕ) (θ : Rec.Char p 𝒢) : Prop := ∃ μ, IsCyc K.fixingSubgroup n μ ∧ IsLoc A θ μ

theorem exists_far_char : ∃ a : 𝒢, ∀ r < 1, ∀ χ η : Rec.Char p 𝒢, ∀ᶠ n in atTop, ∀ {θ}, IsDeep A n θ → r ≤ ‖(χ * θ).toC a - η.toC a‖ := by
  obtain ⟨σ, h⟩ := exists_far K.fixingSubgroup_isOpen
  refine ⟨A.gal σ, fun r r1 χ η => ?_⟩
  obtain ⟨η, rfl⟩ := mul_left_surjective χ η
  filter_upwards [h r r1, h _ (η.norm_sub_one (A.gal σ))] with n a b θ ⟨μ, c, e⟩
  have e : ‖(μ σ).1 - 1‖ = ‖θ.toC (A.gal σ) - 1‖ := by rw [e, ← P.norm_toCp_eq, map_sub, map_one]; rfl
  rw [IwasawaFamilies.toC_mul, IwasawaFamilies.toC_mul, ← mul_sub, norm_mul, Char.norm_toC, one_mul, IwasawaFamilies.norm_eq (b := θ.toC (A.gal σ) - 1), ← e]
  exacts [(a μ c).le, by rw [sub_sub_sub_cancel_left, norm_sub_rev, ← e]; exact b μ c]

theorem bound_eq (n j : ℕ) : bound p n j = size p n (-j) / ‖(j ! : ℂ_[p])‖ := by
  rw [bound, size, show (n * (1 - 2 * -j) : ℤ) = (n + 2 * n * j : ℕ) by push_cast; ring, zpow_natCast, pow_add, pow_mul, pow_mul,
    Real.sq_sqrt p.cast_nonneg, ← P.norm_toCp_eq, map_natCast]

open Classical in
set_option maxHeartbeats 600000 in
theorem lower_all {s : Emb p K → Γ p} (hs : ∀ τ, Rec.emb K (s τ) = τ) {χ : Rec.Char p 𝒢} {j : Emb p K → ℕ}
    (hk : HasIntegerWeights ((A.eps / χ).on A.art) fun τ => j τ + 1) {c : ℝ} (c1 : c < 1) : ∀ᶠ n in atTop, ∀ {θ μ}, IsDeep A n θ → IsLoc A (χ * θ) μ →
      ∃ e : Emb p K → _, (∀ k, IsInt A (e k)) ∧ c ≤ (∏ τ, (bound p n (j τ))⁻¹) * ‖(Matrix.of fun τ k => expStar z μ (s τ) (e k (χ * θ))).det‖ := by
  obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℚ_[p] K = m := ⟨_, rfl⟩
  obtain ⟨R⟩ := A.exists_pres hm
  have q := (Fintype.equivFinOfCardEq (card_emb.trans hm)).symm
  have bij : Function.Bijective (Rec.emb K ∘ s ∘ q) := by simpa only [Function.comp_def, hs] using q.bijective
  obtain ⟨a, far⟩ := exists_far_char A
  obtain ⟨e, u, he, u1, star⟩ := exists_star A z a a
  obtain ⟨C, hW, hC, det⟩ := A.exists_det z U bij
  obtain ⟨v, -, v1, unit⟩ := A.exists_unit z U R bij hW hC
  choose d mem hd using fun g : Fin m → Rec.comm K => det (g ·) fun i => (g i).2
  obtain ⟨f, span, hf⟩ := UnitDeterminants.exists_chart R (fun g => ⟨d g, mem g⟩) hd a a
  have big (ψ) : ∃ g, ‖f.1 ψ‖ ≤ ‖d g ψ‖ := by
    clear hf
    induction span using Submodule.span_induction with
    | mem x h => obtain ⟨g, rfl⟩ := h; exact ⟨g, le_rfl⟩
    | zero => exact ⟨1, by simp⟩
    | add x y _ _ a b => exact (le_max_iff.1 (norm_add_le_max (x.1 ψ) (y.1 ψ))).elim (fun l => a.imp fun _ => l.trans) fun l => b.imp fun _ => l.trans
    | smul c x _ a => exact a.imp fun g l => (norm_mul_le_of_le (iwasawaFunctionRing₂.norm_le c.2 ψ) l).trans_eq (one_mul _)
  obtain ⟨r, r1, r0, le⟩ := ((eventually_gt_nhds one_pos).and
    ((show Continuous fun r : ℝ => (r * r) ^ m * (r ^ m * r) by fun_prop).tendsto 1 |>.eventually_const_le (u := c) (by simpa))).exists_lt
  filter_upwards [far r r1 χ 1, far r r1 χ A.eps, far r r1 (A.eps / χ) 1, far r r1 (A.eps / χ) A.eps, norm_invGamma A z U hk] with n f1 f2 f3 f4 gauss θ μ deep hμ
  have inv : IsDeep A n θ⁻¹ := let ⟨μ, c, e⟩ := deep; ⟨_, c.inv, fun g => congrArg Inv.inv (e g)⟩
  specialize f1 deep; specialize f2 deep; specialize f3 inv; specialize f4 inv
  obtain ⟨ν, cy, hν⟩ := inv
  specialize gauss _ ν cy hν
  have hk : HasIntegerWeights ((A.eps / χ * θ⁻¹).on A.art) fun τ => j τ + 1 := by
    obtain ⟨k, e⟩ := cy.finite
    filter_upwards [hk, A.hasIntegerWeights_of_finite (θ := θ⁻¹) (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, NeZero.pos _,
      ContinuousMonoidHom.ext (A.gal_surj.forall.2 fun g => by rw [ContinuousMonoidHom.pow_apply, ← hν, e g g.2]; rfl)⟩)] with x a b
    rw [UnitDeterminants.on_mul, a, b]; simp [algChar]
  rw [← div_eq_mul_inv, div_div] at hk f3 f4 gauss
  rw [IwasawaFamilies.toC_one] at f1 f3
  choose h ex using fun i => A.exists_isExp z hk (s := s (q i)) (by simp)
  have E : A.IsExps z _ _ (s ∘ q) h := ⟨hk, ex⟩
  have dn : r * r ≤ ‖den A a a (χ * θ)‖ := by rw [den, norm_mul]; gcongr
  obtain ⟨w, wedge, eq⟩ := unit _ _ h (fun e => r0.not_ge (by simpa [e] using f4)) E
  obtain ⟨g, hg⟩ := big (A.eps / (χ * θ))
  rw [hf _ _ h w E wedge, eq, hd g _ _ h E] at hg
  simp only [norm_mul, norm_pow, v1, mul_one] at hg
  have gam : ‖C‖ * ‖gammaStar z U ((A.eps / (χ * θ)).on A.art) fun τ => j τ + 1‖ = ∏ τ, (bound p n (j τ))⁻¹ := by
    rw [gammaStar, norm_mul, gauss, ← mul_assoc, ← mul_assoc, hC, one_mul, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [bound_eq, inv_div, div_eq_inv_mul ‖_‖, size, size, ← zpow_neg, show (-((j τ : ℤ) + 1)).toNat = 0 by omega]
    congr 2
    exacts [by ring, by simp]
  refine ⟨fun k => e (g (q.symm k)), fun _ => he _, le.trans ?_⟩
  have := Matrix.det_mul_column (fun i => u (s (q i)) * den A a a (χ * θ)) (.of fun i j => h i (g j))
  rw [← Matrix.det_submatrix_equiv_self q, ← gam]
  simp only [Matrix.submatrix, Matrix.of_apply, q.symm_apply_apply, star hμ (norm_pos_iff.1 ((mul_pos r0 r0).trans_le dn)) hk (ex _)] at this ⊢
  simp only [this, norm_mul, norm_prod]
  have u1 (s) : 1 ≤ ‖u s‖ := (u1 s).elim fun v e => by simpa [e] using norm_mul_le_of_le (iwasawaFunctionRing₂.norm_le v.2 1) (le_refl ‖u s‖)
  have : (r * r) ^ m ≤ ∏ x, ‖u (s (q x))‖ * ‖den A a a (χ * θ)‖ := by
    rw [← Fin.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => dn.trans (le_mul_of_one_le_left (norm_nonneg _) (u1 _))
  rw [mul_left_comm (‖C‖ * _)]
  grw [← hg]; gcongr

end ArtinSoluble.C.Deep
