import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Divisibility
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.AuxiliaryPrime
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.InverseTranspose
import Gln.GaussianModel.AllRanks.CuspForms.CentralCharacter

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open SteinbergForms.Analysis.Standard (hasProd_euler)
open scoped Classical SchwartzMap ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable {n o : ℕ} {δ : ℝ} {S V : Finset (Place E)} {α : Place E → Fin n → ℂ} {f : GA n E → ℂ} {L : ℂ → ℂ} {s : ℂ}

def twisted (α : Place E → Fin n → ℂ) (τ : ℝ) (v : Place E) (i : Fin n) : ℂ := (pnorm v : ℂ) ^ (-(τ * .I) : ℂ) * α v i

theorem isForm_twisted (c : IsForm S α f) (τ : ℝ) : IsForm S (twisted α τ) fun g => power (τ * .I) g * f g := by
  refine .of_hecke ⟨(continuous_power _).mul c.1.1, by simpa [norm_power] using c.bounded, by simp [power_mul, c.left], fun k p q g => ?_⟩
    (fun v o k m g => by simpa using (satake_power (c.satake v o) (τ * .I) 1 g).right 1 k m)
    fun v o j g => by simpa only [one_mul, map_one, mul_one] using! (satake_power (c.satake v o) (τ * .I) 1 g).sum j 1
  simp only [power, detPos_mul, Edge.detPos_unipotent, integral_const_mul, c.cuspidal k p q, mul_zero]

theorem IsPartialLFunction₂.twist (h : IsPartialLFunction₂ S α L) (τ : ℝ) : IsPartialLFunction₂ S (twisted α τ) fun z => L (z + τ * .I) := by
  have t (v) (o : v ∉ S) (i) : ‖twisted α τ v i‖ = 1 := by simp [twisted, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).pos, h.tempered v o]
  refine ⟨t, h.entire.comp (by fun_prop), fun z l => (h.eq _ (by simpa)).trans <|
    (hasProd_euler h.tempered (one_lt_shift.2 (by simpa))).unique ((hasProd_euler t (one_lt_shift.2 l)).congr_fun fun v => ?_)⟩
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [twisted, mul_comm _ (α v i), mul_assoc, ← Complex.cpow_add _ _ (pnorm_ne_zero _)]
  congr 4; ring

theorem exists_twist (c : IsForm S α f) (ne : f ≠ 0) : ∃ τ, ∀ f, IsForm S (twisted α τ) f → ∀ t g, f (scale t * g) = f g := by
  obtain rfl | nz := eq_or_ne n 0
  · exact ⟨0, fun f _ _ _ => congrArg f (Subsingleton.elim ..)⟩
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨τ, e⟩ := exists_frequency S α
  have : (Module.finrank ℚ E : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨-τ / (n * Module.finrank ℚ E), fun f' d t x => mul_left_cancel₀ (mul_ne_zero (power_ne_zero _ g) ne)
    (((isForm_twisted c _).exchange d _ g x).symm.trans (congrArg (· * _) ?_))⟩
  rw [← scale, e f c, power_mul, mul_mul_mul_comm, power, ← Complex.exp_add, detPos_scale]
  convert one_mul _
  convert Complex.exp_zero
  push_cast; field_simp; ring

theorem IsPartialLFunction₂.isRoot (h : IsPartialLFunction₂ S α L) (two : 2 ≤ n) (c : IsForm S α f) (d : Decays f) (e : ∀ t g, f (scale t * g) = f g) (l : n / 2 < s.re)
    (z : (o + 1 : ℕ) ≤ analyticOrderAt L s) : IsRoot (fun g => f (dual g)) (n - s) o where
  cusp := c.1.dual
  decays := d.dual
  central t g := by rw [map_mul, dual_scale, e]
  euler := h.inv.hasEuler two c.dual
  euler_dual := h.hasEuler two c
  vanishes := (h.vanishes two c l z).reflect two c.1

def IsGood (V : Finset (Place E)) (Ψ : Mat n n E → ℂ) : Prop := IsBruhat Ψ ∧ ∃ (φ : 𝓢(RealMat n n E, ℂ)) (S : _), IsInside φ ∧ IsCut φ S V (tilde Ψ)

def leading (Ψ : Mat n n E → ℂ) (f : GA n E → ℂ) (s : ℂ) (o : ℕ) (g : GA n E) : ℂ := iteratedDeriv (o + 1) (op Ψ · f g) s

theorem IsProduct.eventually_isCut {φ} {F : Mat n n E → ℂ} (p : IsProduct φ F) : ∀ᶠ T in atTop, ∀ c : ℂ, IsCut φ T ∅ fun X => c * F X := by
  filter_upwards [eventually_usual p.1, eventually_usual (bruhat_tilde p.1)] with T u w c
  obtain ⟨b, e⟩ := p.2
  refine ⟨⟨Bruhat.const_mul p.1 c, (c * b ·), fun X => by rw [e, mul_left_comm]⟩, u.const_mul c, ?_, by simp⟩
  rw [show tilde (fun X => c * F X) = fun X => c * tilde F X from funext fun X => transform_const_mul ..]
  exact w.const_mul c

theorem IsPartialLFunction₂.exists_leading (h : IsPartialLFunction₂ S α L) (two : 2 ≤ n) (l : (n - 1) / 2 < s.re) (r : s.re < (n + 1) / 2) (z : analyticOrderAt L s = (o + 1 : ℕ))
    {φ : 𝓢(RealMat n n E, ℂ)} {F} (i : IsInside φ) (p : IsProduct φ F) (u : IsUsual S F) (k : IsNarrow S F) :
    ∀ᶠ T : Finset (Place E) in atTop, ∀ V, (∀ v ∈ V, v ∉ T) → ∃ Ψ, IsGood V Ψ ∧ ∀ f, IsForm S α f → ∀ g,
      leading Ψ (fun g => f (dual g)) (n - s) o g = bad S F (fun x => f (dual g * x)) s := by
  filter_upwards [p.eventually_isCut, eventually_ge_atTop S] with T start sub V far
  have away (v) (m : v ∈ V) : v ∉ S := mt (sub ·) (far v m)
  let Q (z : ℂ) := ∏ v ∈ V, factor v (α v) z * factor v (α⁻¹ v) (n - z)
  have q : Q s ≠ 0 := Finset.prod_ne_zero_iff.2 fun v m => mul_ne_zero (factor_ne_zero (h.tempered v (away v m)) l)
    (factor_ne_zero (h.inv.tempered v (away v m)) (by simp; linarith))
  have low := (le_order_iff h.entire).1 z.ge
  have top : iteratedDeriv (o + 1) L s ≠ 0 := fun e => Nat.not_succ_le_self _ (Nat.cast_le.1 (((le_order_iff h.entire).2 (Nat.forall_lt_succ_right.2 ⟨low, e⟩)).trans z.le))
  obtain ⟨κ, scaled⟩ : ∃ κ, κ * ((-1) ^ (o + 1) * iteratedDeriv (o + 1) L s * Q s) = 1 := ⟨_, inv_mul_cancel₀ (by simp [top, q])⟩
  obtain ⟨G, cut, e⟩ := (start κ).steps two far
  obtain ⟨Ψ, b, rfl⟩ : ∃ Ψ, IsBruhat Ψ ∧ tilde Ψ = G :=
    have b := bruhat_tilde (bruhat_tilde cut.bruhat)
    ⟨_, bruhat_tilde b, funext fun X => by rw [tilde_tilde b, tilde_tilde cut.bruhat, neg_neg]⟩
  refine ⟨Ψ, ⟨b, φ, _, i, cut⟩, fun f c g => ?_⟩
  have d := k.differentiable (c.1.1.comp' (continuous_const_mul (dual g)))
  have : (op Ψ · (fun g => f (dual g)) g) = fun z => (fun z => L z * (Q z * (κ * bad S F (fun x => f (dual g * x)) z))) (n - z) :=
    funext fun z => by
      simp only [op_dual two b c.1.dual, dual_dual, e α f (c.mono sub)]
      rw [op, zeta_const_mul, ← op, h.op_narrow two c p.1 u k]; ring
  generalize bad S _ _ = B at d this ⊢
  rw [leading, this, iteratedDeriv_comp_const_sub _ fun z => L z * (Q z * (κ * B z))]
  beta_reduce
  rw [iteratedDeriv_fun_mul h.entire.contDiff.contDiffAt (Differentiable.contDiff (by fun_prop)).contDiffAt, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j m => by simp [low j (Finset.mem_range.1 m)]]
  simp only [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, smul_eq_mul, Nat.cast_one, sub_sub_cancel]
  linear_combination B s * scaled

theorem IsPartialLFunction₂.exists_pair (h : IsPartialLFunction₂ S α L) (two : 2 ≤ n) (c : IsForm S α f) (ne : f ≠ 0) (l : n / 2 < s.re) (r : s.re < (n + 1) / 2) (z : L s = 0) :
    ∃ T : Finset (Place E), ∀ V, (∀ v ∈ V, v ∉ T) → ∃ (w : ℂ) (o : ℕ) (f f' : GA n E → ℂ) (Ψ Ψ' : _), w.re = n - s.re ∧ IsRoot f w o ∧ IsRoot f' w o ∧
      IsGood V Ψ ∧ IsGood V Ψ' ∧ leading Ψ f w o 1 ≠ 0 ∧ ∀ g, leading Ψ' f' w o (dual g) = conj (leading Ψ f w o g) := by
  wlog big : ∃ g ∈ unitsOff n S, f g ≠ 0 generalizing S L
  · obtain ⟨g, nz⟩ := Function.ne_iff.1 ne
    obtain ⟨T, m, sub⟩ := ((eventually_unitsOff g).and (eventually_ge_atTop S)).exists
    exact this (h.mono sub) (c.mono sub) (by rw [z, zero_mul]) ⟨g, m, nz⟩
  wlog central : ∀ f, IsForm S α f → ∀ t g, f (scale t * g) = f g generalizing α f L s
  · obtain ⟨τ, e⟩ := exists_twist c ne
    simpa using this (s := s - τ * .I) (by simpa [funext_iff, power_ne_zero] using ne) (by simpa) (by simpa) (h.twist τ) (isForm_twisted c τ) (by simpa)
      (by simpa [power_ne_zero] using big) e
  obtain ⟨f, c, d, one⟩ := big.elim fun _ m => c.exists_decays m.1 m.2
  obtain ⟨o, order⟩ : ∃ o : ℕ, analyticOrderAt L s = (o + 1 : ℕ) := by
    obtain ⟨_ | o, e⟩ := ENat.ne_top_iff_exists.1 (h.order_ne_top s)
    exacts [((h.entire.analyticAt s).analyticOrderAt_eq_zero.1 e.symm z).elim, ⟨o, e.symm⟩]
  have c' : IsForm S α fun g => conj (f (dual g)) := ⟨c.1.dual.conjugate, fun v m => by
    simpa [Complex.inv_eq_conj (h.tempered v m _)] using c.dual.conjugate.satake v m⟩
  obtain ⟨δ, p, lt, inside, bump⟩ := ((eventually_lt_nhds one_pos).and ((eventually_isInside E n).and (eventually_bad_ne c (ne_zero_of_eq_one one) s))).exists_gt
  obtain ⟨φ, pos, peak, near⟩ := exists_real_bump (realMat (1 : Mat n n E)) p
  have product := product_cellTest (whole_one (n := n) (S := S)) p
  obtain ⟨narrow, nz⟩ := bump _ (product φ).1.rapid.continuous (norm_cellTest pos) ((cellTest_self p φ).trans peak) fun _ => close_of_cellTest near
  obtain ⟨ψ, i, e⟩ := (inside φ near).exists_dual S lt (s + conj s)
  obtain ⟨C, cpt, sub⟩ := narrow.2
  obtain ⟨T, first, second⟩ := ((h.exists_leading two (by linarith) r order (inside φ near) (product φ) (usual_cellTest whole_one φ) narrow).and
    (h.exists_leading two (by linarith) r order i (product ψ) (usual_cellTest whole_one ψ) ⟨(product ψ).1.rapid.continuous, _, cpt.image continuous_dual,
      fun x m z => ⟨_, sub _ (dual_mem_unitsOff m) (right_ne_zero_of_mul ((e x m).symm.trans_ne z)), rfl⟩⟩)).exists
  refine ⟨T, fun V away => ?_⟩
  obtain ⟨Ψ, good, first⟩ := first V away
  obtain ⟨Ψ', good', second⟩ := second V away
  refine ⟨_, o, _, _, Ψ, Ψ', by simp, h.isRoot two c d (central _ c) l order.ge, h.isRoot two c' d.dual.conjugate (central _ c') l order.ge, good, good',
    by rwa [first f c, map_one], fun g => ?_⟩
  rw [first f c, second _ c', bad, bad, ← integral_conj]
  conv_rhs => rw [← preserving_dual.setIntegral_preimage_emb embedding_dual,
    show dual ⁻¹' (unitsOff n S : Set (GA n E)) = unitsOff n S from Set.ext fun x => ⟨dual_mem_unitsOff (g := dual x), dual_mem_unitsOff⟩]
  refine setIntegral_congr_fun isOpen_unitsOff.measurableSet fun x m => ?_
  have : conj (cellTest φ S δ 1 (dual x).1) = cellTest φ S δ 1 (dual x).1 := by rw [← norm_cellTest pos, Complex.conj_ofReal]
  simp only [e x m, map_mul, this, dual_dual, ← mul_assoc, ← power_add, power_dual]
  simp [power, ← Complex.exp_conj]

end Grand.Jacquet
