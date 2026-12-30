import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.PartialFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CharacterChoice

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Equation
open GeneralLinearForms.LanglandsGroupStatements hiding st st_diff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.SelbergMembership_one (st st_diff st_ne invGammaProd_differentiable invGammaProd_ne_zero_of_re_pos)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu IsTrivialAtInfinityAndOn₂)
open GeneralLinearForms.GodementJacquetLocalFactors (IsComponent GLv IsStandard)
open GeneralLinearForms.Proofs₂.AsaiTwistBound (isChar_mul)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {S : Finset (Pl K)} {u : Pl K}

def Good (D : (Ad K)ˣ) (Y : RealIsobaricSum K) (γ : Sys K) (u : Pl K) (σ : ℂ) (Ψ Ψ' : ℂ → ℂ) : Prop := Differentiable ℂ Ψ ∧ (∀ s, Ψ s ≠ 0) ∧
  ∀ s, EpsilonFactors₂.eul' u (lr γ u) (qs u s) * Ψ' (1 - s) = σ * epsilon Y D u s * (eulerFactorPolynomial (lr γ u) (qs u s) * Ψ s)

theorem side {D C Y γ p μ k H P} (h : Partial S D C Y γ p μ k H P) {T} (sub : T ⊆ S) {Ψ Ψ' : Pl K → ℂ → ℂ} {σ : Pl K → ℂ} (hT : ∀ u ∈ T, Good D Y γ u (σ u) (Ψ u) (Ψ' u))
    {Z A B : ℂ → ℂ} {n : ℕ} (hZ : ∀ s : ℂ, n + 1 ≤ s.re → Z s = A s * partialL S p s * ∏ u ∈ S, Ψ u s ∧ Z (1 - s) = B s * partialL S (fun u => (p u).map conj) s * ∏ u ∈ S, Ψ' u s) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ Λ 3 ≠ 0 ∧ (∀ s : ℂ, n + 2 < s.re → P s * Z s = A s * Λ s * ig μ s * ∏ u ∈ S \ T, eulerFactorPolynomial (lr γ u) (qs u s) * Ψ u s) ∧
      ∀ s : ℂ, s.re < -(n + 2) → P s * Z s * (I ^ k * C s * ∏ u ∈ S \ T, epsilon Y D u s) =
        B (1 - s) * Λ s * st (ig μ) s * (∏ u ∈ T, σ u) * ∏ u ∈ S \ T, EpsilonFactors₂.eul' u (lr γ u) (qs u s) * Ψ' u (1 - s) := by
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨fun s => H s * ∏ u ∈ T, eulerFactorPolynomial (lr γ u) (qs u s) * Ψ u s, h.dH.mul (Differentiable.fun_finsetProd fun u hu => (G.eul_diff u _).mul (hT u hu).1), mul_ne_zero (fun z => ?_) ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact mul_ne_zero (h.ne 3 (by norm_num)).2 (h.ne 3 (by norm_num)).1 ((h.left 3 (by norm_num)).trans (by simp [z]))
  · rw [Finset.prod_mul_distrib]
    exact mul_ne_zero (G.prod_eulerFactor_ne_zero (fun u _ => h.roots u) (by norm_num)) (Finset.prod_ne_zero_iff.2 fun u hu => (hT u hu).2.1 3)
  · have e := h.left s (by linarith)
    rw [(hZ s (by linarith)).1]
    simp only [← Finset.prod_sdiff sub, Finset.prod_mul_distrib] at e ⊢
    linear_combination (A s * (∏ u ∈ S \ T, Ψ u s) * ∏ u ∈ T, Ψ u s) * e
  · have e := h.right s (by linarith)
    have z := (hZ (1 - s) (by simp; linarith)).2
    have g := Finset.prod_congr rfl fun u hu => (hT u hu).2.2 s
    rw [sub_sub_cancel] at z
    rw [z]
    apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun u hu => h.eps u (sub hu) s)
    simp only [← Finset.prod_sdiff sub, Finset.prod_mul_distrib] at e g ⊢
    linear_combination (B (1 - s) * (∏ u ∈ S \ T, Ψ' u (1 - s)) * ∏ u ∈ T, Ψ' u (1 - s)) * e +
      (B (1 - s) * H s * st (ig μ) s * (∏ u ∈ S \ T, Ψ' u (1 - s)) * ∏ u ∈ S \ T, EpsilonFactors₂.eul' u (lr γ u) (qs u s)) * g

theorem centre (ht : St_twists K) {f : Form K} {η} (hη : IsCentre f η) {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv u f.n) V} {i} (c : IsComponent f π i) (z x) :
    π (blockScalarDiagonal f.n z) x = cu η u z • x := by
  obtain ⟨L, hL⟩ := exists_standard' K
  by_cases h : x = 0
  · simp [h]
  refine sub_eq_zero.1 (by_contra fun e => (c.cl _ e).1.ne (funext fun g => ?_))
  rw [map_sub, map_smul, Pi.sub_apply, c.comm, (ht L hL).1 f η _ u z g hη (c.cl x h)]
  simp

theorem central (ht : St_twists K) {f : Form K} {η} (hη : IsCentre f η) {ψ : AddChar (kv u) ℂ} {W} (h : W ∈ model f ψ) : Central (loc η u) W := by
  obtain ⟨V, π, c, Λ, x, -, rfl⟩ := h
  intro z g
  rw [WeightedShifting.coef, map_mul, Module.End.mul_apply, centre ht hη c, map_smul]
  rfl

theorem models (hm : St_models K) {L : Place u} (hL : IsStandard L.μ L.ψ) {f f' : Form K} (hf : Eigen f) (hf' : Eigen f') : ∃ W W', W ≠ 0 ∧ W' ≠ 0 ∧ translates W = model f L.ψ ∧ translates W' = model f' L.ψ⁻¹ ∧
    IsWhittaker L.ψ W ∧ IsWhittaker L.ψ⁻¹ W' ∧ (Premises K → rankinSelbergData (model f L.ψ) (model f' L.ψ⁻¹) ⊆ rankinSelbergData {W | IsWhittaker L.ψ W ∧ L.Tempered W} {W | IsWhittaker L.ψ⁻¹ W ∧ L.Tempered W}) := by
  have a := hm u L hL f hf 1
  have b := hm u L hL f' hf' (-1)
  simp only [mulShift_one', mulShift_neg_one] at a b
  obtain ⟨⟨W, w, w0⟩, -, a⟩ := a
  obtain ⟨⟨W', w', w0'⟩, -, b⟩ := b
  exact ⟨W, W', w0, w0', (a W w).2.1 w0, (b W' w').2.1 w0', (a W w).1, (b W' w').1, fun h d hd =>
    ⟨⟨(a _ hd.1).1, (a _ hd.1).2.2 h.1 h.2.1 h.2.2.2.1.1.1⟩, ⟨(b _ hd.2.1).1, (b _ hd.2.1).2.2 h.1 h.2.1 h.2.2.2.1.1.1⟩, hd.2.2⟩⟩

theorem deep (hs : St_stable K) (hm : St_models K) (ht : St_twists K) {L : Place u} (hL : IsStandard L.μ L.ψ) {f f' : Form K} (le : f'.n ≤ f.n) (hf : Eigen f) (hf' : Eigen f') {ω ω'}
    (hω : IsCentre f ω) (hω' : IsCentre f' ω') : ∃ ε > (0 : ℝ), ∀ D Y γ δ χ Y' γ', Y.rank = f.n * f'.n → Twists L D Y γ (ω ^ f'.n * ω' ^ f.n) δ χ Y' γ' →
      (∃ c e, ‖e.val‖ ≤ min ε δ ∧ L.Deep (cu χ u) c e) → ∃ d ∈ rankinSelbergData (model f L.ψ) (twist (cu χ u) '' model f' L.ψ⁻¹), L.Vanishes d ∧
      Good D Y' γ' u ((cu ω' u (-1) * cu χ u (-1) ^ f'.n) ^ (f.n - 1)) (zeta L.μ L.ϖ f.n (d.left le)) (zeta L.μ L.ϖ f.n (d.right L.μ L.ψ)) := by
  obtain ⟨W, W', w0, w0', e, e', w, w', -⟩ := models hm hL hf hf'
  obtain ⟨ε, ε0, h⟩ := hs u L _ _ le _ _ W W' f'.pos w w' (central ht hω (e ▸ self_mem_translates W)) (central ht hω' (e' ▸ self_mem_translates W')) w0 w0'
  refine ⟨ε, ε0, fun D Y γ δ χ Y' γ' r t ⟨c, x, hx, hd⟩ => ?_⟩
  obtain ⟨d, d1, d2, a, a0, k, hk⟩ := h (loc χ u) c x hd (hx.trans (min_le_left _ _))
  rw [e, e'] at d1
  refine ⟨d, d1, d2, ?_, fun s => ?_, fun s => ?_⟩
  · rw [funext fun s => (hk s).1]
    exact (differentiable_residueCardCpow.zpow (.inl residueCardCpow_ne)).const_mul _
  · rw [(hk s).1]
    exact mul_ne_zero a0 (zpow_ne_zero _ (residueCardCpow_ne s))
  · have := t.deep c x s hd (hx.trans (min_le_right _ _))
    rw [r, show cu (ω ^ f'.n * ω' ^ f.n) u c = cu ω u c ^ f'.n * cu ω' u c ^ f.n from rfl] at this
    rw [(hk s).1, (hk s).2]
    simp only [coe_loc]
    linear_combination -((cu ω' u (-1) * cu χ u (-1) ^ f'.n) ^ (f.n - 1) * (a * qs u s ^ k)) * this

end Equation
open Equation GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements hiding st st_diff
open GeneralLinearForms.Proofs₂.SelbergMembership_one (st st_diff st_ne invGammaProd_differentiable invGammaProd_ne_zero_of_re_pos)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.GammaMultiplicativity (cu IsTrivialAtInfinityAndOn₂)
open GeneralLinearForms.Proofs₂.AsaiTwistBound (isChar_mul)

theorem s_equation (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h6 : St_stable K) (h7 : St_monomials K) (h8 : St_series K) (h9 : St_models K) (h10 : St_twists K)
    (h12 : St_characters K) (h19 : St_global K) : St_equation K := fun hP v L₀ f f' le ω' Y D hL₀ hf hf' hω' hY hD => by
  obtain ⟨L, hL, rfl⟩ := exists_standard L₀ hL₀
  have hA := hP.2.2.2.1
  obtain ⟨ω, c1, c2, -⟩ := (adelic_analysis_character_statement K).1 f
  have hω : IsCentre f ω := ⟨c1, c2⟩
  choose ε ε0 hε using fun u => deep h6 h9 h10 (hL u) le hf hf' hω hω'
  obtain ⟨δ, δ0, hδ⟩ := (h10 L hL).2 hP.2.2.2.2.2 D f f' ω ω' Y hD hf hf' hω hω' hY
  obtain ⟨dd, hd, d0⟩ := hA.2.1.dif
  have : Infinite (Pl K) := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v', hv'⟩ := exists_ne v
  have ae := eventually_cofinite.1 ((hf.and hf').and (hY.2.and d0))
  obtain ⟨S, χ, θ, sub, vS, hχ, hθ, tr, χ1, un, sg, dp1, dp2⟩ := choice h12 L (fun u => min (ε u) (δ u)) (fun u => lt_min (ε0 u) (δ0 u)) v (insert v' ae.toFinset)
  have off : ∀ u ∉ S, ((∃ a, Sat u f.φ a) ∧ ∃ a, Sat u f'.φ a) ∧ Y.HasIsobaricSatakeParameters u (product f f' u) ∧ dd u = 0 := fun u hu => by_contra fun n =>
    hu (sub (Finset.mem_insert_of_mem (ae.mem_toFinset.2 n)))
  have hS : IsUnramifiedCharacterOff (1 : K) S := ⟨one_ne_zero, fun D hD u hu => by rw [hd D hD, (off u hu).2.2]; simp⟩
  choose! z₁ hz₁ using fun u hu => (un u hu).1
  choose! z₂ hz₂ using fun u hu => (un u hu).2
  obtain ⟨Y₁, γ₁, y1, r1, s1, t1⟩ := hδ χ hχ
  obtain ⟨Y₂, γ₂, y2, r2, s2, t2⟩ := hδ _ (isChar_mul hχ hθ)
  have r : Y.rank = f.n * f'.n := by
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset S
    rw [← r1, ← Proofs₂.ExactTransfers_c1F.card_sat _ _ _ (s1 u _ _ (off u hu).2.1 (hz₁ u hu)), Multiset.card_map, Proofs₂.ExactTransfers_c1F.card_sat _ _ _ (off u hu).2.1]
  obtain ⟨C, C0, hC⟩ := exists_partial hA hP.2.2.2.2.1 hD hS (f.n * f'.n)
  obtain ⟨μ₁, k₁, H₁, P₁, p1⟩ := hC Y₁ γ₁ _ y1 r1 fun u hu => s1 u _ _ (off u hu).2.1 (hz₁ u hu)
  obtain ⟨μ₂, k₂, H₂, P₂, p2⟩ := hC Y₂ γ₂ _ y2 r2 fun u hu => s2 u _ _ (off u hu).2.1 (hz₂ u hu)
  obtain ⟨A, B, A0, hG⟩ := h19 hA.1.1 L hL f f' le S _ _ χ (fun u hu => FunctorialLifts₂.HasSatakeParameterAt.sat (off u hu).1.1) (fun u hu => FunctorialLifts₂.HasSatakeParameterAt.sat (off u hu).1.2) hS hχ fun u hu => (un u hu).1
  have (u : Pl K) : Nonempty (Datum u f.n f'.n) := ⟨⟨0, 0, 0⟩⟩
  choose! d₁ a1 b1 g1 using fun u hu => hε u D Y _ _ _ _ _ r (t1 u) (dp1 u hu)
  choose! d₂ a2 b2 g2 using fun u hu => hε u D Y _ _ _ _ _ r (t2 u) (dp2 u hu)
  obtain ⟨Z₂, dZ₂, hZ₂⟩ := hG θ z₂ d₂ hθ tr hz₂ a2 ⟨v, vS, b2 v vS⟩
  obtain ⟨Λ₂, dΛ₂, -, l2, m2⟩ := side p2 subset_rfl g2 (Z := Z₂) (A := A) (B := B) (n := f.n) (by simpa only [Multiset.map_map, product, Function.comp_def] using hZ₂)
  have Z0 : Z₂ (f.n + 1) ≠ 0 := by
    rw [(hZ₂ _ (by simp)).1]
    exact mul_ne_zero (mul_ne_zero A0 (p2.ne _ (by simpa using f.pos)).1) (Finset.prod_ne_zero_iff.2 fun u hu => (g2 u hu).2.1 _)
  obtain ⟨e1, e2⟩ := (t1 v).one χ1
  obtain ⟨W, W', w0, w0', ew, ew', w, w', tm⟩ := models h9 (hL v) hf hf'
  set β := lr (product f f') v
  set σ := ∏ u ∈ S.erase v, (cu ω' u (-1) * cu χ u (-1) ^ f'.n) ^ (f.n - 1) with hσ
  have cu0 {η : (Ad K)ˣ →* ℂ} (h : IsChar η) u x : cu η u x ≠ 0 := norm_ne_zero_iff.1 ((h.abs _).trans_ne one_ne_zero)
  have σ0 : σ ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ (mul_ne_zero (cu0 hω'.1 _ _) (pow_ne_zero _ (cu0 hχ _ _)))
  have eσ : ∏ u ∈ S, (cu ω' u (-1) * cu (χ * θ) u (-1) ^ f'.n) ^ (f.n - 1) = cu ω' v (-1) ^ (f.n - 1) * σ := by
    simp only [cu_mul_character, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, sg, hσ, one_pow, mul_one]
    rw [← Finset.mul_prod_erase S _ vS, ← Finset.mul_prod_erase S (fun u => cu χ u (-1)) vS, χ1, Pi.one_apply]
    ring
  simp only [Finset.sdiff_self, Finset.prod_empty, eσ, mul_one] at l2 m2
  have ser := fun d hd => (h8 v (L v) _ _ le f'.pos).2 d (tm hP hd)
  have dg : Differentiable ℂ fun s => I ^ k₁ / I ^ k₂ * cu ω' v (-1) ^ (f.n - 1) * epsilon Y D v s := (epsilon_diff Y D v).const_mul _
  have key : ∀ d ∈ rankinSelbergData (model f (L v).ψ) (model f' (L v).ψ⁻¹), ∀ s : ℂ, 0 < s.re → s.re < 1 →
      I ^ k₁ / I ^ k₂ * cu ω' v (-1) ^ (f.n - 1) * epsilon Y D v s * (eulerFactorPolynomial β (qs v s) * zeta (L v).μ (L v).ϖ f.n (d.left le) s) * ig μ₁ s * st (ig μ₂) s =
      st (ig μ₁) s * ig μ₂ s * (EpsilonFactors₂.eul' v β (qs v s) * zeta (L v).μ (L v).ϖ f.n (d.right (L v).μ (L v).ψ) (1 - s)) := fun d hd => by
    obtain ⟨Z₁, dZ₁, hZ₁⟩ := hG 1 z₁ (Function.update d₁ v d) isChar_one (fun _ _ => rfl) (by rwa [mul_one]) (fun u hu => by
      rw [mul_one]
      by_cases e : u = v
      · subst e
        rw [Function.update_self, χ1]
        exact ⟨hd.1, ⟨_, hd.2.1, funext fun g => mul_one _⟩, hd.2.2⟩
      · rw [Function.update_of_ne e]
        exact a1 u (Finset.mem_erase.2 ⟨e, hu⟩)) ⟨v', sub (by simp), by
        rw [Function.update_of_ne hv']
        exact b1 v' (Finset.mem_erase.2 ⟨hv', sub (by simp)⟩)⟩
    obtain ⟨Λ₁, dΛ₁, Λ0, l1, m1⟩ := side p1 (S.erase_subset v) (Ψ := fun u => zeta (L u).μ (L u).ϖ f.n ((Function.update d₁ v d u).left le))
      (Ψ' := fun u => zeta (L u).μ (L u).ϖ f.n ((Function.update d₁ v d u).right (L u).μ (L u).ψ)) (fun u hu => by
        simpa only [Function.update_of_ne (Finset.ne_of_mem_erase hu)] using g1 u hu) (Z := Z₁) (A := A) (B := B) (n := f.n) (by simpa only [Multiset.map_map, product, Function.comp_def] using hZ₁)
    simp only [Finset.sdiff_erase_self vS, Finset.prod_singleton, Function.update_self, e1, e2, ← hσ] at l1 m1
    obtain ⟨-, -, a, -, ha⟩ := ser d hd (d.left le) (by simp)
    obtain ⟨-, -, b, -, hb⟩ := ser d hd (d.right (L v).μ (L v).ψ) (by simp)
    refine cross (σ := f.n + 2) (by positivity) ((p1.dP.mul dZ₁).mul dΛ₂) (dZ₂.mul (p2.dP.mul dΛ₁)) (mul_ne dZ₂ (p2.dP.mul dΛ₁) ⟨_, Z0⟩ ⟨3, mul_ne_zero (p2.ne 3 (by norm_num)).2 Λ0⟩) dg
      (invGammaProd_differentiable μ₁) (invGammaProd_differentiable μ₂) (st_diff (invGammaProd_differentiable μ₁)) (st_diff (invGammaProd_differentiable μ₂)) ((G.eul_diff v β).differentiableOn.mul (series_diff ha))
      (Q := fun s => EpsilonFactors₂.eul' v β (qs v s) * zeta (L v).μ (L v).ϖ f.n (d.right (L v).μ (L v).ψ) (1 - s)) (.mul ?_ ?_) (fun s hs => ?_) fun s hs => ?_
    · simp only [← EpsilonFactors₂.Loc.conj_euler_residueCpow_reflect]
      exact (st_diff (G.eul_diff v β)).differentiableOn
    · exact (series_diff hb).comp (differentiable_id.const_sub 1).differentiableOn fun s (hs : s.re < 1) => by simpa using hs
    · simp only [Pi.mul_apply]
      linear_combination Λ₂ s * ig μ₂ s * l1 s hs - Λ₁ s * ig μ₁ s * (eulerFactorPolynomial β (qs v s) * zeta (L v).μ (L v).ϖ f.n (d.left le) s) * l2 s hs
    · simp only [Pi.mul_apply]
      have i0 := zpow_ne_zero k₂ I_ne_zero
      apply mul_left_cancel₀ (mul_ne_zero i0 (mul_ne_zero (C0 s) σ0))
      have := mul_div_cancel₀ (I ^ k₁) i0
      linear_combination Λ₂ s * st (ig μ₂) s * cu ω' v (-1) ^ (f.n - 1) * σ * m1 s hs -
        Λ₁ s * st (ig μ₁) s * σ * (EpsilonFactors₂.eul' v β (qs v s) * zeta (L v).μ (L v).ϖ f.n (d.right (L v).μ (L v).ψ) (1 - s)) * m2 s hs +
        C s * σ * P₁ s * Z₁ s * Λ₂ s * cu ω' v (-1) ^ (f.n - 1) * epsilon Y D v s * st (ig μ₂) s * this
  obtain rfl : μ₁ = μ₂ := by
    obtain ⟨⟨d, hd, h⟩, -⟩ := h7 v (L v) _ _ le W W' 0 f'.pos w w' w0 w0'
    rw [ew, ew'] at hd
    obtain ⟨-, -, b, -, hb⟩ := ser d hd (d.right (L v).μ (L v).ψ) (by simp)
    refine shifts p1.shifts p2.shifts dg (fun s => mul_ne_zero (mul_ne_zero (div_ne_zero (zpow_ne_zero _ I_ne_zero) (zpow_ne_zero _ I_ne_zero)) (pow_ne_zero _ (cu0 hω'.1 _ _))) (e2 ▸ p1.eps v vS s))
      (div_pos Real.two_pi_pos (Real.log_pos (one_lt_q (v := v)))) (fun s hs => ?_) (fun j s s0 s1 => ?_) (key d hd)
    · simpa [h, e1] using G.prod_eulerFactor_ne_zero (S := {v}) (fun u _ => p1.roots u) hs
    · have q1 := qs_periodic (v := v) j s
      have q2 := qs_periodic (v := v) (-j) (1 - s)
      rw [Int.cast_natCast] at q1
      rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_mul, ← sub_eq_add_neg, sub_sub] at q2
      have := hb (1 - (s + j * (2 * Real.pi / Real.log (q v) : ℝ) * I)) (by rw [sub_re, add_re, mul_I_re, ← ofReal_natCast, ← ofReal_mul, ofReal_im]; simpa using s1)
      rw [q2] at this
      simp only [h, q1, this.unique (hb (1 - s) (by simpa using s1)), and_self]
  obtain rfl : k₁ = k₂ := Int.cast_injective (p1.sum.symm.trans p2.sum)
  intro d hd s s0 s1
  have := key d hd s s0 s1
  rw [div_self (zpow_ne_zero _ I_ne_zero)] at this
  apply mul_left_cancel₀ (mul_ne_zero (invGammaProd_ne_zero_of_re_pos μ₁ p1.shifts s s0) (st_ne (invGammaProd_ne_zero_of_re_pos μ₁ p1.shifts) s s1))
  linear_combination -this

end GeneralLinearForms.Pairs
