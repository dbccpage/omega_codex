import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H ProPGrothendieck.CurveTowers.W.X
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {V : OpenSubgroup X.F} {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
theorem ev_inv_of_ne_zero {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) {y : X.E} {c : X.k} (h : X.HasValueAtPlace₈ W y c) (c0 : c ≠ 0) : X.HasValueAtPlace₈ W y⁻¹ c⁻¹ := by
  obtain ⟨-, -, -, l, z⟩ := l3_ev w h h
  have v1 : W.valuation y = 1 := le_antisymm l (not_lt.1 fun k => c0 (z.1 k))
  have y0 : y ≠ 0 := fun e => by simp [e] at v1
  have a0 : algebraMap X.k X.E c ≠ 0 := (map_ne_zero _).2 c0
  have e : y⁻¹ - algebraMap X.k X.E c⁻¹ = -(y - algebraMap X.k X.E c) * y⁻¹ * algebraMap X.k X.E c⁻¹ := by
    rw [map_inv₀]
    field
  rw [CharPTower.HasValueAtPlace₈, e, map_mul, map_mul, Valuation.map_neg, map_inv₀, v1, inv_one, mul_one]
  exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (SurfaceActionLimitTower.A.place_algebraMap_mem w _))).trans_lt h
theorem fixed_smul_of_normal (nV : V.toSubgroup.Normal) (γ : X.F) {f : X.E} (hf : X.IsFixedBySubgroup₆ V f) : X.IsFixedBySubgroup₆ V (γ • f) := fun ν hν => by
  have k := nV.conj_mem ν hν γ⁻¹
  rw [inv_inv] at k
  have e := congrArg (γ • ·) (hf _ k)
  simp only [smul_smul] at e
  rw [smul_smul, ← e]
  congr 1
  group
namespace x6H
variable (H : x6H X V S σ β)
include H
theorem iv {y : X.E} (hy : X.IsFixedBySubgroup₆ V y) : β y⁻¹ = (β y)⁻¹ := by
  obtain ⟨R, r⟩ := l4_R H.be
  have := map_inv₀ R ⟨y, hy⟩
  rwa [r, r] at this
theorem lg (nV : V.toSubgroup.Normal) (γ : X.F) {m : X.E} (h : m ∈ LogFormsWithPolesInOrbits X V S ⊤) : γ • m ∈ LogFormsWithPolesInOrbits X V S ⊤ := by
  obtain ⟨⟨f, hf, rfl⟩, reg⟩ := h
  refine ⟨⟨γ • f, fixed_smul_of_normal nV γ hf, by rw [smul_div₀', H.ok.2.2.2.2.2.1]⟩, fun W o s hs => ?_⟩
  have o' : PlaceCondition X ⊤ S (γ⁻¹ • W) := ⟨place_smul₂ o.1 _, fun i δ _ e => o.2 i (γ * δ) trivial (by rw [mul_smul, e, smul_inv_smul])⟩
  have := ValuationSubring.mem_inv_pointwise_smul_iff.1 (reg _ o' s (extendsImageOnConstants_smul γ⁻¹ hs))
  rwa [smul_div₀', ← H.ok.2.2.2.2.2.1 γ s, hs.2.1 γ trivial] at this
theorem eq (nV : V.toSubgroup.Normal) (gen : ∀ a, X.IsFixedBySubgroup₆ V a → a ∈ adjoin X.k {z | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, z = m / m'}) (γ : X.F) {a : X.E} (ha : X.IsFixedBySubgroup₆ V a) :
    β (γ • a) = γ • β a := by
  have main : ∀ x ∈ adjoin X.k {z | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, z = m / m'}, x ∈ subfieldOfSubgroup V.toSubgroup ∧ β (γ • x) = γ • β x := fun x hx => by
    induction hx using adjoin_induction with
    | mem x hx =>
      obtain ⟨m, hm, m', hm', rfl⟩ := hx
      exact ⟨div_mem (mem_subfieldOfSubgroup_of_mem_logForms H.ok hm) (mem_subfieldOfSubgroup_of_mem_logForms H.ok hm'), by rw [smul_div₀', H.fx _ (H.lg nV γ hm) _ (H.lg nV γ hm'), H.fx _ hm _ hm', smul_div₀']⟩
    | algebraMap c => exact ⟨l4_c _ c, by rw [smul_algebraMap, H.be.2.1, smul_algebraMap]⟩
    | add x y _ _ hx hy =>
      exact ⟨add_mem hx.1 hy.1, by rw [smul_add, (H.be.2.2 _ _ (fixed_smul_of_normal nV γ hx.1) (fixed_smul_of_normal nV γ hy.1)).1, hx.2, hy.2, (H.be.2.2 _ _ hx.1 hy.1).1, smul_add]⟩
    | inv x _ hx => exact ⟨inv_mem hx.1, by rw [smul_inv₀', H.iv (fixed_smul_of_normal nV γ hx.1), hx.2, H.iv hx.1, smul_inv₀']⟩
    | mul x y _ _ hx hy =>
      exact ⟨mul_mem hx.1 hy.1, by rw [smul_mul', (H.be.2.2 _ _ (fixed_smul_of_normal nV γ hx.1) (fixed_smul_of_normal nV γ hy.1)).2, hx.2, hy.2, (H.be.2.2 _ _ hx.1 hy.1).2, smul_mul']⟩
  exact (main a (gen a ha)).2
theorem gu (x31 : ∀ W W', AreGluedPlaces X V S (.refl _) W W' → ∃ γ ∈ V, W' = γ • W) {W W' : ValuationSubring X.E} (g : AreGluedPlaces X V S σ W W') {a : X.E} (ha : X.IsFixedBySubgroup₆ V a) : β a ∈ W' ↔ a ∈ W := by
  obtain ⟨oW, oW', s, s', c₀, c0, hs, hs', val⟩ := g
  obtain ⟨W'', M⟩ := exists_carriesValuationSubring H.be hs'
  obtain ⟨s'', hs''⟩ := H.par W'' M.1
  have o'' : PlaceCondition X ⊤ S W'' := by
    by_contra o
    obtain ⟨i, γ, rfl⟩ : ∃ i γ, γ • S i = W'' := by
      by_contra c
      exact o ⟨M.1, fun i γ _ e => c ⟨i, γ, e⟩⟩
    have same : ∀ b, X.IsFixedBySubgroup₆ V b → (b ∈ W' ↔ b ∈ γ • S i) := fun b hb => by
      obtain ⟨a, ha, rfl⟩ := H.be.1.2.2 hb
      exact (M.2.2 a ha).trans ((H.cusp i γ).2.2 a ha).symm
    obtain ⟨g₁, -, h1, -⟩ := H.g
    obtain ⟨mj, hmj, np⟩ := H.gv.2 V i i γ (g₁ * γ) (H.ds i γ h1)
    refine np fun s₁ hs₁ => ?_
    have k1 : s₁ ∈ subfieldOfSubgroup V.toSubgroup := l4_up _ hs₁.2.1
    have k' : s' ∈ subfieldOfSubgroup V.toSubgroup := l4_up _ hs'.2.1
    have a1 : W'.valuation s₁ < 1 := (valuation_lt_one_iff_inv_notMem₃ (p5_s0 hs₁)).2 fun c => (valuation_lt_one_iff_inv_notMem₃ (p5_s0 hs₁)).1 hs₁.2.2.1 ((same _ (inv_mem k1)).1 c)
    have a2 : (γ • S i).valuation s' < 1 := (valuation_lt_one_iff_inv_notMem₃ (p5_s0 hs')).2 fun c => (valuation_lt_one_iff_inv_notMem₃ (p5_s0 hs')).1 hs'.2.2.1 ((same _ (inv_mem k')).2 c)
    have a3 : s' / s₁ ∈ W' := (same _ (div_mem k' k1)).2 (by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hs₁.2.2.2 _ a2) zero_le)
    have a4 : W'.valuation s' ≤ W'.valuation s₁ := by
      rw [← W'.valuation_le_one_iff, map_div₀] at a3
      exact (div_le_one₀ (zero_lt_iff.2 ((W'.valuation.ne_zero_iff).2 (p5_s0 hs₁)))).1 a3
    have pa : X.IsParameterAtPlace W' s₁ := ⟨hs'.1, hs₁.2.1, a1, fun b hb => (hs'.2.2.2 b hb).trans a4⟩
    exact (same _ (div_mem (mem_subfieldOfSubgroup_of_mem_logForms H.ok hmj) (fixed_derivation H.ok k1))).1 ((mem_logForms_top_of_mem_logForms_pair hmj).2 W' oW' s₁ pa)
  obtain ⟨m₁, hm₁, u₁⟩ := H.q W s hs
  have n₁ : m₁ ≠ 0 := fun e => by simp [e] at u₁
  obtain ⟨a₁, ea₁⟩ := H.ev W hs.1 _ (hm₁.2 _ _ hs)
  have a10 : a₁ ≠ 0 := fun e => ((l3_ev hs.1 ea₁ ea₁).2.2.2.2.2 e).ne u₁
  obtain ⟨b₁, eb₁⟩ := H.ev W'' M.1 _ (hm₁.2 _ _ hs'')
  have tr : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ a, X.HasValueAtPlace₈ W (m / X.d s) a → X.HasValueAtPlace₈ W'' (m / X.d s'') (b₁ / a₁ * a) := fun m hm a ea => by
    have e2 := ev_inv_of_ne_zero hs'.1 (val m₁ (mem_logForms_top_of_mem_forms hm₁) a₁ ea₁) (mul_ne_zero c0 ((map_ne_zero σ).2 a10))
    have e3 := (l3_ev hs'.1 (val m hm a ea) e2).2.1
    rw [← div_eq_mul_inv, div_div_div_cancel_right₀ (derivation_parameter_ne_zero H.q hs'), show c₀ * σ a * (c₀ * σ a₁)⁻¹ = σ (a / a₁) by rw [map_div₀]; field] at e3
    have e4 := (ev_level_map_iff H.be M (div_mem (mem_subfieldOfSubgroup_of_mem_logForms H.ok hm) (mem_subfieldOfSubgroup_of_mem_logForms H.ok (mem_logForms_top_of_mem_forms (S := S) hm₁))) _).1 (by rw [H.fx m hm m₁ (mem_logForms_top_of_mem_forms hm₁)]; exact e3)
    have e5 := (l3_ev M.1 e4 eb₁).2.1
    rwa [div_mul_div_cancel₀ n₁, show a / a₁ * b₁ = b₁ / a₁ * a by ring] at e5
  have b10 : b₁ ≠ 0 := fun e => by
    obtain ⟨m₂, hm₂, u₂⟩ := H.q W'' s'' hs''
    obtain ⟨a₂, ea₂⟩ := H.ev W hs.1 _ (hm₂.2 _ _ hs)
    have := tr m₂ (mem_logForms_top_of_mem_forms hm₂) a₂ ea₂
    rw [e, zero_div, zero_mul] at this
    exact ((l3_ev M.1 this this).2.2.2.2.2 rfl).ne u₂
  obtain ⟨ν, hν, rfl⟩ := x31 W W'' ⟨oW, o'', s, s'', b₁ / a₁, div_ne_zero b10 a10, hs, hs'', tr⟩
  exact (M.2.2 a ha).trans (mem_smul_valuationSubring_iff_of_fixed hν ha)
end x6H
theorem x6_of (p1 : ProPGrothendieck.CurveTowers.S.P1) (p2 : ProPGrothendieck.CurveTowers.S.P2) (x2 : X2) (x1 : X1) (x3 : X3) : X6 := by
  intro p X V hp ok r S p' gv nT nV σ si
  obtain ⟨h1, con, -⟩ := p1 p X V hp ok
  obtain ⟨-, -, q⟩ := p2 p X V hp ok
  obtain ⟨fin, -, -⟩ := x2 p X V hp ok r S p' gv
  obtain ⟨od, -, -⟩ := x1 p X V hp ok
  obtain ⟨x31, -, gen⟩ := x3 p X V hp ok r S p' gv nT
  obtain ⟨s, hs⟩ := (h1 _ (gv.1 0).1).1
  obtain ⟨m₀, h₀, u₀⟩ := q _ s hs
  have n₀ : m₀ ≠ 0 := fun e => by simp [e] at u₀
  obtain ⟨β, be, fx⟩ := exists_semilinear_map_fixing_form_ratios hp ok fin (mem_logForms_top_of_mem_forms h₀) n₀ gen si
  have g : ∃ g₁ g₂ : X.F, g₁ ∉ V ∧ g₂ ∉ V ∧ ∀ ν₁ ∈ V, ∀ ν₂ ∈ V, ν₁ * g₁ ≠ ν₂ * g₂ := by
    obtain ⟨e, he⟩ := ok.2.1 V
    have e0 : e ≠ 0 := fun z => nT (SetLike.ext' (by
      have := Subgroup.index_eq_one.1 (he.trans (by rw [z, pow_zero]))
      exact congrArg (fun K : Subgroup X.F => (K : Set X.F)) this))
    have c3 : 2 < Nat.card (X.F ⧸ V.toSubgroup) := by
      have : 3 ≤ p := by have := hp.two_le; omega
      exact lt_of_lt_of_le (by omega) ((Nat.le_self_pow e0 p).trans_eq he.symm)
    have := Nat.finite_of_card_ne_zero (by omega : Nat.card (X.F ⧸ V.toSubgroup) ≠ 0)
    have := Fintype.ofFinite (X.F ⧸ V.toSubgroup)
    rw [Nat.card_eq_fintype_card] at c3
    obtain ⟨a, b, c, ab, ac, bc⟩ := Fintype.two_lt_card_iff.1 c3
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
    have hq : ∀ ν ∈ V, (QuotientGroup.mk ν : X.F ⧸ V.toSubgroup) = 1 := fun ν h => (QuotientGroup.eq_one_iff ν).2 h
    refine ⟨x⁻¹ * y, x⁻¹ * z, fun h => ab (QuotientGroup.eq.2 h), fun h => ac (QuotientGroup.eq.2 h), fun ν₁ n1 ν₂ n2 e => bc ?_⟩
    have := congrArg (QuotientGroup.mk : X.F → X.F ⧸ V.toSubgroup) e
    simpa [QuotientGroup.mk_mul, hq _ n1, hq _ n2] using this
  have H : x6H X V S σ β := ⟨hp, ok, gv, fun W w => (h1 W w).1, fun W w => (h1 W w).2.1, con, q, od, be, fx, g⟩
  exact ⟨β, be, H.one, fun a ha => ⟨derivation_level_map_chain_rule hp ok (H.ev _ hs.1) hs be ha, fun γ => ⟨H.eq nV gen γ ha, fun i => (H.cusp i γ).2.2 a ha⟩⟩, fun W W' gu a ha => H.gu x31 gu ha⟩
end ProPGrothendieck.CurveTowers.W
