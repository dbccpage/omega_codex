import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H ProPGrothendieck.CurveTowers.W.X
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p}
structure x6H (X : S.CharPTower p) (V : OpenSubgroup X.F) {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) (σ : X.k ≃+* X.k) (β : X.E → X.E) : Prop where
  hp : p.Prime
  ok : X.IsUnramifiedOrdinary
  gv : HasTwoPoleForms X S
  par : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s
  ev : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c
  con : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  q : ∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V, W.valuation (m / X.d s) = 1
  od : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n
  be : IsLevelMapOver X V σ β
  fx : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, β (m / m') = m / m'
  g : ∃ g₁ g₂ : X.F, g₁ ∉ V ∧ g₂ ∉ V ∧ ∀ ν₁ ∈ V, ∀ ν₂ ∈ V, ν₁ * g₁ ≠ ν₂ * g₂
variable {V : OpenSubgroup X.F} {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
theorem mem_logForms_top_of_mem_forms {m : X.E} (h : m ∈ X.M V) : m ∈ LogFormsWithPolesInOrbits X V S ⊤ := ⟨h.1, fun W _ s hs => h.2 W s hs⟩
theorem mem_logForms_top_of_mem_logForms_pair {i j : Fin (r + 1)} {γ δ : X.F} {m : X.E} (h : m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, δ • S j] V) : m ∈ LogFormsWithPolesInOrbits X V S ⊤ :=
  ⟨h.1, fun W w => h.2 W ⟨w.1, fun t ν _ e => by
    fin_cases t
    exacts [w.2 i (ν * γ) trivial (by rw [mul_smul]; exact e), w.2 j (ν * δ) trivial (by rw [mul_smul]; exact e)]⟩⟩
theorem mem_smul_valuationSubring_iff_of_fixed {ν : X.F} (hν : ν ∈ V) {a : X.E} (ha : X.IsFixedBySubgroup₆ V a) {W : ValuationSubring X.E} : a ∈ ν • W ↔ a ∈ W := by
  conv_lhs => rw [← ha ν hν]
  exact ValuationSubring.smul_mem_pointwise_smul_iff
namespace x6H
variable (H : x6H X V S σ β)
include H
theorem fr {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) {a b : X.F} (e : a • W = b • W) : a = b :=
  (inv_mul_eq_one.1 (H.ok.2.2.2.2.2.2.2.1 W (b⁻¹ * a) w (by rw [mul_smul, e, inv_smul_smul]))).symm
theorem ds (i : Fin (r + 1)) (γ : X.F) {g : X.F} (hg : g ∉ V) : PlacesInDistinctOrbits X V ![γ • S i, (g * γ) • S i] := by
  have w := (H.gv.1 i).1
  have k0 : ∀ ν ∈ V, ν • γ • S i ≠ (g * γ) • S i := fun ν hν e => hg (by
    rw [← mul_smul] at e
    exact mul_right_cancel (H.fr w e) ▸ hν)
  have k1 : ∀ ν ∈ V, ν • (g * γ) • S i ≠ γ • S i := fun ν hν e => k0 ν⁻¹ (inv_mem hν) (by rw [← e, inv_smul_smul])
  intro t
  fin_cases t
  · exact ⟨place_smul₂ w γ, fun t' ν hν e => by fin_cases t'; exacts [rfl, (k0 ν hν e).elim]⟩
  · exact ⟨place_smul₂ w _, fun t' ν hν e => by fin_cases t'; exacts [(k1 ν hν e).elim, rfl]⟩
theorem b0 {f : X.E} (hf : X.IsFixedBySubgroup₆ V f) (f0 : f ≠ 0) : β f ≠ 0 := by
  obtain ⟨R, r⟩ := l4_R H.be
  rw [← r ⟨f, hf⟩]
  exact (map_ne_zero R).2 fun e => f0 (congrArg Subtype.val e)
theorem cusp (i : Fin (r + 1)) (γ : X.F) : carriesValuationSubring V β (γ • S i) (γ • S i) := by
  have w := (H.gv.1 i).1
  have wC := place_smul₂ w γ
  obtain ⟨sC, hsC⟩ := H.par _ wC
  obtain ⟨W, M⟩ := exists_carriesValuationSubring H.be hsC
  obtain ⟨s, hs⟩ := H.par W M.1
  have key : ∀ g ∉ V, ∃ ν ∈ V, ν • γ • S i = W ∨ ν • (g * γ) • S i = W := fun g hg => by
    obtain ⟨mj, hmj, np⟩ := H.gv.2 V i i γ (g * γ) (H.ds i γ hg)
    obtain ⟨m, hm, um⟩ := H.q W s hs
    have fz := H.fx m (mem_logForms_top_of_mem_forms hm) mj (mem_logForms_top_of_mem_logForms_pair hmj)
    obtain ⟨s₁, hs₁, n₁⟩ : ∃ s₁, X.IsParameterAtPlace (γ • S i) s₁ ∧ mj / X.d s₁ ∉ γ • S i := by
      by_contra c
      exact np fun s h => by_contra fun n => c ⟨s, h, n⟩
    have d1 := derivation_parameter_ne_zero H.q hs₁
    have d2 := derivation_parameter_ne_zero H.q hs
    have mj0 : mj ≠ 0 := fun e => n₁ (by simp [e])
    have zK : X.IsFixedBySubgroup₆ V (m / mj) := div_mem (mem_subfieldOfSubgroup_of_mem_logForms H.ok (mem_logForms_top_of_mem_forms (S := S) hm)) (mem_subfieldOfSubgroup_of_mem_logForms H.ok hmj)
    have v1 : (γ • S i).valuation (m / mj) < 1 := by
      rw [← div_div_div_cancel_right₀ d1, map_div₀]
      have a := not_le.1 (mt ((γ • S i).valuation_le_one_iff _).1 n₁)
      exact (div_lt_one₀ (zero_lt_one.trans a)).2 ((((γ • S i).valuation_le_one_iff _).2 (hm.2 _ _ hs₁)).trans_lt a)
    have v2 : W.valuation (m / mj) < 1 := (valuation_level_map_lt_one_iff H.be M zK).1 (by rw [fz]; exact v1)
    have v3 : mj / X.d s ∉ W := fun c => by
      rw [← div_div_div_cancel_right₀ d2, map_div₀, um] at v2
      have z : W.valuation (mj / X.d s) ≠ 0 := (W.valuation.ne_zero_iff).2 (div_ne_zero mj0 d2)
      exact absurd v2 (not_lt.2 ((one_le_div₀ (zero_lt_iff.2 z)).2 ((W.valuation_le_one_iff _).2 c)))
    by_contra no
    exact v3 (hmj.2 W ⟨M.1, fun t ν hν e => by
      fin_cases t
      exacts [no ⟨ν, hν, .inl e⟩, no ⟨ν, hν, .inr e⟩]⟩ s hs)
  obtain ⟨g₁, g₂, h1, h2, h3⟩ := H.g
  have fin : ∀ ν ∈ V, ν • γ • S i = W → carriesValuationSubring V β (γ • S i) (γ • S i) := fun ν hν e => ⟨wC, wC, fun a ha => (M.2.2 a ha).trans (by rw [← e]; exact mem_smul_valuationSubring_iff_of_fixed hν ha)⟩
  obtain ⟨ν₁, n1, e1 | e1⟩ := key g₁ h1
  · exact fin ν₁ n1 e1
  obtain ⟨ν₂, n2, e2 | e2⟩ := key g₂ h2
  · exact fin ν₂ n2 e2
  · refine (h3 ν₁ n1 ν₂ n2 ?_).elim
    have := H.fr w (a := ν₁ * (g₁ * γ)) (b := ν₂ * (g₂ * γ)) (by rw [mul_smul ν₁, mul_smul ν₂, e1, e2])
    exact mul_right_cancel (b := γ) (by simpa [mul_assoc] using this)
theorem tw {f : X.E} (hf : X.IsFixedBySubgroup₆ V f) : β (X.d f / f) * X.d (β X.x) = X.d (β f) / β f := by
  obtain ⟨s, hs⟩ := H.par _ (H.gv.1 0).1
  obtain ⟨R, r⟩ := l4_R H.be
  have e := map_div₀ R ⟨_, fixed_derivation H.ok hf⟩ ⟨f, hf⟩
  rw [r, r, r] at e
  rw [show β (X.d f / f) = _ from e, derivation_level_map_chain_rule H.hp H.ok (H.ev _ hs.1) hs H.be hf, div_mul_eq_mul_div]
theorem sc {m₀ m : X.E} (h₀ : m₀ ∈ LogFormsWithPolesInOrbits X V S ⊤) (n₀ : m₀ ≠ 0) (h : m ∈ LogFormsWithPolesInOrbits X V S ⊤) : β m * X.d (β X.x) = β m₀ * X.d (β X.x) / m₀ * m := by
  have e := (H.be.2.2 (m / m₀) m₀ (div_mem (mem_subfieldOfSubgroup_of_mem_logForms H.ok h) (mem_subfieldOfSubgroup_of_mem_logForms H.ok h₀)) (mem_subfieldOfSubgroup_of_mem_logForms H.ok h₀)).2
  rw [div_mul_cancel₀ _ n₀, H.fx m h m₀ h₀] at e
  rw [e]
  field
theorem uu {u : X.E} (hu : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, β m * X.d (β X.x) = u * m) (W : ValuationSubring X.E) (w : IsPlaceTrivialOnConstants X.k W) : u ∈ W ∧ (¬ PlaceCondition X ⊤ S W → W.valuation (u - 1) < 1) := by
  obtain ⟨s, hs⟩ := H.par W w
  have dq : ∀ {W : ValuationSubring X.E} (s), X.IsParameterAtPlace W s → X.d s ≠ 0 := fun _ h => derivation_parameter_ne_zero H.q h
  by_cases o : PlaceCondition X ⊤ S W
  · refine ⟨?_, fun n => (n o).elim⟩
    obtain ⟨W'', M⟩ := exists_carriesValuationSubring H.be hs
    obtain ⟨s'', hs''⟩ := H.par W'' M.1
    obtain ⟨m, hm, um⟩ := H.q W s hs
    obtain ⟨⟨f, hf, rfl⟩, reg⟩ := id hm
    have f0 : f ≠ 0 := fun e => by simp [e] at um
    obtain ⟨n, on⟩ := H.od W'' M.1 f f0
    have n0 := (logDeriv_regular_iff_order_cast_eq_zero H.hp H.ok (H.ev _ M.1) dq hs'' f0 on).1 fun s h => reg _ s h
    have r2 := (logDeriv_regular_iff_order_cast_eq_zero H.hp H.ok (H.ev _ w) dq hs (H.b0 hf f0) (order_level_map H.be M hs'' hs hf on)).2 n0 s hs
    rw [← H.tw hf, hu _ (mem_logForms_top_of_mem_forms hm)] at r2
    have i1 : (X.d f / f / X.d s)⁻¹ ∈ W := by rw [← W.valuation_le_one_iff, map_inv₀, um, inv_one]
    have z : X.d f / f / X.d s ≠ 0 := fun e => by simp [e] at um
    convert mul_mem r2 i1 using 1
    rw [mul_div_assoc, mul_inv_cancel_right₀ z]
  · obtain ⟨i, γ, rfl⟩ : ∃ i γ, γ • S i = W := by
      by_contra c
      exact o ⟨w, fun i γ _ e => c ⟨i, γ, e⟩⟩
    obtain ⟨g₁, -, h1, -⟩ := H.g
    obtain ⟨mj, hmj, np⟩ := H.gv.2 V i i γ (g₁ * γ) (H.ds i γ h1)
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := id hmj
    have f0 : f ≠ 0 := fun e => np fun s _ => by simp [e]
    obtain ⟨n, on⟩ := H.od _ w f f0
    have nn : (n : X.E) ≠ 0 := fun e => np ((logDeriv_regular_iff_order_cast_eq_zero H.hp H.ok (H.ev _ w) dq hs f0 on).2 e)
    have A := logDeriv_div_sub_order_mul_inv_mem H.hp H.ok (H.ev _ w) hs (dq _ hs) f0 on
    have B := logDeriv_div_sub_order_mul_inv_mem H.hp H.ok (H.ev _ w) hs (dq _ hs) (H.b0 hf f0) (order_level_map H.be (H.cusp i γ) hs hs hf on)
    rw [← H.tw hf, hu _ (mem_logForms_top_of_mem_logForms_pair hmj)] at B
    have D := sub_mem B A
    rw [show u * (X.d f / f) / X.d s - n * s⁻¹ - (X.d f / f / X.d s - n * s⁻¹) = (u - 1) * (X.d f / f / X.d s) by ring] at D
    have nb : X.d f / f / X.d s ∉ γ • S i := fun c => by
      have a1 := sub_mem c A
      rw [sub_sub_cancel] at a1
      have a2 : ((n : X.E))⁻¹ ∈ γ • S i := by simpa using SurfaceActionLimitTower.A.place_algebraMap_mem w ((n : X.k)⁻¹)
      exact inv_notMem_of_valuation_lt_one hs.2.2.1 (p5_s0 hs) (by rw [← inv_mul_cancel_left₀ nn s⁻¹]; exact mul_mem a2 a1)
    have big := not_le.1 (mt ((γ • S i).valuation_le_one_iff _).1 nb)
    have lt : (γ • S i).valuation (u - 1) < 1 := by
      have c1 := ((γ • S i).valuation_le_one_iff _).2 D
      rw [map_mul] at c1
      exact ((le_div_iff₀ (zero_lt_one.trans big)).2 c1).trans_lt ((div_lt_one₀ (zero_lt_one.trans big)).2 big)
    exact ⟨by simpa using add_mem (((γ • S i).valuation_le_one_iff _).1 lt.le) (one_mem _), fun _ => lt⟩
theorem one : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, β m * X.d (β X.x) = m := by
  have w0 := (H.gv.1 0).1
  obtain ⟨s, hs⟩ := H.par _ w0
  obtain ⟨m₀, h₀, u₀⟩ := H.q _ s hs
  have n₀ : m₀ ≠ 0 := fun e => by simp [e] at u₀
  have hu := fun m h => H.sc (mem_logForms_top_of_mem_forms h₀) n₀ (m := m) h
  obtain ⟨c, hc⟩ := H.con _ fun W w => (H.uu hu W w).1
  have l := (H.uu hu (S 0) w0).2 fun o => o.2 0 1 trivial (one_smul _ _)
  rw [hc, ← map_one (algebraMap X.k X.E), ← map_sub] at l
  have c1 : c - 1 = 0 := by
    by_contra n
    refine (valuation_lt_one_iff_inv_notMem₃ ((map_ne_zero (algebraMap X.k X.E)).2 n)).1 l ?_
    rw [← map_inv₀]
    exact SurfaceActionLimitTower.A.place_algebraMap_mem w0 _
  intro m h
  rw [hu m h, hc, sub_eq_zero.1 c1, map_one, one_mul]
end x6H
end ProPGrothendieck.CurveTowers.W
