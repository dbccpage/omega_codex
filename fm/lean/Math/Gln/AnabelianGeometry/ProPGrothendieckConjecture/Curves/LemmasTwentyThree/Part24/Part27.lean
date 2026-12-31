import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {U U' V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' m m' μ : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
structure xK (X : CharPTower p) : Prop where
  pp : p.Prime
  ok : X.IsUnramifiedOrdinary
  pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s
  ev : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, ∃ c : X.k, hasValueAt₂ (E := X.E) W a c
  od : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n
  ct : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  nz : ∀ {W s}, X.IsParameterAtPlace W s → ∃ m ∈ X.M ⊤, W.valuation (m / X.d s) = 1
  rg : ∀ {W s}, X.IsParameterAtPlace W s → ∀ a ∈ W, X.d a / X.d s ∈ W
theorem xK_of_P1_P2_X1 (p1 : P1) (p2 : P2) (x1 : X1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) : xK X := by
  obtain ⟨a, b, -⟩ := p1 p X ⊤ hp ok
  have := Fact.mk hp
  refine ⟨hp, ok, fun W w => (a W w).1, fun W w => (a W w).2.1, (x1 p X ⊤ hp ok).1, b, (p2 p X ⊤ hp ok).2.2 _ _, fun {W s} h z m => ?_⟩
  obtain ⟨r, l⟩ := p2_loc h (a W h.1).2.1
  obtain ⟨K, hK, _, td⟩ := p2_K X ⟨MulAction.stabilizer _ z, ok.2.2.1 z⟩ ok
  exact l.reg X.d m ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := X.E) K td).2 W ⟨s, (hK _).2 fun γ _ => h.2.1 γ trivial⟩ r l ⟨z, (hK _).2 fun _ o => o⟩).2
theorem mem_Lf_top_of_le {J : Type} {S' : J → _} {V' : Subgroup X.F} (l : m ∈ LogFormsWithPolesInOrbits X V S U) (le : V' ≤ V) (o : ∀ i, ∃ j, ∃ δ : X.F, S i = δ • S' j) : m ∈ LogFormsWithPolesInOrbits X V' S' ⊤ := ⟨l.1.imp fun _ u => ⟨fun γ q => u.1 γ (le q), u.2⟩, fun W w => l.2 W (Of_of_Of_top_of_translates w o)⟩
theorem mem_logForms_of_mem_forms_top (l : m ∈ X.M ⊤) : m ∈ LogFormsWithPolesInOrbits X V S U := ⟨l.1.imp fun _ u => ⟨fun γ _ => u.1 γ trivial, u.2⟩, fun W _ => l.2 W⟩
theorem add_natCast_mul_mem_logForms (l : m ∈ LogFormsWithPolesInOrbits X V S U) (l' : m' ∈ LogFormsWithPolesInOrbits X V S U) (n : ℕ) : m + n * m' ∈ LogFormsWithPolesInOrbits X V S U := by
  have k : ∀ z ∈ LogFormsWithPolesInOrbits X V S U, ∃ f ∈ levelSubfield X V, f ≠ 0 ∧ z = X.d f / f := fun z ⟨⟨f, u, e⟩, _⟩ => by
    obtain rfl | o := eq_or_ne f 0
    exacts [⟨1, one_mem _, one_ne_zero, by simp [e]⟩, ⟨f, u, o, e⟩]
  induction n with
  | zero => simpa using l
  | succ n ih =>
    obtain ⟨f, u, o, e⟩ := k _ ih
    obtain ⟨f', u', o', e'⟩ := k _ l'
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine ⟨⟨f * f', mul_mem u u', ?_⟩, fun W w s q => by rw [add_div]; exact add_mem (ih.2 W w s q) (l'.2 W w s q)⟩
    rw [e, e', X.d.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
theorem prime_pow_form_ratio_identity {m₀ : X.E} (hp : p ≠ 0) {x b : ℕ} (l : b ≤ x) (μ0 : μ ≠ 0) (n0 : m₀ ≠ 0) : (m ^ (p ^ b - 1) * m') ^ p ^ (x - b) / (μ ^ (p ^ x - 1) * m₀) = ((m / μ) ^ (p ^ b - 1) * (m' / m₀)) ^ p ^ (x - b) * (m₀ / μ) ^ (p ^ (x - b) - 1) := by
  rw [← pow_mul_pow_sub p l]
  obtain ⟨A, e⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero b hp)
  obtain ⟨t, e'⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero (x - b) hp)
  rw [e, e', show (A + 1) * (t + 1) - 1 = A * (t + 1) + t by rw [add_mul]; omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
  simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring
theorem wr_div_cube (n : μ ≠ 0) : wr X m m' / μ ^ 3 = (m / μ * X.d (m' / μ) - m' / μ * X.d (m / μ)) / μ := by
  simp only [wr, X.d.leibniz_div, smul_eq_mul]; field_simp; ring
theorem mem_valueAgreementSubring_of_valuation_lt_one {w : IsPlaceTrivialOnConstants X.k W} {w' : IsPlaceTrivialOnConstants X.k W'} (u : W.valuation a < 1) (v : W'.valuation a < 1) : a ∈ valueAgreementSubring w w' σ := ⟨0, by simpa [hasValueAt₂], by simpa [hasValueAt₂]⟩
theorem mem_valueAgreementSubring_smul_place {w : IsPlaceTrivialOnConstants X.k W} {w' : IsPlaceTrivialOnConstants X.k (γ • W)} (f : a ∈ levelSubfield X V) (m : γ ∈ V) (u : a ∈ valueAgreementSubring w w σ) : a ∈ valueAgreementSubring w w' σ := u.imp fun _ o => ⟨o.1, (smul_valuation_lt_one_iff_of_mem_levelSubfield (sub_mem f (algebraMap_mem_levelSubfield _)) m).2 o.2⟩
theorem div_mem_of_valuation_div_eq_one (u : m / a ∈ W) (v : W.valuation (μ / a) = 1) : m / μ ∈ W := by
  have := mul_mem u (mem_and_inv_mem_of_valuation_eq_one v).2
  rwa [inv_div, div_mul_div_cancel₀ fun o => by simp [o] at v] at this
namespace xK
variable (h : xK X)
include h
omit h in
theorem s0 (_ : xK X) (u : X.IsParameterAtPlace W s) : s ≠ 0 := p5_s0 u
theorem d0 (u : X.IsParameterAtPlace W s) : X.d s ≠ 0 := (h.nz u).elim fun _ o z => by simp [z] at o
omit h in
theorem fs (_ : xK X) [n : V.Normal] (δ : X.F) (u : a ∈ levelSubfield X V) : δ • a ∈ levelSubfield X V := fun γ m => by simpa [mul_smul] using congrArg (δ • ·) (u _ (n.conj_mem' γ m δ))
theorem fd (u : a ∈ levelSubfield X V) : X.d a ∈ levelSubfield X V := fun γ m => by rw [← h.ok.2.2.2.2.2.1, u γ m]
theorem fl (u : m ∈ LogFormsWithPolesInOrbits X V S U) : m ∈ levelSubfield X V := u.1.elim fun _ o => o.2 ▸ div_mem (h.fd o.1) o.1
theorem ri (u : X.IsParameterAtPlace W s) : IsRegularFormAt X W m ↔ m / X.d s ∈ W := ⟨(· s u), fun o t v => by simpa only [div_mul_div_cancel₀ (h.d0 u)] using mul_mem o (h.rg v s (mem_of_valuation_lt_one u.2.2.1))⟩
theorem rs (w : IsPlaceTrivialOnConstants X.k W) : IsRegularFormAt X (γ • W) (γ • m) ↔ IsRegularFormAt X W m := by
  obtain ⟨s, u⟩ := h.pa W w
  rw [h.ri u, h.ri (extendsImageOnConstants_smul γ u), ← h.fd (V := ⊤) u.2.1 γ trivial, ← smul_div₀', ValuationSubring.smul_mem_pointwise_smul_iff, h.fd (V := ⊤) u.2.1 γ trivial]
theorem ls [V.Normal] (l : m ∈ LogFormsWithPolesInOrbits X V S ⊤) (δ : X.F) : δ • m ∈ LogFormsWithPolesInOrbits X V S ⊤ := by
  obtain ⟨⟨f, u, e⟩, v⟩ := l
  refine ⟨⟨δ • f, h.fs δ u, by rw [h.ok.2.2.2.2.2.1, ← smul_div₀', ← e]⟩, fun W w => ?_⟩
  simpa using (h.rs (γ := δ) (place_smul_group_element _ w.1)).2 (v (δ⁻¹ • W) ⟨place_smul_group_element _ w.1, fun i ε _ e => w.2 i (δ * ε) trivial ((mul_smul _ _ _).trans (eq_inv_smul_iff.1 e))⟩)
theorem lg (u : X.IsParameterAtPlace W s) (l : m ∈ LogFormsWithPolesInOrbits X V S U) : ∃ n : ℤ, hasValueAt₂ W (m / (X.d s / s)) (n : X.k) := by
  obtain ⟨⟨f, -, rfl⟩, -⟩ := l
  obtain rfl | f0 := eq_or_ne f 0
  · exact ⟨0, by simp [hasValueAt₂]⟩
  obtain ⟨n, o⟩ := h.od W u.1 f f0
  have s0 := h.s0 u
  have sn := zpow_ne_zero n s0
  have m := mem_and_inv_mem_of_valuation_eq_one (W := W) (a := f / s ^ n) (by rw [map_div₀, map_zpow₀, o s u, div_self (zpow_ne_zero _ (by simpa))])
  have g0 := div_ne_zero f0 sn
  rw [← div_mul_cancel₀ f sn]
  generalize f / s ^ n = g at m g0
  refine ⟨n, ?_⟩
  have := h.d0 u
  refine lt_of_eq_of_lt (congrArg _ ?_) (valuation_mul_lt_one_of_lt_one_of_mem₂ u.2.2.1 (mul_mem (h.rg u g m.1) m.2))
  rw [X.d.leibniz, X.d.leibniz_zpow, zpow_sub_one₀ s0, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul]
  field_simp
  ring
theorem po (u : X.IsParameterAtPlace W s) (l : μ ∈ LogFormsWithPolesInOrbits X V S U) (n : ¬ IsRegularFormAt X W μ) : W.valuation (μ / (X.d s / s)) = 1 := by
  rw [div_div_eq_mul_div, mul_div_right_comm]
  exact valuation_mul_eq_one_of_not_mem u (mt (h.ri u).2 n) ((h.lg u l).elim fun _ o => by simpa only [div_div_eq_mul_div, mul_div_right_comm] using mem_of_hasValueAt₂ (algebraMap_mem_of_place u.1) o)
theorem pd {J : Type} {S' : J → _} {V' : Subgroup X.F} (w : IsPlaceTrivialOnConstants X.k W) (l : μ ∈ LogFormsWithPolesInOrbits X V S U) (n : ¬ IsRegularFormAt X W μ) (k : m ∈ LogFormsWithPolesInOrbits X V' S' U') : m / μ ∈ W :=
  (h.pa W w).elim fun _ u => div_mem_of_valuation_div_eq_one ((h.lg u k).elim fun _ o => mem_of_hasValueAt₂ (algebraMap_mem_of_place w) o) (h.po u l n)
theorem pv (w : IsPlaceTrivialOnConstants X.k W) (n : ¬ IsRegularFormAt X W μ) (r : IsRegularFormAt X W m) : W.valuation (m / μ) < 1 := (h.pa W w).elim fun s u => by
  simpa only [inv_div, mul_comm (X.d s / μ), div_mul_div_cancel₀ (h.d0 u)] using valuation_mul_lt_one_of_lt_one_of_mem₂ (valuation_inv_lt_one_of_not_mem (mt (h.ri u).2 n)) (r s u)
omit h in
theorem rm (_ : xK X) (r : IsRegularFormAt X W μ) (n : μ ≠ 0) (u : m / μ ∈ W) : IsRegularFormAt X W m := fun s v => by simpa only [div_mul_div_cancel₀ n] using mul_mem u (r s v)
variable (B : IsLevelMapOver X V σ β)
include B
theorem br (r : carriesPlaceOnLevel V β W W') (w w') (u : a ∈ levelSubfield X V) (e : β a = a) (m : a ∈ W) : a ∈ valueAgreementSubring (W := W) (W' := W') w w' σ := (h.ev W w a m).imp fun _ v => ⟨v, e ▸ hasValueAt_beta B u r v⟩
theorem bp (r : carriesPlaceOnLevel V β W W') (u : X.IsParameterAtPlace W s) (u' : X.IsParameterAtPlace W' s') : W'.valuation (β s) = W'.valuation s' := by
  have f := mem_levelSubfield_of_mem_top (V := V) u.2.1
  obtain ⟨a, m, rfl⟩ := B.1.surjOn (mem_levelSubfield_of_mem_top (V := V) u'.2.1)
  exact le_antisymm (u'.2.2.2 _ ((valuation_beta_lt_one_iff B f r).2 u.2.2.1)) (valuation_le_of_div_mem (levelMap_div B m f ▸ (r _ (div_mem m f)).2 (div_mem_of_valuation_le₂ (u.2.2.2 _ ((valuation_beta_lt_one_iff B m r).1 u'.2.2.1)))) (mt (levelMap_eq_zero_iff B f).1 (h.s0 u)))
theorem tr (w : IsPlaceTrivialOnConstants X.k W') : ∃ W, IsPlaceTrivialOnConstants X.k W ∧ carriesPlaceOnLevel V β W W' := by
  have := Fact.mk h.pp
  obtain ⟨W, e⟩ := PadicSimpsonCocycles.exists_valuationSubring_comap_eq₄ (levelSubfield X V).subtype (W'.comap (levelRingHom B))
  have r : carriesPlaceOnLevel V β W W' := fun a u => (SetLike.ext_iff.1 e ⟨a, u⟩).symm
  refine ⟨W, place_of_ne_top h.ok.1 fun o => ?_, r⟩
  obtain ⟨s, u⟩ := h.pa W' w
  obtain ⟨a, m, e⟩ := B.1.surjOn (inv_mem (mem_levelSubfield_of_mem_top (V := V) u.2.1))
  exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 u.2.2.1).elim (h.s0 u) (· (e ▸ (r a m).2 (o.ge trivial)))
theorem kp {d : I → ℤ} (v : HasDivisor₂ X V S d a) (n : a ≠ 0) (r : ∀ i, IsPlaceTrivialOnConstants X.k (S i) ∧ carriesPlaceOnLevel V β (S i) (S i)) : ∃ c, β a / a = algebraMap X.k X.E c := h.ct _ fun W' w => by
  have f : a ∈ levelSubfield X V := v.1
  have f' : β a ∈ levelSubfield X V := B.1.mapsTo f
  obtain o | ⟨i, γ, m, rfl⟩ := placeCondition_or_exists_smul_eq V S w
  · have x := mem_and_inv_mem_of_valuation_eq_one (v.2.2 W' o)
    obtain ⟨W, y, q⟩ := h.tr B w
    refine div_eq_mul_inv _ a ▸ mul_mem ((q a f).2 ?_) x.2
    obtain o | ⟨i, γ, m, rfl⟩ := placeCondition_or_exists_smul_eq V S y
    · exact (mem_and_inv_mem_of_valuation_eq_one (v.2.2 W o)).1
    obtain ⟨b, g, rfl⟩ := B.1.surjOn f
    exact (mem_smul_iff_of_mem_levelSubfield f m).2 (((r i).2 b g).2 ((mem_smul_iff_of_mem_levelSubfield g m).1 ((q b g).1 x.1)))
  obtain ⟨s, u⟩ := h.pa _ (r i).1
  have g := mem_levelSubfield_of_mem_top (V := V) u.2.1
  have z : (S i).valuation s ^ d i ≠ 0 := zpow_ne_zero _ (by simpa using h.s0 u)
  have := valuation_levelMap_eq_one B (div_mem f (zpow_mem g (d i))) (r i).2 (by rw [map_div₀, map_zpow₀, v.2.1 i s u, div_self z])
  rw [levelMap_div B f (zpow_mem g _), beta_zpow B g, map_div₀, map_zpow₀, h.bp B (r i).2 u u, ← v.2.1 i s u, ← map_div₀] at this
  exact (mem_smul_iff_of_mem_levelSubfield (div_mem f' f) m).2 (mem_and_inv_mem_of_valuation_eq_one this).1
theorem or (w : IsPlaceTrivialOnConstants X.k W) (r : carriesPlaceOnLevel V β W W) (f : a ∈ levelSubfield X V) (n : a ≠ 0) : W.valuation (β a / a) = 1 := by
  obtain ⟨s, u⟩ := h.pa _ w
  obtain ⟨d, v⟩ := h.od W w a n
  have g := mem_levelSubfield_of_mem_top (V := V) u.2.1
  have := valuation_levelMap_eq_one B (div_mem f (zpow_mem g d)) r (by rw [map_div₀, map_zpow₀, v s u, div_self (zpow_ne_zero _ (by simpa using h.s0 u))])
  rwa [levelMap_div B f (zpow_mem g _), beta_zpow B g, map_div₀, map_zpow₀, h.bp B r u u, ← v s u, ← map_div₀] at this
variable [V.Normal]
variable (cm : ∀ a ∈ levelSubfield X V, ∀ δ : X.F, β (δ • a) = δ • β a)
include cm
theorem top : IsLevelMapOver X ⊤ σ β := by
  refine ⟨⟨fun a u γ m => by rw [← cm a (mem_levelSubfield_of_mem_top u), u γ m], B.1.injOn.mono fun _ => mem_levelSubfield_of_mem_top, fun a u => ?_⟩, B.2.1, fun a b u v => B.2.2 a b (mem_levelSubfield_of_mem_top u) (mem_levelSubfield_of_mem_top v)⟩
  obtain ⟨b, v, rfl⟩ := B.1.surjOn (mem_levelSubfield_of_mem_top (V := V) u)
  exact ⟨b, fun γ m => B.1.injOn (h.fs γ v) v (by rw [cm b v, u γ m]), rfl⟩
theorem fx {d : I → ℤ} (v : HasDivisor₂ X ⊤ S d a) (r : ∀ i, IsPlaceTrivialOnConstants X.k (S i) ∧ carriesPlaceOnLevel ⊤ β (S i) (S i)) (w : IsPlaceTrivialOnConstants X.k W) (q : carriesPlaceOnLevel V β W W) (f : b ∈ levelSubfield X V) (e : β b = b) (o : hasValueAt₂ W (a / b) (1 : X.k)) : β a = a := by
  have n : a ≠ 0 := fun z => by simp [z, hasValueAt₂] at o
  obtain ⟨c, x⟩ := h.kp (h.top B cm) v n r
  have g := mem_levelSubfield_of_mem_top (V := V) v.1
  have y := hasValueAt_beta B (div_mem g f) q o
  rw [levelMap_div B g f, e, (div_eq_iff n).1 x, mul_div_assoc] at y
  have := hasValueAt_unique₂ (algebraMap_mem_of_place w) (hasValueAt_mul (algebraMap_mem_of_place w) (hasValueAt_algebraMap c) o) y
  rw [(div_eq_iff n).1 x, show c = 1 by simpa using this, map_one, one_mul]
end xK
end ProPGrothendieck.CurveTowers.W.X
