import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part31

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {U U' V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' m m' μ : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
variable (X U V) in
def CuspidalFormSet {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) (x k : ℕ) : Set X.E := {y | ∃ b m, HasPolesAtMarksOnly X U S x b m ∧ ∃ η ∈ X.M V, ∃ η' ∈ X.M V, y = (m ^ ((p ^ b - 1) * p ^ (k + 1)) * η ^ (p ^ (k + 1) - 3) * wr X η η') ^ p ^ (x - b)}
theorem xD.al2 {U V : OpenNormalSubgroup X.F} {r M x y k e : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {ω z₀ : X.E} {F : Fin r → X.E} (D : xD X U V S ω M F) (g2 : xG U V S) (x0 : x ≠ 0) (k3 : 3 ≤ p ^ (k + 1)) (he : M * e = (p ^ x - 1) * p ^ y) (γ2 : γ * γ ∉ V)
    (n3 : ∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V.toSubgroup, ∃ m' ∈ X.M V.toSubgroup, W.valuation (m * wr X m m' / X.d s ^ 4) = 1) (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W') (g : z₀ ∈ MarkedFormSet X U.toSubgroup S x) (z0 : z₀ ≠ 0)
    (H : ∀ z ∈ MarkedFormSet X U.toSubgroup S x, z / z₀ ∈ valueAgreementSubring w w' σ) : (ω ^ p ^ (x + y) / (∏ j, F j) ^ e) ^ p / z₀ ^ p ^ y ∈ valueAgreementSubring w w' σ ∧ (∀ z ∈ CuspidalFormSet X U.toSubgroup V.toSubgroup S x k, z / z₀ ^ p ^ k ∈ valueAgreementSubring w w' σ) ∧
      (W.valuation ((ω ^ p ^ (x + y) / (∏ j, F j) ^ e) ^ p / z₀ ^ p ^ y) = 1 → AreGluedPlaces X U.toSubgroup ![S 0] σ W W' ∧ ∃ z ∈ CuspidalFormSet X U.toSubgroup V.toSubgroup S x k, W.valuation (z / z₀ ^ p ^ k) = 1) := by
  have h := D.k
  have := Fact.mk h.pp
  have p0 := h.pp.ne_zero
  have p1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt h.pp.one_lt
  have q0 := pow_ne_zero x p0
  have q1 : p ^ x - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ h.pp.one_lt x0)
  have γ1 : γ ∉ V := fun m => γ2 (mul_mem m m)
  obtain ⟨s, u⟩ := h.pa W w
  obtain ⟨s', u'⟩ := h.pa W' w'
  obtain ⟨m₀, l₀, n₀⟩ := h.nz u
  obtain ⟨m₁, l₁, n₁⟩ := h.nz u'
  have m0 : m₀ ≠ 0 := fun z => by simp [z] at n₀
  have nM : ∀ {μ W}, ¬ IsRegularFormAt X W μ → μ ∉ X.M U.toSubgroup := fun c q => c (q.2 _)
  have P0 : HasPolesAtMarksOnly X U.toSubgroup S x 0 m₀ := ⟨x.zero_le, mem_logForms_of_mem_forms_top l₀, .inl rfl⟩
  have G : ∀ {b m η}, HasPolesAtMarksOnly X U.toSubgroup S x b m → η ∈ X.M U.toSubgroup → ((m ^ (p ^ b - 1) * η) ^ p ^ (x - b)) ^ p ∈ MarkedFormSet X U.toSubgroup S x := fun {b m η} q l => ⟨b, m, q, η, (mem_forms_and_logForms_of_le l le_rfl).2, η, l, .inl rfl, by rw [pow_right_comm, mul_pow, mul_assoc, pow_sub_one_mul p0, pow_mul]⟩
  have L0 := (mem_forms_and_logForms_of_le (S := S) (U' := ⊤) l₀ (le_top (a := U.toSubgroup))).1
  have L1 := (mem_forms_and_logForms_of_le (S := S) (U' := ⊤) l₁ (le_top (a := U.toSubgroup))).1
  have ch : ∀ A n, A ^ (p ^ x - 1) * n ∈ MarkedFormSet X U.toSubgroup S x → A ≠ 0 → n ≠ 0 → n / A ∈ W → (∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup (S ∘ Fin.succ) ⊤, m ^ p / A ∈ W) → (∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup ![S 0] ⊤, ∀ η ∈ X.M U.toSubgroup, m ^ (p - 1) * η / n ∈ W) →
      (∀ z ∈ MarkedFormSet X U.toSubgroup S x, z / (A ^ (p ^ x - 1) * n) ∈ valueAgreementSubring w w' σ) ∧ ∃ t ∈ valueAgreementSubring w w' σ, W.valuation t = 1 ∧ ∀ z (i : ℕ), z / z₀ ^ i = z / (A ^ (p ^ x - 1) * n) ^ i * t ^ i := fun A n q A0 n0 d0 d1 d2 => by
    have y0 := mul_ne_zero (pow_ne_zero (p ^ x - 1) A0) n0
    have a := H _ q
    have b := inv_mem_valueAgreement a (.inl (by
      obtain ⟨b, m, q, m', q', η, l, -, rfl⟩ := g
      rw [inv_div, pow_mul', mul_assoc, prime_pow_form_ratio_identity p0 q.1 A0 n0]
      exact mul_mem (pow_mem (mul_mem (pow_mem (d1 m q.2.1) _) (d2 m' q' η l)) _) (pow_mem d0 _)))
    exact ⟨fun z q => by have := mul_mem (H z q) b; rwa [inv_div, div_mul_div_cancel₀ z0] at this, _, a, valuation_eq_one_of_mem_of_inv_mem₇ (div_ne_zero y0 z0) (mem_and_mem_of_mem_valueAgreement a).1 (mem_and_mem_of_mem_valueAgreement b).1, fun z n => by rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ y0)]⟩
  have t1 : ∀ μ ≠ 0, ω ^ p ^ (x + y) / (∏ j, F j) ^ e / (μ ^ (p ^ x - 1) * m₀) ^ p ^ y = (ω / m₀) ^ p ^ (x + y) * ((m₀ / μ) ^ M / ∏ j, F j) ^ e := fun μ μ0 => by
    obtain ⟨q, eq⟩ := Nat.exists_eq_add_one_of_ne_zero q0
    rw [div_pow _ _ e, ← pow_mul, he, pow_add, eq, Nat.add_sub_cancel, div_right_comm, ← mul_div_assoc]; congr 1
    simp only [div_pow, mul_pow, ← pow_mul]; field_simp; ring
  have t2 : ∀ b m η η' Y, (m ^ ((p ^ b - 1) * p ^ (k + 1)) * η ^ (p ^ (k + 1) - 3) * wr X η η') ^ p ^ (x - b) / Y ^ p ^ k = (((m ^ (p ^ b - 1) * m₀) ^ p ^ (x - b)) ^ p / Y) ^ p ^ k * ((η / m₀) ^ (p ^ (k + 1) - 3) * (wr X η η' / m₀ ^ 3)) ^ p ^ (x - b) := fun b m η η' Y => by
    rw [div_pow _ Y, ← pow_mul _ p, ← pow_succ', pow_right_comm, div_mul_eq_mul_div, ← mul_pow, mul_pow _ m₀, ← pow_sub_mul_pow m₀ k3, ← pow_mul, div_pow]; congr 2; field_simp
  by_cases o : PlaceCondition X ⊤ ![S 0] W
  swap
  · obtain ⟨μ, l, c⟩ := (D.p0 w o).1
    have μ0 := ne_zero_of_not_isRegularFormAt c
    have n0 := mul_ne_zero (pow_ne_zero (p - 1) μ0) m0
    have om : PlaceCondition X ⊤ (S ∘ Fin.succ) W := ⟨w, fun i δ _ e => o ⟨w, Fin.forall_fin_one.2 fun ε _ e' => i.succ_ne_zero ((D.gv.1 _).2 0 (ε⁻¹ * δ) trivial (by rw [mul_smul, inv_smul_eq_iff]; exact e.trans e'.symm))⟩⟩
    have K : ∀ η ∈ X.M U.toSubgroup, (μ ^ (p - 1) * η) ^ p ^ x ∈ MarkedFormSet X U.toSubgroup S x := fun η q => ⟨0, m₀, P0, μ, (mem_logForms_of_single_place_of_le l D.le).1, η, q, .inr (nM c), by simp⟩
    obtain ⟨H, t, a, v, T⟩ := ch _ _ (pow_sub_one_mul q0 (μ ^ (p - 1) * m₀) ▸ K _ L0) n0 n0 (by simp [n0]) (fun m q => by
      rw [← pow_sub_one_mul p0 m, mul_div_mul_comm, ← div_pow]; exact mul_mem (pow_mem (h.pd w l c q) _) (div_mem_of_valuation_div_eq_one (q.2 W om s u) n₀)) fun m q η q' => by
      rw [mul_div_mul_comm, ← div_pow]; exact mul_mem (pow_mem (h.pd w l c q) _) (div_mem_of_valuation_div_eq_one (q'.2 W s u) n₀)
    simp only [pow_sub_one_mul q0] at H T
    have b := (mem_and_mem_of_mem_valueAgreement (H _ (K _ L1))).2
    rw [← div_pow, mul_div_mul_left _ _ (pow_ne_zero _ μ0)] at b
    have n₀' : W'.valuation (m₀ / X.d s') = 1 := eq_one_of_one_le_mul_right ((W'.valuation_le_one_iff _).2 (mem_valuationSubring_of_pow_mem q0 b)) ((W'.valuation_le_one_iff _).2 (l₀.2 _ _ u')) (by rw [← map_mul, div_mul_div_cancel₀ m0, n₁])
    have e0 : (m₀ ^ p ^ x) ^ p / (μ ^ (p - 1) * m₀) ^ p ^ x = ((m₀ / μ) ^ (p - 1)) ^ p ^ x := by rw [pow_right_comm, ← div_pow, ← pow_sub_one_mul p0 m₀, mul_div_mul_right _ _ m0, div_pow m₀]
    have V1 : ∀ {b m}, HasPolesAtMarksOnly X U.toSubgroup S x b m → W.valuation (((m ^ (p ^ b - 1) * m₀) ^ p ^ (x - b)) ^ p / (μ ^ (p - 1) * m₀) ^ p ^ x) < 1 := fun q => by
      rw [← div_mul_div_cancel₀ (pow_ne_zero p (pow_ne_zero (p ^ x) m0)), e0, ← div_pow, ← pow_sub_one_mul q0 m₀, prime_pow_form_ratio_identity p0 q.1 m0 m0, div_self m0, mul_comm]
      exact valuation_mul_lt_one_of_lt_one_of_mem₂ (by rw [map_pow, map_pow]; exact pow_lt_one' (pow_lt_one' (h.pv w c (l₀.2 W)) p1) q0) (pow_mem (mul_mem (pow_mem (mul_mem (pow_mem (div_mem_of_valuation_div_eq_one (q.2.1.2 W om s u) n₀) _) (one_mem _)) _) (pow_mem (one_mem _) _)) _)
    have V2 := fun {b m} (q : HasPolesAtMarksOnly X U.toSubgroup S x b m) => (valuation_lt_one_iff_of_mem_valueAgreement (H _ (G q L0))).1 (V1 q)
    have a1 := V1 P0
    have a2 := V2 P0
    rw [pow_zero, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero] at a1 a2
    have o' : ¬ PlaceCondition X ⊤ ![S 0] W' := fun z => by
      rw [e0, map_pow, map_pow, pow_lt_one_iff q0, pow_lt_one_iff p1] at a2
      exact n₀'.not_lt (by rw [← div_mul_div_cancel₀ μ0]; exact valuation_mul_lt_one_of_lt_one_of_mem₂ a2 (l.2 W' z s' u'))
    have k1 : ∀ W s, X.IsParameterAtPlace W s → W.valuation (m₀ / X.d s) = 1 → (¬ PlaceCondition X ⊤ ![S 0] W → W.valuation ((m₀ ^ p ^ x) ^ p / (μ ^ (p - 1) * m₀) ^ p ^ x) < 1 → W.valuation ((ω ^ p ^ (x + y) / (∏ j, F j) ^ e) ^ p / ((μ ^ (p - 1) * m₀) ^ p ^ x) ^ p ^ y) < 1) ∧
        ∀ η ∈ X.M V.toSubgroup, ∀ η' ∈ X.M V.toSubgroup, (η / m₀) ^ (p ^ (k + 1) - 3) * (wr X η η' / m₀ ^ 3) ∈ W := fun W s u n => ⟨fun o a => by
      rw [← div_mul_div_cancel₀ (pow_ne_zero (p ^ y) (pow_ne_zero p (pow_ne_zero (p ^ x) m0))), ← div_pow _ _ (p ^ y), pow_right_comm _ p, ← div_pow _ _ p, ← pow_sub_one_mul q0 m₀, t1 _ m0, pow_sub_one_mul q0, mul_comm, div_self m0, one_pow, one_div, ← Finset.prod_inv_distrib]
      exact valuation_mul_lt_one_of_lt_one_of_mem₂ (by rw [map_pow]; exact pow_lt_one' a (pow_ne_zero _ p0)) (pow_mem (mul_mem (pow_mem (div_mem_of_valuation_div_eq_one (D.o2 W u.1 s u) n) _) (pow_mem (prod_mem fun j _ => (D.p0 u.1 o).2 j) _)) _), fun η q η' q' => by
      have a := div_mem_of_valuation_div_eq_one (q.2 W s u) n
      have b := div_mem_of_valuation_div_eq_one (q'.2 W s u) n
      rw [wr_div_cube m0, sub_div, mul_div_assoc, mul_div_assoc]
      exact mul_mem (pow_mem a _) (sub_mem (mul_mem a (div_mem_of_valuation_div_eq_one (h.rg u _ b) n)) (mul_mem b (div_mem_of_valuation_div_eq_one (h.rg u _ a) n)))⟩
    refine ⟨T _ _ ▸ mul_mem (mem_valueAgreementSubring_of_valuation_lt_one ((k1 W s u n₀).1 o a1) ((k1 W' s' u' n₀').1 o' a2)) (pow_mem a _), ?_, fun z => (((k1 W s u n₀).1 o a1).ne (by rwa [T, map_mul, map_pow _ t, v, one_pow, mul_one] at z)).elim⟩
    rintro _ ⟨b, m, q, η, l, η', l', rfl⟩
    rw [T, t2]
    exact mul_mem (mem_valueAgreementSubring_of_valuation_lt_one (valuation_mul_lt_one_of_lt_one_of_mem₂ (by rw [map_pow]; exact pow_lt_one' (V1 q) (pow_ne_zero _ p0)) (pow_mem ((k1 W s u n₀).2 η l η' l') _)) (valuation_mul_lt_one_of_lt_one_of_mem₂ (by rw [map_pow]; exact pow_lt_one' (V2 q) (pow_ne_zero _ p0)) (pow_mem ((k1 W' s' u' n₀').2 η l η' l') _))) (pow_mem a _)
  obtain ⟨μ, b₀, l, P1, e1, μ0, d1, c⟩ : ∃ μ b, μ ∈ LogFormsWithPolesInOrbits X V.toSubgroup (S ∘ Fin.succ) ⊤ ∧ HasPolesAtMarksOnly X U.toSubgroup S x b μ ∧ (μ ^ (p ^ b - 1) * m₀) ^ p ^ (x - b) = μ ^ (p ^ x - 1) * m₀ ∧ μ ≠ 0 ∧ (∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup (S ∘ Fin.succ) ⊤, m / μ ∈ W) ∧
      (PlaceCondition X ⊤ (S ∘ Fin.succ) W ∧ μ = m₀ ∨ ¬ IsRegularFormAt X W μ) := by
    by_cases c : PlaceCondition X ⊤ (S ∘ Fin.succ) W
    · exact ⟨m₀, 0, mem_logForms_of_mem_forms_top l₀, P0, by simp [pow_sub_one_mul q0], m0, fun m q => div_mem_of_valuation_div_eq_one (q.2 W c s u) n₀, .inl ⟨c, rfl⟩⟩
    obtain ⟨μ, -, a, b⟩ := D.p2 V w c γ1
    exact ⟨μ, x, a, ⟨le_rfl, mem_Lf_top_of_le a D.le fun i => ⟨i, 1, (one_smul _ _).symm⟩, .inr (nM b)⟩, by simp, ne_zero_of_not_isRegularFormAt b, fun m => h.pd w a b, .inr b⟩
  have e2 : (μ ^ p) ^ (p ^ x - 1) * m₀ ^ p = (μ ^ (p ^ x - 1) * m₀) ^ p := by rw [mul_pow, pow_right_comm]
  have y0 := mul_ne_zero (pow_ne_zero (p ^ x - 1) μ0) m0
  obtain ⟨H, t, a, v, T⟩ := ch (μ ^ p) (m₀ ^ p) (e2 ▸ e1 ▸ G P1 L0) (pow_ne_zero _ μ0) (pow_ne_zero _ m0) (div_pow m₀ μ p ▸ pow_mem (d1 _ (mem_logForms_of_mem_forms_top l₀)) _) (fun m q => div_pow m μ p ▸ pow_mem (d1 m q) _) fun m q η q' => by
    rw [← pow_sub_one_mul p0 m₀, mul_div_mul_comm, ← div_pow]; exact mul_mem (pow_mem (div_mem_of_valuation_div_eq_one (q.2 W o s u) n₀) _) (div_mem_of_valuation_div_eq_one (q'.2 W s u) n₀)
  simp only [e2] at H T
  have H1 : ∀ {b m η}, HasPolesAtMarksOnly X U.toSubgroup S x b m → η ∈ X.M U.toSubgroup → (m ^ (p ^ b - 1) * η) ^ p ^ (x - b) / (μ ^ (p ^ x - 1) * m₀) ∈ valueAgreementSubring w w' σ := fun q l => mem_lhR_of_pow_mem h 1 (by rw [pow_one, div_pow]; exact H _ (G q l))
  have A0 : ∀ η ∈ X.M U.toSubgroup, η / m₀ ∈ valueAgreementSubring w w' σ := fun η q => mem_lhR_of_pow_mem h (x - b₀) (by have := H1 P1 q; rwa [← e1, ← div_pow, mul_div_mul_left _ _ (pow_ne_zero _ μ0)] at this)
  have A : ∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup ![S 0] ⊤, m / m₀ ∈ valueAgreementSubring w w' σ := fun m q => (em _).elim (A0 m) fun n => values_at_places_of_charP (p := p) (n := x - b₀) h.ev fun j _ => by
    have := H _ ⟨b₀, μ, P1, _, add_natCast_mul_mem_logForms q (mem_logForms_of_mem_forms_top l₀) j, m₀, L0, .inr (add_natCast_mul_not_mem_M q n l₀ j), rfl⟩
    rwa [← e1, pow_right_comm, ← div_pow, mul_pow, ← pow_mul, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ μ0), ← pow_sub_one_mul p0 m₀, mul_div_mul_right _ _ m0, ← div_pow, add_div, mul_div_cancel_right₀ _ m0] at this
  have B : ∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup (S ∘ Fin.succ) ⊤, m ∉ X.M U.toSubgroup → (m / μ) ^ (p ^ x - 1) ∈ valueAgreementSubring w w' σ := fun m q n => by
    have := H1 ⟨le_rfl, q, .inr n⟩ L0
    rwa [Nat.sub_self, pow_zero, pow_one, mul_div_mul_right _ _ m0, ← div_pow] at this
  obtain ⟨g0, g1, g2, g3⟩ := D.of2 o u w' l₀ n₀ (mem_Lf_top_of_le l le_rfl fun i => ⟨_, 1, (one_smul _ _).symm⟩) A (c.imp (by
    rintro ⟨c1, rfl⟩
    refine ⟨⟨w, Fin.cases (o.2 0) c1.2⟩, rfl, by_contra fun n => let ⟨m, _, k, z⟩ := D.p2 U w' n (mt (D.le ·) γ1); z (h.rm (l₀.2 W') m0 (mem_valuationSubring_of_pow_mem q1 (mem_and_mem_of_mem_valueAgreement (B m k (nM z))).2)), fun m q => (em _).elim (A0 m) fun n => values_at_places_of_charP (p := p) (n := x - 1) h.ev fun j _ => ?_⟩
    have := H1 ⟨Nat.one_le_iff_ne_zero.2 x0, add_natCast_mul_mem_logForms q (mem_logForms_of_mem_forms_top l₀) j, .inr (add_natCast_mul_not_mem_M q n l₀ j)⟩ L0
    rwa [prime_pow_form_ratio_identity p0 (Nat.one_le_iff_ne_zero.2 x0) m0 m0, div_self m0, one_pow, mul_one, mul_one, pow_one, add_div, mul_div_cancel_right₀ _ m0] at this) fun c => ⟨c, by
    have a := H1 P0 L0
    rw [pow_zero, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, ← pow_sub_one_mul q0 m₀, mul_div_mul_right _ _ m0, ← div_pow] at a
    replace a := (valuation_lt_one_iff_of_mem_valueAgreement a).1 (by rw [map_pow]; exact pow_lt_one' (h.pv w c (l₀.2 _)) q1)
    rw [map_pow, pow_lt_one_iff q1] at a
    have K : ∀ ε ∉ U, (∃ κ ∈ U.toSubgroup, κ • W = W') ∨ ∃ κ ∈ U.toSubgroup, κ • ε • W = W' := fun ε n => by
      obtain ⟨ν, k1, k2, k3⟩ := D.p2 U w (fun z => c (l.2 W z)) n
      have b := mem_valuationSubring_of_pow_mem q1 (mem_and_mem_of_mem_valueAgreement (inv_pow (ν / μ) _ ▸ inv_mem_valueAgreement (B _ k2 (nM k3)) (.inl (by rw [← inv_pow, inv_div]; exact pow_mem (h.pd w k1 k3 l) _)))).2
      refine Fin.exists_fin_two.1 ((placeCondition_or_exists_smul_eq U.toSubgroup ![W, ε • W] w').resolve_left fun z => n₁.not_lt ?_)
      rw [← div_mul_div_cancel₀ m0, ← div_mul_div_cancel₀ μ0 (a := m₀), mul_comm]
      exact valuation_mul_lt_one_of_lt_one_of_mem₂ (valuation_mul_lt_one_of_lt_one_of_mem₂ a (h.rm (k1.2 _ z) (ne_zero_of_not_isRegularFormAt k3) (inv_div ν μ ▸ b) s' u')) (mem_and_mem_of_mem_valueAgreement (A0 _ L1)).2
    refine (K γ (mt (D.le ·) γ1)).elim id fun ⟨κ, i, e⟩ => (K γ⁻¹ fun z => γ1 (D.le (inv_mem_iff.1 z))).resolve_right fun ⟨κ', j, e'⟩ => γ2 (D.le ?_)
    have := h.ok.2.2.2.2.2.2.2.1 W (γ * κ'⁻¹ * κ * γ) w (by rw [mul_smul, mul_smul, e, ← e', mul_smul, inv_smul_smul, smul_inv_smul])
    rw [show γ * γ = (γ * (κ'⁻¹ * κ) * γ⁻¹)⁻¹ * (γ * κ'⁻¹ * κ * γ) by group, this, mul_one]
    exact inv_mem (U.isNormal'.conj_mem _ (mul_mem (inv_mem j) i) γ)⟩) g2
  refine ⟨by rw [T, pow_right_comm _ p, ← div_pow, t1 _ μ0]; exact mul_mem (pow_mem (mul_mem (pow_mem g1 _) (pow_mem g2 _)) _) (pow_mem a _), ?_, fun _ => ⟨g0, ?_⟩⟩
  · rintro _ ⟨b, m, q, η, l, η', l', rfl⟩
    rw [T, t2]
    exact mul_mem (mul_mem (pow_mem (H _ (G q L0)) _) (pow_mem (mul_mem (pow_mem (A _ (mem_forms_and_logForms_of_le l D.le).2) _) (g3 _ (mem_forms_and_logForms_of_le l le_rfl).2 _ (mem_forms_and_logForms_of_le l' le_rfl).2)) _)) (pow_mem a _)
  obtain ⟨m, q, m', q', n⟩ := n3 W s u
  have d0 := h.d0 u
  rw [show m * wr X m m' / X.d s ^ 4 = m / m₀ * (wr X m m' / m₀ ^ 3) * (m₀ / X.d s) ^ 4 by field_simp, map_mul, map_pow, n₀, one_pow, mul_one, map_mul] at n
  have i := (W.valuation_le_one_iff _).2 (div_mem_of_valuation_div_eq_one (q.2 W s u) n₀)
  have j := (W.valuation_le_one_iff _).2 (mem_and_mem_of_mem_valueAgreement (g3 _ (mem_forms_and_logForms_of_le q le_rfl).2 _ (mem_forms_and_logForms_of_le q' le_rfl).2)).1
  exact ⟨_, ⟨b₀, μ, P1, m, q, m', q', rfl⟩, by rw [T, t2, e1, div_self (pow_ne_zero _ y0)]; simp only [map_mul, map_pow, map_one, eq_one_of_one_le_mul_left i j n.ge, eq_one_of_one_le_mul_right i j n.ge, v, one_pow, mul_one]⟩
end ProPGrothendieck.CurveTowers.W.X
