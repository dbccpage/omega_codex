import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part28

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {U U' V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' m m' μ : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
variable (X V S) in
def AuxiliaryCharPSubset (o : I) (x k : ℕ) : Set X.E := {z | ∃ μ ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m ∈ LogFormsWithPolesInOrbits X V ![S o] ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V ![S o] ⊤, z = μ ^ ((p ^ x - 1) * p ^ k) * m ^ (p ^ k - 3) * wr X m m'}
theorem xD.all {U V : OpenNormalSubgroup X.F} {r M x y k e : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {ω z₀ : X.E} {F : Fin r → X.E} (D : xD X U V S ω M F) (x0 : x ≠ 0) (k3 : 3 ≤ p ^ k) (he : M * e = (p ^ x - 1) * p ^ y)
    (n3 : ∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ ![S 0] W → ∃ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, W.valuation (m * wr X m m' / X.d s ^ 4) = 1) (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W') (g : z₀ ∈ PowersOfMeans X U.toSubgroup S 0 x) (z0 : z₀ ≠ 0)
    (H : ∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, z / z₀ ∈ valueAgreementSubring w w' σ) : ω ^ p ^ (x + y) / (∏ j, F j) ^ e / z₀ ^ p ^ y ∈ valueAgreementSubring w w' σ ∧ (∀ z ∈ AuxiliaryCharPSubset X V.toSubgroup S 0 x k, z / z₀ ^ p ^ k ∈ valueAgreementSubring w w' σ) ∧
      (W.valuation (ω ^ p ^ (x + y) / (∏ j, F j) ^ e / z₀ ^ p ^ y) = 1 → AreGluedPlaces X U.toSubgroup ![S 0] σ W W' ∧ ∃ z ∈ AuxiliaryCharPSubset X V.toSubgroup S 0 x k, W.valuation (z / z₀ ^ p ^ k) = 1) := by
  have h := D.k
  have p0 := h.pp.ne_zero
  obtain ⟨s, u⟩ := h.pa W w
  obtain ⟨μ, m₀, l, l', μ0, m0, d1, d2, c⟩ : ∃ μ m₀, μ ∈ LogFormsWithPolesInOrbits X V.toSubgroup S ⊤ ∧ m₀ ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤ ∧ μ ≠ 0 ∧ m₀ ≠ 0 ∧ (∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup S ⊤, m / μ ∈ W) ∧ (∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup ![S 0] ⊤, m / m₀ ∈ W) ∧
      (μ = m₀ ∧ ¬ IsRegularFormAt X W μ ∨ PlaceCondition X ⊤ ![S 0] W ∧ m₀ ∈ X.M ⊤ ∧ W.valuation (m₀ / X.d s) = 1 ∧ (PlaceCondition X ⊤ S W ∧ μ = m₀ ∨ ¬ IsRegularFormAt X W μ)) := by
    by_cases o : PlaceCondition X ⊤ ![S 0] W
    swap; · exact (D.p0 w o).1.elim fun μ q => ⟨μ, μ, (mem_logForms_of_single_place_of_le q.1 le_rfl).2, q.1, ne_zero_of_not_isRegularFormAt q.2, ne_zero_of_not_isRegularFormAt q.2, fun m => h.pd w q.1 q.2, fun m => h.pd w q.1 q.2, .inl ⟨rfl, q.2⟩⟩
    obtain ⟨m₀, l₀, n₀⟩ := h.nz u
    have m0 : m₀ ≠ 0 := fun z => by simp [z] at n₀
    by_cases c : PlaceCondition X ⊤ S W
    · exact ⟨m₀, m₀, mem_logForms_of_mem_forms_top l₀, mem_logForms_of_mem_forms_top l₀, m0, m0, fun m q => div_mem_of_valuation_div_eq_one (q.2 W c s u) n₀, fun m q => div_mem_of_valuation_div_eq_one (q.2 W o s u) n₀, .inr ⟨o, l₀, n₀, .inl ⟨c, rfl⟩⟩⟩
    obtain ⟨_, _, -, μ, -, a, b⟩ := D.p1 V o c
    exact ⟨μ, m₀, a, mem_logForms_of_mem_forms_top l₀, ne_zero_of_not_isRegularFormAt b, m0, fun m => h.pd w a b, fun m q => div_mem_of_valuation_div_eq_one (q.2 W o s u) n₀, .inr ⟨o, l₀, n₀, .inr b⟩⟩
  have up : ∀ {m}, m ∈ LogFormsWithPolesInOrbits X V.toSubgroup S ⊤ → m ∈ LogFormsWithPolesInOrbits X U.toSubgroup S ⊤ := fun l => mem_Lf_top_of_le l D.le fun i => ⟨i, 1, (one_smul _ _).symm⟩
  have y0 := mul_ne_zero (pow_ne_zero (p ^ x - 1) μ0) m0
  have a := H _ (pow_mul_mem_Ga (up l) (mem_logForms_of_single_place_of_le l' D.le).1)
  have b := inv_mem_valueAgreement a (.inl (by
    obtain ⟨m, q, m', q', b, bx, rfl⟩ := g
    rw [inv_div, prime_pow_form_ratio_identity p0 bx μ0 m0]
    exact mul_mem (pow_mem (mul_mem (pow_mem (d1 m q) _) (d2 m' q')) _) (pow_mem (d1 _ (mem_logForms_of_single_place_of_le l' D.le).2) _)))
  have v := valuation_eq_one_of_mem_of_inv_mem₇ (div_ne_zero y0 z0) (mem_and_mem_of_mem_valueAgreement a).1 (mem_and_mem_of_mem_valueAgreement b).1
  replace H : ∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, z / (μ ^ (p ^ x - 1) * m₀) ∈ valueAgreementSubring w w' σ := fun z q => by simpa only [inv_div, div_mul_div_cancel₀ z0] using mul_mem (H z q) b
  have t : ∀ z n, z / z₀ ^ n = z / (μ ^ (p ^ x - 1) * m₀) ^ n * (μ ^ (p ^ x - 1) * m₀ / z₀) ^ n := fun z n => by rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ y0)]
  have t1 : ω ^ p ^ (x + y) / (∏ j, F j) ^ e / (μ ^ (p ^ x - 1) * m₀) ^ p ^ y = (ω / m₀) ^ p ^ (x + y) * ((m₀ / μ) ^ M / ∏ j, F j) ^ e := by
    obtain ⟨q, eq⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero x p0)
    rw [div_pow _ _ e, ← pow_mul, he, pow_add, eq, Nat.add_sub_cancel, div_right_comm, ← mul_div_assoc]; congr 1
    simp only [div_pow, mul_pow, ← pow_mul]; field_simp; ring
  have t2 : ∀ ν m m', ν ^ ((p ^ x - 1) * p ^ k) * m ^ (p ^ k - 3) * wr X m m' / (μ ^ (p ^ x - 1) * m₀) ^ p ^ k = ((ν / μ) ^ (p ^ x - 1)) ^ p ^ k * (m / m₀) ^ (p ^ k - 3) * (wr X m m' / m₀ ^ 3) := fun ν m m' => by
    rw [mul_pow, ← pow_sub_mul_pow m₀ k3]; simp only [div_pow, ← pow_mul]; field_simp
  simp only [t, t1, map_mul, map_pow _ (_ / z₀), v, one_pow, mul_one]
  rcases c with ⟨rfl, c⟩ | ⟨o, l₀, n₀, c⟩
  · have k : ∀ W, IsPlaceTrivialOnConstants X.k W → ¬ IsRegularFormAt X W μ → W.valuation ((ω / μ) ^ p ^ (x + y) * ((μ / μ) ^ M / ∏ j, F j) ^ e) < 1 ∧ ∀ z ∈ AuxiliaryCharPSubset X V.toSubgroup S 0 x k, W.valuation (z / (μ ^ (p ^ x - 1) * μ) ^ p ^ k) < 1 := fun W w c => ⟨valuation_mul_lt_one_of_lt_one_of_mem₂ (by
      rw [map_pow]; exact pow_lt_one' (h.pv w c (D.o2 W w)) (pow_ne_zero _ p0)) (pow_mem (by rw [div_self μ0, one_pow, one_div, ← Finset.prod_inv_distrib]; exact prod_mem fun j _ => (D.p0 w fun o => c (l'.2 W o)).2 j) _), by
      rintro _ ⟨ν, q, m, q', m', q'', rfl⟩
      rw [t2, mul_comm, wr_div_cube μ0]
      exact valuation_mul_lt_one_of_lt_one_of_mem₂ (h.pv w c fun s u => by rw [sub_div, mul_div_assoc, mul_div_assoc]; exact sub_mem (mul_mem (h.pd w l c q') (h.rg u _ (h.pd w l c q''))) (mul_mem (h.pd w l c q'') (h.rg u _ (h.pd w l c q')))) (mul_mem (pow_mem (pow_mem (h.pd w l c q) _) _) (pow_mem (h.pd w l c q') _))⟩
    have c' : ¬ IsRegularFormAt X W' μ := fun o => by
      obtain ⟨s', u'⟩ := h.pa W' w'
      obtain ⟨m₁, l₁, n₁⟩ := h.nz u'
      have := H _ (pow_mul_mem_Ga (up l) (mem_logForms_of_mem_forms_top l₁))
      rw [mul_div_mul_left _ _ (pow_ne_zero _ μ0)] at this
      exact n₁.not_lt (by simpa only [div_mul_div_cancel₀ μ0] using valuation_mul_lt_one_of_lt_one_of_mem₂ ((valuation_lt_one_iff_of_mem_valueAgreement this).1 (h.pv w c (l₁.2 W))) (o s' u'))
    exact ⟨mul_mem (mem_valueAgreementSubring_of_valuation_lt_one (k W w c).1 (k W' w' c').1) (pow_mem a _), fun z q => mul_mem (mem_valueAgreementSubring_of_valuation_lt_one ((k W w c).2 z q) ((k W' w' c').2 z q)) (pow_mem a _), fun o => ((k W w c).1.ne ((map_mul _ _ _).trans o)).elim⟩
  obtain ⟨g0, g1, g2, g3⟩ := D.off x0 o u w' l₀ n₀ l c H
  refine ⟨mul_mem (mul_mem (pow_mem g1 _) (pow_mem g2 _)) (pow_mem a _), ?_, fun _ => ⟨g0, ?_⟩⟩
  · rintro _ ⟨ν, q, m, q', m', q'', rfl⟩
    rw [t2]
    exact mul_mem (mul_mem (mul_mem (pow_mem (by simpa only [mul_div_mul_right _ _ m0, div_pow] using H _ (pow_mul_mem_Ga (up q) (mem_logForms_of_mem_forms_top l₀))) _) (pow_mem (by simpa only [mul_div_mul_left _ _ (pow_ne_zero _ μ0)] using H _ (pow_mul_mem_Ga (up l) (mem_logForms_of_single_place_of_le q' D.le).1)) _)) (g3 m q' m' q'')) (pow_mem a _)
  obtain ⟨m, q, m', q', n⟩ := n3 W s u o
  have d0 := h.d0 u
  rw [show m * wr X m m' / X.d s ^ 4 = m / m₀ * (wr X m m' / m₀ ^ 3) * (m₀ / X.d s) ^ 4 by field_simp, map_mul, map_pow, n₀, one_pow, mul_one, map_mul] at n
  have := ((W.valuation_le_one_iff _).2 (d2 m (mem_logForms_of_single_place_of_le q D.le).1))
  have t := ((W.valuation_le_one_iff _).2 (mem_and_mem_of_mem_valueAgreement (g3 m q m' q')).1)
  replace n := And.intro (eq_one_of_one_le_mul_left this t n.ge) (eq_one_of_one_le_mul_right this t n.ge)
  exact ⟨_, ⟨μ, l, m, q, m', q', rfl⟩, by simp only [t2, map_mul, map_pow, div_self μ0, map_one, n.1, n.2, one_pow, mul_one]⟩
theorem charPLeads_dat (h : xK X) (p2 : p ≠ 2) (x1 : X1) (x5 : X5) (x6 : X6) {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} (gv : HasTwoPoleForms X S) (V : OpenNormalSubgroup X.F) (ne : ∃ γ, γ ∉ V) {ω} (f : X.IsFixedBySubgroup₆ ⊤ ω) (o : ∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ ![S 0] W → W.valuation (ω / X.d s) = 1)
    {n : ℕ} (od : ∀ s, X.IsParameterAtPlace (S 0) s → HasOrderAt₂ X (S 0) (ω / X.d s) n) : ∃ U M F, ∃ c ≠ (0 : X.k), M ≠ 0 ∧ xD X U V S (c • ω) M F := by
  have w := (gv.1 0).1
  have g0 : HasTwoPoleForms X ![S 0] := ⟨Fin.forall_fin_one.2 ⟨w, fun _ _ _ _ => Subsingleton.elim _ _⟩, fun U => Fin.forall_fin_one.2 (Fin.forall_fin_one.2 (gv.2 U 0 0))⟩
  have nt : V.toOpenSubgroup ≠ ⊤ := fun e => ne.elim fun γ q => q (e.ge trivial : γ ∈ V.toOpenSubgroup)
  obtain ⟨U₁, a1, b1⟩ := x5 p X V.toOpenSubgroup h.pp h.ok r S p2 gv
  obtain ⟨U₂, a2, b2⟩ := x5 p X V.toOpenSubgroup h.pp h.ok 0 _ p2 g0
  obtain ⟨U, lU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U₁ ⊓ U₂).isOpen (one_mem _)
  obtain ⟨s, u⟩ := h.pa _ w
  have s0 : (S 0).valuation s ≠ 0 := by simpa using h.s0 u
  have d0 := h.d0 u
  obtain ⟨m₀, l₀, n₀⟩ := h.nz u
  have m0 : m₀ ≠ 0 := fun z => by simp [z] at n₀
  obtain ⟨μ, l, c⟩ := exists_logForm_pair_not_isRegularFormAt h gv V (γ := 1) (δ := ne.choose) (i := 0) (j := 0) fun _ => by simpa using ne.choose_spec
  replace l : μ ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤ := mem_Lf_top_of_le l le_rfl (Fin.forall_fin_two.2 ⟨⟨0, _, rfl⟩, 0, _, rfl⟩)
  rw [one_smul] at c
  have f0 : m₀ ∈ levelSubfield X V.toSubgroup := h.fl (mem_logForms_of_mem_forms_top (S := S) (U := ⊤) l₀)
  have ft := div_mem f0 (h.fl l)
  have nr : ∀ a (d : ℤ), (S 0).valuation a = (S 0).valuation s ^ d → ∃ c ≠ (0 : X.k), hasValueAt₂ (S 0) (c • a / (m₀ / μ) ^ d) (1 : X.k) := fun a d e => by
    have v : (S 0).valuation (a / (m₀ / μ) ^ d) = 1 := by
      rw [map_div₀, map_zpow₀, show m₀ / μ = m₀ / X.d s * s / (μ / (X.d s / s)) by have := h.s0 u; field_simp, map_div₀, h.po u l c, map_mul, n₀, e, one_mul, div_one, div_self (zpow_ne_zero _ s0)]
    obtain ⟨c, q⟩ := h.ev _ w _ (mem_and_inv_mem_of_valuation_eq_one v).1
    have c0 := mt (valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place w) q).2 v.not_lt
    exact ⟨c⁻¹, inv_ne_zero c0, by simpa only [inv_mul_cancel₀ c0, Algebra.smul_def, mul_div_assoc] using hasValueAt_mul (algebraMap_mem_of_place w) (hasValueAt_algebraMap c⁻¹) q⟩
  have sv : ∀ W : ValuationSubring X.E, IsPlaceTrivialOnConstants X.k W → ∀ c ≠ (0 : X.k), ∀ a, W.valuation (c • a) = W.valuation a := fun W w c o a => by rw [Algebra.smul_def, map_mul, valuation_eq_one_of_mem_of_inv_mem₇ ((map_ne_zero _).2 o) (algebraMap_mem_of_place w c) (map_inv₀ (algebraMap X.k X.E) c ▸ algebraMap_mem_of_place w _), one_mul]
  have fc : ∀ (c : X.k), ∀ a ∈ levelSubfield X ⊤, c • a ∈ levelSubfield X ⊤ := fun c a q => Algebra.smul_def c a ▸ mul_mem (algebraMap_mem_levelSubfield c) q
  have ds : ∀ i j, i ≠ j → ∀ γ : X.F, γ • S i ≠ S j := fun i j q γ e => q ((gv.1 i).2 j γ trivial e)
  choose N N0 a ha using fun j : Fin r => ((x1 p X ⊤ h.pp h.ok).2.1 2 ![S j.succ, S 0] ![1, -1] (Fin.forall_fin_two.2 ⟨⟨(gv.1 _).1, Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun γ _ e => (ds _ _ j.succ_ne_zero γ e).elim⟩⟩, w,
    Fin.forall_fin_two.2 ⟨fun γ _ e => (ds _ _ j.succ_ne_zero.symm γ e).elim, fun _ _ _ => rfl⟩⟩)).2 (by simp)
  choose κ κ0 hκ using fun j => nr (a j) _ ((ha j).2.1 1 s u)
  replace ha : ∀ j, HasDivisor₂ X ⊤ ![S j.succ, S 0] (N j • ![1, -1]) (κ j • a j) := fun j => ⟨fc _ _ (ha j).1, fun i t q => (sv _ q.1 _ (κ0 j) _).trans ((ha j).2.1 i t q), fun W q => (sv _ q.1 _ (κ0 j) _).trans ((ha j).2.2 W q)⟩
  choose E E0 hE using fun (j i : Fin r) => show ∃ E ≠ 0, i ≠ j → hasValueAt₂ (S i.succ) ((κ j • a j) ^ E) (1 : X.k) by
    by_cases q : i = j
    · exact ⟨1, one_ne_zero, (absurd q ·)⟩
    have v := (ha j).2.2 (S i.succ) ⟨(gv.1 _).1, Fin.forall_fin_two.2 ⟨fun γ _ => ds _ _ (by simpa using Ne.symm q) γ, fun γ _ => ds _ _ i.succ_ne_zero.symm γ⟩⟩
    obtain ⟨c, t⟩ := h.ev _ (gv.1 _).1 _ (mem_and_inv_mem_of_valuation_eq_one v).1
    obtain ⟨n, n0, e⟩ := h.ok.1 c
    exact ⟨p ^ n - 1, Nat.sub_ne_zero_of_lt (one_lt_pow₀ h.pp.one_lt n0), fun _ => mul_right_cancel₀ (mt (valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place (gv.1 _).1) t).2 v.not_lt) ((pow_sub_one_mul (pow_ne_zero n h.pp.ne_zero) c).trans (e.trans (one_mul c).symm)) ▸ hasValueAt_pow (algebraMap_mem_of_place (gv.1 _).1) t _⟩
  choose t ht using fun j => Finset.dvd_prod_of_mem (fun j => N j * ∏ i, E j i) (Finset.mem_univ j)
  obtain ⟨c₀, c0, hc⟩ := nr (ω / m₀) n (by rw [← div_div_div_cancel_right₀ d0, map_div₀, n₀, div_one, od s u s u])
  rw [← smul_div_assoc] at hc
  replace o : ∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ ![S 0] W → W.valuation (c₀ • ω / X.d s) = 1 := fun W s u q => by rw [smul_div_assoc, sv W u.1 _ c0, o W s u q]
  have o0 : IsRegularFormAt X (S 0) (c₀ • ω) := (h.ri u).2 (((S 0).valuation_le_one_iff _).1 (by rw [smul_div_assoc, sv _ w _ c0, od s u s u, zpow_natCast]; exact pow_le_one' u.2.2.1.le n))
  replace f := fc c₀ ω f
  refine ⟨U, _, fun j => (κ j • a j) ^ ((∏ i, E j i) * t j), c₀, c0, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => mul_ne_zero (N0 j) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => E0 j i), ?_⟩
  generalize c₀ • ω = ω at f o o0 hc
  have o2 : ∀ W, IsPlaceTrivialOnConstants X.k W → IsRegularFormAt X W ω := fun W q => (placeCondition_or_exists_smul_eq ⊤ ![S 0] q).elim (fun z s u => (mem_and_inv_mem_of_valuation_eq_one (o W s u z)).1) (Fin.exists_fin_one.1 · |>.elim fun γ z => z.2 ▸ f γ trivial ▸ (h.rs w).2 o0)
  have ω0 : ω ≠ 0 := fun z => by simp [z, hasValueAt₂] at hc
  refine ⟨h, gv, fun _ m => a1 (lU m).1, ne, f, o2, fun j => ⟨⟨(levelSubfield X ⊤).pow_mem (ha j).1 _, fun i s u => ?_, fun W q => by rw [map_pow, (ha j).2.2 W q, one_pow]⟩, fun i q => ?_⟩, fun b σ W W' g => ?_⟩
  · rw [map_pow, (ha j).2.1 i s u, ← zpow_natCast, ← zpow_mul, ht j]; congr 1; fin_cases i <;> simp [mul_assoc]
  · obtain ⟨z, e⟩ := Finset.dvd_prod_of_mem (E j) (Finset.mem_univ i)
    simpa only [e, pow_mul, one_pow] using hasValueAt_pow (algebraMap_mem_of_place (gv.1 _).1) (hasValueAt_pow (algebraMap_mem_of_place (gv.1 _).1) (hE j i q) z) (t j)
  have mo : ∀ {J : Type} {S' : J → _} {T : Subgroup X.F}, U.toSubgroup ≤ T → AreGluedPlaces X U.toSubgroup S' σ W W' → AreGluedPlaces X T S' σ W W' := fun le ⟨a, b, s, s', c, c0, u, u', k⟩ => ⟨a, b, s, s', c, c0, u, u', fun m q => k m (mem_Lf_top_of_le q le fun i => ⟨i, 1, (one_smul _ _).symm⟩)⟩
  obtain ⟨β, B, k1, k2, k3, k4⟩ : ∃ β, IsLevelMapOver X V.toSubgroup σ β ∧ (∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, β m * X.d (β X.x) = m) ∧ (∀ a, X.IsFixedBySubgroup₆ V.toSubgroup a → X.d (β a) = β (X.d a) * X.d (β X.x) ∧ ∀ γ : X.F, β (γ • a) = γ • β a ∧ (β a ∈ γ • S 0 ↔ a ∈ γ • S 0)) ∧
      carriesPlaceOnLevel V.toSubgroup β W W' ∧ (b → ∀ j, carriesPlaceOnLevel ⊤ β (S j) (S j)) := by
    cases b
    · exact (x6 p X V.toOpenSubgroup h.pp h.ok 0 _ p2 g0 nt inferInstance σ (b2 σ W W' (mo (fun _ m => (lU m).2) g))).imp fun β q => ⟨q.1, q.2.1, fun a m => (q.2.2.1 a m).imp_right fun z γ => (z γ).imp_right (· 0), q.2.2.2 W W' (mo (fun _ m => a1 (lU m).1) g), by simp⟩
    · exact (x6 p X V.toOpenSubgroup h.pp h.ok r S p2 gv nt inferInstance σ (b1 σ W W' (mo (fun _ m => (lU m).1) g))).imp fun β q => ⟨q.1, fun m z => q.2.1 m (mem_logForms_of_single_place_of_le z le_rfl).2, fun a m => (q.2.2.1 a m).imp_right fun z γ => (z γ).imp_right (· 0),
        q.2.2.2 W W' (mo (fun _ m => a1 (lU m).1) g), fun _ j a m => by simpa using ((q.2.2.1 a (mem_levelSubfield_of_mem_top m)).2 1).2 j⟩
  have cm := fun a m δ => ((k2 a m).2 δ).1
  have r0 : carriesPlaceOnLevel V.toSubgroup β (S 0) (S 0) := fun a m => by simpa using ((k2 a m).2 1).2
  have b0 := right_ne_zero_of_mul ((k1 m₀ (mem_logForms_of_mem_forms_top l₀)).trans_ne m0)
  have bd : ∀ a ∈ levelSubfield X V.toSubgroup, ∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, β (a / m) = β a * X.d (β X.x) / m := fun a q m z => by rw [levelMap_div B q (h.fl z), ← mul_div_mul_right _ _ b0, k1 m z]
  have bt : ∀ d : ℤ, β ((m₀ / μ) ^ d) = (m₀ / μ) ^ d := fun d => by rw [beta_zpow B ft, bd _ f0 _ l, k1 m₀ (mem_logForms_of_mem_forms_top l₀)]
  refine ⟨β, B, k3, ?_, k1, fun a m => (k2 a m).1, fun a m => (h.top B cm).1.mapsTo m, fun j q => (beta_pow₂ B (mem_levelSubfield_of_mem_top (ha j).1) _).trans (congrArg (· ^ _)
    (h.fx B cm (ha j) (Fin.forall_fin_two.2 ⟨⟨(gv.1 _).1, q.elim (k4 · _) id⟩, w, fun a m => r0 a (mem_levelSubfield_of_mem_top m)⟩) w r0 (zpow_mem ft _) (bt _) (hκ j)))⟩
  obtain ⟨c, e⟩ := h.ct (β ω * X.d (β X.x) / ω) fun W' w' => by
    obtain ⟨s', u'⟩ := h.pa W' w'
    obtain ⟨m, q, n⟩ := h.nz u'
    have m1 : m ≠ 0 := fun z => by simp [z] at n
    have fm := div_mem (mem_levelSubfield_of_mem_top (V := V.toSubgroup) f) (h.fl (mem_logForms_of_mem_forms_top (S := S) (U := ⊤) q))
    rw [← div_div_div_cancel_right₀ m1, ← bd _ (mem_levelSubfield_of_mem_top f) _ (mem_logForms_of_mem_forms_top q)]
    obtain z | z := placeCondition_or_exists_smul_eq ⊤ ![S 0] w'
    swap
    · obtain ⟨γ, -, rfl⟩ := Fin.exists_fin_one.1 z
      exact (mem_and_inv_mem_of_valuation_eq_one (h.or B w' (fun a m => ((k2 a m).2 γ).2) fm (div_ne_zero ω0 m1))).1
    obtain ⟨W, w, r⟩ := h.tr B w'
    obtain ⟨s, u⟩ := h.pa W w
    obtain ⟨m₁, q₁, n₁⟩ := h.nz u
    have f1 : m₁ ∈ levelSubfield X V.toSubgroup := h.fl (mem_logForms_of_mem_forms_top (S := S) (U := ⊤) q₁)
    have := mul_mem (div_mem_of_valuation_div_eq_one (o2 W w s u) n₁) ((r _ (div_mem f1 (h.fl (mem_logForms_of_mem_forms_top (S := S) (U := ⊤) q)))).1 (by rw [bd _ f1 _ (mem_logForms_of_mem_forms_top q), k1 _ (mem_logForms_of_mem_forms_top q₁)]; exact div_mem_of_valuation_div_eq_one (q₁.2 W' s' u') n))
    rw [div_mul_div_cancel₀ fun z => by simp [z] at n₁] at this
    rw [div_eq_mul_inv, inv_div]
    exact mul_mem ((r _ fm).2 this) (div_mem_of_valuation_div_eq_one (q.2 W' s' u') (o W' s' u' z))
  have y := hasValueAt_beta B (div_mem (div_mem (mem_levelSubfield_of_mem_top f) f0) (zpow_mem ft n)) r0 hc
  rw [levelMap_div B (div_mem (mem_levelSubfield_of_mem_top f) f0) (zpow_mem ft n), bt, bd _ (mem_levelSubfield_of_mem_top f) _ (mem_logForms_of_mem_forms_top l₀), (div_eq_iff ω0).1 e, mul_div_assoc, mul_div_assoc] at y
  rw [(div_eq_iff ω0).1 e, show c = 1 by simpa using hasValueAt_unique₂ (algebraMap_mem_of_place w) (hasValueAt_mul (algebraMap_mem_of_place w) (hasValueAt_algebraMap c) hc) y, map_one, one_mul]
end ProPGrothendieck.CurveTowers.W.X
