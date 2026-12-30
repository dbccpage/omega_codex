import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part21

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
structure ValuationRadiusFamily {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
    (U : OpenNormalSubgroup Y.Q) (a : ℕ) (c : ℝ) (Xa : ℝ → Set T.KK) : Prop where
  m3 : ∀ m m' η η' R R', ∀ b ≤ a, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m' R' → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η ⊥ → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η' ⊥ →
    (∀ i q, (R' i q → i = 0) ∧ ¬ R 0 q) → b = 0 ∨ R ≠ ⊥ → (m' = η ∨ R' ≠ ⊥ → ∃ ξ ∈ Xa 1, v (ξ ^ p ^ (b + 1) - m ^ ((p ^ b - 1) * p) * m' ^ (p - 1) * η) < 1) ∧
      ∀ k ≥ 2, ∃ ξ, (ζ k - 1) • ξ ∈ Xa ‖ζ k - 1‖ ∧ v (ξ ^ p ^ (b + k) - m ^ ((p ^ b - 1) * p ^ k) * η ^ (p ^ k - 3) * (η * D η' - η' * D η)) < 1
  gp : ∀ (n : ℕ) (ξ : Fin (p ^ n) → T.KK) (ρ : Fin (p ^ n) → ℝ) (ρ' : ℝ), 0 < ρ' → ρ' ^ p ^ n = ∏ i, ρ i → (∀ i, c⁻¹ ≤ ρ i ∧ ρ i ≤ c ∧ ξ i ∈ Xa (ρ i)) → ∃ μ ∈ Xa ρ', v (μ ^ p ^ n - ∏ i, ξ i) < ∏ i, ρ i
  zr : ∀ ρ > 0, 0 ∈ Xa ρ
  sb : ∀ ρ > 0, ∀ ξ ∈ Xa ρ, ∀ ξ' ∈ Xa ρ, ξ - ξ' ∈ Xa ρ
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
  {V : Fin (r + 1) → ValuationSubring T.KK} {R : CurveTowers.S.CharPTower p} {ρ : Y.Q →* R.F} {C : Fin (r + 1) → ValuationSubring R.E} {G : Subring (T.KK × R.E)} (F : ResidueMapGraph T v D x ζ S V R ρ C G)
  {U : OpenNormalSubgroup Y.Q} {U' : Subgroup R.F} (hU : U.toSubgroup = U'.comap ρ) {a : ℕ} {c : ℝ} {Xa : ℝ → Set T.KK} (E : ValuationRadiusFamily T v D ζ S U a c Xa)
include F
theorem mem_graph_of_abv_sub_lt_one {b b' y} (h : (b, y) ∈ G) (k : v (b' - b) < 1) : (b', y) ∈ G := ((F.le b y h).2.2 b').2 k
theorem mem_Lf_poles_in_some_orbits {I : Type} (S' : I → ValuationSubring R.E) (j : I → Fin (r + 1)) (hS : ∀ i, S' i = C (j i)) {m : R.E} (hm : m ∈ X.LogFormsWithPolesInOrbits R U' S' ⊤) :
    m ∈ X.LogFormsWithPolesInOrbits R U' C ⊤ ∧ (∀ i q, ¬ X.IsRegularFormAt R (ρ q • C i) m → ∃ i', j i' = i) ∧ (m ∉ R.M U' → (fun i q => ¬ X.IsRegularFormAt R (ρ q • C i) m) ≠ ⊥) := by
  have sub : ∀ W, PlaceCondition R ⊤ C W → PlaceCondition R ⊤ S' W := fun W o => ⟨o.1, fun i γ hγ => hS i ▸ o.2 (j i) γ hγ⟩
  refine ⟨⟨hm.1, fun W o => hm.2 W (sub W o)⟩, fun i q n => ?_, fun nm e => nm ⟨hm.1, fun W s pa => ?_⟩⟩
  · by_contra e
    refine n (hm.2 _ ⟨CurveTowers.S.place_smul₂ (F.gv.1 i).1 _, fun i' γ _ eq => e ⟨i', ?_⟩⟩)
    rw [hS] at eq
    exact (F.gv.1 (j i')).2 i ((ρ q)⁻¹ * γ) trivial (by rw [mul_smul, eq, inv_smul_smul])
  · by_contra cc
    have nr : ¬ X.IsRegularFormAt R W m := fun g => cc (g s pa)
    have no : ¬ ∀ i, ∀ γ ∈ (⊤ : Subgroup R.F), γ • C i ≠ W := fun h => nr (hm.2 W (sub W ⟨pa.1, h⟩))
    push Not at no
    obtain ⟨i, γ, -, rfl⟩ := no
    obtain ⟨q, rfl⟩ := F.rs γ
    exact (congrFun (congrFun e i) q).mp nr
omit F in
theorem mem_Lf_and_regular_of_mem_M {η : R.E} (h : η ∈ R.M U') : η ∈ X.LogFormsWithPolesInOrbits R U' C ⊤ ∧ (fun (i : Fin (r + 1)) (q : Y.Q) => ¬ X.IsRegularFormAt R (ρ q • C i) η) = ⊥ :=
  ⟨⟨h.1, fun W _ s pa => h.2 W s pa⟩, funext fun _ => funext fun _ => eq_false (not_not_intro fun s pa => h.2 _ s pa)⟩
include hU
theorem exists_hasLogFormClassOfLayer_mem_graph {m : R.E} (h : m ∈ X.LogFormsWithPolesInOrbits R U' C ⊤) : ∃ a, (a, m) ∈ G ∧ (∀ d ∈ DistinguishedElements T v, T.af d a = a) ∧ HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup a fun i q => ¬ X.IsRegularFormAt R (ρ q • C i) m :=
  F.lo U m (fun d i => by
    show d ∈ U.toSubgroup
    rw [hU]
    exact (show ρ d ∈ U' from (F.rk d).2 i ▸ one_mem _)) (by rwa [hU, Subgroup.map_comap_eq_self_of_surjective F.rs])
include E
theorem exists_pow_pair_mem_of_mem_Ha {y : R.E} (hy : y ∈ X.MarkedFormSet R U' C a) : ∃ ξ ∈ Xa 1, (ξ ^ p ^ (a + 1), y) ∈ G := by
  obtain ⟨b, m, ⟨ba, hm, bm⟩, m', hm', η, hη, mo, rfl⟩ := hy
  obtain ⟨m1, m2, m3⟩ := mem_Lf_poles_in_some_orbits F (C ∘ Fin.succ) Fin.succ (fun _ => rfl) hm
  obtain ⟨n1, n2, n3⟩ := mem_Lf_poles_in_some_orbits F ![C 0] (fun _ => 0) (fun i => by simp) hm'
  obtain ⟨am, gm, -, lm⟩ := exists_hasLogFormClassOfLayer_mem_graph F hU m1
  obtain ⟨aη, gη, -, lη⟩ := exists_hasLogFormClassOfLayer_mem_graph F hU (mem_Lf_and_regular_of_mem_M (ρ := ρ) hη).1
  obtain ⟨am', gm', lm', hh⟩ : ∃ am', (am', m') ∈ G ∧ HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup am' (fun i q => ¬ X.IsRegularFormAt R (ρ q • C i) m') ∧ (am' = aη ∨ (fun i q => ¬ X.IsRegularFormAt R (ρ q • C i) m') ≠ ⊥) := by
    rcases mo with rfl | nm
    · exact ⟨aη, gη, lη, .inl rfl⟩
    · obtain ⟨a', g', -, l'⟩ := exists_hasLogFormClassOfLayer_mem_graph F hU n1
      exact ⟨a', g', l', .inr (n3 nm)⟩
  rw [(mem_Lf_and_regular_of_mem_M (ρ := ρ) (C := C) hη).2] at lη
  obtain ⟨ξ, hξ, lt⟩ := (E.m3 am am' aη aη _ _ b ba lm lm' lη lη (fun i q => ⟨fun h => (n2 i q h).elim fun _ e => e.symm, fun h => (m2 0 q h).elim fun i' e => Fin.succ_ne_zero i' e⟩) (bm.imp_right m3)).1 hh
  have := A.P.pair_pow_mem₂ (mem_graph_of_abv_sub_lt_one F (A.P.mul_mem_graph (A.P.mul_mem_graph (A.P.pair_pow_mem₂ gm _) (A.P.pair_pow_mem₂ gm' _)) gη) lt) (p ^ (a - b))
  rw [← pow_mul, ← pow_add, show b + 1 + (a - b) = a + 1 by omega] at this
  exact ⟨ξ, hξ, this⟩
theorem exists_pow_pair_mem_of_mem_Hb {k : ℕ} (k0 : k ≠ 0) {y : R.E} (hy : y ∈ X.MarkedFormLevelSet R U' C a k) : ∃ ξ, (ζ (k + 1) - 1) • ξ ∈ Xa ‖ζ (k + 1) - 1‖ ∧ (ξ ^ p ^ (a + k + 1), y) ∈ G := by
  obtain ⟨b, m, ⟨ba, hm, bm⟩, η, hη, η', hη', rfl⟩ := hy
  obtain ⟨m1, m2, m3⟩ := mem_Lf_poles_in_some_orbits F (C ∘ Fin.succ) Fin.succ (fun _ => rfl) hm
  obtain ⟨am, gm, -, lm⟩ := exists_hasLogFormClassOfLayer_mem_graph F hU m1
  obtain ⟨aη, gη, fη, lη⟩ := exists_hasLogFormClassOfLayer_mem_graph F hU (mem_Lf_and_regular_of_mem_M (ρ := ρ) hη).1
  obtain ⟨aη', gη', fη', lη'⟩ := exists_hasLogFormClassOfLayer_mem_graph F hU (mem_Lf_and_regular_of_mem_M (ρ := ρ) hη').1
  rw [(mem_Lf_and_regular_of_mem_M (ρ := ρ) (C := C) hη).2] at lη
  rw [(mem_Lf_and_regular_of_mem_M (ρ := ρ) (C := C) hη').2] at lη'
  obtain ⟨ξ, hξ, lt⟩ := (E.m3 am aη aη aη' _ _ b ba lm lη lη lη' (fun i q => ⟨fun h => False.elim h, fun h => (m2 0 q h).elim fun i' e => Fin.succ_ne_zero i' e⟩) (bm.imp_right m3)).2 (k + 1) (by omega)
  have := A.P.pair_pow_mem₂ (mem_graph_of_abv_sub_lt_one F (A.P.mul_mem_graph (A.P.mul_mem_graph (A.P.pair_pow_mem₂ gm _) (A.P.pair_pow_mem₂ gη _)) (A.P.pair_sub_mem (A.P.mul_mem_graph gη (F.dr _ _ gη' fη').1) (A.P.mul_mem_graph gη' (F.dr _ _ gη fη).1))) lt) (p ^ (a - b))
  rw [← pow_mul, ← pow_add, show b + (k + 1) + (a - b) = a + k + 1 by omega] at this
  exact ⟨ξ, hξ, this⟩
theorem exists_lead_pow_mem_graph_of_prod (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {k i n : ℕ} (k0 : k ≠ 0) (le : i * p ^ k ≤ p ^ n) {c1 : Qb p} (hc : c1 ^ p ^ n = (ζ (k + 1) - 1) ^ (i * p ^ k)) (z0 : ζ (k + 1) - 1 ≠ 0)
    (b1 : c⁻¹ ≤ ‖ζ (k + 1) - 1‖) (b2 : ‖ζ (k + 1) - 1‖ ≤ c) (o1 : c⁻¹ ≤ 1) (o2 : 1 ≤ c) {z : R.E} (hz : z ∈ X.MarkedFormLevelSet R U' C a k) {u : Fin (p ^ n - i * p ^ k) → R.E} (hu : ∀ j, u j ∈ X.MarkedFormSet R U' C a) :
    ∃ μ ∈ Xa ‖c1‖, ((c1⁻¹ • μ) ^ p ^ (a + 1 + n), z ^ i * ∏ j, u j) ∈ G := by
  obtain ⟨ξz, xz, gz⟩ := exists_pow_pair_mem_of_mem_Hb F hU E k0 hz
  choose ξu xu gu using fun j => exists_pow_pair_mem_of_mem_Ha F hU E (hu j)
  have c0 : c1 ≠ 0 := fun o => pow_ne_zero (i * p ^ k) z0 (by rw [← hc, o, zero_pow (pow_ne_zero _ hp.out.ne_zero)])
  generalize ζ (k + 1) - 1 = ϖ at *
  have gpN : ∀ N, N = p ^ n → ∀ (ξ : Fin N → T.KK) (ρ : Fin N → ℝ), ‖c1‖ ^ N = ∏ i, ρ i → (∀ i, c⁻¹ ≤ ρ i ∧ ρ i ≤ c ∧ ξ i ∈ Xa (ρ i)) → ∃ μ ∈ Xa ‖c1‖, v (μ ^ N - ∏ i, ξ i) < ∏ i, ρ i := by
    rintro N rfl ξ ρ
    exact E.gp n ξ ρ ‖c1‖ (norm_pos_iff.2 c0)
  have eN : i * p ^ k + (p ^ n - i * p ^ k) = p ^ n := Nat.add_sub_cancel' le
  obtain ⟨μ, hμ, lt⟩ := gpN _ eN (Fin.append (fun _ => ϖ • ξz) ξu) (Fin.append (fun _ => ‖ϖ‖) fun _ => 1) (by
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
    rw [eN, ← norm_pow, hc, norm_pow]) (Fin.addCases (fun j => by simp only [Fin.append_left]; exact ⟨b1, b2, xz⟩) fun j => by simp only [Fin.append_right]; exact ⟨o1, o2, xu j⟩)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at lt
  rw [eN] at lt
  have e : (c1⁻¹ • μ) ^ p ^ n - ξz ^ (i * p ^ k) * ∏ j, ξu j = (c1 ^ p ^ n)⁻¹ • (μ ^ p ^ n - (ϖ • ξz) ^ (i * p ^ k) * ∏ j, ξu j) := by
    rw [smul_sub, smul_pow, inv_pow, smul_pow ϖ, ← hc, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ c0), one_smul]
  have lt' : v ((c1⁻¹ • μ) ^ p ^ n - ξz ^ (i * p ^ k) * ∏ j, ξu j) < 1 := by
    rw [e, Algebra.smul_def, map_mul, cv, norm_inv, hc, norm_pow]
    exact (inv_mul_lt_iff₀ (pow_pos (norm_pos_iff.2 z0) _)).2 (by rwa [mul_one])
  have gB : ((ξz ^ (i * p ^ k) * ∏ j, ξu j) ^ p ^ (a + 1), z ^ i * ∏ j, u j) ∈ G := by
    have := A.P.mul_mem_graph (A.P.pair_pow_mem₂ gz i) (prod_pair_mem Finset.univ gu)
    rwa [show (ξz ^ p ^ (a + k + 1)) ^ i * ∏ j, ξu j ^ p ^ (a + 1) = (ξz ^ (i * p ^ k) * ∏ j, ξu j) ^ p ^ (a + 1) by
      rw [mul_pow, Finset.prod_pow, ← pow_mul, ← pow_mul]; congr 2; ring] at this
  have vB : v (ξz ^ (i * p ^ k) * ∏ j, ξu j) ≤ 1 := by
    have := (F.le _ _ gB).1
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero)] at this
  have := mem_graph_of_abv_sub_lt_one F gB (val_pow_sub_pow_lt_one na lt' vB (p ^ (a + 1)))
  rw [← pow_mul, ← pow_add, add_comm n] at this
  exact ⟨μ, hμ, this⟩
theorem exists_lead_pow_mem_graph_of_mem_closure (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {k i n : ℕ} (k0 : k ≠ 0) (le : i * p ^ k ≤ p ^ n) {c1 : Qb p} (hc : c1 ^ p ^ n = (ζ (k + 1) - 1) ^ (i * p ^ k)) (z0 : ζ (k + 1) - 1 ≠ 0)
    (b1 : c⁻¹ ≤ ‖ζ (k + 1) - 1‖) (b2 : ‖ζ (k + 1) - 1‖ ≤ c) (o1 : c⁻¹ ≤ 1) (o2 : 1 ≤ c) {P : R.E}
    (hP : P ∈ AddSubgroup.closure {y | ∃ z ∈ X.MarkedFormLevelSet R U' C a k, ∃ u : Fin (p ^ n - i * p ^ k) → R.E, (∀ i, u i ∈ X.MarkedFormSet R U' C a) ∧ y = z ^ i * ∏ i, u i}) :
    ∃ μ ∈ Xa ‖c1‖, ((c1⁻¹ • μ) ^ p ^ (a + 1 + n), P) ∈ G := by
  have c0 : 0 < ‖c1‖ := norm_pos_iff.2 fun o => pow_ne_zero (i * p ^ k) z0 (by rw [← hc, o, zero_pow (pow_ne_zero _ hp.out.ne_zero)])
  have q0 := pow_ne_zero (a + 1 + n) hp.out.ne_zero
  have v1 : ∀ {μ : T.KK} {y : R.E}, ((c1⁻¹ • μ) ^ p ^ (a + 1 + n), y) ∈ G → v (c1⁻¹ • μ) ≤ 1 := fun g => by
    have := (F.le _ _ g).1
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg _) q0] at this
  induction hP using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨z, hz, u, hu, rfl⟩ := h
    exact exists_lead_pow_mem_graph_of_prod F hU E na cv k0 le hc z0 b1 b2 o1 o2 hz hu
  | zero => exact ⟨0, E.zr _ c0, by rw [smul_zero, zero_pow q0]; exact zero_mem G⟩
  | add y y' _ _ h h' =>
    obtain ⟨μ, hμ, g⟩ := h
    obtain ⟨ν, hν, g'⟩ := h'
    refine ⟨μ + ν, by simpa using E.sb _ c0 μ hμ _ (E.sb _ c0 0 (E.zr _ c0) ν hν), ?_⟩
    have s : ((c1⁻¹ • μ) ^ p ^ (a + 1 + n) + (c1⁻¹ • ν) ^ p ^ (a + 1 + n), y + y') ∈ G := add_mem g g'
    rw [smul_add]
    refine mem_graph_of_abv_sub_lt_one F s ?_
    rw [← sub_sub]
    exact CurveTowers.S.frobenius_abv_add_pow_pow_sub_lt_one na ((CurveTowers.T.K.absoluteValue_prime_pos_le_half cv).2.trans_lt (by norm_num)) (v1 g) (v1 g') _
  | neg y _ h =>
    obtain ⟨μ, hμ, g⟩ := h
    refine ⟨-μ, by simpa using E.sb _ c0 0 (E.zr _ c0) μ hμ, ?_⟩
    rw [smul_neg, (hp.out.odd_of_ne_two Y.odd).pow.neg_pow]
    exact neg_mem g
omit hU E
theorem mem_levelSubfield_of_mem_closure_products {k i m : ℕ} {P : R.E} (hP : P ∈ AddSubgroup.closure {y | ∃ z ∈ X.MarkedFormLevelSet R U' C a k, ∃ u : Fin m → R.E, (∀ i, u i ∈ X.MarkedFormSet R U' C a) ∧ y = z ^ i * ∏ i, u i}) : P ∈ levelSubfield₂ R U' := by
  have lg : ∀ {m : R.E}, (∃ f, R.IsFixedBySubgroup₆ U' f ∧ m = R.d f / f) → m ∈ levelSubfield₂ R U' := by
    rintro _ ⟨f, hf, rfl⟩
    exact div_mem (deriv_mem_levelSubfield F.ok hf) hf
  induction hP using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨_, ⟨b, m, hm, η, hη, η', hη', rfl⟩, u, hu, rfl⟩ := h
    refine mul_mem (pow_mem (pow_mem (mul_mem (mul_mem (pow_mem (lg hm.2.1.1) _) (pow_mem (lg hη.1) _)) (sub_mem (mul_mem (lg hη.1) (deriv_mem_levelSubfield F.ok (lg hη'.1))) (mul_mem (lg hη'.1) (deriv_mem_levelSubfield F.ok (lg hη.1))))) _) _) (prod_mem fun j _ => ?_)
    obtain ⟨b, m, hm, m', hm', η, hη, -, e⟩ := hu j
    rw [e]
    exact pow_mem (mul_mem (mul_mem (pow_mem (lg hm.2.1.1) _) (pow_mem (lg hm'.1) _)) (lg hη.1)) _
  | zero => exact zero_mem _
  | add y y' _ _ h h' => exact add_mem h h'
  | neg y _ h => exact neg_mem h
end ProPGrothendieck.CurveTowers.W
