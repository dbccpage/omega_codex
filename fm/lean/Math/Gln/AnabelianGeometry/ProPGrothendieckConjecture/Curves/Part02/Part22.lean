import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)

theorem norm_pow_sub_le_inv_and_valuation_pow {p : ℕ} [hp : Fact p.Prime] {a β : Qb p} {m e r : ℕ} (i : ℕ) (h : HasValuationEq a (m / e)) (h' : ‖β ^ p ^ r - a‖ ≤ ‖a‖ / p) :
    ‖β ^ p ^ r - a‖ ≤ (p : ℝ)⁻¹ ∧ HasValuationEq (β ^ p ^ i) ((p ^ i * m : ℕ) / (e * p ^ r : ℕ)) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have a0 : 0 < ‖a‖ := h ▸ Real.rpow_pos_of_pos (by linarith) _
  have a1 : ‖a‖ ≤ 1 := by rw [h]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p) (y := 0)).2 (by positivity)
  refine ⟨h'.trans (by rw [inv_eq_one_div]; gcongr), ?_⟩
  rw [HasValuationEq, ← pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero r hp.out.ne_zero), ← norm_pow, pow_right_comm, norm_pow, c2_eq (h'.trans_lt (div_lt_self a0 p1)), h, prime_rpow_neg_pow, prime_rpow_neg_pow]
  congr 2
  push_cast
  field_simp

theorem co_j {p : ℕ} (hp : 1 < p) (k n : ℕ) : ∃ j, k + 3 ≤ j ∧ (n + 3) * p < p ^ j ∧ (n + 3 : ℝ) ≤ (p ^ j - p) / (p - 1) := by
  obtain ⟨j, a, b⟩ : ∃ j, k + 3 ≤ j ∧ (n + 3) * p + p < p ^ j := ⟨k + 3 + ((n + 3) * p + p), by omega, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp)⟩
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp
  have : ((n + 3) * p + p : ℝ) < p ^ j := by exact_mod_cast b
  exact ⟨j, a, by omega, by rw [le_div_iff₀ (by linarith)]; nlinarith [n.cast_nonneg (α := ℝ)]⟩

theorem co_of : G.ResidueDiscLemma → G.TowerFrameLemma → G.A1 → O.DiscPointsLemma → O.SheetsOfOneRadius₂ → O.PoleRemovalLemma → O.KummerRootsExist₂ → O.DiscEquivariance → S.ConstantFormsAreLeadingTerms → R.R1 → R.R2 → R.RamificationAuxiliaryStatement → R.C2 → C1 → C3 → TowerDiscAuxStatement → C4 → C5 → C6 → C7 → C8 → CharacterReadAtRoot → X1 → G9 → SheetsToOneOrbit → O.DiscMainLemma := by
  intro ds fr _ _ _ _ _ _ sp r1 r2 cl c2 c1 c3 ss c4 c5 c6 c7 c8 ch x1 g9 eg p hp Y T v D x fu hv hc xT dx ζ S gd hi hζ N md oy hch hS
  classical
  obtain ⟨n₀, y₀, m, c₀, W, Φ, δ, h1, h2, h3⟩ := hch
  obtain rfl : δ = fun a => D a / m 0 := funext fun a => (h2 1 a).2.2
  have : NeZero (2 * Y.g - 2) := ⟨by have := Y.sf.1; omega⟩
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨f1, f2, t, t1, t2, H, HS, tH, e₀, l₀⟩ := co_fr ds fr sp fu hv hc xT dx hζ oy S hS h1
  choose s co vs using fun w => f1 _ (h3 w).1
  have wv := fun w => ((h3 w).2.2.1 _ (co w).2.2).2
  have un : ∀ w a, (W w).valuation a = 1 → v a = 1 := fun w a h =>
    ((h3 w).1.1 a (((W w).valuation_le_one_iff a).1 h.le)).eq_of_not_lt fun l => (a4_lt (h3 w).1 l).ne h
  have v0 : v (m 0) = 1 := by simpa [vs 0] using un 0 _ (wv 0)
  have lg : ∀ i, 1 ≤ v (D (m i / m 0) / m 0) → TowerFunctionCondition T v D (m i) := fun i h => ⟨le_antisymm (f2 i).2 (h.trans (by
    simpa [v0, dx] using (gd.1.2.2.2.2 _ (div_mem (f2 i).1 (f2 0).1)).2)), y₀ i, (h1 i).1, (h1 i).2.1⟩
  have L0 : TowerFunctionCondition T v D (m 0) := ⟨v0, y₀ 0, (h1 0).1, (h1 0).2.1⟩
  have v1 := un 0 _ (h3 0).2.2.2.1
  have L1 := lg 1 v1.ge
  obtain ⟨τ, T₀, tk, ld, hT1, hT2, ce⟩ := c1 p Y T v D x fu hv hc xT dx ζ S gd hi hζ t (m 0) oy t1 t2 L0
  have cτ : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => trivial)
  replace c3 := fun w => c3 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ (co w) (wv w)
  replace ss := fun w => ss p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ (co w) (wv w)
  replace c5 := fun w => c5 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ (co w) (wv w)
  replace c6 := fun w => c6 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ (co w) (wv w) N
  replace c7 := fun w => c7 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ (co w) (wv w)
  replace ch := fun w => ch p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 _ _ (co w) (wv w) N
  replace c8 := c8 p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 2
  replace eg := eg p Y T v D x fu hv hc xT dx ζ S gd hi hζ τ T₀ _ oy L0 ld hT1 hT2 N H
  choose e he using fun i : {i // TowerFunctionCondition T v D (m i)} => ce _ i.2
  obtain ⟨E, E1⟩ : ∃ E : _ → Y.Q → ℤ_[p], ∀ i (d : CyclicTowerLevel τ 2), E i d = (e i 2 d).toAdd := ⟨fun i d => if h : d ∈ CyclicTowerLevel τ 2 then (e i 2 ⟨d, h⟩).toAdd else 0, fun i d => dif_pos d.2⟩
  obtain ⟨F, F1⟩ : ∃ F : _ × Fin 2 → Y.Q → ℤ_[p], ∀ ι, F ι = (fun F d => F (T₀⁻¹ * d * T₀) - F d)^[ι.2 + 1] (E ι.1) := ⟨_, fun _ => rfl⟩
  have F2 : ∀ ι, SubgroupMapCondition (CyclicTowerLevel τ 2) (F ι) := fun ι => F1 ι ▸ subgroupMapCondition_iterate_conj_sub (co_no 2) T₀ _ ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp ((he ι.1).2 2).1).congr fun d => (E1 _ d).symm),
    fun a x b y => by rw [E1 _ ⟨a, x⟩, E1 _ ⟨b, y⟩, ← toAdd_mul, ← map_mul]; exact E1 _ (⟨a, x⟩ * ⟨b, y⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ q : Y.Q, q ^ p ^ A ∈ H := by
    obtain ⟨P, hP⟩ := co_P (R := (· ∈ H)) H.mem_nhds_one
    exact (exists_pow_prime_pow_mem_of_isOpen_normal P.toSubgroup P.isOpen).imp fun _ h q => hP _ (h q)
  obtain ⟨V, V1, V2⟩ := exists_not_pow_dvd_map_conj_sub g9 H t1 cτ (fun h => by simpa [h] using congrArg toAdd hT2) tk
  obtain ⟨P, hP⟩ := co_P (R := fun d => d ∈ H ∧ d ∈ V ∧ ∀ ι, (p : ℤ_[p]) ^ (A + 2) ∣ F ι d)
    (Eventually.and H.mem_nhds_one (Eventually.and V1 (eventually_all.2 fun ι => co_ev (co_op cτ 2) (F2 ι) _)))
  have ti : ∀ d, d ∈ AuxiliaryGroupSubset T v ↔ t d = 1 := fun d => by rw [← t2]; rfl
  have ik : ∀ b d, d ∈ TowerLevelSet T v τ b ↔ d ∈ t.ker ⊓ CyclicTowerLevel τ b := fun b d => and_congr_left' (ti d)
  obtain ⟨k, k2, hk⟩ := co_k t1.1 cτ ((ti _).1 hT1) hT2 P
  obtain ⟨n, n1, n2⟩ := ((eventually_all.2 fun w => ss w P).and (eventually_gt_atTop (p ^ (k + 1)))).exists
  obtain ⟨j, j1, j2, j3⟩ := co_j hp.out.one_lt k n
  choose u hu using fun w => ((c3 w).2 j (by omega)).1
  choose c₈ c81 c82 using fun r : Fin 2 => c8 j r le_rfl (by omega) (by omega)
  have : Finite (Y.Q ⧸ P.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ P.isOpen
  let I := {f : Y.Q ⧸ P.toSubgroup → ZMod p // (∀ a ∈ t.ker ⊓ CyclicTowerLevel τ k, (a ∈ P.toSubgroup → f a = 0) ∧ ∀ b ∈ t.ker ⊓ CyclicTowerLevel τ k, f (a * b : Y.Q) = f a + f b) ∧ ∃ a, t a = 1 ∧ τ a = 1 ∧ f a ≠ 0}
  let ε : I ⊕ _ → Y.Q → ℕ := Sum.elim (fun f d => (f.1 d).val) fun ι d => (F ι d).appr 1
  have εP : ∀ ι, ∀ d ∈ TowerLevelSet T v τ k, d ∈ P → p ∣ ε ι d := by
    rintro (f | ι) d a b
    · simp [ε, (f.2.1 d ((ik _ _).1 a)).1 b]
    · exact dvd_appr_one_of_dvd ((dvd_pow_self _ (by omega)).trans ((hP d b).2.2 ι))
  have AS : ∀ w ι, ∃ y g a c n', IsArtinSchreierCovering T v x ζ τ (W w) j (u w) (ε ι) y g a c ∧ ‖c‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j) ∧ ¬ p ∣ n' ∧ (∀ f, ι = .inl f → c = a n') ∧
      ∀ i r, ι = .inr (i, r) → n' = 1 ∧ c = c₈ r ∧ (W w).valuation (algebraMap _ _ ((a 1 / c₈ r) ^ p ^ j) - (fun a => D a / m 0)^[r + 1] (m i / m 0)) < 1 := by
    rintro w (f | ⟨i, r⟩)
    · obtain ⟨a, a1, a2, a3⟩ := f.2.2
      obtain ⟨y, g, a, n', b1, b2, b3⟩ := c7 w P k j (u w) (ε (.inl f)) j1 (hu w) (fun a x => ⟨εP _ a x, fun b y => (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
        simpa [ε] using (f.2.1 a ((ik _ _).1 x)).2 b ((ik _ _).1 y))⟩) ⟨a, (ti _).2 a1, a2, fun h => a3 (by simpa [ε] using (ZMod.natCast_eq_zero_iff _ _).2 h)⟩
      exact ⟨y, g, a, _, n', b1, b3, b2, fun _ _ => rfl, by simp⟩
    · obtain ⟨y, g, a, b1, b2⟩ := c82 r _ _ (E i) _ _ (u w) i.2 (he i) (E1 i) (co w) (wv w) (hu w)
      refine ⟨y, g, a, c₈ r, 1, by simpa only [ε, Sum.elim_inr, F1] using b1, (c81 r).trans (Real.rpow_le_rpow_of_exponent_le p1.le (by gcongr; exact p1.le)), by simpa using hp.out.ne_one, by simp, ?_⟩
      rintro _ _ ⟨⟩
      exact ⟨rfl, rfl, b2⟩
  choose y g a c n' s1 s2 s3 s4 s5 using AS
  obtain ⟨n₁, n3⟩ := Finite.exists_le (Function.uncurry n')
  choose K₅ k1 δ δ0 k3 using fun w => c5 w (m 1) _ _ H e₀ j (u w) L1 (he ⟨1, L1⟩) (sum_mem fun i _ => IntermediateField.smul_mem _ (f2 i).1) ((h3 w).2.2.1 _ (co w).2.2).1
    (h3 w).2.2.2.1 (h3 w).2.2.2.2.1 l₀ (hu w)
  have := fun w ι => (s1 w ι).2.2.2.2.2.1
  have : ∀ c : Qb p, FiniteDimensional ℚ_[p] ℚ_[p]⟮c⟯ := fun c => adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  obtain ⟨K₁, k4, e₁, c4⟩ := c4 p Y T v D x fu hv hc xT dx ζ S gd hi hζ N ((Set.finite_range u).union (Set.finite_range (Function.uncurry y))).toFinset (Set.finite_range W).toFinset
    (ℚ_[p]⟮ζ j - 1⟯ ⊔ ⨆ w, K₅ w ⊔ ⨆ ι, adjoin ℚ_[p] (Set.range (g w ι) ∪ Set.range (a w ι)) ⊔ ℚ_[p]⟮c w ι⟯) md oy (by simpa using fun w => (h3 w).1) inferInstance
  simp only [ge_iff_le, sup_le_iff, iSup_le_iff, adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at k4
  obtain ⟨e0, m₀, m1, m2⟩ : e₁ ≠ 0 ∧ ∃ m₀ : ℕ, m₀ * (p ^ (j - 1) * (p - 1)) = e₁ ∧ HasValuationEq (ζ j - 1) (m₀ / e₁) := by
    obtain ⟨_, _, _, _, ro, -⟩ := c4 0
    have e0 : e₁ ≠ 0 := fun h => ro.2.1.2.1 (by simp [h])
    obtain ⟨z, hz⟩ := (ro.2.2.2 _ k4.1).1 ((hζ j).1.sub_one_ne_zero (Nat.one_lt_pow (by omega) hp.out.one_lt))
    exact ⟨e0, co_m (by omega) (hζ j).1 e0 hz⟩
  obtain ⟨i, i1, i2⟩ := co_num n n₁ m1 e0 (by omega)
  obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, b4, b5⟩ := ((i2.and V2).and ((eventually_all.2 n1).and (eventually_all.2 fun w => ((tendsto_const_nhds (x := (p : ℝ) ^ (i + 1) / (p - 1) + (n + 3))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt p1)).eventually (ge_mem_nhds (δ0 w))))).exists
  have d0 := Nat.div_mul_cancel (Nat.gcd_dvd_right (p ^ i * m₀) (p ^ b - 1))
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := b2 _ _ _ rfl rfl d0
  obtain ⟨K, ϖ, Z, ρ, ro, zp, hZ⟩ := c4 (b - j)
  simp only [Set.Finite.mem_toFinset, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Prod.forall, Function.uncurry_apply_pair] at hZ
  obtain ⟨z1, z2, ⟨z3, z4⟩, z5, z6⟩ := hZ
  obtain ⟨β, β1, β2⟩ := (ro.2.2.2 _ k4.1).2
  obtain ⟨β3, β4⟩ := norm_pow_sub_le_inv_and_valuation_pow i m2 β2
  generalize (p ^ b - 1) / (p ^ i * m₀).gcd (p ^ b - 1) = d at *
  generalize p ^ i * m₀ = μ at *
  have ba := ro.2.1
  generalize e₁ * p ^ (b - j) = E' at d1 d2 d5 d6 d7 β4 ba
  choose U hU using fun w => ((c3 w).2 b (by omega)).1
  choose r hr using fun w => b4 w _ N (hU w)
  have := co_no (τ := τ) b
  let ι₁ : ↥(H.toSubgroup ⊓ CyclicTowerLevel τ b) →* CyclicTowerLevel τ b := Subgroup.inclusion inf_le_right
  let l : ↥(H.toSubgroup ⊓ CyclicTowerLevel τ b) →* Multiplicative ℤ_[p] := e₀.comp (Subgroup.inclusion inf_le_left) *
    ((e ⟨1, L1⟩ b).comp ((MulAut.conjNormal (T₀ ^ p ^ i)⁻¹).toMonoidHom.comp ι₁) / (e ⟨1, L1⟩ b).comp ι₁) ^ p ^ b
  have lc : Continuous l := (l₀.1.comp (continuous_subtype_val.subtype_mk _)).mul (((((he _).2 b).1.comp
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)).div' (((he _).2 b).1.comp (continuous_subtype_val.subtype_mk _))).pow _)
  have q0 : (0 : ℝ) < p ^ b := by positivity
  choose Sw Ψ q1 q2 q3 q4 q5 q6 using fun w => k3 w K₁ (k4.2 w).1 K e₁ ϖ i b (U w) β l _ _ b1 ro (hU w) β3 rfl rfl (le_trans (by gcongr; linarith [n.cast_nonneg (α := ℝ)]) (b5 w))
    (fun d d₀ d₁ d₂ x y z => by
      obtain rfl : d₀ = Subgroup.inclusion inf_le_left d := Subtype.ext x
      obtain rfl : d₁ = ι₁ d := Subtype.ext y
      obtain rfl : d₂ = MulAut.conjNormal (T₀ ^ p ^ i)⁻¹ (ι₁ d) := Subtype.ext (by rw [z, MulAut.conjNormal_apply, inv_inv]; rfl)
      rfl)
  clear_value l
  obtain ⟨R, mo⟩ : ∃ R : _ → Set (Qb p), ∀ w, IsModelPolynomialWithSmallRoots K E' b μ d (β ^ p ^ i) (Sw w) (Ψ w) (R w) := ⟨_, fun w => ⟨by omega, fun o => ⟨ba.2.2.1 _ (q1 w o).1, (q1 w o).2.1, c2_t1 (q1 w o).1, by
    obtain ⟨t, a, b⟩ := (q1 w o).2.2
    simpa using r2_add (b.trans (c2_r1.2 (by positivity)).le) (c2_t1 a)⟩, q2 w, by
    obtain ⟨o, a, b⟩ := (q1 w 1).1
    exact r2_n1 (N := p ^ o - 1) (by have := Nat.one_lt_pow a hp.out.one_lt; omega) (mul_left_cancel₀ (q3 w) (by rw [mul_pow_sub_one (pow_ne_zero _ hp.out.ne_zero), b, mul_one])),
    q4 w, q5 w, pow_mem β1 _, β4, d2, d3, d0, d4, rfl⟩⟩
  replace r1 := fun w => r1 p K E' ϖ _ b μ d _ _ _ _ ba zp (mo w)
  replace r2 := fun w => r2 p K E' ϖ _ b μ d _ _ _ _ ba zp (mo w)
  replace x1 := fun w w' => x1 p K E' ϖ _ b μ d _ _ _ _ ba zp (mo w) _ _ _ (mo w')
  replace c6 := fun w => c6 w P.toOpenSubgroup ⟨H.toSubgroup ⊓ CyclicTowerLevel τ b, H.isOpen.inter (co_op cτ b)⟩ l j b n μ d E' (u w) (U w) (r w) K ϖ _ _ _ _ _ lc (fun d h => ⟨(hP d h.1).1, h.2⟩) (by omega)
    (hu w) (hU w) (hr w) ba (mo w) (d5.trans_le (by exact_mod_cast (by omega : 1 ≤ n))) j2 (by
      obtain ⟨o, a, b⟩ := q6 w
      rw [d1]
      exact ⟨o, a, fun a z ρ x y z' => (b a z ρ x y z').imp_left fun h h' => (h h').trans (prime_rpow_neg_le_rpow_neg_iff.2 (by
        rw [← add_div]; exact le_min (b5 w) (by gcongr; exact le_min i1 j3)))⟩) rfl
  have jb : j ≤ b := by omega
  have kb : ∀ d ∈ TowerLevelSet T v τ b, d ∈ TowerLevelSet T v τ k := fun d h => ⟨h.1, co_le (by omega) h.2⟩
  have two : ∀ w w₀, ∃ w₁ ∈ R w, w₁ ≠ w₀ := fun w => Set.exists_ne_of_one_lt_ncard ((r1 w).1 ▸ Nat.one_lt_pow (by omega) hp.out.one_lt)
  have nk : ∀ w z w₀, TowerPointValueCondition T v x (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ → ∀ κ ∈ TowerLevelSet T v τ b, TowerPointValueCondition T v x (W w) (b - j) (u w) ((n + 1) / p ^ b) (z ∘ T.af κ) w₀ := fun w z w₀ h κ hκ =>
    co_nr h (((((c3 w).1 z h.1.1).2 h.1) κ).2 hκ.1) (congrArg z (co_u (hζ j).1.1 (hu w) jb hκ))
  have hM := fun w ι => co_M ro ((k4.2 w).2 ι).2 (s1 w ι).2.2.1 (s2 w ι) (by omega) n2
  have CH' : ∀ w ι o M, HasValuationEq (c w ι) (-((p ^ o * M : ℕ) / e₁)) → p ^ o * M * p ^ j < n * e₁ → ∃ A t, HasRootOfUnityLeadingTerms K ϖ o M (1 / (e₁ * p ^ (b - j))) A (Ψ w) t ∧
      ‖t (n' w ι) ^ p ^ (b - j) - ϖ ^ (p ^ o * M * p ^ (b - j)) * a w ι (n' w ι)‖ < 1 ∧ ∀ (σ : Z) z w₀ κ, w₀ ∈ R w → ρ σ w₀ = w₀ → TowerPointValueCondition T v x (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ →
        TowerPointActionCondition T v x τ (W w) (r w) b σ z κ → characterValueIs (ρ σ) (A.eval w₀) (ε ι κ) := fun w ι o M x y => by
    have μ0 := div_pos (c2_num ba (mo w)).1 q0
    obtain ⟨A, t, a1, a2⟩ := ch w P.toSubgroup j b n e₁ _ _ _ _ K₁ K ϖ _ _ _ _ _ _ jb (hu w) (hU w) (hr w) ro (s1 w ι) (fun d h => εP ι d (kb d h))
      (fun i => ⟨((k4.2 w).2 ι).1.1 i, ((k4.2 w).2 ι).1.2 i⟩) x y j2 μ0
    exact ⟨A, t, fun o => ⟨(a1 o).1, (a1 o).2.1, (a1 o).2.2.1, (q1 w o).2.2⟩, (a1 _).2.2.2 (le_trans (by gcongr; exact n3 (w, ι)) d6), fun σ z w₀ κ x₁ x₂ x₃ x₄ Y' =>
      a2 σ (z1 σ) (ρ σ) z w₀ κ Y' (z6 σ) (z3 σ w) (z4 σ w ι) ((r1 w).2.1 w₀ x₁).1.le x₃ x₂ x₄⟩
  have sep : ∀ w ι, ‖a w ι (n' w ι)‖ = ‖c w ι‖ → ∀ w₀ ∈ R w, ∀ w₁ ∈ R w, w₁ ≠ w₀ → ∃ σ : Z, (∀ y ∈ R w, ρ σ y = y) ∧ ∀ z z' κ κ', TowerPointValueCondition T v x (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ →
      TowerPointValueCondition T v x (W w) (b - j) (u w) ((n + 1) / p ^ b) z' w₁ → TowerPointActionCondition T v x τ (W w) (r w) b σ z κ → TowerPointActionCondition T v x τ (W w) (r w) b σ z' κ' → ¬ (p : ℤ) ∣ ε ι κ' - ε ι κ := fun w ι h w₀ x₀ w₁ x₁ x₂ => by
    obtain ⟨o, M, a1, a2, a3, a4, a5⟩ := hM w ι
    obtain ⟨A, t, ap, a6, a7⟩ := CH' w ι o M a3 a4
    obtain ⟨_, ⟨σ, rfl⟩, a8, a9⟩ := co_cl cl ba zp (mo w) β1 (n := n' w ι) (fun k h => d7 o M k a2 a1 (h.trans (n3 (w, ι)))) ap (s3 w ι) (fun h' => by
      rw [h', zero_pow (pow_ne_zero _ hp.out.ne_zero), zero_sub, norm_neg, norm_mul, h, ← norm_mul, a5] at a6; exact a6.false) x₀ x₁ x₂
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ => a9 _ _ (a7 σ z _ κ x₀ (a8 _ x₀) y₀ y₂) (a7 σ z' _ κ' x₁ (a8 _ x₁) y₁ y₃)⟩
  refine ⟨⟨H.toSubgroup ⊓ CyclicTowerLevel τ b, H.isOpen.inter (co_op cτ b)⟩, l, fun d h => HS h.1, eg P b A l W s U _ r Z ((MulAction.toPermHom _ (Qb p)).comp ρ) R
    (fun w => TowerPointValueCondition T v x (W w) (b - j) (u w) ((n + 1) / p ^ b)) (Set.range F) Φ.toRingEquiv ⟨fun a h => Φ.commutes ⟨a, h⟩, fun q => RingEquiv.ext fun a => (h2 q a).1, fun a => (h2 1 a).2.1⟩ lc
    (fun d h => (hP d h).1) (fun q => ⟨t q, ⟨tH ⟨q, rfl⟩, tk ⟨q, rfl⟩⟩, (ti _).2 (by simp [t1.2.1])⟩) (fun d h => (hk d ((ik _ _).1 (kb d h))).imp fun d' h => ⟨(ti _).2 h.1, h.2⟩) hA
    (fun a h w => (h3 w).2.1 a h) (exists_algEquiv_apply_algebraMap_eq hc _ fun a => (h2 1 a).2.1) (Set.forall_mem_range.2 fun ι => ⟨subgroupMapCondition_mono (co_le (by omega)) (F2 ι), fun d h _ => (hP d h).2.2 ι⟩) ?_
    (fun γ _ x y => ?_) fun w => ⟨co w, wv w, hU w, hr w, (r1 w).1, (c6 w).1, fun σ => ⟨z1 σ, z2 σ, z5 σ w, fun w' h w₀ x => ?_⟩, fun w₀ x₀ => ⟨((c6 w).2 w₀ x₀).1, fun w₁ => ⟨fun x₁ => ?_, ?_⟩,
      fun z hz => ⟨hz.1, fun w₁ x₁ z' hz' => ⟨fun h => (((c6 w).2 w₀ x₀).2 z hz).2.1 z' (h ▸ hz'), ?_⟩, nk w z w₀ hz, fun σ z' x y => co_mv hz x y (hu w).2.2.1 (z3 σ w) (z6 σ w₀),
        (((c6 w).2 w₀ x₀).2 z hz).2.2⟩, fun ε' x y w₁ x₁ x₂ => ?_, fun w' ne y₀ x₁ hst => ?_⟩⟩⟩
  · obtain ⟨w₀, x₀, -⟩ := two 0 0
    obtain ⟨w₁, x₁, x₂⟩ := two 0 w₀
    obtain ⟨a1, a2, a3⟩ := s5 0 _ ⟨1, L1⟩ 0 rfl
    have a4 := un 0 _ (((W 0).valuation.map_eq_of_sub_lt (a3.trans_eq (h3 0).2.2.2.1.symm)).trans (h3 0).2.2.2.1)
    rw [hc, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero), norm_div] at a4
    obtain ⟨σ, a5, a6⟩ := sep 0 _ (by rw [a1, a2]; exact eq_of_div_eq_one a4) w₀ x₀ w₁ x₁ x₂
    have kp : ∀ w₀ ∈ R 0, ∃ z κ, TowerPointValueCondition T v x (W 0) (b - j) (u 0) ((n + 1) / p ^ b) z w₀ ∧ TowerPointActionCondition T v x τ (W 0) (r 0) b σ z κ := fun w₀ x₀ => by
      obtain ⟨z, hz⟩ := ((c6 0).2 w₀ x₀).1
      obtain ⟨z', x, y⟩ := (z5 σ 0).2 z hz.1
      obtain ⟨κ, x', y'⟩ := (((c6 0).2 w₀ x₀).2 z hz).2.1 z' (co_mv hz x y (hu 0).2.2.1 (z3 σ 0) (by rw [z6, a5 _ x₀]))
      exact ⟨z, κ, hz, x', z', x, y, y'⟩
    obtain ⟨z, κ, y₀, y₁⟩ := kp w₀ x₀
    obtain ⟨z', κ', y₂, y₃⟩ := kp w₁ x₁
    by_contra! h
    exact a6 z z' κ κ' y₀ y₂ y₁ y₃ (dvd_sub (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ ⟨_, rfl⟩ _ y₃.1))) (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ ⟨_, rfl⟩ _ y₁.1))))
  · obtain ⟨G, k', o, a1, a2, a3, a4, a5, a6⟩ := b3 γ x y
    exact ⟨G, k', o, ⟨(ti _).2 a1, co_ker a2⟩, a3, a4, a5, fun d h _ => a6 d (hP d h).2.1⟩
  · exact (congrArg (· w₀) (map_pow ρ σ p)).trans ((x1 w w').1 (ρ σ) h w₀ x)
  · obtain ⟨_, ⟨σ, rfl⟩, h⟩ := (r2 w w₀ x₀).1 w₁ x₁
    exact ⟨σ, h⟩
  · rintro ⟨σ, rfl⟩
    exact c2_orb (mo w) (ρ σ) x₀
  · rintro ⟨κ, a1, a2⟩
    obtain ⟨z₁, a3, a4, a5, -⟩ := (((c6 w).2 w₀ x₀).2 _ (nk w z w₀ hz κ a1)).2.2
    obtain ⟨z₂, -, a6, -, a7⟩ := (((c6 w).2 w₁ x₁).2 _ hz').2.2
    obtain ⟨d, a8, a9⟩ := ((((c3 w).2 b (by omega)).2 _ (hU w)).2.2.2.2.1 z₁ z₂ a4.1 a6.1).2 (a7 z₁ (((hr w z' hz'.1).2.2.2.2 _ a2).2.2.1 _ a3) a5)
    exact (((c6 w).2 w₀ x₀).2 z₂ (co_nr (nk w z₁ w₀ a4 d a8) a6.1 (a9 _ (hu w).2.2.1))).1 w₁ x₁ a6
  · simp only [ik] at x y
    obtain ⟨f, a1, a2⟩ := co_ext (I := t.ker ⊓ CyclicTowerLevel τ b) (P := P.toSubgroup) (J := t.ker ⊓ CyclicTowerLevel τ k) (fun d h => (hk d h).imp fun d' h => ⟨⟨h.1, co_ker h.2.1⟩, h.2.2⟩) ε' x
    obtain ⟨d, a3, a4⟩ := y
    obtain ⟨d', a5, a6, a7⟩ := hk d ⟨a3.1, co_le (by omega) a3.2⟩
    obtain ⟨σ, a8, a9⟩ := sep w (.inl ⟨f, a2, d', a5, a6, by rwa [← QuotientGroup.eq.2 a7, a1 d a3]⟩) (by rw [← s4 w _ _ rfl]) w₀ x₀ w₁ x₁ x₂
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ h => a9 z z' κ κ' y₀ y₁ y₂ y₃ (by
      show (p : ℤ) ∣ ((f κ').val : ℕ) - ((f κ).val : ℕ)
      rw [a1 _ ((ik _ _).1 y₂.1), a1 _ ((ik _ _).1 y₃.1), h, sub_self]
      exact dvd_zero _)⟩
  obtain ⟨w₁, x₂, x₃⟩ := two w w₀
  obtain ⟨_, ⟨σ₀, rfl⟩, rfl⟩ := (r2 w w₀ x₀).1 w₁ x₂
  have x₄ := c2_orb (mo w') (ρ σ₀) x₁
  have x₅ : ρ σ₀ y₀ ≠ y₀ := mt (hst σ₀).2 x₃
  have v2 := ((r1 w).2.1 w₀ x₀).2.2 _ x₂ x₃
  have v3 := (((r1 w').2.1 y₀ x₁).2.2 _ x₄ x₅).trans v2.symm
  by_contra h
  have key : ∀ i r, ‖(a w (.inr (i, r)) 1 / c₈ r) ^ p ^ j - (a w' (.inr (i, r)) 1 / c₈ r) ^ p ^ j * (((ρ σ₀ y₀ - y₀) / (ρ σ₀ w₀ - w₀)) ^ p ^ (b - j)) ^ p ^ j‖ < 1 := fun i r => by
    obtain ⟨a1, a2, -⟩ := s5 w _ i r rfl
    obtain ⟨a3, a4, -⟩ := s5 w' _ i r rfl
    obtain ⟨o, M, g1, g2, g3, g4, g5⟩ := hM w (.inr (i, r))
    obtain ⟨A, t, ap, a5, a6⟩ := CH' w _ o M g3 g4
    obtain ⟨A', t', ap', a7, a8⟩ := CH' w' _ o M (by rwa [a4, ← a2]) g4
    rw [a1] at a5
    rw [a3] at a7
    refine co_v1 (ap 1).2.1 (ap' 1).2.1 (a2 ▸ g5) (a2 ▸ ((s1 w _).2.2.2.1 1).1) (a4 ▸ ((s1 w' _).2.2.2.1 1).1) a5 a7 (sub_ne_zero.2 x₃) v3 fun ve => h ?_
    obtain ⟨_, ⟨σ, rfl⟩, g6, g7⟩ := co_c2 c2 ba zp (mo w) (mo w') β1 (d7 o M 0 g2 g1 (by omega)) ap ap' x₀ x₂ x₁ x₄
      ((x1 w w').2 _ x₀ _ x₁ (by rintro _ ⟨σ, rfl⟩; exact hst σ)) x₃ x₅ (ve.trans v2)
    exact ⟨_, ⟨(i, r), rfl⟩, σ₀, σ, g6, fun z κ hz dv => g7 _ _ _ _ (a6 σ _ _ _ x₂ (g6 _ (.inl x₂)) (hz 0).1 (hz 0).2) (a6 σ _ _ _ x₀ (g6 _ (.inl x₀)) (hz 1).1 (hz 1).2)
      (a8 σ _ _ _ x₄ (g6 _ (.inr x₄)) (hz 2).1 (hz 2).2) (a8 σ _ _ _ x₁ (g6 _ (.inr x₁)) (hz 3).1 (hz 3).2) (co_ap dv)⟩
  obtain ⟨a', b', g1, g2, g3⟩ := (h3 w).2.2.2.2.2 w' ne
  obtain ⟨i', r', g4⟩ : ∃ (i : {i // TowerFunctionCondition T v D (m i)}) (r : Fin 2), (fun a => D a / m 0)^[r + 1] (m i / m 0) = D a' / m 0 := by
    rcases g1 with rfl | ⟨i, rfl⟩
    · exact ⟨⟨1, L1⟩, 1, rfl⟩
    refine ⟨⟨i, lg i (not_lt.1 fun g => ?_)⟩, 0, rfl⟩
    have g5 : v (D (m i / m 0) / m 0 / (D (m 1 / m 0) / m 0)) < 1 := by rwa [map_div₀, v1, div_one]
    have g6 := (W w).valuation.map_sub_lt (a4_lt (h3 w).1 g5) g2
    rw [sub_sub_cancel] at g6
    have g7 := ((h3 w).1.1 _ (((W w).valuation_le_one_iff _).1 g6.le)).lt_of_ne fun e => g6.ne (valuation_algebraMap_eq_one_of_norm_eq_one₂ (h3 w).1 (hc _ ▸ e))
    exact ((W w').valuation.map_sub_lt (a4_lt (h3 w').1 g5) (a4_lt (h3 w').1 g7)).ne g3
  have g5 := fun w => (s5 w _ i' r' rfl).2.2
  rw [g4] at g5
  refine co_v2 hc (h3 w).1 (h3 w').1 (h3 w).2.2.2.1 (h3 w').2.2.2.1 g2 g3 (s5 w _ ⟨1, L1⟩ 0 rfl).2.2 (s5 w' _ ⟨1, L1⟩ 0 rfl).2.2 (g5 w) (g5 w')
    ?_ (by rw [norm_pow, norm_pow, norm_div, v3, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 x₃)), one_pow, one_pow]) (key _ _) (key _ _)
  rw [norm_pow, norm_div, ← (s5 w _ i' r' rfl).2.1]
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ ((s1 w _).2.2.2.1 1).1 (norm_nonneg _))
end ProPGrothendieck.CurveTowers.C
