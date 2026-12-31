import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace MulAction
open scoped Classical
theorem ncard_orbit_mul_card_centralizer {G F : Type} [Group G] [Group F] [MulDistribMulAction G F] (hin : ∀ y : F, ∃ u : G, ∀ x, u • x = y * x * y⁻¹) (x : F) :
    ∃ S : Subgroup G, (∀ u, u ∈ S ↔ IsConj x (u • x)) ∧ (orbit G x).ncard * Nat.card (Subgroup.centralizer {x}) = S.index * Nat.card F := by
  have m : ∀ (u : G) {a b : F}, IsConj a b → IsConj (u • a) (u • b) := fun u _ _ h => (MulDistribMulAction.toMonoidHom F u).map_isConj h
  let S : Subgroup G := { carrier := {u | IsConj x (u • x)}, one_mem' := show IsConj x ((1 : G) • x) by rw [one_smul]
                          mul_mem' := fun {a b} ha hb => by
                            show IsConj x ((a * b) • x)
                            rw [mul_smul]; exact IsConj.trans ha (m a hb)
                          inv_mem' := fun {a} ha => by
                            have := m a⁻¹ ha
                            rw [inv_smul_smul] at this
                            exact this.symm }
  refine ⟨S, fun _ => Iff.rfl, ?_⟩
  have h1 : stabilizer G x ≤ S := fun u hu => show IsConj x (u • x) by rw [mem_stabilizer_iff.1 hu]
  have h2 : orbit S x = orbit (ConjAct F) x := by
    ext y
    rw [ConjAct.mem_orbit_conjAct]
    refine ⟨fun ⟨u, hu⟩ => hu ▸ IsConj.symm u.2, fun h => ?_⟩
    obtain ⟨c, rfl⟩ := isConj_iff.1 h.symm
    obtain ⟨u, hu⟩ := hin c
    exact ⟨⟨u, show IsConj x (u • x) from hu x ▸ h.symm⟩, hu x⟩
  have h3 : (stabilizer G x).relIndex S = (stabilizer (ConjAct F) x).index := by
    rw [index_stabilizer, ← h2, ← index_stabilizer]; rfl
  rw [← index_stabilizer, ← Subgroup.relIndex_mul_index h1, h3, Subgroup.nat_card_centralizer_nat_card_stabilizer, mul_right_comm, Subgroup.index_mul_card, mul_comm]
  rfl
theorem norm_sum_le_of_orbit_invariant {G F C : Type} [Group G] [Fintype F] [MulAction G F] [NormedField C] [IsUltrametricDist C] (H : F → C) (h : ∀ (u : G) x, H (u • x) = H x) {M : ℝ} (hM : 0 ≤ M)
    (b : ∀ x, ‖((orbit G x).ncard : C)‖ * ‖H x‖ ≤ M) : ‖∑ x, H x‖ ≤ M := by
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk (orbitRel G F))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun z _ => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  have e : (Finset.univ.filter fun y => Quotient.mk (orbitRel G F) y = Quotient.mk (orbitRel G F) x) = (orbit G x).toFinset := by
    ext y; simp [Quotient.eq, orbitRel_apply]
  rw [e, Finset.sum_congr rfl (g := fun _ => H x) (fun y hy => by obtain ⟨u, rfl⟩ := Set.mem_toFinset.1 hy; exact h u x), Finset.sum_const, nsmul_eq_mul, norm_mul,
    ← Set.ncard_eq_toFinset_card']
  exact b x
theorem dl_comp_mulAut₂ {Q A : Type} [Group Q] [Sub A] (κ : MulAut Q) (f : Q → A) (l : List Q) : IteratedDifference₂ l (f ∘ κ) = IteratedDifference₂ (l.map κ) f ∘ κ := by
  induction l with
  | nil => rfl
  | cons a l ih => funext y; simp [IteratedDifference₂, ih]
theorem layerSubgroup_action_mem {p : ℕ} [Fact p.Prime] {X : Fr p} {c m : ℕ} (e : X.E) {q : X.Q} (h : q ∈ PolynomialFunctionStabilizer X c m) : X.κ e q ∈ PolynomialFunctionStabilizer X c m := fun f hf hl y => by
  simpa using h (f ∘ X.κ e) (hf.comp_continuous (X.con.2.2.comp (Continuous.prodMk_right e))) (fun l h => by rw [dl_comp_mulAut₂, hl _ (by simpa using h)]; rfl) ((X.κ e).symm y)
theorem norm_ncard_mul_norm_sub_le_key {Q G C : Type} [Group Q] [Group G] [NormedField C] [CharZero C] [IsUltrametricDist C] (κ : G →* MulAut Q) (hin : ∀ y, ∃ u, κ u = MulAut.conj y)
    (N O : Subgroup Q) [N.Normal] [N.FiniteIndex] (hNO : N ≤ O) (hN : ∀ u, ∀ q ∈ N, κ u q ∈ N) (t : Q → C) (a ε : C) (Y : Set Q)
    (y1 : ∀ x, ∀ o ∈ O, x * o ∈ Y ↔ x ∈ Y) (y2 : ∀ u x, κ u x ∈ Y ↔ x ∈ Y) (h1 : ∀ x, ∀ n ∈ N, t (x * n) = t x) (h2 : ∀ u x, t (κ u x) = t x)
    (av : ∀ x ∈ Y, (N.relIndex O : C) * a = ∑ᶠ o : O ⧸ N.subgroupOf O, t (x * o.out)) {B D : ℝ} (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hB : ∀ x, ‖t x - ε‖ ≤ ‖(Nat.card (Subgroup.centralizer {(x : Q ⧸ N)}) : C)‖ * B)
    (hD : ∀ x ∈ Y, ∀ S : Subgroup G, (∀ u, u ∈ S ↔ ∃ y, (y * x * y⁻¹)⁻¹ * κ u x ∈ N) → ‖(S.index : C)‖ ≤ D) :
    ‖({y : Q ⧸ O | y.out ∈ Y}.ncard : C)‖ * ‖a - ε‖ ≤ D * B := by
  let A : G → Q ⧸ N →* Q ⧸ N := fun u => QuotientGroup.map N N (κ u).toMonoidHom (hN u)
  let : MulDistribMulAction G (Q ⧸ N) :=
    { smul := fun u x => A u x
      one_smul := fun x => QuotientGroup.induction_on x fun x => show ((κ 1 x : Q) : Q ⧸ N) = x by simp
      mul_smul := fun u v x => QuotientGroup.induction_on x fun x => show ((κ (u * v) x : Q) : Q ⧸ N) = (κ u (κ v x) : Q) by simp
      smul_mul := fun u => map_mul (A u)
      smul_one := fun u => map_one (A u) }
  have sm : ∀ (u : G) (x : Q), u • (x : Q ⧸ N) = (κ u x : Q) := fun _ _ => rfl
  have : O.FiniteIndex := Subgroup.finiteIndex_of_le hNO
  let := Fintype.ofFinite (Q ⧸ N)
  let := Fintype.ofFinite (Q ⧸ O)
  let := Fintype.ofFinite (O ⧸ N.subgroupOf O)
  obtain ⟨H, hH⟩ : ∃ H : Q ⧸ N → C, ∀ x : Q, H x = if x ∈ Y then t x - ε else 0 := ⟨fun z => if z.out ∈ Y then t z.out - ε else 0, fun x => by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N x
    simp only [hn, y1 x n (hNO n.2), h1 x n n.2]⟩
  have r0 : 0 < ‖(N.relIndex O : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
  have k := norm_sum_le_of_orbit_invariant (G := G) H (fun u x => QuotientGroup.induction_on x fun x => by simp only [sm, hH, y2, h2]) (M := ‖(N.relIndex O : C)‖ * (D * B)) (by positivity) fun x =>
    QuotientGroup.induction_on x fun x => by
      rw [hH]
      split_ifs with hx
      · obtain ⟨S, s1, s2⟩ := ncard_orbit_mul_card_centralizer (G := G) (fun y => QuotientGroup.induction_on y fun y => (hin y).imp fun u hu z => QuotientGroup.induction_on z fun z => by
          rw [sm, hu]; simp) (x : Q ⧸ N)
        have := hD x hx S fun u => by
          rw [s1, sm, isConj_iff, QuotientGroup.mk_surjective.exists]
          exact exists_congr fun y => QuotientGroup.eq (a := y * x * y⁻¹)
        refine (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)).trans ?_
        rw [← mul_assoc, ← norm_mul, ← Nat.cast_mul, s2, ← Subgroup.index, ← Subgroup.relIndex_mul_index hNO, ← mul_assoc _ D]
        refine mul_le_mul_of_nonneg_right ?_ hB0
        rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_comm]
        exact mul_le_mul (mul_le_of_le_one_right r0.le (IsUltrametricDist.norm_natCast_le_one _ _)) this (norm_nonneg _) r0.le
      · rw [norm_zero, mul_zero]; positivity
  have e : ∑ x, H x = N.relIndex O * ({y : Q ⧸ O | y.out ∈ Y}.ncard * (a - ε)) := by
    rw [← (Subgroup.quotientEquivProdOfLE hNO).symm.sum_comp, Fintype.sum_prod_type, Set.ncard_eq_toFinset_card', mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const, Set.toFinset_ofPred,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∀ o, (Subgroup.quotientEquivProdOfLE hNO).symm (y, o) = (y.out * o.out : Q) := fun o => by
      conv_lhs => rw [← Quotient.out_eq o]
      rfl
    simp only [this, hH, y1 _ _ (Subtype.prop _)]
    split_ifs with hy
    · rw [mul_sub, av _ hy, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
    · simp
  rw [e, norm_mul, norm_mul] at k
  exact le_of_mul_le_mul_left k r0
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem trace_mul_pow_invariant (ha : LayerCohomology) {Θ : Fam p X.E} (r : IsRigidFamily₂ Θ) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O} (h1 : TransformsBy ρ φ) (h2 : IsHomBasisExtendedByZero O φ) (i : ℕ) (t : X.Q → ℂ_[p])
    (ht : t = fun q => (bc (ρ (X.j q)) * Θ ι ρ ^ i).trace) : (∀ x, ∀ n ∈ O, t (x * n) = t x) ∧ ∀ (u : X.G) x, t ((X.κ.comp X.G.subtype) u x) = t x := by
  obtain ⟨-, a2, a3, -⟩ := ha.2 p X ι ρ φ O h1 h2
  subst ht
  refine ⟨fun x n hn => by simp only [map_mul, a3 n hn, mul_one], fun u x => ?_⟩
  have := trace_conj_aeval_eq_of_rigid r a2 (Polynomial.X ^ i) _ (.inl ⟨x, rfl⟩) (X.G.inv_mem u.2)
  rw [map_pow, Polynomial.aeval_X, inv_inv] at this
  refine Eq.trans ?_ this
  show (bc (ρ (X.j (X.κ u x))) * _).trace = _
  rw [(X.inn _ _).1, map_mul, map_mul, bc, Matrix.map_mul, Matrix.map_mul, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]
theorem norm_natCast_le_of_pow_dvd {a b n : ℕ} (h : p ^ a ∣ p ^ b * n) : ‖(n : ℂ_[p])‖ ≤ p ^ b / p ^ a := by
  have hp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← Padic.norm_p, ← padicComplex_norm_algebraMap (p : ℚ_[p]), map_natCast]
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨k, hk⟩ := h
  have := congrArg (fun n : ℕ => ‖(n : ℂ_[p])‖) hk
  simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hp, inv_pow] at this
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity), ← mul_assoc] at this
  rw [this]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
theorem pow_div_pow_mul_pow_le {P C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C) (A c m : ℕ) {i j : ℕ} (h : i ≤ j) :
    P ^ c / P ^ ((A * j + 1) * m) * (C * (c * P ^ m + 1) ^ A) ^ i ≤ P ^ c * (C * (c + 1) ^ A) ^ i * P⁻¹ ^ m := by
  have h1 : 1 ≤ P ^ m := one_le_pow₀ hP
  have h2 : (C * (c * P ^ m + 1) ^ A) ^ i ≤ (C * (c + 1) ^ A) ^ i * (P ^ m) ^ (A * j) := calc
    _ ≤ (C * ((c + 1) * P ^ m) ^ A) ^ i := by gcongr; linarith
    _ = (C * (c + 1) ^ A) ^ i * (P ^ m) ^ (A * i) := by simp only [mul_pow, pow_mul, mul_assoc]
    _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [mul_comm _ m, pow_mul, pow_succ, inv_pow]
  field_simp
theorem powerTraceOfRigid_of_layerTraceBound : LargeOrbitsLoewyLength → LayerCohomology → AV → SenTraceDuality → LayerTraceBound → PowerTraceOfRigid := by
  intro ob ha av du uz p _ X H s Θ pt r ι _ _ ρ φ O h1 h2 q hq j hj
  have nt := pt.2.2.2.1
  obtain ⟨st, -, a3, a4, -⟩ := ha.2 p X ι ρ φ O h1 h2
  obtain ⟨C, A, hz⟩ := uz p X H s Θ pt
  obtain ⟨c, c', hb⟩ := ob p X ⟨⟨O, st.1⟩, ((ha.1 p X O).2 st).1⟩ (A * j + 1)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := Subgroup.quotient_finite_of_isOpen O st.1
  obtain ⟨t, ht⟩ : ∃ t : ℕ → X.Q → ℂ_[p], ∀ i, t i = fun q => (bc (ρ (X.j q)) * Θ ι ρ ^ i).trace := ⟨_, fun _ => rfl⟩
  have iv := fun i => trace_mul_pow_invariant ha r h1 h2 i _ (ht i)
  have y1 : ∀ x, ∀ o ∈ O, x * o ∉ O ↔ x ∉ O := fun x o ho => not_congr (O.mul_mem_cancel_right ho)
  have k : ∀ m : ℕ, ∃ ε : ℂ_[p], 1 ≤ m → ∀ q, ∀ i, 1 ≤ i → i ≤ j →
      ‖({y : X.Q ⧸ O | y.out ∈ {x | x ∉ O ∧ t i x = t i q}}.ncard : ℂ_[p])‖ * ‖t i q - ε ^ i‖ ≤ p ^ c' * (|C| * (c' + 1) ^ A) ^ i * (p : ℝ)⁻¹ ^ m := fun m => by
    by_cases hm : 1 ≤ m
    swap
    · exact ⟨0, fun h => (hm h).elim⟩
    obtain ⟨N, n1, n2, n3, n4⟩ := hb m hm
    have sN : IsOpenActionStableSubgroup N.toSubgroup := ⟨N.isOpen', fun e q hq => by
      have : q ∈ PolynomialFunctionStabilizer X c m := n1 ▸ hq
      exact (n1 ▸ layerSubgroup_action_mem e this : X.κ e q ∈ (N : Set X.Q))⟩
    obtain ⟨-, d, ρ', φ', g1, g2⟩ := (ha.1 p X _).2 sN
    obtain ⟨ε, hε⟩ := hz _ ρ' φ' N.toSubgroup _ g1 g2 n3
    refine ⟨ε, fun _ q i i1 i2 => le_trans ?_ (pow_div_pow_mul_pow_le p1.le (abs_nonneg C) A c' m i2)⟩
    have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup)
    obtain ⟨v1, v2⟩ := trace_mul_pow_invariant ha r g1 g2 i _ rfl
    refine norm_ncard_mul_norm_sub_le_key (X.κ.comp X.G.subtype) (fun y => ⟨⟨_, (X.inn 1 y).2.2⟩, (X.inn 1 y).2.1⟩) N.toSubgroup O n2 (fun u => sN.2 u) _ _ _ _
      (fun x o ho => and_congr (y1 x o ho) (by rw [(iv i).1 x o ho])) (fun u x => and_congr (not_congr ⟨fun h => ?_, st.2 u x⟩) (by rw [(iv i).2])) v1 v2
      (fun x hx => ?_) (by positivity) (by positivity) (fun x => (hε x i i1).trans ?_) fun x hx S hS => norm_natCast_le_of_pow_dvd (n4 x hx.1 S hS)
    · simpa using st.2 u⁻¹ _ h
    · rw [← hx.2, ht]; exact av p X _ ρ' φ' _ g1 g2 ι ρ φ O 1 Θ h1 h2 n2 nt x i
    · refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq ?_) (norm_nonneg _)
      rw [abs_pow, abs_mul, abs_of_nonneg (a := _ ^ A) (by positivity)]; push_cast; rfl
  choose ε hε using k
  have lim : ∀ q ∉ O, ∀ i, 1 ≤ i → i ≤ j → Tendsto (fun m => ε m ^ i) atTop (nhds (t i q)) := fun q hq i i1 i2 => by
    have n0 : 0 < ‖({y : X.Q ⧸ O | y.out ∈ {x | x ∉ O ∧ t i x = t i q}}.ncard : ℂ_[p])‖ := by
      refine norm_pos_iff.2 (Nat.cast_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := (q : X.Q ⧸ O)) ?_))
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul O q
      rw [Set.mem_ofPred_eq, hn]; exact ⟨(y1 q n n.2).2 hq, (iv i).1 q n n.2⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 1).mono fun m hm =>
      (norm_sub_rev _ _).trans_le ((le_div_iff₀' n0).2 (hε m hm q i i1 i2))) ?_)
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).const_mul _).div_const _
  have l1 := lim q hq 1 le_rfl hj
  have e1 : t j q = t 1 q ^ j := tendsto_nhds_unique (lim q hq j hj le_rfl) (by simpa using l1.pow j)
  have e2 : ∀ x : X.Q, t 1 x = t 1 q + if x ∈ O then (Θ ι ρ).trace - t 1 q else 0 := fun x => by
    split_ifs with hx
    · simp [ht, a3 x hx]
    · rw [add_zero]; exact tendsto_nhds_unique (lim x hx 1 le_rfl hj) l1
  obtain ⟨-, d, ρ', φ', g1, g2⟩ := (ha.1 p X ⊤).2 ⟨isOpen_univ, fun _ _ _ => trivial⟩
  have b4 := (ha.2 p X _ ρ' φ' ⊤ g1 g2).2.2.2.1
  have d1 := du p X ι ρ φ O h1 h2 1 Θ nt
  have d2 := du p X _ ρ' φ' ⊤ g1 g2 1 Θ nt
  have e3 := av p X ι ρ φ O h1 h2 _ ρ' φ' ⊤ 1 Θ g1 g2 le_top nt 1 1
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  let := Fintype.ofFinite ((⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤)
  have e4 : ∀ x : (⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤, (bc (ρ (X.j (1 * x.out))) * Θ ι ρ ^ 1).trace = t 1 q + if ((1 : (⊤ : Subgroup X.Q)) : _ ⧸ O.subgroupOf ⊤) = x then (Θ ι ρ).trace - t 1 q else 0 := fun x => by
    refine (congrFun (ht 1) _).symm.trans ((e2 _).trans ?_)
    congr 2
    conv_rhs => rw [← QuotientGroup.out_eq' x, QuotientGroup.eq, inv_one]
    rfl
  have e5 : Fintype.card ((⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤) = O.index := by rw [← Nat.card_eq_fintype_card, ← Subgroup.relIndex_top_right]; rfl
  simp only [e4, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.card_univ, e5, Subgroup.relIndex_top_right, nsmul_eq_mul] at e3
  rw [map_one, map_one, bc, Matrix.map_one _ (map_zero _) (map_one _), one_mul, pow_one] at e3
  rw [Subgroup.index_top] at b4
  have a5 := congrArg (Nat.cast : ℕ → ℂ_[p]) a4
  have b5 := congrArg (Nat.cast : ℕ → ℂ_[p]) b4
  push_cast at a5 b5
  have i1 : (O.index : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 (Nat.cast_ne_one.2 fun h => hq (Subgroup.index_eq_one.1 h ▸ trivial))
  have e6 : t 1 q = -1 := mul_left_cancel₀ i1 (by linear_combination -e3 - d1 / 2 + O.index * d2 / 2 + a5 / 2 - O.index * b5 / 2)
  rw [← e6, ← e1, ht]
end ProPGrothendieck.SurfaceGroupOuterActions.C
