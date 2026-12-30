import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc TransformsBy IsHomBasisExtendedByZero)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsOpenActionStableSubgroup LayerCohomology exists_conj_add_of_commutator_eq_self mul_aeval_eq_aeval_mul_of_semiconj bc_inv_mul_bc layerCohomology_holds averaging_holds₂ senTraceDuality_of_layerCohomology layerTraceBound_of_padicSimpsonCocycles lp_holds hs_holds basisDualToPoints_holds norm_ncard_mul_norm_sub_le_key norm_natCast_le_of_pow_dvd pow_div_pow_mul_pow_le)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E}
open Polynomial in
theorem trace_mul_conj_aeval_eq_trace {ι : Type} [Fintype ι] [DecidableEq ι] {Θ : Fam p X.E} (r : IsRigidFamily G Θ) {ρ : X.E →* Matrix ι ι ℚ_[p]} (h : SurfaceGroupOuterActions.IsOuterRepresentation ρ) (g : ℂ_[p][X]) (B : Matrix ι ι ℂ_[p])
    (b : (∃ q, B = bc (ρ (X.j q))) ∨ ∀ T θ : Matrix ι ι ℂ_[p], T.charpoly = (Θ ι ρ).charpoly → T * θ = θ * T + θ → Commute (aeval T g) θ) {e} (m : e ∈ G) :
    (B * (bc (ρ e) * aeval (Θ ι ρ) g * bc (ρ e⁻¹))).trace = (B * aeval (Θ ι ρ) g).trace := by
  have v : ∀ T : Matrix ι ι ℂ_[p], MvPolynomial.eval (fun x => T x.1 x.2) (B.map MvPolynomial.C * aeval (mvPolynomialX ι ι ℂ_[p]) g).trace = (B * aeval T g).trace := fun T => by
    have := aeval_algHom_apply (MvPolynomial.aeval (R := ℂ_[p]) fun x : ι × ι => T x.1 x.2).mapMatrix (mvPolynomialX ι ι ℂ_[p]) g
    rw [mvPolynomialX_mapMatrix_aeval] at this
    rw [this]
    simp [trace, mul_apply]
  have := r ι ρ _ h (fun T θ c k s => by
    rw [v, v]
    obtain ⟨u, w, z⟩ := exists_conj_add_of_commutator_eq_self s
    rw [← (Units.mul_inv_eq_iff_eq_mul u).2 (mul_aeval_eq_aeval_mul_of_semiconj w.symm g)]
    rcases b with ⟨q, rfl⟩ | b
    · rw [← mul_assoc, ← mul_assoc, (z _ (k (ρ (X.j q)) ⟨q, rfl⟩).2).eq, trace_mul_comm, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    · rw [← (z _ (b T θ c s)).eq, Units.mul_inv_cancel_right]) e m
  rw [v, v] at this
  rw [← this, mul_aeval_eq_aeval_mul_of_semiconj (a := bc (ρ e) * Θ ι ρ * bc (ρ e⁻¹)) (by rw [mul_assoc _ _ (bc (ρ e)), bc_inv_mul_bc, mul_one]), mul_assoc _ (bc (ρ e)), mul_eq_one_comm.1 (bc_inv_mul_bc ρ e), mul_one]
theorem trace_function_invariant (ha : LayerCohomology) {Θ : Fam p X.E} (r : IsRigidFamily G Θ) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O} (h1 : TransformsBy ρ φ) (h2 : IsHomBasisExtendedByZero O φ) (i : ℕ) (t : X.Q → ℂ_[p])
    (ht : t = fun q => (bc (ρ (X.j q)) * Θ ι ρ ^ i).trace) : (∀ x, ∀ n ∈ O, t (x * n) = t x) ∧ ∀ (u : G) x, t ((X.κ.comp G.subtype) u x) = t x := by
  obtain ⟨-, a2, a3, -⟩ := ha.2 p X ι ρ φ O h1 h2
  subst ht
  refine ⟨fun x n hn => by simp only [map_mul, a3 n hn, mul_one], fun u x => ?_⟩
  have := trace_mul_conj_aeval_eq_trace r a2 (Polynomial.X ^ i) _ (.inl ⟨x, rfl⟩) (G.inv_mem u.2)
  rw [map_pow, Polynomial.aeval_X, inv_inv] at this
  refine Eq.trans ?_ this
  show (bc (ρ (X.j (X.κ u x))) * _).trace = _
  rw [(X.inn _ _).1, map_mul, map_mul, bc, Matrix.map_mul, Matrix.map_mul, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]
end
theorem rigidInertiaFamilyStatement_of (ob : ProPGrothendieck.IR.CharacteristicLayerOrbitBound) : ProPGrothendieck.IR.RigidInertiaFamilyStatement := by
  have ha := layerCohomology_holds
  have av := averaging_holds₂
  have du := senTraceDuality_of_layerCohomology ha
  have uz := layerTraceBound_of_padicSimpsonCocycles lp_holds.1 hs_holds basisDualToPoints_holds ha
  intro p _ X G cl jG kG gl H s Θ pt r ι _ _ ρ φ O h1 h2 q hq j hj
  have nt := pt.2.2.2.1
  obtain ⟨st, -, a3, a4, -⟩ := ha.2 p X ι ρ φ O h1 h2
  obtain ⟨C, A, hz⟩ := uz p X H s Θ pt
  obtain ⟨c', hb⟩ := ob p X G cl jG kG gl ⟨⟨O, st.1⟩, ((ha.1 p X O).2 st).1⟩ (A * j + 1)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := Subgroup.quotient_finite_of_isOpen O st.1
  obtain ⟨t, ht⟩ : ∃ t : ℕ → X.Q → ℂ_[p], ∀ i, t i = fun q => (bc (ρ (X.j q)) * Θ ι ρ ^ i).trace := ⟨_, fun _ => rfl⟩
  have iv := fun i => trace_function_invariant ha r h1 h2 i _ (ht i)
  have y1 : ∀ x, ∀ o ∈ O, x * o ∉ O ↔ x ∉ O := fun x o ho => not_congr (O.mul_mem_cancel_right ho)
  have k : ∀ m : ℕ, ∃ ε : ℂ_[p], 1 ≤ m → ∀ q, ∀ i, 1 ≤ i → i ≤ j →
      ‖({y : X.Q ⧸ O | y.out ∈ {x | x ∉ O ∧ t i x = t i q}}.ncard : ℂ_[p])‖ * ‖t i q - ε ^ i‖ ≤ p ^ c' * (|C| * (c' + 1) ^ A) ^ i * (p : ℝ)⁻¹ ^ m := fun m => by
    by_cases hm : 1 ≤ m
    swap
    · exact ⟨0, fun h => (hm h).elim⟩
    obtain ⟨N, n2, n1, n3, n4⟩ := hb m hm
    have sN : IsOpenActionStableSubgroup N := St_of_Cr n1
    obtain ⟨nN, d, ρ', φ', g1, g2⟩ := (ha.1 p X _).2 sN
    have := Subgroup.quotient_finite_of_isOpen N sN.1
    obtain ⟨ε, hε⟩ := hz _ ρ' φ' N _ g1 g2 n3
    refine ⟨ε, fun _ q i i1 i2 => le_trans ?_ (pow_div_pow_mul_pow_le p1.le (abs_nonneg C) A c' m i2)⟩
    have := Subgroup.finiteIndex_of_finite_quotient (H := N)
    obtain ⟨v1, v2⟩ := trace_function_invariant ha r g1 g2 i _ rfl
    refine norm_ncard_mul_norm_sub_le_key (X.κ.comp G.subtype) (fun y => ⟨⟨_, jG ⟨y, rfl⟩⟩, (X.inn 1 y).2.1⟩) N O n2 (fun u => sN.2 u) _ _ _ _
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
end ProPGrothendieck.IR
