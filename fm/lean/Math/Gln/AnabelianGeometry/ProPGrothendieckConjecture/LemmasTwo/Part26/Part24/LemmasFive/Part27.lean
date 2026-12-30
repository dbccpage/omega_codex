import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part26
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition LayerProPTower)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
theorem xa_sum {F I : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {B : ℝ} (B0 : 0 ≤ B) (t : Finset I) (f : I → F) (h : ∀ i ∈ t, w (f i) ≤ B) : w (∑ i ∈ t, f i) ≤ B := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using B0
  | insert i t n ih =>
    rw [Finset.sum_insert n]
    exact (na _ _).trans (max_le (h i (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))
theorem xa_prod {F I : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {R δ : ℝ} (R0 : 0 ≤ R) (δ0 : 0 ≤ δ) (t : Finset I) (a b : I → F) (ha : ∀ i, w (a i) ≤ R) (hb : ∀ i, w (b i) ≤ R)
    (hd : ∀ i, w (a i - b i) ≤ δ * R) : w (∏ i ∈ t, a i - ∏ i ∈ t, b i) ≤ δ * R ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using δ0
  | insert i t n ih =>
    rw [Finset.prod_insert n, Finset.prod_insert n, Finset.card_insert_of_notMem n, show a i * ∏ k ∈ t, a k - b i * ∏ k ∈ t, b k = a i * (∏ k ∈ t, a k - ∏ k ∈ t, b k) + (a i - b i) * ∏ k ∈ t, b k by ring]
    refine (na _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul (ha i) ih (w.nonneg _) R0).trans_eq (by ring)
    · rw [map_mul, map_prod]
      exact (mul_le_mul (hd i) ((Finset.prod_le_prod₀ (fun k _ => w.nonneg _) fun k _ => hb k).trans_eq (by rw [Finset.prod_const])) (Finset.prod_nonneg fun k _ => w.nonneg _) (mul_nonneg δ0 R0)).trans_eq (by ring)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {U : OpenSubgroup X.P} {ζ : ℕ → Qb p}
theorem xa_nr {w : AbsoluteValue X.T.KK ℝ} (nv : H.NormalizedValueCondition p w) {O : Subgroup X.P} {e : O →* Multiplicative ℤ_[p]} {ξ μ : X.T.KK} {ρ : ℝ} (h : IsLeadApproximation X.T w X.D ζ e ξ ρ) (l : w (μ - ξ) < ρ) : IsLeadApproximation X.T w X.D ζ e μ ρ :=
  ⟨h.1, h.2.mono fun m q y k => by
    have := nv.1 (p ^ m * X.D y / y - ξ) (ξ - μ)
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt (q y k) (by rwa [w.map_sub]))⟩
variable {N : Subgroup X.P} {J : Type} {v : J → AbsoluteValue X.T.KK ℝ} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include z
theorem xa_pos {r : J → ℝ} {c : ℝ} {ξ : X.T.KK} (m : ξ ∈ KillingClassForms X.T v X.D ζ r N N U.toSubgroup c) (j : J) : 0 < c * r j := by
  obtain ⟨O, e, -, -, kl, h⟩ := m
  obtain ⟨m, q⟩ := (h j).2.2.exists
  obtain ⟨y, k⟩ := H.exists_kummer_root_of_isPrimitiveRoot z kl.2.1 m
  exact ((v j).nonneg _).trans_lt (q y k)
variable {s : LayerProPTower X U.toSubgroup} {D' : Derivation (Qb p) s.T.KK s.T.KK} (hD : ∀ a, s.ι (D' a) = X.D (s.ι a)) {N' : Subgroup s.Y.Q} (hN : layersCorrespond s N N')
include hD hN
theorem xa_up {R : J → ℝ} {γ : ℝ} {η : s.T.KK} (m : η ∈ KillingClassForms s.T (fun j => proPTowerAbsoluteValue s (v j)) D' ζ R N' N' (⊤ : OpenSubgroup s.Y.Q).toSubgroup γ) : s.ι η ∈ KillingClassForms X.T v X.D ζ R N N U.toSubgroup γ := by
  obtain ⟨O', e', n1, -, kl, h⟩ := m
  have hO := layersCorrespond_comap s O'.toSubgroup
  have nO : N ≤ (O'.toSubgroup.comap s.r).map U.toSubgroup.subtype := fun n hn => (hO.2 ⟨n, hN.1 hn⟩).2 (n1 ((hN.2 ⟨n, hN.1 hn⟩).1 hn))
  refine ⟨⟨_, U.isOpen.isOpenMap_subtype_val _ (O'.isOpen.preimage s.ok.1)⟩, e'.comp hO.φ, nO, hO.1, ⟨nO, kl.2.1.comp hO.con, fun d hd => kl.2.2 _ ((hN.2 ⟨d.1, hO.1 d.2⟩).1 hd)⟩,
    fun j => ⟨(h j).1, kl.2.1.comp hO.con, (h j).2.2.mono fun m a y k => ?_⟩⟩
  obtain ⟨y', rfl, k'⟩ := hO.ky (z m).1 k
  have := a y' k'
  rwa [proPTowerAbsoluteValue_apply, map_sub, map_div₀, map_mul, map_pow, map_natCast, hD] at this
theorem xa_ap [Finite J] (nv : ∀ j, H.NormalizedValueCondition p (v j)) {x' : J → s.T.KK} (sm : ∀ j, IsSmoothWithCoordinate (proPTowerAbsoluteValue s (v j)) D' (fx (Qb p) s.T.af (⊤ : OpenSubgroup s.Y.Q)) (x' j)) {r : J → ℝ} {c : ℝ} {ξ : X.T.KK}
    (m : ξ ∈ KillingClassForms X.T v X.D ζ r N N U.toSubgroup c) (ρ : J → ℝ) (ρ0 : ∀ j, 0 < ρ j) :
    ∃ (O' : OpenSubgroup s.Y.Q) (e' : O'.toSubgroup →* Multiplicative ℤ_[p]) (η : s.T.KK), N' ≤ O'.toSubgroup ∧ ClassKillsSubgroup N' e' ∧ (∀ j, v j (s.ι η - ξ) < c * r j) ∧ ∀ j, IsLeadApproximation s.T (proPTowerAbsoluteValue s (v j)) D' ζ e' η (ρ j) := by
  obtain ⟨O, e, n1, n2, kl, h⟩ := m
  have hO := layersCorrespond_map (s := s) (hN.kn.trans n1) n2
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have oS : IsOpen ((O.toSubgroup.subgroupOf U.toSubgroup : Subgroup U.toSubgroup) : Set U.toSubgroup) := O.isOpen.preimage continuous_subtype_val
  have cl : IsClosed (((O.toSubgroup.subgroupOf U.toSubgroup).map s.r : Subgroup s.Y.Q) : Set s.Y.Q) := s.ok.1.isClosedMap _ (Subgroup.isClosed_of_isOpen _ oS)
  have := Subgroup.quotient_finite_of_isOpen _ oS
  have f0 : (O.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have fi : ((O.toSubgroup.subgroupOf U.toSubgroup).map s.r).FiniteIndex := ⟨fun e0 => f0.index_ne_zero (Nat.eq_zero_of_zero_dvd (e0 ▸ Subgroup.index_map_dvd _ s.ok.2.1))⟩
  have oO' := Subgroup.isOpen_of_isClosed_of_finiteIndex _ cl
  obtain ⟨e', ce', rfl⟩ := hO.dn O.isClosed kl.2.1 fun d k => kl.2.2 d (hN.kn k)
  have nO : N' ≤ (O.toSubgroup.subgroupOf U.toSubgroup).map s.r := fun n' hn => by
    obtain ⟨u, rfl⟩ := s.ok.2.1 n'
    exact (hO.2 u).1 (n1 ((hN.2 u).2 hn))
  choose x'' sm'' using fun j => ((CurveTowers.T.K.lu_holds₂ p s.Y s.T (proPTowerAbsoluteValue s (v j)) D' ζ ⊤ (x' j) (proPTowerAbsoluteValue_normalized s (nv j)).1 (proPTowerAbsoluteValue_normalized s (nv j)).2 z (sm j)).2.2.1 ⟨_, oO'⟩ fun _ _ => Subgroup.mem_top _).1
  have E1 : ∀ᶠ m in atTop, ∀ j, ∀ y, Km X.T ζ (e'.comp hO.φ) m y → v j (p ^ m * X.D y / y - ξ) < c * r j := eventually_all.2 fun j => (h j).2.2
  have E2 : ∀ᶠ m in atTop, ∀ j, proPTowerAbsoluteValue s (v j) (p ^ m * D' (x'' j)) < ρ j := eventually_all.2 fun j => H.eventually_val_prime_pow_mul_lt (proPTowerAbsoluteValue_normalized s (nv j)) _ (ρ0 j)
  obtain ⟨m, a1, a2⟩ := (E1.and E2).exists
  obtain ⟨y, ky⟩ := H.exists_kummer_root_of_isPrimitiveRoot z kl.2.1 m
  obtain ⟨y', rfl, ky'⟩ := hO.ky (z m).1 ky
  refine ⟨⟨_, oO'⟩, e', p ^ m * D' y' / y', nO, ⟨nO, ce', fun d' hd => ?_⟩, fun j => ?_, fun j => ?_⟩
  · obtain ⟨d, rfl⟩ := hO.sur d'
    exact kl.2.2 d ((hN.2 ⟨d.1, hO.1 d.2⟩).2 hd)
  · rw [map_div₀, map_mul, map_pow, map_natCast, hD]
    exact a1 j _ ky
  · exact ((CurveTowers.T.K.lu_holds₂ p s.Y s.T (proPTowerAbsoluteValue s (v j)) D' ζ ⟨_, oO'⟩ (x'' j) (proPTowerAbsoluteValue_normalized s (nv j)).1 (proPTowerAbsoluteValue_normalized s (nv j)).2 z (sm'' j)).2.2.2 e' m ce').2 _ y' ky' (a2 j)
end
theorem xa_fr (st : B.ST) {p : ℕ} [Fact p.Prime] (X : Fr p) (J : Type) [Finite J] (v : J → AbsoluteValue X.T.KK ℝ) (ζ : ℕ → Qb p) (N : Subgroup X.P) (U : OpenSubgroup X.P) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
    (kN : ProPQuotientKernel p U.toSubgroup ≤ N) (nU : N ≤ U.toSubgroup) (nN : (N.subgroupOf U.toSubgroup).Normal) (fk : EveryKillingClassIsNorm p N U.toSubgroup) (hj : ∀ j, H.NormalizedValueCondition p (v j) ∧ (∃ x, IsSmoothWithCoordinate (v j) X.D (fx _ X.T.af U) x) ∧ SetSubgroupPairCondition (X.TowerInertiaSet (v j)) N U) :
    ∃ (s : LayerProPTower X U.toSubgroup) (D' : Derivation (Qb p) s.T.KK s.T.KK) (N' : Subgroup s.Y.Q) (x' : J → s.T.KK), (∀ a, s.ι (D' a) = X.D (s.ι a)) ∧ layersCorrespond s N N' ∧
      (∀ j, IsSmoothWithCoordinate (proPTowerAbsoluteValue s (v j)) D' (fx (Qb p) s.T.af (⊤ : OpenSubgroup s.Y.Q)) (x' j)) ∧
      ∀ R : J → ℝ, (∀ j, 0 < R j) → ∀ T, CurveTowers.T.K.AN' T → T p s.Y s.T J (fun j => proPTowerAbsoluteValue s (v j)) D' ζ R N' (⊤ : OpenSubgroup s.Y.Q).toSubgroup x' := by
  obtain ⟨s⟩ := (st p X U).1
  obtain ⟨D', hD⟩ := xa_D s
  have hN := layersCorrespond_map (s := s) kN nU
  choose x sm using fun j => (hj j).2.1
  choose x' _ sm' using fun j => exists_lift_proPTowerAbsoluteValue hD (layersCorrespond_top (s := s)) (sm j)
  have nN' : (((N.subgroupOf U.toSubgroup).map s.r).subgroupOf (⊤ : OpenSubgroup s.Y.Q).toSubgroup).Normal := by
    have := nN.map s.r s.ok.2.1
    infer_instance
  exact ⟨s, D', _, x', hD, hN, sm', fun R R0 T h => h p s.Y s.T J _ D' ζ R _ ⊤ x' z (fun _ _ => Subgroup.mem_top _) nN' (layer_condition_top_of_layer_condition hN fk) fun j =>
    ⟨(proPTowerAbsoluteValue_normalized s (hj j).1).1, (proPTowerAbsoluteValue_normalized s (hj j).1).2, R0 j, sm' j, fun u _ => xa_in hN nN (hj j).2.2 u⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
