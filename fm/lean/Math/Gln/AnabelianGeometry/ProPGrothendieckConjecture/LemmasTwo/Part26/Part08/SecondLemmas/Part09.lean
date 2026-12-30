import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part10
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
def hhN {p : ℕ} [Fact p.Prime] (X : Fr p) (ζ : ℕ → Qb p) (O : OpenSubgroup X.P) (τ : O.toSubgroup →* Multiplicative ℤ_[p]) (U : OpenSubgroup X.P) : Prop := ∀ w₁ w₂ y₁ y₂ ξ, LiesOverDiscBoundary p w₁ y₁ → LiesOverDiscBoundary p w₂ y₂ → F.IsLeadApproximation X.T w₂ X.D ζ τ ξ (w₂ ξ) →
  ∃ u ∈ fx (Qb p) X.T.af U, DiscValueCondition p w₁ u ∧ DiscValueCondition p w₂ u ∧ DiscFieldCondition u (fx (Qb p) X.T.af U) ∧ ∀ γ > 0, ∃ ω, (∀ w, w = w₁ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u → F.IsLeadApproximation X.T w X.D ζ τ ω (γ * w ω)) ∧
    ∀ O' ≤ U, ∀ e : O'.toSubgroup →* Multiplicative ℤ_[p], (O'.toSubgroup.subgroupOf O).Normal → Continuous e → ∀ ε > 0, ∃ φ ∈ fx (Qb p) X.T.af O', HasNoPoleOverDisc p u φ ∧ ∀ w, w = w₁ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u → F.IsLeadApproximation X.T w X.D ζ e (φ * ω) ε
def hhZ : Prop := ForallTowerCharacterData fun _ _ X ζ O τ => hhN X ζ O τ O
theorem formSizes_nz (nz : hhZ) (sm : InertiaFieldSmooth) : ForallTowerCharacterData fun _ _ X ζ O τ => ∀ U ≤ O, hhN X ζ O τ U := by
  intro p _ X ζ O τ z ct U le w₁ w₂ y₁ y₂ ξ g₁ g₂ l
  have cu : Continuous (τ.comp (Subgroup.inclusion le)) := ct.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨Y, ι, c, i, -, h⟩ := exists_local_inertia_pullbackTower U sm z g₂
  obtain ⟨u, a1, a2, a3, a4, a⟩ := nz p X ζ U (τ.comp (Subgroup.inclusion le)) z cu w₁ w₂ y₁ y₂ ξ g₁ g₂
    (leafData_of_pullbackTower (V := ⊤) (e' := ((τ.comp (Subgroup.inclusion le)).comp ι).comp (Subgroup.subtype _)) (fun d => ⟨(ι d).2, rfl⟩) cu (leafData_pullbackTower (fun d => ⟨le (ι d).2, rfl⟩) h isOpen_univ l))
  refine ⟨u, a1, a2, a3, a4, fun γ γ0 => ?_⟩
  obtain ⟨ω, b1, b2⟩ := a γ γ0
  exact ⟨ω, fun w m => ⟨ct, (b1 w m).2.mono fun n o y k => o y ⟨k.1, fun d => k.2 ⟨d, le d.2⟩⟩⟩, fun O' l' e n => b2 O' l' e (n.comap (Subgroup.inclusion le))⟩
theorem formSizes_core (h4 : H4) (nz : hhZ) (sm : InertiaFieldSmooth) (f1 : F1) (f2 : F2p) : RamificationSpreads := by
  intro p _ X ζ O τ z ct w₁ w₂ y₁ y₂ t e ξ g₁ g₂ l ti nc ⟨k₀, d₀, d1, d2, d3⟩
  classical
  have pp : p.Prime := Fact.out
  obtain ⟨Y₂, ι₂, _, _, r₂, h₂⟩ := exists_local_inertia_pullbackTower O sm z g₂
  have td (n : ℕ) : (t ^ n).1 ∈ X.DecompositionSet₂ w₂ := let ⟨x, o⟩ := ι₂.range.pow_mem ((r₂ t).1 ti) n; o ▸ h₂.2.2.1 x
  suffices ∃ k, ∃ d ∈ ι₂.range, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d by
    obtain ⟨k, d, a1, a2, a3⟩ := this
    refine (eventually_ge_atTop k).mono fun j o => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le o
    obtain ⟨n, b⟩ := exists_not_dvd_class_conj_pow nc a2 a3 j
    have := ι₂.range.pow_mem ((r₂ t).1 ti) n
    exact ⟨_, (r₂ _).2 (mul_mem (mul_mem (inv_mem this) a1) this), (character_conj_subgroup_eq ..).trans a2, b⟩
  by_contra! ur
  obtain ⟨Y, ι, c, i, r₁, h⟩ := exists_local_inertia_pullbackTower O sm z g₁
  obtain ⟨a, f, cf, sf, ef⟩ : ∃ (a : ℕ) (f : Y.Q →* Multiplicative ℤ_[p]), Continuous f ∧ Function.Surjective f ∧ f ^ p ^ a = τ.comp ι := by
    obtain ⟨u, -, -, -, -, b⟩ := nz p X ζ O τ z ct w₁ w₂ y₁ y₂ ξ g₁ g₂ l
    obtain ⟨ω, b, -⟩ := b 1 one_pos
    exact exists_surjective_pow_eq_comp_of_leafData h (by simpa only [one_mul] using b w₁ (.inl rfl))
  obtain ⟨T, tT⟩ := sf (ofAdd 1)
  have tT' (n : ℕ) : (τ (ι T ^ n)).toAdd = n * p ^ a := by rw [map_pow, toAdd_pow, toAdd_eq_pow_mul_toAdd_of_pow_eq ef, tT, toAdd_ofAdd, mul_one, nsmul_eq_mul]
  obtain ⟨E, nE, ⟨k₁, _, ⟨x, rfl⟩, x1, x2⟩, uE⟩ := exists_normCompatibleClasses_not_dvd nc (J := ι.range) ((r₂ t).1 ti) ⟨T, rfl⟩ (by simpa using tT' 1) ((r₁ _).1 d1) d2 d3 ur
  choose U le mU nU hU using exists_continuous_hom_toAdd_eq_on_level ct
  choose ε cε eε using fun k => hU k (E k) (nE.2 k).1 (nE.2 k).2.1
  have UL {j k} (o : j ≤ k) : U k ≤ U j := fun d m => (mU j ⟨d, le k m⟩).2 ((mem_level_iff_pow_dvd₂ ..).2 ((pow_dvd_pow _ o).trans ((mem_level_iff_pow_dvd₂ ..).1 ((mU k ⟨d, le k m⟩).1 m))))
  obtain ⟨γ, γ0, γ1, f2⟩ := f2 p
  obtain ⟨u, uU, i₁, i₂, tc, b⟩ := formSizes_nz nz sm p X ζ O τ z ct (U a) (le a) w₁ w₂ y₁ y₂ ξ g₁ g₂ l
  obtain ⟨ω, lω, b⟩ := b γ γ0
  have lω' (w) (m) : F.IsLeadApproximation X.T w X.D ζ τ ω (w ω) := ⟨ct, (lω w m).2.mono fun n o y k => (o y k).trans_le (mul_le_of_le_one_left (w.nonneg _) γ1.le)⟩
  have l₁ := ld_div_prime_pow h cf ef (lω w₁ (.inl rfl))
  have p0 := w₁.pos_iff.1 (val_prime_pos_and_lt_one g₁.1).1
  have ω0 : ω ≠ 0 := fun o => by simpa [o] using (val_sub_lt_max_of_leafData h isOpen_univ l₁ l₁).1
  obtain ⟨φ', hφ'⟩ := exists_forms_frobenius_compatible h f2 (E := fun k d => E (k + a) (ι d)) l₁ tT (fun k => ⟨⟨(nE.2 _).1.comp (c.subtype_mk fun d => (ι d).2).continuousOn fun _ => mem_lv_add_of_mem_ok ef,
      fun x m y n => by simp only [map_mul, (nE.2 _).2.1 _ (mem_lv_add_of_mem_ok ef m) _ (mem_lv_add_of_mem_ok ef n)]⟩, fun d m => by
    have m' := mem_lv_add_of_mem_ok ef m
    rw [add_right_comm] at m'
    refine ((nE.2 _).2.2 _ m').trans (Finset.sum_congr rfl fun j _ => ?_)
    simp only [cj_pow_apply, map_mul, map_inv, map_pow, add_right_comm k 1]
    exact class_conj_eq_of_toAdd_eq nE m' (by rw [tT']; simp [nc.1, pow_add, mul_assoc])⟩)
    ⟨k₁, x, toAdd.injective ((mul_eq_zero.1 ((toAdd_eq_pow_mul_toAdd_of_pow_eq ef x).symm.trans (congrArg toAdd x1))).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero))), x2⟩
  choose φ mφ rφ lφ using fun k => b (U (k + a)) (UL le_add_self) (ε _) (nU _) (cε _) (if φ' k = 0 then 1 else min 1 (w₁ (φ' k * (ω / p ^ a) / p ^ k))) (by
    split_ifs with o
    exacts [one_pos, lt_min one_pos (w₁.pos (div_ne_zero (mul_ne_zero o (div_ne_zero ω0 (pow_ne_zero _ p0))) (pow_ne_zero _ p0)))])
  have lφ' (k w m) : F.IsLeadApproximation X.T w X.D ζ (ε (k + a)) (φ k * ω) 1 := ⟨cε _, (lφ k w m).2.mono fun n o y q => (o y q).trans_le (by split_ifs; exacts [le_rfl, min_le_left _ _])⟩
  obtain ⟨ψ, eψ⟩ : ∃ ψ : ℕ → X.T.KK, ∀ k, ψ k = p ^ (k + a) * φ k := ⟨_, fun _ => rfl⟩
  have mψ (k) : ψ k ∈ fx (Qb p) X.T.af (U (k + a)) := eψ k ▸ mul_mem (pow_mem (_root_.natCast_mem _ p) _) (mφ k)
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ > (0 : ℝ), ∀ᶠ k in atTop, w₁ (ψ k) ^ p ^ k = κ := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hφ'.mono (q := fun k => φ' k ≠ 0 ∧ w₁ (ψ k) = w₁ (φ' k) ∧ w₁ (φ' (k + 1)) ^ p = w₁ (φ' k)) fun k ⟨_, ⟨s, s1, s2⟩, s3⟩ => by
      obtain ⟨q1, q2⟩ := val_sub_lt_max_of_leafData h (isOpen_level₃ cf k) s2 (leafData_pullbackTower (fun d => ⟨(mU _ (ι d)).2 (mem_lv_add_of_mem_ok ef d.2), toAdd.injective ((eε _ (ι d) _).trans (s1 d).symm)⟩) h (isOpen_level₃ cf k) (lφ k w₁ (.inl rfl)))
      have o : φ' k ≠ 0 := fun o => by simp [o] at q1
      rw [if_neg o, w₁.map_sub] at q2
      have q3 := g₁.1.1.add_eq_right_of_lt w₁.map_neg (q2.trans_le (max_le (mul_le_of_le_one_left (w₁.nonneg _) γ1.le) (min_le_right _ _)))
      have q4 := g₁.1.1.add_eq_right_of_lt w₁.map_neg (s3.trans_lt (mul_lt_of_lt_one_left (w₁.pos o) γ1))
      rw [sub_add_cancel] at q3 q4
      refine ⟨o, ?_, (map_pow w₁ _ _).symm.trans q4⟩
      rw [eψ, show p ^ (k + a) * φ k = φ k * ω * (p ^ (k + a) * ω⁻¹) by field_simp, map_mul, q3, ← map_mul]
      congr 1
      field_simp
      ring)
    refine ⟨w₁ (φ' K) ^ p ^ K, pow_pos (w₁.pos (hK K le_rfl).1) _, (eventually_ge_atTop K).mono fun k o => ?_⟩
    rw [(hK k o).2.1]
    induction k, o using Nat.le_induction with
    | base => rfl
    | succ k o ih => rw [pow_succ' p, pow_mul, (hK k o).2.2, ih]
  have sz (w y m) (g : LiesOverDiscBoundary p w y) (o : w = w₁ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u) (m1 : m ≤ 1) (q : ∀ k (d : O.toSubgroup), d.1 ∈ X.TowerInertiaSet w → d ∈ CurveTowers.X.E.LevelSubgroupAt τ k → (p : ℤ_[p]) ^ m ∣ E k d) :
      ∃ C ≥ (1 : ℝ), ∀ᶠ k in atTop, w (ψ k) ^ p ^ (k + a) ≤ C * (w p ^ m) ^ p ^ (k + a) :=
    let ⟨C, c1, s⟩ := (val_form_pow_le_of_leafData sm f1 z g (lω' w o)).2
    ⟨C, c1, ((tendsto_add_atTop_nat a).eventually s).mono fun k s => eψ k ▸ s _ _ _ m m1 (mU _) (fun d n j => eε _ d n ▸ q _ d j ((mU _ d).1 n)) (lφ' k w o)⟩
  obtain ⟨N, eN⟩ : ∃ N : ℕ → X.T.KK, ∀ k, N k = ∏ j ∈ Finset.range (p ^ k), X.T.af (ι T ^ j).1 (ψ k) := ⟨_, fun _ => rfl⟩
  have Tu (j : ℕ) : X.T.af (ι T ^ j).1 u = u := (tower_mem_fixedField_iff X.T _ _).1 uU _ ((mU _ _).2 ((mem_level_iff_pow_dvd₂ ..).2 (tT' j ▸ dvd_mul_left _ _)))
  obtain ⟨S, s1, s2⟩ := exists_finset_liesOverDiscBoundary_eqOn h4 (transcendental_of_discValueCondition i₁) (CurveTowers.T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (transcendental_of_discValueCondition i₁)) uU (fg_fixedField_openSubgroup X _)
  obtain ⟨C, c1, hC⟩ := exists_eventually_uniform_bound_finset S (fun w k => w (N k)) fun w m => by
    have g := s1 w m
    obtain ⟨n, hn⟩ := (val_form_pow_le_of_leafData sm f1 z g (lω' w (.inr (.inr g)))).1
    obtain ⟨C, c1, hC⟩ := exists_eventually_uniform_bound_finset (Finset.range n) (fun j k => w (X.T.af (ι T ^ j).1 (ψ k)) ^ p ^ (k + a)) fun j _ => by
      have g' := liesOverDiscBoundary_comapRingAut (X.T.lin.1 (ι T ^ j).1) ((Tu j).symm ▸ g)
      obtain ⟨C, -, s⟩ := sz _ _ 0 g' (.inr (.inr g')) zero_le_one (by simp)
      exact ⟨C, by simpa only [pow_zero, one_pow, mul_one, comapRingAut_apply] using s⟩
    refine ⟨C * 1, hC.mono fun k s => ?_⟩
    rw [eN, ← one_pow (p ^ k)]
    refine abs_prod_range_le_mul_pow w (a := a) c1 zero_le_one fun j => ?_
    obtain ⟨j', q1, d, q2, q3⟩ := hn j
    have q4 (n : ℕ) (y) : w (X.T.af (d ^ n).1 y) = w y := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Subgroup.coe_mul, map_mul, RingAut.mul_apply, q2, ih]
    rw [action_eq_of_pow_dvd_toAdd_sub (mU _) (mψ k) (g' := d ^ p ^ a * ι T ^ j') (by rw [map_mul, toAdd_mul, tT', tT', q3]; simp [mul_add, mul_comm]), Subgroup.coe_mul, map_mul, RingAut.mul_apply, q4, one_pow, mul_one]
    exact s j' q1
  obtain ⟨C', c2, hC'⟩ := sz w₂ y₂ 1 g₂ (.inr (.inl rfl)) le_rfl fun k d m n => (pow_one (p : ℤ_[p])).symm ▸ uE k d ((r₂ d).1 m) n
  have vp := val_prime_pos_and_lt_one g₂.1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (one_pos.trans_le c1)) vp.2
  have pm := pow_pos vp.1 m
  have vm (w) (n : NormalizedValueCondition p w) (k) : w (p ^ m * N k) = w₂ p ^ m * w (N k) := by rw [map_mul, map_pow, val_prime_eq_inv₂ n, val_prime_eq_inv₂ g₂.1]
  obtain ⟨δ, δ0, li⟩ := tc w₁ w₂ i₁ i₂ (w₂ p ^ m * (κ / 2)) (by positivity)
  have := (((tendsto_pow_atTop_nhds_zero_of_lt_one vp.1.le vp.2).comp (tendsto_pow_atTop_atTop_of_one_lt pp.one_lt)).const_mul C').eventually_lt_const (show C' * 0 < δ by simpa)
  obtain ⟨k, k1, k2, k3, k4⟩ := (hκ.and (hC.and (hC'.and this))).exists
  have ψ0 : ψ k ≠ 0 := fun o => by simp [← k1, o, pp.ne_zero] at κ0
  have mN : N k ∈ fx (Qb p) X.T.af (U a) := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
    obtain ⟨y, q⟩ := (mem_level_iff_pow_dvd₂ ..).1 ((mU a ⟨d, le a o⟩).1 o)
    rw [eN, map_prod, ← prod_range_shift_of_periodic (h := fun j => X.T.af (ι T ^ j).1 (ψ k)) (fun j => action_eq_of_pow_dvd_toAdd_sub (mU _) (mψ k) (by rw [tT', tT']; simp [add_mul, pow_add])) (fun j => (map_ne_zero _).2 ψ0) (y.appr k)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← RingAut.mul_apply, ← map_mul]
    refine action_eq_of_pow_dvd_toAdd_sub (g := ⟨d, le a o⟩ * ι T ^ j) (mU _) (mψ k) ?_
    rw [map_mul, toAdd_mul, tT', tT', q, pow_add]
    convert mul_dvd_mul_right (CurveTowers.F.g2_as y k) (p ^ a) using 1
    push_cast
    ring
  have := li (p ^ m * N k) ⟨mul_mem (pow_mem (_root_.natCast_mem _ p) _) mN, fun V c pl c1 o => mul_mem (pow_mem (_root_.natCast_mem _ p) _) (eN k ▸ prod_mem fun j _ =>
    hasNoPoleOverDisc_map_ringAut (X.T.lin.1 _) (Tu j) (fun V c pl c1 o => eψ k ▸ mul_mem (pow_mem (_root_.natCast_mem _ p) _) (rφ k V c pl c1 o)) V c pl c1 o), fun w g => by
      obtain ⟨w', q1, q2⟩ := s2 w g
      rw [vm w g.1, q2 _ mN]
      exact (mul_le_mul hm.le (k2 w' q1) (w'.nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))⟩ (by
    rw [vm w₂ g₂.1, eN]
    refine (mul_le_of_le_one_left (w₂.nonneg _) (pow_le_one₀ vp.1.le vp.2.le)).trans ((abs_prod_range_le_mul_pow w₂ (a := a) c2 vp.1.le fun j => ?_).trans k4.le)
    rwa [action_eq_of_pow_dvd_toAdd_sub (mU _) (mψ k) (g' := t ^ (j * p ^ a)) (by rw [tT']; simp [nc.1]), td, ← pow_one (w₂ p)])
  rw [vm w₁ g₁.1, eN, map_prod, Finset.prod_congr rfl fun j _ => (show w₁ (X.T.af (ι T ^ j).1 (ψ k)) = w₁ (ψ k) from map_pow ι T j ▸ h.2.2.1 (T ^ j) _), Finset.prod_const, Finset.card_range, k1] at this
  nlinarith
theorem mainStatement_of_hypotheses (h4 : H4) (nz : ZeroFreeDiscExists) (sm : InertiaFieldSmooth) (f1 : F1) (f2 : F2p) : RamificationSpreads := formSizes_core h4 (fun p _ X ζ O τ z c w₁ w₂ y₁ y₂ ξ g₁ g₂ l =>
  let ⟨u, a1, a2, a3, a4, a⟩ := nz p X ζ O τ z c w₁ w₂ y₁ y₂ ξ O le_rfl g₁ g₂ l
  ⟨u, a1, a2, a3, a4, fun γ γ0 => let ⟨ω, _, _, b⟩ := a _ rfl γ γ0; ⟨ω, b⟩⟩) sm f1 f2
theorem hh_of_h4_ny_sm_f1_f2p (h4 : H4) (ny : ZeroFreeDiscWithParameter) (sm : InertiaFieldSmooth) (f1 : F1) (f2 : F2p) : RamificationSpreads := formSizes_core h4 (fun p _ X ζ O τ z c w₁ w₂ y₁ y₂ ξ g₁ g₂ l =>
  let ⟨u, a1, a2, a4, a⟩ := ny p X ζ O τ z c w₁ w₂ y₁ y₂ ξ O le_rfl g₁ g₂ l
  ⟨u, a1, by simpa using (a2 1 O.one_mem).1, by simpa using (a2 1 O.one_mem).2, a4, fun γ γ0 => let ⟨ω, _, _, b⟩ := a _ rfl γ γ0; ⟨ω, b⟩⟩) sm f1 f2
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
