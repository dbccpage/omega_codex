import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition RotatesByRootOfOrder)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (sm : H.InertiaFieldSmooth)
include z sm
theorem exists_scalar_value_eq_Tu_pow_coprime {N₀ θ c g n ψ} (md : X.IsModelOverPadicField N₀) (th : X.IsTameGenerator N₀ θ c) (z1 : algebraMap _ _ (ζ 1) ∈ N₀) (gI : g ∈ X.TowerInertiaSet X.v) (n0 : n ≠ 0) {W : OpenSubgroup X.P} {S : Subgroup X.P} (le : W.toSubgroup ≤ S) {κ : S → S}
    (kW : ∀ d, d.1 ∈ W → (κ d).1 ∈ W) (hκ : ∀ d, (κ d).1 = g * c d * g⁻¹) {e : W.toSubgroup →* Multiplicative ℤ_[p]} {E : S → ℤ_[p]} (ee : ∀ (d : S) m, (e ⟨d, m⟩).toAdd = E d)
    (rl : ∀ d, d.1 ∈ W → (Polynomial.cyclotomic n ℤ).sum (fun i x => x * E (κ^[i] d)) = 0) (l : IsLeadApproximation X.T X.v X.D ζ e ψ (X.v ψ)) (m : ψ ∈ fx (Qb p) X.T.af W) :
    ∃ μ : Qb p, X.v (algebraMap _ _ μ) = X.v ψ ∧ ∀ j : ℕ, j.Coprime n → RotatesByRootOfOrder X θ (μ ^ j) n := by
  obtain ⟨xN, ⟨B, hB⟩, ad, -⟩ := md
  obtain ⟨⟨tN, -, tc, tf⟩, th⟩ := th
  have na := X.gd.1
  have φ0 := X.v.pos_iff.1 (mk_pos z W.isOpen na l)
  obtain ⟨μ, vμ⟩ := (exists_deriv_bound_and_value_scalar z sm _).elim fun _ y => (y _ m).2 φ0
  have μ0 := X.v.pos_iff.1 (vμ ▸ X.v.pos φ0)
  obtain ⟨Θ, eΘ⟩ : ∃ Θ : RingAut X.T.KK, ∀ a b, Θ a = b ↔ a = X.T.af g (θ b) := ⟨(X.T.af g * θ).symm, fun _ _ => RingEquiv.symm_apply_eq _⟩
  have θi := valuation_map_eq_of_sub_lt_one fun a => (th a).1
  have Θi (a) (o : X.v a ≤ 1) : X.v (Θ a - a) < 1 := by
    rw [← θi, ← valuation_map_eq_of_sub_lt_one gI, map_sub, map_sub, ← (eΘ a _).1 rfl, X.v.map_sub, ← sub_add_sub_cancel _ (θ a)]
    exact (na _ _).trans_lt (max_lt (gI _ ((θi a).trans_le o)) ((th a).1 o))
  have ΘN (a) (o : a ∈ N₀) : Θ a = a := (eΘ _ _).2 (by rw [tN a o, (tower_mem_fixedField_top_iff X.T a).1 (ad ▸ subset_adjoin _ _ o)])
  obtain ⟨G, hG⟩ := Z.exists_padicAbsGaloisGroup_pow_apply_algebraMap (θ := Θ) fun c => ΘN _ (hB.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩)))
  replace hG (c) : Θ (algebraMap _ _ c) = algebraMap _ _ (G c) := by simpa using hG 1 c
  obtain ⟨η, η1, η2⟩ := exists_near_form_relation_lt z sm (derivation_comm_ringAut_of_fix_coordinate (fun c => ⟨_, hG c⟩) (ΘN _ xN)) (fun i => (eΘ _ _).2 (by rw [fix_rootsOfUnity_of_prime_to_p_order z (tN _ z1) tf, X.T.lin.1])) le kW
    (fun d y => ((eΘ _ _).2 (by rw [← RingAut.mul_apply θ, tc, RingAut.mul_apply, ← towerAction_mul_apply, hκ]; conv_lhs => rw [(eΘ y _).1 rfl, ← towerAction_mul_apply, inv_mul_cancel_right])).symm) ee rl l
  obtain ⟨ω, ω1, ω2⟩ := exists_primitiveRoot_isNearWithin_mul Θi n0 η2
  have η0 := ne_zero_of_valuationClose (isNearWithin_symm na le_rfl η1)
  have vG := hG μ ▸ valuation_map_eq_of_sub_lt_one Θi (algebraMap _ _ μ)
  have q := valuationClose_mul na le_rfl ω2 (valuationClose_map_self_of_inertial Θi (a := algebraMap _ _ μ / η) (by rw [map_div₀, valuation_eq_of_valuationClose na le_rfl η1, vμ, div_self (X.v.ne_zero μ0)]))
  rw [← map_mul, mul_assoc, mul_div_cancel₀ _ η0, hG] at q
  have vω := valuation_eq_of_valuationClose na le_rfl q
  rw [vG, map_mul, eq_comm, mul_eq_right₀ (X.v.ne_zero μ0)] at vω
  have G0 := X.v.pos_iff.1 (vG ▸ X.v.pos μ0)
  have ω0 := X.v.pos_iff.1 (vω ▸ one_pos)
  refine ⟨G μ, vG.trans vμ.symm, fun j o => (tower_condition_mul_left_iff g).1 ⟨μ ^ j, _, ((eΘ _ _).1 (by rw [hG, map_pow G])).symm, ω1.inv.pow_of_coprime j o, ?_⟩⟩
  have := isNearWithin_pow na le_rfl one_pos (isNearWithin_mul_right (isNearWithin_symm na le_rfl q) (inv_ne_zero (mul_ne_zero ω0 G0))) j
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ ω0, ← div_eq_mul_inv, div_mul_cancel_right₀ G0, nhC] at this
  rw [← X.gd.2.1]
  simpa [vω, div_pow] using this
theorem exists_character_leafData_toAdd_eq_pow_mul (f2 : H.F2p) {τ m k N} {S : OpenSubgroup X.P} {σ t E} {d₀ : S.toSubgroup} (lt : HasLogarithmicForm X ζ τ m) (nS : N ≤ S.toSubgroup) (nk : N ≤ τ.ker) (hσ : ∀ d : S.toSubgroup, (τ d.1).toAdd = p ^ k * (σ d).toAdd) (tI : t.1 ∈ X.TowerInertiaSet X.v) (nc : IsNormCompatibleClasses σ t E)
    (d1 : d₀.1 ∈ X.TowerInertiaSet X.v) (d2 : σ d₀ = 1) (d3 : ¬ (p : ℤ_[p]) ∣ E 0 d₀) (rl : ∀ a, ∀ d ∈ LevelSubgroupAt σ a, d.1 ∈ N → E a d = 0) (lσ : ∀ j (d : S.toSubgroup), d.1 ∈ LevelSubgroupAt τ (j + k) ↔ d ∈ LevelSubgroupAt σ j) :
    ∃ δ > 0, δ < 1 ∧ ∃ (K : ℕ) (φ : ℕ → X.T.KK), ∀ a, K + k ≤ a → φ a ∈ fx (Qb p) X.T.af (S.toSubgroup ⊓ LevelSubgroupAt τ a) ∧ nhC X.v δ (φ (a + 1) ^ p) (φ a) ∧ ∃ e : ↥(S.toSubgroup ⊓ LevelSubgroupAt τ a) →* Multiplicative ℤ_[p],
      (ClassKillsSubgroup N e ∧ IsLeadApproximation X.T X.v X.D ζ e (m * φ a) (δ * X.v (φ a))) ∧ ∀ (d : S.toSubgroup) o, (e ⟨d, o⟩).toAdd = p ^ a * E (a - k) d := by
  have na := X.gd.1
  obtain ⟨x, gs⟩ := mk_g1 (X := X)
  obtain ⟨-, r, r1, mm⟩ := Lt_inertia_onto_and_exists_near_Ld z sm lt
  obtain ⟨ct, m1, ⟨mL, -⟩, -⟩ := lt
  have m0 : m ≠ 0 := X.v.pos_iff.1 (m1 ▸ one_pos)
  have pz (i : ℕ) : (p : ℤ_[p]) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  let W (a : ℕ) : OpenSubgroup X.P := ⟨S.toSubgroup ⊓ LevelSubgroupAt τ a, S.isOpen.inter (isOpen_level₃ ct a)⟩
  have cσ : Continuous σ := by
    obtain ⟨f, cf, ef⟩ := g2_div (e := τ.comp S.toSubgroup.subtype) (ct.comp continuous_subtype_val) k fun d => ⟨_, hσ d⟩
    exact cf.congr fun d => toAdd.injective (mul_left_cancel₀ (pz k) (by rw [← toAdd_pow_prime_pow_apply, ef, ← hσ d]; rfl))
  obtain ⟨Y, ι, cι, iι, rι, h⟩ := exists_local_inertia_pullbackTower S sm z gs
  have cι' : Continuous ι := cι.subtype_mk fun d => (ι d).2
  have cf : Continuous (σ.comp ι) := cσ.comp cι'
  obtain ⟨T₀, rfl⟩ := (rι t).1 tI
  obtain ⟨d₀, rfl⟩ := (rι d₀).1 d1
  obtain ⟨γ, γ0, γ1, f2⟩ := f2 p
  obtain ⟨m', m2, m3⟩ := mm γ γ0
  have m4 : X.v m' = 1 := (valuation_eq_of_valuationClose na r1.le m2).trans m1
  obtain ⟨δ, δ0, δ1⟩ := exists_between (max_lt γ1 r1)
  obtain ⟨δ2, δ3⟩ := max_lt_iff.1 δ0
  replace δ0 := γ0.trans δ2
  have p0 := X.v.pos_iff.1 (val_prime_pos_and_lt_one gs.1).1
  obtain ⟨φ', hφ'⟩ := exists_forms_frobenius_compatible h f2 (τ := σ.comp ι) (ξ := m' / (p : X.T.KK) ^ k) (E := fun j d => E j (ι d)) (by
      rw [map_div₀, m4, ← mul_div_assoc, mul_one]
      exact leafData_div_prime_pow h (cf.comp continuous_subtype_val) k (leafData_pullbackTower (O := ⊤) (fun d => ⟨trivial, toAdd.injective ((hσ (ι d)).trans (by rw [toAdd_pow_prime_pow_apply]; rfl))⟩) h isOpen_univ m3)) nc.1
    (fun j => ⟨⟨(nc.2 j).1.comp cι'.continuousOn fun _ => id, fun x a y b => by simp only [map_mul]; exact (nc.2 j).2.1 _ a _ b⟩, fun d a => by
      simpa only [cj_pow_apply, map_mul, map_inv, map_pow] using (nc.2 j).2.2 _ a⟩) ⟨0, d₀, d2, d3⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hφ'
  have (a) (o : K + k ≤ a) : ∃ φ ∈ fx (Qb p) X.T.af (W a), nhC X.v δ φ (φ' (a - k)) ∧ nhC X.v δ (φ' (a + 1 - k) ^ p) (φ' (a - k)) ∧ ∃ e : (W a).toSubgroup →* Multiplicative ℤ_[p], (ClassKillsSubgroup N e ∧ IsLeadApproximation X.T X.v X.D ζ e (m * φ) (δ * X.v φ)) ∧
      ∀ (d : S.toSubgroup) o, (e ⟨d, o⟩).toAdd = p ^ a * E (a - k) d := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right o)
    obtain ⟨-, ⟨s, s1, s2⟩, s3⟩ := hK j (by omega)
    rw [add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have w (d : (W (j + k)).toSubgroup) := (lσ j ⟨d, d.2.1⟩).1 d.2.2
    let e : (W (j + k)).toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (p ^ (j + k) * E j ⟨d, d.2.1⟩)) fun x y => congrArg ofAdd ((congrArg _ ((nc.2 j).2.1 _ (w x) _ (w y))).trans (mul_add ..))
    have ce : Continuous e := continuous_ofAdd.comp (((nc.2 j).1.comp_continuous (continuous_subtype_val.subtype_mk _) w).const_mul _)
    have l := leafData_of_pullbackTower (e := e) (fun d => ⟨⟨(ι d).2, (lσ j _).2 d.2⟩, toAdd.injective ((toAdd_pow_prime_pow_apply s _ d).trans (congrArg _ (s1 d))).symm⟩) ce (leafData_pow_prime_pow h (isOpen_level₃ cf j) (j + k) s2)
    rw [mul_left_comm, ← map_mul, show (p : X.T.KK) ^ (j + k) * (φ' j * (m' / p ^ k) / p ^ j) = m' * φ' j by field_simp; ring] at l
    obtain ⟨ψ, ψ1, ψ2, ψ3⟩ := mk_mv z (W _).isOpen na l
    have φ0 := right_ne_zero_of_mul (ne_zero_of_valuationClose ψ2)
    have q := isNearWithin_mul_right (valuationClose_trans na δ1.le (isNearWithin_mono ψ2 δ2.le) (isNearWithin_mul_right (isNearWithin_mono m2 δ3.le) φ0)) (inv_ne_zero m0)
    rw [mul_right_comm, mul_inv_cancel₀ m0, one_mul] at q
    refine ⟨_, mul_mem ψ1 (inv_mem (tower_fixedField_top_le X.T _ mL)), q, s3.trans_lt (mul_lt_mul_of_pos_right δ2 (X.v.pos φ0)), e, ⟨⟨fun d o => ⟨nS o, (mem_level_iff_pow_dvd₂ ..).2 (by simp [show τ d = 1 from nk o])⟩, ce, fun d o => toAdd.injective (mul_eq_zero_of_right _ (rl j _ (w d) o))⟩, ?_⟩, fun _ _ => rfl⟩
    rw [mul_left_comm, mul_inv_cancel₀ m0, mul_one, valuation_eq_of_valuationClose na δ1.le q]
    exact leafData_mono_radius ψ3 (by rw [map_mul, m4, one_mul]; exact mul_le_mul_of_nonneg_right δ2.le (X.v.nonneg _))
  choose! φ φ1 φ2 φ3 φ4 using this
  exact ⟨δ, δ0, δ1, K, φ, fun a o => ⟨φ1 a o, valuationClose_trans na δ1.le (isNearWithin_pow na δ1.le δ0 (φ2 _ o.step) p) (valuationClose_trans na δ1.le (φ3 a o) (isNearWithin_symm na δ1.le (φ2 a o))), φ4 a o⟩⟩
omit z sm
theorem seedsAsFunctions_of_lemmas (_ : B.ST) (sm : H.InertiaFieldSmooth) (rh : RegularFormsStatement) (f2 : H.F2p) (d0 : CurvesPositiveChar.D0) (_ : T1.G.PP) : SeedsAsFunctions := by
  rintro p hp X ζ z N₀ θ c md th z1 τ m z₀ n k O S N lt n0 τc ⟨⟨-, -, kO, ol, -⟩, -, -, -, on1, -⟩ ⟨nS, -, so, on2, g, gI, ⟨-, gk⟩, -, σ, t, E, κ, hσ, tI, nc, ⟨d₀, d1, d2, d3⟩, rl⟩
  have na := X.gd.1
  obtain ⟨x, gs⟩ := mk_g1 (X := X)
  obtain ⟨I, eI, -, pr, de, -⟩ := sm p X _ x gs
  obtain ⟨⟨t₀, t1, t2⟩, -⟩ := Lt_inertia_onto_and_exists_near_Ld z sm lt
  obtain ⟨ct, m1, ⟨mL, -⟩, -⟩ := id lt
  have pz (i : ℕ) : (p : ℤ_[p]) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have sl : S.toSubgroup ≤ LevelSubgroupAt τ k := so ▸ le_sup_left
  have kl (a) : τ.ker ≤ LevelSubgroupAt τ a := fun d o => (mem_level_iff_pow_dvd₂ ..).2 (by simp [show τ d = 1 from o])
  have ll {a} (o : k ≤ a) : LevelSubgroupAt τ a ≤ LevelSubgroupAt τ k := fun d q => (mem_level_iff_pow_dvd₂ ..).2 ((pow_dvd_pow _ o).trans ((mem_level_iff_pow_dvd₂ ..).1 q))
  have tv : ∀ u ∈ LevelSubgroupAt τ k, ∃ d ∈ I ⊓ (O.toSubgroup ⊓ τ.ker), d⁻¹ * u ∈ S.toSubgroup := fun u o => by
    obtain ⟨s, a, w, b, e⟩ := (Subgroup.coe_mul_of_left_le_normalizer_right S.toSubgroup O.toSubgroup fun s a => Subgroup.mem_normalizer_iff.2 fun d =>
      ⟨fun b => (kO d b).2 s (sl a), fun b => by simpa [mul_assoc] using (kO _ b).2 _ (sl (inv_mem a))⟩).le (so.ge (inv_mem o))
    obtain ⟨d', a1, a2⟩ := on2.2 w b
    obtain ⟨d, a3, a4⟩ := on1.2 d' a1
    refine ⟨d⁻¹, ⟨I.inv_mem (eI.ge a3), (mul_mem_cancel_left a1).1 (on1.1 a4)⟩, ?_⟩
    simpa [show s = u⁻¹ * w⁻¹ from eq_mul_inv_of_mul_eq e, mul_assoc] using inv_mem (mul_mem a (mul_mem a2.1 (nS a4)))
  have tl (a) (u) (_ : u ∈ (⊤ : Subgroup X.P)) : ∃ d ∈ (I : Set X.P), d⁻¹ * u ∈ LevelSubgroupAt τ a := let ⟨i, o⟩ := exists_pow_inv_mul_mem_Lv t2 a u; ⟨_, pow_mem (eI.ge t1) i, o⟩
  let W (a : ℕ) : OpenSubgroup X.P := ⟨S.toSubgroup ⊓ LevelSubgroupAt τ a, S.isOpen.inter (isOpen_level₃ ct a)⟩
  have tw {a} (o : k ≤ a) (u) : ∃ d ∈ I, d⁻¹ * u ∈ W a := by
    obtain ⟨d, a1, a2⟩ := tl a u trivial
    obtain ⟨d', a3, a4⟩ := tv _ (ll o a2)
    exact ⟨d * d', mul_mem a1 a3.1, by rw [mul_inv_rev, mul_assoc]; exact ⟨a4, (LevelSubgroupAt τ a).mul_mem (inv_mem (kl a a3.2.2)) a2⟩⟩
  obtain ⟨i₀, ix⟩ := pr ⟨S.toSubgroup.subgroupOf I, S.isOpen.preimage continuous_subtype_val⟩
  replace ix := (Subgroup.relIndex_dvd_index_of_le sl).trans ((index_subgroupOf_eq_of_cosets_meet fun u => (tw le_rfl u).imp fun _ o => ⟨o.1, o.2.1⟩).symm.trans ix).dvd
  obtain ⟨b, b1, b2⟩ := exists_coset_representatives_permuted (fun d o => ol o.2.1) tv (ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.out.ne_zero) ix)
  generalize S.toSubgroup.relIndex (LevelSubgroupAt τ k) = β at ix b b1 b2
  have bN {a} (o : k ≤ a) {ψ} (q : ψ ∈ fx (Qb p) X.T.af (W a)) : ∏ i, X.T.af (b i) ψ ∈ fx (Qb p) X.T.af (LevelSubgroupAt τ a) :=
    prod_conjugates_mem_fixedField (W := S.toSubgroup ⊓ LevelSubgroupAt τ a) (fun u e => (b2 u (ll o e)).imp fun π y i => ⟨y i, (LevelSubgroupAt τ a).mul_mem (mul_mem (inv_mem (kl a (b1 _).2.2)) e) (kl a (b1 _).2.2)⟩) q
  have lσ (j) (d : S.toSubgroup) : d.1 ∈ LevelSubgroupAt τ (j + k) ↔ d ∈ LevelSubgroupAt σ j := by rw [mem_level_iff_pow_dvd₂, mem_level_iff_pow_dvd₂, (hσ d).1, pow_add, mul_comm, mul_dvd_mul_iff_left (pz k)]
  obtain ⟨δ, δ0, δ1, K, φ, hφ⟩ := exists_character_leafData_toAdd_eq_pow_mul z sm f2 lt nS (fun _ o => (on1.1 o).2) (fun d => (hσ d).1) tI nc d1 d2 d3 (fun a d o => (rl a d o).1) lσ
  have φ1 (a o) := (hφ a o).1
  have ka {a} (o : K + k ≤ a) : k ≤ a := le_of_add_le_right o
  have bD (i) := de (eI.le (b1 i).1)
  have hH (a) (o : K + k ≤ a) : nhC X.v δ ((∏ i, X.T.af (b i) (φ (a + 1))) ^ p) (∏ i, X.T.af (b i) (φ a)) := by
    simp only [← Finset.prod_pow, ← map_pow]
    exact isNearWithin_prod na δ1.le δ0 _ fun i _ => valuationClose_map_of_isometry (bD i) (hφ a o).2.1
  obtain ⟨e, ⟨-, le⟩, ee⟩ := (hφ _ le_rfl).2.2
  replace le := leafData_mono_radius le (mul_le_of_le_one_left (X.v.nonneg _) δ1.le)
  obtain ⟨μ, vG, tu⟩ := exists_scalar_value_eq_Tu_pow_coprime z sm md th z1 gI (fun o : n = 0 => n0 (o ▸ dvd_zero p)) (W := W (K + k)) inf_le_left (κ := κ)
    (fun d o => ⟨(κ d).2, (hσ d).2 ▸ (LevelSubgroupAt τ _).mul_mem (mul_mem (kl _ gk) ((mem_level_iff_pow_dvd₂ ..).2 (τc d ▸ (mem_level_iff_pow_dvd₂ ..).1 o.2))) (inv_mem (kl _ gk))⟩)
    (fun d => (hσ d).2) ee
    (fun d o => by
      have := congrArg ((p : ℤ_[p]) ^ (K + k) * ·) (rl K d ((lσ K d).1 o.2)).2
      simpa only [Polynomial.sum, Finset.mul_sum, mul_left_comm, Nat.add_sub_cancel, mul_zero] using this) (by rwa [map_mul, m1, one_mul]) (mul_mem (tower_fixedField_top_le X.T _ mL) (φ1 _ le_rfl))
  rw [map_mul, m1, one_mul] at vG
  have G0 := X.v.pos_iff.1 (vG ▸ X.v.pos (ne_zero_of_valuationClose (hφ _ le_rfl).2.1))
  obtain ⟨b', b3, b4⟩ := exists_coset_representatives_permuted (U := ⊤) (S := LevelSubgroupAt τ (K + k)) le_top (tl _) (by simp [index_Lv_eq_prime_pow t2, hp.out.ne_zero])
  have eN (ψ) : ∏ j : _ × _, X.T.af (b' j.1 * b j.2) ψ = ∏ i, X.T.af (b' i) (∏ i, X.T.af (b i) ψ) := by simp only [Fintype.prod_prod_type, towerAction_mul_apply, map_prod]
  have cN (ψ) (o : ψ ∈ fx (Qb p) X.T.af (W (K + k))) := eN ψ ▸ prod_conjugates_mem_fixedField b4 (bN le_add_self o)
  have vH : X.v (∏ i, X.T.af (b i) (φ (K + k))) = X.v (algebraMap _ _ (μ ^ β)) := by simp [fun i => bD i (φ (K + k)), vG]
  have u := isNearWithin_prod na le_rfl one_pos .univ fun i _ => isNearWithin_one_map_of_fixed_value_eq (eI.le (b3 i)) (ne_zero_of_valuationClose (hH _ le_rfl)) vH (X.T.lin.1 _ _)
  rw [← eN, Finset.prod_const, (Finset.card_fin _).trans ((Subgroup.relIndex_top_right _).trans (index_Lv_eq_prime_pow t2 _))] at u
  have vN := valuation_eq_of_valuationClose na le_rfl u
  rw [map_pow, vH, ← map_pow, ← map_pow, ← pow_mul] at vN
  have l0 : algebraMap _ X.T.KK (μ ^ (β * p ^ (K + k))) ≠ 0 := map_pow (algebraMap (Qb p) X.T.KK) _ _ ▸ pow_ne_zero _ G0
  have h1 := (div_eq_one_iff_eq (X.v.ne_zero l0)).2 vN
  rw [← map_div₀, div_eq_mul_inv, ← map_inv₀] at h1
  refine ⟨δ, δ1, K + k, le_add_self, φ, μ ^ (β * p ^ (K + k)), _, ⟨mul_mem (cN _ (φ1 _ le_rfl)) (IntermediateField.algebraMap_mem _ _), h1, β, b, fun a => ∏ i, X.T.af (b i) (φ a), fun i => ⟨eI.le (b1 i).1, (b1 i).2.1⟩,
    fun a o => ⟨bN (ka o) (φ1 a o), (hH a o).le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) δ0.le)⟩, fun a o => ⟨rfl, fun d => ?_, ?_⟩⟩,
    tu _ ?_,
    mem_valuationSubring_of_norm_of_form z rh d0 le m1 mL (fun j => de (eI.le (I.mul_mem (b3 _) (b1 _).1))) cN rfl h1, fun a o _ e => e ▸ ⟨φ1 a o, (hφ a o).2.2.imp fun _ => And.left⟩⟩
  · obtain ⟨d', a1, a2⟩ := tw (ka o) d
    rw [← mul_inv_cancel_left d' d, towerAction_mul_apply, de (eI.le a1), (tower_mem_fixedField_iff X.T _ _).1 (φ1 a o) _ a2]
  · rw [Algebra.smul_def, map_inv₀, mul_left_comm, mul_inv_cancel₀ l0, mul_one, ← X.gd.2.1, ← vN, ← one_mul (X.v (Finset.prod _ _))]
    induction a, o using Nat.le_induction with
    | base => exact isNearWithin_symm na le_rfl u
    | succ a o ih => exact valuationClose_trans na le_rfl (by rw [pow_succ' p, pow_mul]; exact isNearWithin_pow na le_rfl one_pos (isNearWithin_mono (hH a o) δ1.le) _) ih
  · exact (((hp.out.coprime_iff_not_dvd.2 n0).pow_left _).coprime_dvd_left ix).mul_left ((hp.out.coprime_iff_not_dvd.2 n0).pow_left _)
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
