import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.KernelTraceInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.CompleteCurveAbove
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Linear.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem ar (hp : p ≠ 2) {χ : ℤ_[p]} (n1 : χ ≠ 1) (d : (p : ℤ_[p]) ∣ χ - 1) (t : ℕ) (ht : t ≤ 1) : ∃ m e e' f f' : ℕ, (0 < e ∧ e < p ^ m ∧ e' < p ^ m ∧ f < p ^ m ∧ f' < p ^ m) ∧
    f + (t + 2) * e = (t + 1) * p ^ m ∧ f' + (t + 2) * e' = (t + 2) * p ^ m ∧ (p : ℤ_[p]) ^ m ∣ χ * e - e' := by
  have P : p.Prime := Fact.out
  obtain ⟨h, ph⟩ := P.odd_of_ne_two hp
  have h1 : 1 ≤ h := by have := P.two_le; omega
  obtain ⟨u, k, hk⟩ : ∃ (u : ℤ_[p]ˣ) (k : ℕ), χ - 1 = u * p ^ k := ⟨_, _, PadicInt.unitCoeff_spec (sub_ne_zero.2 n1)⟩
  obtain _ | k := k
  · exact (PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_unit d (by simp [hk]))).elim
  obtain ⟨δ, hδ⟩ : ∃ δ, t * h + δ = 2 * h := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right h (by omega)) |>.imp fun _ => Eq.symm
  obtain ⟨a, a1, w, hw⟩ : ∃ a < p, (p : ℤ_[p]) ∣ (u⁻¹ : ℤ_[p]ˣ) * δ - (a : ℕ) := ⟨_, by simpa using PadicInt.appr_lt ((u⁻¹ : ℤ_[p]ˣ) * δ : ℤ_[p]) 1, by simpa using Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 ((u⁻¹ : ℤ_[p]ˣ) * δ : ℤ_[p]))⟩
  have a0 : 0 < a := Nat.pos_of_ne_zero fun o => by
    have : (p : ℤ_[p]) ^ 1 ∣ ((δ : ℤ) : ℤ_[p]) := ⟨u * w, by rw [o] at hw; push_cast at hw ⊢; linear_combination u * hw - δ * u.mul_inv⟩
    have := Nat.le_of_dvd (show 0 < δ by interval_cases t <;> omega) (Int.natCast_dvd_natCast.1 (by simpa using (PadicInt.pow_p_dvd_int_iff 1 _).1 this))
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (k + 1) := ⟨_, rfl⟩
  have q1 : p ≤ q := hq ▸ Nat.le_self_pow k.succ_ne_zero p
  have q2 : q ≤ h * q := Nat.le_mul_of_pos_left q h1
  have q3 : p ^ (k + 2) = 2 * (h * q) + q := by rw [pow_succ, ← hq, ph]; ring
  refine ⟨k + 2, a + t * (h * q), a + 2 * (h * q), (t + 1) * p ^ (k + 2) - (t + 2) * (a + t * (h * q)), (t + 2) * p ^ (k + 2) - (t + 2) * (a + 2 * (h * q)), ?_, ?_, ?_, u * (t * h) * p ^ k - u * w, ?_⟩
  iterate 3 rw [q3]; interval_cases t <;> omega
  have := congrArg (Nat.cast : ℕ → ℤ_[p]) hδ
  rw [hq]
  push_cast at this ⊢
  linear_combination (a + t * (h * p ^ (k + 1))) * hk - u * p ^ (k + 1) * hw + δ * p ^ (k + 1) * u.mul_inv + p ^ (k + 1) * this
variable {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {A : Cu X Q} {r g n : ℕ} {x : Fin (r + 1) → Q}
  {a b : Fin g → Q} {y : Fin (n + 1) → Q} (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p ⊤ x) (tg : A.IsProPGroupOfCurve₂) (mc : A.IsCuspMarking ⊤ a b y)
include hp r1 fr tg mc
theorem lam (w : Fin n → ℤ) : ∃ (c : ℕ) (L : Q →* Multiplicative ℤ_[p]), Continuous L ∧ (∀ u ∈ CommonHomKernel ⊤ {l | A.HasWeight₂ ⊤ 1 l}, L u = 1) ∧ (∀ k, (L (y k.succ)).toAdd = p ^ c * w k) ∧ ∑ k, (L (y k)).toAdd = 0 := by
  obtain ⟨l, z', l1, l2⟩ : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ (∀ u ∈ CommonHomKernel ⊤ {l | A.HasWeight₂ ⊤ 1 l}, l u = 0) ∧ ∀ k, l (y k.succ) = algebraMap ℚ_[p] ℂ_[p] (w k) := by
    obtain ⟨m, z, ez⟩ : ∃ m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m ∧ m ∘ _ = _ := ⟨_, cocycle_extension_spec mc.1.1 (d1_zero ⊤) (Fin.append 0 fun k => (w k : ℂ_[p]))⟩
    obtain ⟨_, _, e, l, _, -, -, he, hl, un⟩ := weightsZeroAndOne_holds p X hp Q A tg ⟨⊤, normal_of_ch fun _ _ _ => Iff.rfl⟩
    obtain ⟨s, hs, -⟩ := un m z
    refine ⟨_, e1_sum (d1_zero ⊤) (fun i => (hl i).1.1) s.2, fun u o => Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (o.2 _ (hl j).1 (hl j).1.1), fun j => ?_⟩
    have q : ∀ i, e i (y j.succ) = 0 := fun i => congrFun (((is_of j_P weightsZeroAndOne_holds p X hp Q A ⊤ g n a b y tg inferInstance mc).2 _ (he i).1.1).1 (he i).2).1 _
    have := hs (y j.succ) trivial
    simp only [q, mul_zero, Finset.sum_const_zero, zero_add] at this
    exact this.symm.trans (by simpa using congrFun ez (Fin.natAdd _ j))
  obtain ⟨N, c, -, ad, -, -, rp⟩ := exists_padicInt_coords_of_homs (hp := hp) (r1 := r1) (fr := fr)
  obtain ⟨τ, hτ⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (p2_p1 (p := p))).eventually_ge_atTop ‖fun i => τ (l (x i))‖).exists
  let α : Fin (r + 1) → ℤ_[p] := fun i => ⟨p ^ k * τ (l (x i)), by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (one_pos.trans p2_p1) k)]
    exact (norm_le_pi_norm (fun i => τ (l (x i))) i).trans hk⟩
  let L : Q →* Multiplicative ℤ_[p] := .mk' (fun u => .ofAdd (∑ i, N u i * α i)) fun u v => congrArg Multiplicative.ofAdd (by simp [ad u trivial v trivial, add_mul, Finset.sum_add_distrib])
  have K : ∀ u, ((L u).toAdd : ℚ_[p]) = p ^ k * τ (l u) := fun u => by
    rw [rp u trivial _ z', map_sum, Finset.mul_sum]
    refine (map_sum PadicInt.Coe.ringHom _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [show zC p (N u i) * l (x i) = (N u i : ℚ_[p]) • l (x i) from (Algebra.smul_def (N u i : ℚ_[p]) _).symm, map_smul, smul_eq_mul, mul_left_comm]
    exact PadicInt.coe_mul _ _
  refine ⟨k, L, continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuousOn_univ.1 c)).mul continuous_const), fun u o => Subtype.ext ((K u).trans ?_),
    fun j => Subtype.ext ((K _).trans ?_), ?_⟩
  · rw [l1 u o, map_zero, mul_zero]
    rfl
  · rw [l2, show τ (algebraMap _ _ _) = _ from LinearMap.congr_fun hτ _]
    simp
  · clear_value L
    simpa [Fin.sum_univ_succ, rel, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod, Function.comp_def] using congrArg (fun u => (L u).toAdd) mc.1.2
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] r1 fr tg in
theorem cusp (k) : ∃ s ∈ A.J, ∃ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V ∧ s • V = V ∧ A.π s = y k := by
  obtain ⟨L, -, hL, cL, -⟩ := is_fld hp A ⊤
  obtain ⟨-, -, V, s, hV, -⟩ := mc
  have sm : s k ∈ co_sub A.mp (⊤ : OpenSubgroup Q).toSubgroup := hL ▸ cL ▸ (hV k).2.1.1
  exact ⟨_, sm.1, _, (hV k).1.1, (hV k).2.1.2.1, (hV k).2.2⟩
theorem cnt (n2 : 2 ≤ n) (n3 : 3 ≤ g + n) : ¬ HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ ζ, IsNontrivialFiniteOrder ζ → A.KillsWeightOneKernel ζ → 2 ≤ Module.finrank ℂ_[p] (A.Fi ⊤ x ζ.1) → Module.finrank ℂ_[p] (A.Fi ⊤ x (ζ.1 ∘ κ)) ≤ Module.finrank ℂ_[p] (A.Fi ⊤ x ζ.1) := fun H => by
  have P : p.Prime := Fact.out
  choose σ s1 V s2 s3 s4 using cusp hp mc
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and H ((galoisActionAndLayers_holds p X hp Q A tg).2.2.1 ⊤).1) (nearOne_forall fun k => galois_action_on_inertia_cyclotomic hp A (s2 k) (s1 k) (s3 k))
  obtain ⟨U, hU⟩ := p3_op' hp A.mp.rc.1 fS
  obtain ⟨s, m, ne⟩ : ∃ s ∈ X.PointwiseFixingSubgroup S, (X.χ s : ℤ_[p]) ^ (p - 1) ≠ 1 := by
    by_contra! o
    refine one_ne_zero ((tt_holds p U 1 hp).1 (p - 1 : ℕ) (fun τ c => ?_) (by have := P.two_le; omega))
    obtain ⟨s, m, rfl⟩ := (hU τ).1 c
    rw [zpow_natCast, ← map_pow, show ((padicCyclotomicChar (X.res s) : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) = 1 from o s m, map_one, one_mul]
    exact map_one (galoisExtendCompletion _)
  obtain ⟨⟨H, κ, G, -⟩, lc⟩ := hS _ (pow_mem m (p - 1))
  rw [map_pow, Units.val_pow_eq_pow_val] at lc
  obtain ⟨t, t1, t2, t3⟩ : ∃ t ≤ 1, t + 2 ≤ n ∧ 1 ≤ g + t := if o : g = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨M, e, e', f, f', ⟨e0, e1, e2, e3, e4⟩, q1, q2, v, q3⟩ := ar hp ne (by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_one,
      ZMod.pow_card_sub_one_eq_one ((X.χ s).isUnit.map _).ne_zero, sub_self]) t t1
  generalize (X.χ s : ℤ_[p]) ^ (p - 1) = χ at lc q3
  obtain ⟨c, L, cL, kl, ly, l0⟩ := lam hp r1 fr tg mc fun k => if k.1 < t + 2 then -e else 0
  have sm : ∀ {R : Type} [AddCommMonoid R] (e : R), ∑ k : Fin n, (if k.1 < t + 2 then e else 0) = (t + 2) • e := fun e => by
    rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right t2]
  have y0 : (L (y 0)).toAdd = p ^ c * ((t + 2) * e) := by
    simp only [Fin.sum_univ_succ, ly, ← Finset.mul_sum, ← Int.cast_sum, sm] at l0
    simp only [nsmul_eq_mul] at l0
    push_cast at l0
    linear_combination l0
  have nz := NeZero.mk (prime_pow_ne_zero₂ (p := p) (c + M))
  have pr : IsPrimitiveRoot (X.ζ (c + M) : ℂ_[p]) (p ^ (c + M)) := (X.ep _).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
  let E : ℤ_[p] → ℂ_[p] := fun a => (X.ζ (c + M) : ℂ_[p]) ^ (PadicInt.toZModPow (c + M) a).val
  have E1 : ∀ a (k : ℕ), (p : ℤ_[p]) ^ (c + M) ∣ a + k → E a * (X.ζ (c + M) : ℂ_[p]) ^ k = 1 := fun a k o => by
    rw [← pow_add, pr.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ← map_natCast (PadicInt.toZModPow (c + M)), ← map_add, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact o
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Q) := ⟨fun u => E (L u).toAdd, zero_cocycle_of_continuous_character ((continuous_of_discreteTopology (f := fun a : ZMod (p ^ (c + M)) => (X.ζ (c + M) : ℂ_[p]) ^ a.val)).comp
    ((SurfaceGroupOuterActions.A.continuous_toZModPow_reduction _).comp (continuous_toAdd.comp cL))).continuousOn (by simp [E]) fun u _ v _ => by
      simp only [E, map_mul, toAdd_mul, map_add, ZMod.val_add, ← pow_add]
      exact (pow_eq_pow_mod _ pr.pow_eq_one).symm, fun _ o => (o trivial).elim⟩
  let ξ : CharacterSpace₂ p (⊤ : Subgroup Q) := ⟨ζ.1 ∘ κ, cocycle_comp_mulAut ζ.2.1 κ G.1 fun _ => .rfl, fun _ o => (o trivial).elim⟩
  have tr : ∀ u, ζ.1 u ^ p ^ (c + M) = 1 := fun u => by rw [← pow_mul, mul_comm, pow_mul, pr.pow_eq_one, one_pow]
  have lt : ∀ {e}, e < p ^ M → p ^ c * e < p ^ (c + M) := fun o => pow_add p c M ▸ Nat.mul_lt_mul_of_pos_left o (pow_pos P.pos c)
  have n1 : ζ.1 (y (Fin.succ ⟨0, by omega⟩)) ≠ 1 := fun o => by
    have := E1 (L (y (Fin.succ ⟨0, by omega⟩))).toAdd (p ^ c * e) (by rw [ly]; simp)
    rw [show E _ = 1 from o, one_mul] at this
    exact pr.pow_ne_one_of_pos_of_lt (mul_ne_zero (prime_pow_ne_zero₂ c) e0.ne') (lt e1) this
  have cw := fun (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) (e f : ℕ) => kernelDimension_holds p X hp Q A ⊤ r x r1 fr g n a b y ψ (c + M) (Fin.cons (p ^ c * f) fun k => if k.1 < t + 2 then p ^ c * e else 0) tg inferInstance mc
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sm, smul_eq_mul, Fin.forall_fin_succ] at cw
  have lk : ∀ k, (L (κ (y k))).toAdd = χ * (L (y k)).toAdd := fun k => isometry_padicInt_coe_padicComplex.injective (by
    rw [map_mul, ← s4]
    exact lc k κ G (fun u => zC p (L u).toAdd) ⟨continuousOn_const, (isometry_padicInt_coe_padicComplex.continuous.comp (continuous_toAdd.comp cL)).continuousOn, rfl, fun _ _ _ _ => by simp⟩)
  have Q1 := congrArg (Nat.cast : ℕ → ℤ_[p]) q1
  have Q2 := congrArg (Nat.cast : ℕ → ℤ_[p]) q2
  push_cast at Q1 Q2
  have p0 : 0 < p ^ (c + M) := pow_pos P.pos _
  have c1 := cw ζ e f ⟨_, fun u _ => tr u⟩ ⟨_, trivial, n1⟩ ⟨⟨lt e3, E1 _ _ ⟨t + 1, by rw [y0]; push_cast; linear_combination p ^ c * Q1⟩⟩, fun k =>
    ⟨by split_ifs; exacts [lt e1, p0], E1 _ _ (by rw [ly]; split_ifs <;> simp)⟩⟩
  have c2 := cw ξ e' f' ⟨_, fun u _ => tr _⟩ ⟨κ.symm _, trivial, by rwa [← κ.apply_symm_apply (y _)] at n1⟩ ⟨⟨lt e4, E1 _ _ ⟨(t + 2) * (1 + v), by
    rw [lk, y0]; push_cast; linear_combination p ^ c * Q2 + p ^ c * (t + 2) * q3⟩⟩, fun k => ⟨by split_ifs; exacts [lt e2, p0], E1 _ _ (by
      rw [lk, ly]
      split_ifs
      exacts [⟨-v, by push_cast; linear_combination -p ^ c * q3⟩, by simp])⟩⟩
  replace c1 := Nat.eq_of_mul_eq_mul_left p0 (c1.trans (show _ = _ * (g + (t + 1)) by rw [mul_left_comm, ← mul_add, q1]; ring))
  replace c2 : Module.finrank ℂ_[p] (A.Fi ⊤ x (ζ.1 ∘ κ)) = _ := Nat.eq_of_mul_eq_mul_left p0 (c2.trans (show _ = _ * (g + (t + 2)) by rw [mul_left_comm, ← mul_add, q2]; ring))
  have := H κ G ζ ⟨⟨_, fun u _ => tr u⟩, _, trivial, n1⟩ (fun u o => by simp [ζ, E, kl u o]) (by omega)
  omega
theorem top (n2 : 2 ≤ n) {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] {B : Cu X P} (t0 : B.IsProPGroupOfCurve₂) :
    ∃ (Y : rfG p) (Z : Cu X Y.Q), Z.IsProPGroupOfCurve₂ ∧ (A.SubgroupScalarNearOne (B.HomTrivialGaloisSubgroup ⊓ A.HomTrivialGaloisSubgroup) → ScalarActionNearOne Z A) := by
  obtain ⟨M, _, k, G, J, i⟩ := id tg
  obtain ⟨M₀, _, k₀, G₀, J₀, i₀⟩ := id t0
  have := G.1.2.2.2.1
  have al : Algebra.IsAlgebraic (M ⊔ M₀ :) X.Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) _ fun a => (le_sup_left : M ≤ _) a.2
  have cv : ∀ D : Set _, D.Finite → Cv (M ⊔ M₀) D := fun D f => ⟨IntermediateField.fg_sup G.1.1 G₀.1.1, (trdeg_eq_of_isAlgebraic_intermediateField _).symm.trans X.dim, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, al, f⟩
  obtain ⟨_, _, _, _, _, k', G'⟩ := exists_isProPCurveGroup_empty (cv ∅ Set.finite_empty)
  obtain ⟨Z', J', i'⟩ := exists_Cu_of_Gh hp G'
  have b1 := isCompleteCurveAbove_of_le G J i G' J' i' le_sup_left
  have b0 := isCompleteCurveAbove_of_le G₀ J₀ i₀ G' J' i' le_sup_right
  have gm := homomorphismSpace_gm_of_rc Z'.mp.rc
  rw [isCompleteCurveAbove] at b1 b0
  rw [J'] at b1 b0 gm
  obtain ⟨C, fC, hC⟩ := finite_places_over_values_and_infinity hp A.mp.rc.1 (b1.1.trans (re_le A.mp.rc A.mp.ft)) gm A.mp.rc.2.1
  obtain ⟨D, fD, hD⟩ := finite_places_over_values_and_infinity hp B.mp.rc.1 (b0.1.trans (re_le B.mp.rc B.mp.ft)) gm B.mp.rc.2.1
  obtain ⟨R, _, _, _, _, κ, K⟩ := exists_isProPCurveGroup (p := p) (cv _ (fC.union fD))
  obtain ⟨_, _, t, T, π, mp, j⟩ := existsUnramifiedContinuousMap_holds p X hp _ _ R κ K
  let Z : Cu X R := ⟨t, T, _, π, mp⟩
  have tz : Z.IsProPGroupOfCurve₂ := ⟨_, _, κ, K, rfl, j⟩
  have lf : ∀ {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] {B : Cu X P}, B.IsProPGroupOfCurve₂ → Z.J ≤ B.J →
      (∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap _ _) ∉ C ∪ D → V ∈ X.PP B.t B.Bᶜ) → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → (∀ g ∈ Z.J, l (B.π g) = 0) → l = 0) →
      ∃ φ : R →* P, Continuous φ ∧ (∀ s ∈ Z.J, φ (π s) = B.π s) ∧ HoldsNearIdentity₃ X fun s => ∀ μ, Z.IsCompatibleAutomorphismPair s μ → IsTrivialOnHoms p ⊤ μ → s ∈ B.HomTrivialGaloisSubgroup := fun {P} _ _ _ _ _ _ B tb le h ij => by
    obtain ⟨φ, c, e⟩ := exists_continuous_hom_lift_conj (A := B) (u5_pro tb) K (τ := 1) (fun s m => by simpa using le m) fun V v n s u a e _ => by
      simpa using B.mp.ur V (h V v n) s (le (mem_Fx_iff_forall_apply_eq.2 fun x m => (a x).trans (u.1.commutes ⟨x, m⟩))) e
    replace e : ∀ s ∈ Z.J, φ (π s) = B.π s := fun s m => let ⟨u, a, b⟩ := j s m; by simpa [b] using e s u a
    refine ⟨φ, c, e, nearOne_mono ((galoisActionAndLayers_holds p X hp P B tb).2.2.1 ⊤).1 fun s ⟨ν, w, _⟩ μ a v => Subgroup.subset_closure ⟨ν, w, w.1, fun l z u _ => ?_⟩⟩
    have := congrFun (ij _ (d1_lin (-1) z (zc_comp_mulAut_of_mapsTo z w.1 fun _ => id)) fun g m => by
      simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply]
      rw [← (w.2 g (le m)).2.2, ← e _ (a.2 g m).1, show π _ = _ from (a.2 g m).2.2, show l (φ _) = _ from v.2 (l ∘ φ)
        ⟨continuousOn_const, ((continuousOn_univ.1 z.2.1).comp c).continuousOn, rfl, fun _ _ _ _ => by simp [trivial_cocycle_map_mul z trivial trivial]⟩ _ trivial, Function.comp_apply, show φ _ = _ from e g m]
      simp) u
    exact (neg_add_eq_zero.1 (by simpa using this)).symm
  obtain ⟨ψ, c, e, n1⟩ := lf tg b1.1 (fun V v o => hC V v fun a => o (.inl a)) fun l z => (b1.2 l z).2
  obtain ⟨-, -, -, n0⟩ := lf t0 b0.1 (fun V v o => hD V v fun a => o (.inr a)) fun l z => (b0.2 l z).2
  obtain ⟨g', n', a', b', y', ⟨f', -⟩, -⟩ := exists_mc_of_normal_of_cusp (A := Z) (O := ⊤) hp K rfl j isOpen_univ (by
    obtain ⟨s, m, V, v, o, q⟩ := cusp hp mc (Fin.succ ⟨0, by omega⟩)
    obtain ⟨u, ua, ub⟩ := i s m
    obtain ⟨d, L, -, -, ly, -⟩ := lam hp r1 fr tg mc 1
    have := isGalois_of_isAlgClosed_of_charZero M
    obtain ⟨S, fS, hS⟩ := gm
    let U := fixingSubgroup (X.Ω ≃ₐ[M] X.Ω) S
    have : Finite (_ ⧸ U) := U.quotient_finite_of_isOpen (U.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((eventually_all_finite fS).2 fun y _ =>
      (stabilizer_isOpen_of_isIntegral (K := M) y).mem_nhds (Subgroup.one_mem _)) fun e he => (mem_fixingSubgroup_iff _).2 he))
    obtain ⟨N, n0, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U)) u.1
    have pw : ∀ N z, (s ^ N) z = (u ^ N).1 z := fun N => by
      induction N with
      | zero => exact fun _ => rfl
      | succ N h => exact fun z => by rw [pow_succ, pow_succ]; exact (h _).trans (congrArg _ (ua z))
    have mz := hS (s ^ N) (mem_Fx_iff_forall_apply_eq.2 fun y a => (pw N y).trans (a.elim ((mem_fixingSubgroup_iff _).1 w y) (by
      rintro ⟨c, rfl⟩; exact (u ^ N).1.commutes (algebraMap _ M c))))
    refine ⟨V, v, _, mz, (MulAction.stabilizer _ V).pow_mem o N, fun z => ?_⟩
    have : (L _).toAdd = (L _).toAdd := congrArg (fun u => (L u).toAdd) (e _ mz)
    rw [show π _ = 1 from z, (mem_J_and_proj_eq_of_agree J i (u ^ N) (pw N)).2, map_pow, ub, q, map_pow, toAdd_pow, ly] at this
    simp [n0.ne', (Fact.out : p.Prime).ne_zero] at this)
  obtain ⟨d, d1, d2, -⟩ := exists_dual_basis_homs fr
  have := card_le_of_linearIndependent_homs f' (fun i u => (d i).1 (ψ u)) (Fintype.linearIndependent_iff.2 fun s q h => by
    have := congrFun ((b1.2 _ (Zc_of_continuous_additive (Po_continuous (∑ i, s i • d i)) fun u v => by simp [d1 _ u v, mul_add, Finset.sum_add_distrib])).2 fun g m => by
      rw [← e g m]
      exact (congrArg (algebraMap (Qb p) ℂ_[p]) (by simpa using congrFun q (π g))).trans (map_zero _)) (x h)
    exact (algebraMap (Qb p) ℂ_[p]).injective (.trans (congrArg _ (by simp [d2])) (this.trans (map_zero _).symm))) (fun i => (Po_continuous _).comp c) fun i u v => by rw [map_mul, d1 i]
  generalize Fin.append (Fin.append a' b') (y' ∘ Fin.succ) = x' at f'
  generalize g' + g' + n' = N at x' f' this
  obtain ⟨N, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  exact ⟨{ Q := R, r := N, x := x', odd := hp, r1 := by omega, fr := f' }, Z, tz, fun bd => nearOne_mono (nearOne_and bd (nearOne_and n0 n1)) fun s h ν ⟨w, μ, u, v⟩ => h.1 ⟨h.2.1 μ u v, h.2.2 μ u v⟩ ν w⟩
end ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
theorem nonscalarForPuncturedCurve_holds : NonscalarForPuncturedCurve := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg ky g n a b y mc n2 n3 P _ _ _ _ _ _ B t0 bd
  obtain ⟨Y₀, Z, tz, h⟩ := MetabelianOpenCurves.top hp r1 fr tg mc n2 t0
  let Y : rfG p := { Q := Q, r := r, x := x, odd := hp, r1 := r1, fr := fr }
  obtain ⟨S, f, a2, b2⟩ := MetabelianOpenCurves.d2p (Y := Y) tg tz (h bd)
  have e : ∀ ψ, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ 0 → MetabelianOpenCurves.FormKernelSpan (Y := Y) ⊤ ψ x A = A.Fi ⊤ x ψ := fun ψ z => congrArg (Submodule.span _) (Set.ext fun w => ⟨fun ⟨c, u, v, o⟩ =>
    (congrArg (A.bz ψ) (funext fun q => (MetabelianOpenCurves.uqS (MetabelianOpenCurves.syT Y) _ _ _ _ (cocycle_extension_spec fr z w).1 u rfl).2 ((cocycle_extension_spec fr z w).2.trans v.symm) trivial)).trans o, fun o => ⟨_, (cocycle_extension_spec fr z w).1, (cocycle_extension_spec fr z w).2, o⟩⟩)
  refine MetabelianOpenCurves.cnt hp r1 fr tg mc n2 n3 (nearOne_mono (MetabelianOpenCurves.d4_p4 () () (MetabelianOpenCurves.syT Y) characteristic_top_subgroup (MetabelianOpenCurves.syT Y₀) characteristic_top_subgroup A tg Z tz ky (D := A.KillsWeightOneKernel)
    (fun ζ ψ l z d w e a m => by rw [e a trivial, d a m, m.2 l w w.1, mul_zero, NormedSpace.exp_zero, mul_one]) f a2 fun θ a b => b2 θ a fun l z => funext fun v => b l z v trivial) fun s o κ G ζ t d => ?_)
  rw [← e _ ζ.2.1, ← e _ (cocycle_comp_mulAut ζ.2.1 κ G.1 fun _ => .rfl)]
  exact o κ G ζ t d
end ProPGrothendieck.HyperbolicCurves
