import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B Filter
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open scoped Pointwise
open Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [hp' : Fact p.Prime] {X : ClosedCurveField p} {w : AbsoluteValue X.Ω ℝ} {t : X.Ω} {B : Set (Qb p)}
theorem z_set {S n} {ρ : X.Au → Matrix (Fin n) (Fin n) ℤ_[p]} (d0 : D0) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (fB : B.Finite) (tS : t ∈ S) (rp : X.IsFixingGroupRep S ρ) (ur : X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ)) (rm : LiesOverDiscRim X t w) {F : Set X.Ω} (fF : F.Finite) :
    ∃ (T : Set X.Ω) (B' : Set (Qb p)) (N : Subgroup X.Au) (D s W : _), S ⊆ T ∧ F ⊆ T ∧ T.Finite ∧ B'.Finite ∧ X.PP t B'ᶜ ⊆ X.PP t Bᶜ ∧ (∀ s, s ∈ N ↔ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ∧ ρ s = 1) ∧ IsSmoothWithCoordinate w D (adjoin (Qb p) T) s ∧ IsDiscParameter₂ w D (adjoin (Qb p) T) W s ∧
      (∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → V ∈ X.PP t B'ᶜ) ∧ (∀ V ∈ X.PP t B'ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ N) ∧ (∀ g ∈ X.PointwiseFixingSubgroup T, ∀ s ∈ N, g * s * g⁻¹ ∈ N) ∧
      ∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), s ∉ N → ∃ U : Subgroup X.Au, N ≤ U ∧ s ∉ U ∧ (∃ F : Set X.Ω, F.Finite ∧ X.PointwiseFixingSubgroup (F ∪ X.ConstantField₃) ≤ U) ∧ ∃ e, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), g ^ p ^ e ∈ U := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun m : ℕ => (p : ℝ) ^ (-m : ℤ)) atTop (𝓝 0) := by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)
  have sm : ∀ A : Matrix (Fin n) (Fin n) ℤ_[p], ∀ᶠ m : ℕ in atTop, (∀ i j, ‖(A - 1) i j‖ ≤ (p : ℝ) ^ (-m : ℤ)) → A = 1 := fun A => by
    by_cases o : A = 1
    · exact .of_forall fun _ _ => o
    obtain ⟨i, j, k⟩ : ∃ i j, (A - 1) i j ≠ 0 := by by_contra! k; exact o (sub_eq_zero.1 (Matrix.ext k))
    exact (lim.eventually_lt_const (norm_pos_iff.2 k)).mono fun m l h => (l.not_ge (h i j)).elim
  choose R R1 R2 using fun m : ℕ => rp.2.2.2 ((p : ℝ) ^ (-m : ℤ)) (by positivity)
  obtain ⟨T, sT, fT, st, -⟩ := exists_finite_superset_stable_Fx_singleton ev_holds₂ hp ht ((rp.1.union fF).union ((R1 1).union (R1 1)))
  simp only [Set.union_subset_iff, ge_iff_le] at sT
  have br := eventually_cofinite_stabilizer_fixes hp ht fT st
  have fB' := fB.union br
  obtain ⟨B', hB⟩ : ∃ B', B' = B ∪ {z | ∀ V ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup T}ᶜ := ⟨_, rfl⟩
  rw [← hB] at fB'
  have PB : X.PP t B'ᶜ ⊆ X.PP t Bᶜ := PP_mono (Set.compl_subset_compl.2 (hB ▸ Set.subset_union_left))
  obtain ⟨J, hJ⟩ : ∃ J, J = X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := ⟨_, rfl⟩
  have j1 : J ≤ X.PointwiseFixingSubgroup T := hJ ▸ Fx_le_Fx_of_subset Set.subset_union_left
  have j2 : J ≤ X.PointwiseFixingSubgroup S := j1.trans (Fx_le_Fx_of_subset sT.1.1)
  have le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := hJ ▸ Fx_le_Fx_of_subset (Set.insert_subset (.inl (sT.1.1 tS)) Set.subset_union_right)
  have un : ∀ V ∈ X.PP t B'ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J ∧ ρ s = 1 := fun V v s m e => ⟨by
    rw [hJ, Fx_union_eq_inf]
    exact ⟨not_not.1 (fun o => v.2.2 (hB ▸ .inr o)) V ⟨v.1, v.2.1, rfl⟩ s m e, Fx_le_Fx_of_subset (Set.subset_insert _ _) m⟩, (ur V (PB v) s m e).2⟩
  let r : J →* Matrix (Fin n) (Fin n) ℤ_[p] := ⟨⟨fun s => ρ s, rp.2.1⟩, fun a b => rp.2.2.1 _ (j2 a.2) _ (j2 b.2)⟩
  let π := fun m => (PadicInt.toZModPow (p := p) m).mapMatrix.toMonoidHom.comp r
  have mk : ∀ {H : Type} [Monoid H] (f : J →* H) s, s ∈ f.ker.map J.subtype ↔ ∃ h : s ∈ J, f ⟨s, h⟩ = 1 := fun f s => ⟨fun ⟨a, b, e⟩ => e ▸ ⟨a.2, b⟩, fun ⟨a, b⟩ => ⟨⟨s, a⟩, b, rfl⟩⟩
  have mN : ∀ s, s ∈ r.ker.map J.subtype ↔ s ∈ J ∧ ρ s = 1 := fun s => (mk r s).trans ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
  have mK : ∀ m s, s ∈ (π m).ker.map J.subtype ↔ s ∈ J ∧ ∀ i j, ‖(ρ s - 1) i j‖ ≤ (p : ℝ) ^ (-m : ℤ) := fun m s => (mk _ s).trans (exists_prop.symm.trans (exists_congr fun h => by
    simp only [Matrix.sub_apply, ← toZModPow_eq_iff_norm_sub_le]
    rw [← map_one (PadicInt.toZModPow (p := p) m).mapMatrix]
    exact Matrix.ext_iff)).symm
  have gK : ∀ m, PadicSimpsonCocycles.AutomorphismCondition X (· ∈ (π m).ker.map J.subtype) := fun m => ⟨T ∪ R m, fT.union (R1 m), fun s h => (mK m s).2 ⟨hJ ▸ Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) h,
    R2 m s (Fx_le_Fx_of_subset (Set.subset_union_right.trans Set.subset_union_left) h)⟩⟩
  have NK : ∀ m, r.ker.map J.subtype ≤ (π m).ker.map J.subtype := fun m s h => (mK m s).2 ⟨((mN s).1 h).1, fun i j => by rw [((mN s).1 h).2, sub_self, Matrix.zero_apply, norm_zero]; positivity⟩
  obtain ⟨D, s, W₀, sm₀, d₀, hF⟩ := d0 p X hp t w T (F ∪ insert t ((t - X.c ·) '' B')) _ rm fT (sT.1.1 tS) rfl (fF.union ((fB'.image _).insert t)) (by
    have k := IntermediateField.subset_adjoin (Qb p) T
    rintro _ (h | rfl | ⟨b, -, rfl⟩)
    exacts [k (sT.1.2 h), k (sT.1.1 tS), sub_mem (k (sT.1.1 tS)) (IntermediateField.algebraMap_mem _ b)]) fun g m => st g (mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 m).1)
  have sP₀ : ∀ U, CurveTowers.T.L.PlaceLiesInLocalDisc p W₀ U → U ∈ X.PP t B'ᶜ := fun U u => by
    have v := Pl_Qb_iff_Pl_padic.1 u.1
    have m := (hF t (.inr (.inl rfl)) U u).1
    refine ⟨v, m, fun o => ?_⟩
    have := (hF _ (.inr (.inr ⟨_, o, rfl⟩)) U u).2
    rw [place_ev_sub v m (c_mem_valuationSubring v _), placeValue_const v, sub_self, norm_zero, eq_comm, map_eq_zero, sub_eq_zero] at this
    exact ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, this.symm⟩)
  exact ⟨T, B', r.ker.map J.subtype, D, s, W₀, sT.1.1, sT.1.2, fT, fB', PB, fun s => (mN s).trans (by rw [hJ]), sm₀, d₀, sP₀, fun V v s m e => (mN s).2 (un V v s m e), (fun g m s o => by
      obtain ⟨o, k⟩ := (mN s).1 o
      have g1 := Fx_le_Fx_of_subset sT.1.1 m
      refine (mN _).2 ⟨?_, by rw [rp.2.2.1 _ (mul_mem g1 (j2 o)) _ (inv_mem g1), rp.2.2.1 _ g1 _ (j2 o), k, mul_one, ← rp.2.2.1 _ g1 _ (inv_mem g1), mul_inv_cancel, rp.2.1]⟩
      rw [hJ, Fx_union_eq_inf] at o ⊢
      exact Subgroup.mem_inf.2 ⟨(X.PointwiseFixingSubgroup T).mul_mem ((X.PointwiseFixingSubgroup T).mul_mem m o.1) ((X.PointwiseFixingSubgroup T).inv_mem m), Fx_Cs_normal.conj_mem _ o.2 g⟩), (fun s m o => by
      obtain ⟨k, l⟩ := (sm (ρ s)).exists
      refine ⟨_, NK k, fun i => o ((mN s).2 ⟨hJ ▸ m, l ((mK k s).1 i).2⟩), gK k, k, fun g m => ?_⟩
      rw [← hJ] at m
      choose A hA using fun i j => (PadicInt.norm_lt_one_iff_dvd _).1 ((R2 1 g (Fx_le_Fx_of_subset sT.2.2 (j1 m)) i j).trans_lt (zpow_lt_one_of_neg₀ p1 (by simp)))
      obtain ⟨A', q⟩ := exists_one_add_smul_pow_prime_pow_eq (A := .of A) k
      rw [show 1 + (p : ℤ_[p]) • Matrix.of A = r ⟨g, m⟩ from (sub_eq_iff_eq_add'.1 (Matrix.ext hA)).symm, ← map_pow] at q
      refine (mK k _).2 ⟨pow_mem m _, fun i j => ?_⟩
      rw [show ρ (g ^ p ^ k) = _ from q, add_sub_cancel_left, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact (pow_dvd_pow _ k.le_succ).mul_right _)⟩
section
variable {D : Derivation (Qb p) X.Ω X.Ω} {L : IntermediateField (Qb p) X.Ω} {W : ResidueDisc₂ X.Ω} {s : X.Ω} (vc : ∀ a, w (X.c a) = ‖a‖) (dk : IsDiscParameter₂ w D L W s) (d : D s ≠ 0)
include vc dk d
theorem eventually_mem_and_norm_ev_lt {f} (m : f ∈ L) (l : w f < 1) : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ‖X.ev V s‖ = r → f ∈ V ∧ ‖X.ev V f‖ < r := by
  obtain ⟨b, b1, b2, b3⟩ := z_fr vc dk m l.le
  obtain ⟨ms, φ, φs, k, -⟩ := dk.2.2.2.2.2
  have pw : ∀ (n : ℕ) (x : ℝ), x < 1 → ∀ᶠ r in 𝓝 (1 : ℝ), x < r ^ n := fun n x o => ((continuous_pow n).tendsto' 1 1 (one_pow n)).eventually_const_lt o
  have P : ∀ n, ∀ b : W.A, ‖PowerSeries.coeff n (φ b)‖ = 1 → ∀ᶠ r in 𝓝 (1 : ℝ), ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ‖X.ev V s‖ = r → r ^ n ≤ ‖X.ev V b‖ := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro b o
    obtain ⟨β, a, a1, e⟩ := layerCount_sp dk (fun o => d (by rw [o, map_zero])) b.2
    have q := (k (b - ⟨s, ms⟩ * ⟨a, a1⟩)).1 β (sub_eq_of_eq_add e)
    rw [map_sub, map_mul, φs, sub_eq_iff_eq_add] at q
    have ev : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → X.ev V b = β + X.ev V s * X.ev V a ∧ ‖X.ev V s‖ < 1 := fun V v => ⟨by
      have u := Pl_Qb_iff_Pl_padic.1 v.1
      rw [e, ← c_eq_algebraMap₂, place_ev_add u (c_mem_valuationSubring u _) (mul_mem (u1_sz v ms).1 (u1_sz v a1).1), placeValue_const u, place_ev_mul u (u1_sz v ms).1 (u1_sz v a1).1], (u1_sz v ms).2 dk.2.1.2.1⟩
    rcases le_or_gt 1 ‖β‖ with u | u
    · refine .of_forall fun r V v e => ?_
      have := (norm_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (ev V v).2 (u1_l1 vc dk v a1))
      rw [(ev V v).1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (this.trans_le u).ne', ← e]
      exact le_max_of_le_left ((pow_le_one₀ (norm_nonneg _) (ev V v).2.le).trans u)
    · cases n with
      | zero => exact absurd o (by simpa [q] using u.ne)
      | succ n =>
        filter_upwards [ih n n.lt_succ_self ⟨a, a1⟩ (by simpa [q, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] using o), pw (n + 1) _ u] with r i j V v e
        have : r ^ (n + 1) ≤ ‖X.ev V s * X.ev V a‖ := by rw [norm_mul, e, pow_succ']; exact mul_le_mul_of_nonneg_left (i V v e) (e ▸ norm_nonneg _)
        rw [(ev V v).1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (j.trans_le this).ne]
        exact le_max_of_le_right this
  obtain ⟨n, e⟩ := (k ⟨b, b1⟩).2.1.1
  filter_upwards [P n _ (e.trans b2), pw (n + 1) _ l, lt_mem_nhds one_pos] with r i j r0 V v e
  have o := (pow_pos r0 n).trans_le (i V v e)
  obtain ⟨x, y⟩ := div_mem_and_ev_div (Pl_Qb_iff_Pl_padic.1 v.1) (u1_sz v b3).1 (u1_sz v b1).1 (norm_pos_iff.1 o)
  rw [mul_div_cancel_right₀ _ (w.ne_zero_iff.1 (b2 ▸ one_ne_zero))] at x y
  refine ⟨x, ?_⟩
  have := u1_le vc dk v ((dk.2.2.1 _).1 b3).1 ((dk.2.2.1 _).1 b3).2.2
  rw [map_mul, b2, mul_one] at this
  rw [y, norm_div, div_lt_iff₀ o]
  exact (this.trans_lt j).trans_le (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (i V v e) r0.le)
theorem exists_eventually_norm_eval_pow_eq (p2 : p ≠ 2) (na : IsNonarchimedean w) (hs : IsSmoothWithCoordinate w D L s) {ζ η G y z σ} (h : IsRadicialStep w D L ζ η G y z σ) : ∃ b ∈ L⟮y⟯, ∀ᶠ r in 𝓝 (1 : ℝ), ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ‖X.ev V s‖ = r → b ∈ V ∧ ‖X.ev V b‖ ^ p = r := by
  have pp := hp'.out
  obtain ⟨a1, -, a3, a4⟩ := st_of s0_holds p X.Ω w D _ p2 na vc ζ η G y z σ _ _ h rfl rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, -⟩ := h
  have η0 := (norm_nonneg _).trans_lt z2
  have vp : w p < ‖η‖ ^ (p - 1) := (abv_primitiveRoot_eq_one_and_abv_prime_le na (z1.map_of_injective X.c.injective)).2.trans_lt (by
    rw [← map_one X.c, ← map_sub, vc]; exact pow_lt_pow_left₀ z2 (norm_nonneg _) (Nat.sub_ne_zero_of_lt pp.one_lt))
  have sL : s ∈ L⟮y⟯ := L⟮y⟯.algebraMap_mem ⟨s, hs.1.1⟩
  obtain ⟨b, b1, b2⟩ : ∃ b ∈ L⟮y⟯, w (s - b ^ p) < 1 := by
    by_contra! n
    have := (((s0_holds p X.Ω w D _ p2 na vc z a1).2 s sL).2.1 hs.1.2.1).1 ⟨sL, hs.1.2.1, n⟩
    rw [← (((s0_holds p X.Ω w D _ p2 na vc s hs).2 G z4.1.1).2.1 z4.1.2.1).1 z4.1, a3] at this
    exact (mul_lt_of_lt_one_left (w.pos a1.2.2.2.1) ((div_lt_one (pow_pos η0 _)).2 vp)).ne this
  choose m m1 m2 using fun j : Fin p => (a4 ((s - b ^ p) * z ^ j.1) (mul_mem (sub_mem sL (pow_mem b1 p)) (pow_mem a1.1.1 _))).1
  refine ⟨b, b1, ?_⟩
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun i => eventually_mem_and_norm_ev_lt vc dk d (m j i).2 ((m2 j i).trans_lt (by
      rw [map_mul, map_pow]; exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) b2 (pow_le_one₀ (w.nonneg _) a1.1.2.1))),
    eventually_mem_and_norm_ev_lt vc dk d (mul_mem (L.algebraMap_mem (ζ - 1)) z4.1.1) (by rw [map_mul, ← c_eq_algebraMap₂, vc]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (z2.trans_le z3) z4.1.2.1)] with r i j V v e
  have u := Pl_Qb_iff_Pl_padic.1 v.1
  have rt : ∀ {x}, x ^ p ∈ V → x ∈ V := fun {x} o => by rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff pp.ne_zero, V.valuation_le_one_iff] at o
  have sm : ∀ (c : Qb p) {x}, x ∈ V → c • x ∈ V := fun c x o => Algebra.smul_def c x ▸ mul_mem (c_mem_valuationSubring u c) o
  have GV : G ∈ V := by simpa only [← Algebra.smul_def, inv_smul_smul₀ (norm_pos_iff.1 (norm_sub_one_pos_and_lt_one z1).1)] using sm (ζ - 1)⁻¹ (j V v e).1
  have zV : z ∈ V := by
    have := sm η⁻¹ (sub_mem (rt (z5 ▸ add_mem (one_mem V) (sm _ GV))) (one_mem V))
    rwa [← sub_eq_iff_eq_add'.2 z6 |>.symm, inv_smul_smul₀ (norm_pos_iff.1 η0)] at this
  have tV : ∀ j k, (m j k).1 * z ^ k.1 ∈ V := fun j k => mul_mem (i j k V v e).1 (pow_mem zV _)
  have : Nonempty (Fin p) := ⟨⟨0, pp.pos⟩⟩
  have eV : s - b ^ p ∈ V := by
    have := sum_mem fun k (_ : k ∈ Finset.univ) => tV ⟨0, pp.pos⟩ k
    rwa [← m1, pow_zero, mul_one] at this
  have sV := (u1_sz v dk.2.2.2.2.2.1).1
  have bV := rt (sub_sub_cancel s (b ^ p) ▸ sub_mem sV eV)
  obtain ⟨k, hk⟩ := Finite.exists_max fun k : Fin p => ‖X.ev V z ^ k.1‖
  have k0 : 0 < ‖X.ev V z ^ k.1‖ := one_pos.trans_le (by simpa using hk ⟨0, pp.pos⟩)
  have q := congrArg (fun x => ‖X.ev V x‖) (m1 k)
  simp only [place_ev_mul u eV (pow_mem zV _), place_ev_sum u _ _ fun j _ => tV k j, place_ev_mul u (i _ _ V v e).1 (pow_mem zV _), place_ev_pow u zV, norm_mul] at q
  obtain ⟨l, -, hl⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ fun j : Fin p => X.ev V (m k j) * X.ev V z ^ j.1
  have := lt_of_mul_lt_mul_right ((q.trans_le hl).trans_lt (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hk l) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (i k l V v e).2 k0))) k0.le
  rw [place_ev_sub u sV (pow_mem bV _), place_ev_pow u bV, ← e, ← norm_neg] at this
  exact ⟨bV, by rw [← norm_pow, ← e, ← max_eq_left this.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne']; congr 1; ring⟩
end
theorem exists_finset_fixing_mem_openSubgroup (U : OpenSubgroup (padicAbsGaloisGroup p)) : ∃ A : Finset (Qb p), ∀ σ : padicAbsGaloisGroup p, (∀ a ∈ A, σ a = a) → σ ∈ U := by
  obtain ⟨E, d, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (U.isOpen.mem_nhds (one_mem U))
  obtain ⟨A, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
  exact ⟨A, fun σ k => h ((mem_fixingSubgroup_adjoin_iff _ _).2 k)⟩
theorem z_dp (p2 : p ≠ 2) (U : OpenSubgroup (padicAbsGaloisGroup p)) {R : ℝ → Prop} (h : ∀ᶠ r in 𝓝 1, R r) : ∃ c : Qb p, ‖c‖ < 1 ∧ R ‖c‖ ∧ ∀ b : Qb p, ‖b‖ ^ p = ‖c‖ →
    ∃ σ ∈ U, σ c = c ∧ σ b ≠ b ∧ ∀ a : Qb p, ‖a‖ ≤ 1 → ‖σ a - a‖ < 1 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp'.out.one_lt
  obtain ⟨A, k⟩ := exists_finset_fixing_mem_openSubgroup U
  have := finiteDimensional_adjoin (K := ℚ_[p]) (S := (A : Set (Qb p))) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨K₁, le, e, H⟩ := CurveTowers.C.exists_localFieldPairCondition p2 (adjoin ℚ_[p] (A : Set (Qb p)))
  have : Tendsto (fun n : ℕ => (p : ℝ) ^ (-(1 / ((e * p ^ n : ℕ) : ℝ)))) atTop (𝓝 1) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).mul_const (e : ℝ)⁻¹).neg
    simpa using tendsto_const_nhds.rpow this (.inl (one_pos.trans p1).ne')
  obtain ⟨n, hn⟩ := (this.eventually h).exists
  obtain ⟨K, c, l, ⟨-, E0, te, cK, vc, ds⟩, -⟩ := H n
  have E1 : (0 : ℝ) < (e * p ^ n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero E0)
  replace vc : ‖c‖ = _ := vc
  refine ⟨c, vc ▸ Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (one_div_pos.2 E1)), vc ▸ hn, fun b o => ?_⟩
  obtain ⟨σ, s1, s2⟩ : ∃ σ ∈ K.fixingSubgroup, σ b ≠ b := by
    by_contra! q
    obtain ⟨m, u⟩ := ds b ((InfiniteGalois.fixedField_fixingSubgroup K).le ((mem_fixedField_iff _ _).2 q)) (by
      rintro rfl; rw [norm_zero, zero_pow hp'.out.ne_zero, vc] at o; exact (Real.rpow_pos_of_pos (one_pos.trans p1) _).ne o)
    rw [show ‖b‖ = _ from u, vc, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_right_inj (one_pos.trans p1) p1.ne'] at o
    have : (p : ℤ) * m = 1 := by field_simp at o; exact_mod_cast (by linarith : (p : ℝ) * m = 1)
    exact hp'.out.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨m, this.symm⟩)
  refine ⟨σ, k σ fun a m => s1 ⟨a, l (le (subset_adjoin _ _ m))⟩, s1 ⟨c, cK⟩, s2, fun a l => ?_⟩
  obtain ⟨x, t, -, -, k⟩ := CurveTowers.C.exists_teichmuller_norm_sub_pow_lt_one l 0
  rw [pow_zero, pow_one] at k
  rw [show σ a - a = σ (a - x) + -(a - x) by rw [map_sub, show σ x = x from s1 ⟨x, te x t⟩]; ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rwa [norm_padicAbsGaloisGroup_apply, norm_neg, max_self])
omit hp' in
theorem u2_of (d0 : D0) (sp : InertiaActsAlikeAtAllPoints) : U2 := by
  intro p hp X p2 t B S n ρ tr fB tS rp ur z0 w rm V v
  obtain ⟨T₀, -, f0, -, sp⟩ := sp p X p2 t B S n ρ tr fB tS rp ur z0 V v
  obtain ⟨T, B', N, D, s, W, ST, TT, fT, fB', PB, mN, sm, dk, sP, un, nm, pp⟩ := z_set d0 p2 tr fB tS rp ur rm f0
  have le : N ≤ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := fun g m => ((mN g).1 m).1
  let L := (fixedField N).toSubfield.toIntermediateField (K := Qb p) fun a => (mem_fixedField_iff _ _).2 fun g m => mem_Fx_iff_forall_apply_eq.1 (le m) _ (.inr ⟨a, rfl⟩)
  have mL : ∀ a, a ∈ L ↔ ∀ g ∈ N, g a = a := fun a => mem_fixedField_iff _ _
  have d := sm.2.2.2.1
  have vc := rm.2.1
  have ev := fun V (v : V ∈ X.PP t Bᶜ) S f => ((ev_holds₂ p X p2).1 V v.1).2.2.2 S f
  have l1 : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ≤ X.PointwiseFixingSubgroup T := Fx_le_Fx_of_subset Set.subset_union_left
  have l2 : ∀ {g}, g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → X.res g = 1 := fun m => res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset Set.subset_union_right m)
  have mu : ∀ {g h}, g ∈ X.PointwiseFixingSubgroup T → h ∈ X.PointwiseFixingSubgroup T → ρ (g * h) = ρ g * ρ h := fun a b => rp.2.2.1 _ (Fx_le_Fx_of_subset ST a) _ (Fx_le_Fx_of_subset ST b)
  have pt : ∀ {L W}, IsDiscParameter₂ w D L W s → ∀ c : Qb p, ‖c‖ < 1 → ∃ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ V.valuation (s - X.c c) < 1 := fun ⟨_, _, _, _, _, _, _, _, _, h, _⟩ => h
  have i : AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ N := by
    obtain ⟨M, W', m0, m1, hs, dk', l, m4, e | ⟨ζ, η, G, y, z, σ, h, yL, -⟩⟩ := z_max tr (ST tS) mL pp le p2 rm.1 vc un sm dk sP
    · exact fun g m => z_cl tr (ST tS) mL pp le (e ▸ m4 m)
    obtain ⟨b, b1, b2⟩ := exists_eventually_norm_eval_pow_eq vc dk' d p2 rm.1 hs h
    have bL : b ∈ L := (adjoin_simple_le_iff (K := extendScalars m1)).2 yL b1
    obtain ⟨V₀, v₀, e₀⟩ := pt dk 0 (by simp)
    rw [map_zero, sub_zero] at e₀
    obtain ⟨U, hU⟩ := ev V v _ f0
    obtain ⟨U', hU'⟩ := ev V₀ (PB (sP _ v₀)) _ ((fT.insert b).insert s)
    obtain ⟨c, c1, c2, c3⟩ := z_dp p2 (U ⊓ U') b2
    obtain ⟨R, r, e⟩ := pt dk' c c1
    have u := Pl_Qb_iff_Pl_padic.1 r.1
    obtain ⟨bR, c2⟩ := c2 R r (by rw [ev_eq_of_valuation_sub_c_lt_one u e])
    obtain ⟨τ, ⟨t1, t2⟩, t3, t4, t5⟩ := c3 _ c2
    obtain ⟨s', s1, s2, s3⟩ := hU τ t1
    obtain ⟨m, k1, k2, rfl⟩ := hU' τ t2
    have mT := Fx_le_Fx_of_subset ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) k1
    have st : ∀ g ∈ X.PointwiseFixingSubgroup T, ∀ a ∈ adjoin (Qb p) T, g a ∈ adjoin (Qb p) T := fun g o a x => by
      induction x using adjoin_induction with
      | mem x k => exact (mem_Fx_iff_forall_apply_eq.1 o x k).symm ▸ subset_adjoin _ _ k
      | algebraMap x => exact c_res_eq_apply_c g x ▸ IntermediateField.algebraMap_mem _ _
      | add x y _ _ a b => exact map_add g x y ▸ add_mem a b
      | inv x _ a => exact map_inv₀ g x ▸ inv_mem a
      | mul x y _ _ a b => exact map_mul g x y ▸ mul_mem a b
    have r0 := u1_dn vc dk' r d dk l
    obtain ⟨q, q'⟩ := z_rc rm.1 vc dk d c1
    have a1 : ∀ a ∈ W.A, a ∈ m • R := fun a o => mem_smul_valuationSubring_iff_inv_apply_mem.2 (u1_sz r0 (z_tr dk d v₀ e₀ (mem_Fx_iff_forall_apply_eq.1 (inv_mem k1) s (.inl rfl)) (inv_smul_eq_iff.2 k2.symm)
      (fun a => ⟨fun o => automorphism_apply_inv_apply m a ▸ st m mT _ o, st _ (inv_mem mT) a⟩) o).1).1
    have a2 : (m • R).valuation (s - X.c c) < 1 := by rwa [← valuation_smul_apply_lt_one_iff (s := m), map_sub, mem_Fx_iff_forall_apply_eq.1 k1 s (.inl rfl), ← c_res_eq_apply_c, t3] at e
    have a3 := Pl_Qb_iff_Pl_padic.2 (Pl_smul_valuationSubring u m)
    have := z_gal tr (subset_adjoin (Qb p) T (ST tS))
    obtain ⟨γ, γ1, γ2⟩ := exists_smul_eq_of_agree_on_subfield (L := adjoin (Qb p) T) (V := m • R) (V' := R) fun a o => ⟨mem_valuationSubring_of_valuation_lt_one q q' a3 r.1 a2 e a1 (fun _ o => (u1_sz r0 o).1) o, mem_valuationSubring_of_valuation_lt_one q q' r.1 a3 e a2 (fun _ o => (u1_sz r0 o).1) a1 o⟩
    rw [Fx_adjoin_Qb_eq_Fx_union_Cs] at γ1
    have rs : X.res (γ * m) = X.res m := by rw [map_mul, l2 γ1, one_mul]
    have sp := (sp s' s1 s2 (s3 ▸ t5)).2.2
    have := (sp R (PB (sP R r0)) _ (Fx_le_Fx_of_subset TT (mul_mem (l1 γ1) mT)) ((mul_smul _ _ _).trans γ2) (rs.trans s3.symm)).trans (sp V₀ (PB (sP _ v₀)) m (Fx_le_Fx_of_subset TT mT) k2 s3.symm).symm
    have γN := (mN γ).2 ⟨γ1, by rw [← mul_inv_cancel_right γ m, mu (mul_mem (l1 γ1) mT) (inv_mem mT), this, ← mu mT (inv_mem mT), mul_inv_cancel, rp.2.1]⟩
    refine (t4 ?_).elim
    rw [← rs, ← ev_smul_apply_eq_res_ev u _ bR, mul_smul, γ2, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 k1 b (.inr (.inl rfl)), (mL b).1 bL γ γN]
  obtain ⟨W', dk', l, k⟩ := auxiliary_statement_holds₆ p X p2 t B' w T N fB' rm fT (ST tS) le nm pp un i D s W L sm dk sP mL
  obtain ⟨V₀, v₀, -⟩ := pt dk' 0 (by simp)
  obtain ⟨F, fF, k⟩ := k V₀ v₀
  have v₁ := PB (sP _ (u1_dn vc dk' v₀ d dk l))
  obtain ⟨U, hU⟩ := ev V₀ v₁ _ (fT.union fF)
  obtain ⟨A, hA⟩ := exists_finset_fixing_mem_openSubgroup U
  refine ⟨T ∪ X.c '' A, fT.union (A.finite_toSet.image _), fun x ⟨x1, x2⟩ s' s1 s2 s3 => ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := hU _ (hA (X.res x) fun a m => X.c.injective ((c_res_eq_apply_c x a).trans (mem_Fx_iff_forall_apply_eq.1 x2 _ (.inr ⟨a, m, rfl⟩))))
  have xi : ∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res x c - c‖ < 1 := fun c l => by simpa only [← c_res_eq_apply_c, ← map_sub, vc] using x1 (X.c c) ((vc c).trans_le l)
  obtain ⟨h, h1, h2⟩ := k g (Fx_le_Fx_of_subset Set.subset_union_right g1) g2 (g3 ▸ xi)
  have gT := Fx_le_Fx_of_subset Set.subset_union_left g1
  have hT := mul_mem (l1 (le h1)) gT
  have xT := mul_mem (Fx_le_Fx_of_subset Set.subset_union_left x2) (inv_mem hT)
  have := ((mN _).1 (i ⟨(rimInertiaSubgroup rm).mul_mem x1 ((rimInertiaSubgroup rm).inv_mem h2), (Fx_union_eq_inf _ _).ge ⟨xT, res_eq_one_iff_fixes_Cs.1 (by rw [map_mul, map_inv, map_mul, l2 (le h1), one_mul, g3, mul_inv_cancel])⟩⟩)).2
  rw [← inv_mul_cancel_right x (h * g), mu xT hT, this, one_mul, mu (l1 (le h1)) gT, ((mN h).1 h1).2, one_mul]
  exact (sp s' (Fx_le_Fx_of_subset (TT.trans Set.subset_union_left) s1) s2 (s3 ▸ xi)).2.2 V₀ v₁ g (Fx_le_Fx_of_subset TT gT) g2 (g3.trans s3.symm)
end ProPGrothendieck.SO.G
