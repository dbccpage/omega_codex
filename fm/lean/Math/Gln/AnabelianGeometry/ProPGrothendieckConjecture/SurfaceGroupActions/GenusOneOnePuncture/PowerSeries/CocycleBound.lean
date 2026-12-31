import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.Divisibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DerivationBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck.SecondMomentDistributions PowerSeries Filter Multiplicative
variable {p : ℕ} [Fact p.Prime]
theorem exists_evaluation_bounded_powerSeries : ∃ (A : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧) (ev : ℂ_[p] → A →ₐ[ℂ_[p]] ℂ_[p]), (∀ (f : ℂ_[p]⟦X⟧) (M : ℝ), (∀ n, ‖coeff n f‖ ≤ M) → f ∈ A) ∧
    (∀ w, ‖w‖ < 1 → ∀ u : A, HasSum (fun n => coeff n u.1 * w ^ n) (ev w u)) ∧ ∀ u : A, (∀ w, ‖w‖ < 1 → ev w u = 0) → u = 0 := by
  obtain ⟨A, ev, mA, hA⟩ := B.ek.1 p Unit
  refine ⟨A, fun w => ev fun _ => w, fun f M h => (mA _).2 (gw_of_norm_coeff_le_quadratic (c := M) fun n => (h n).trans (le_add_of_nonneg_left (mul_nonneg ((norm_nonneg _).trans (h 0)) (by positivity)))), fun w s u => ?_, fun u h => ?_⟩
  · convert (Finsupp.uniqueEquiv ()).symm.hasSum_iff.2 ((hA (fun _ => w) fun _ => s).1 u).1 using 2 with n
    simp [coeff, MvPowerSeries.coeff_apply]
  · by_contra n
    obtain ⟨s, a, b⟩ := ((hA 0 (by simp)).1 u).2.2 n 1 one_pos
    exact b (h _ (a ()).2)
theorem exists_eq_X_sub_C_mul_of_bounded_root {g : ℂ_[p]⟦X⟧} {M : ℝ} (h : ∀ n, ‖coeff n g‖ ≤ M) {z : ℂ_[p]} (s : ‖z‖ < 1) (r : HasSum (fun n => coeff n g * z ^ n) 0) : ∃ f : ℂ_[p]⟦X⟧, (∀ n, ‖coeff n f‖ ≤ M) ∧ g = (X - C z) * f := by
  have b (n j) : ‖coeff (n + j) g * z ^ j‖ ≤ M * ‖z‖ ^ j := by rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (h _) (by positivity)
  have m0 := (norm_nonneg _).trans (h 0)
  have e (n) : ∑' j, coeff (n + j) g * z ^ j = coeff n g + z * ∑' j, coeff (n + 1 + j) g * z ^ j := by
    rw [(Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) s).mul_left M) (b n)).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, mul_one, add_zero, pow_succ', mul_left_comm z, add_assoc, add_comm 1]
  refine ⟨mk fun n => ∑' j, coeff (n + 1 + j) g * z ^ j, fun n => ?_, ext fun n => ?_⟩
  · rw [coeff_mk]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg m0 fun j => (b _ j).trans (mul_le_of_le_one_right m0 (pow_le_one₀ (norm_nonneg _) s.le))
  · rw [sub_mul, map_sub, coeff_C_mul, coeff_mk]
    cases n with
    | zero => have := e 0; simp only [zero_add, r.tsum_eq] at this; simp only [coeff_zero_X_mul, zero_add]; linear_combination -this
    | succ n => rw [coeff_succ_X_mul, coeff_mk, e]; ring
theorem bounded_powerSeries_eq_zero_of_roots_of_unity {g : ℂ_[p]⟦X⟧} {M : ℝ} (h : ∀ n, ‖coeff n g‖ ≤ M) (r : ∀ (z : ℂ_[p]) (m : ℕ), z ^ p ^ m = 1 → HasSum (fun n => coeff n g * (z - 1) ^ n) 0) : g = 0 := by
  classical
  obtain ⟨A, ev, a1, a2, a3⟩ := exists_evaluation_bounded_powerSeries (p := p)
  have hp := (Fact.out : p.Prime)
  have bX (n) : ‖coeff n (X : ℂ_[p]⟦X⟧)‖ ≤ 1 := by rw [coeff_X]; split_ifs <;> simp
  have eX (w) (s : ‖w‖ < 1) : ev w ⟨X, a1 _ _ bX⟩ = w := (a2 w s _).unique (by simpa using hasSum_single (f := fun n : ℕ => coeff n (X : ℂ_[p]⟦X⟧) * w ^ n) 1 fun n h => by simp [coeff_X, h])
  have key (S : Finset ℂ_[p]) : ∀ (f) (b : ∀ n, ‖coeff n f‖ ≤ M), (∀ z ∈ S, ‖z - 1‖ < 1 ∧ ev (z - 1) ⟨f, a1 _ _ b⟩ = 0) → ∀ w, ‖w‖ < 1 → ‖ev w ⟨f, a1 _ _ b⟩‖ ≤ ‖∏ z ∈ S, (w + 1 - z)‖ * M := by
    induction S using Finset.induction_on with
    | empty =>
      intro f b _ w s
      rw [← (a2 w s _).tsum_eq, Finset.prod_empty, norm_one, one_mul]
      exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (b 0)) fun j => by
        rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) s.le)).trans (b j)
    | insert y S n ih =>
      intro f b k w s
      obtain ⟨k1, k2⟩ := k y (by simp)
      obtain ⟨f', b', e⟩ := exists_eq_X_sub_C_mul_of_bounded_root b k1 (k2 ▸ a2 _ k1 ⟨f, a1 _ _ b⟩)
      have q (w) (s : ‖w‖ < 1) : ev w ⟨f, a1 _ _ b⟩ = (w + 1 - y) * ev w ⟨f', a1 _ _ b'⟩ := by
        rw [show (⟨f, a1 _ _ b⟩ : A) = (⟨X, a1 _ _ bX⟩ - algebraMap _ _ (y - 1)) * ⟨f', a1 _ _ b'⟩ from Subtype.ext e, map_mul, map_sub, eX w s, AlgHom.commutes]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
      rw [q w s, Finset.prod_insert n, norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (ih f' b' (fun z m => ?_) w s) (norm_nonneg _)
      obtain ⟨c, d⟩ := k z (by simp [m])
      rw [q _ c, sub_add_cancel, mul_eq_zero, sub_eq_zero] at d
      exact ⟨c, d.resolve_left fun u => n (u ▸ m)⟩
  refine congrArg Subtype.val (a3 ⟨g, a1 _ _ h⟩ fun w s => norm_le_zero_iff.1 ?_)
  have : CharZero ℂ_[p] := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have δ1 : max ‖w‖ ‖(p : ℂ_[p])‖ < 1 := max_lt s SurfaceGroupOuterActions.A.r1_p
  have sm (m : ℕ) : ‖(w + 1) ^ p ^ m - 1‖ ≤ ‖w‖ * max ‖w‖ ‖(p : ℂ_[p])‖ ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have le : ‖(w + 1) ^ p ^ m - 1‖ ≤ ‖w‖ := ih.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) δ1.le))
      have n1 : ‖(w + 1) ^ p ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le s.le norm_one.le))
      rw [pow_succ, pow_mul, ← mul_geom_sum, norm_mul, pow_succ, ← mul_assoc]
      refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
      rw [show ∑ i ∈ Finset.range p, ((w + 1) ^ p ^ m) ^ i = ∑ i ∈ Finset.range p, (((w + 1) ^ p ^ m) ^ i - 1) + p by simp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max_right _ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_))
      rw [← mul_geom_sum, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) n1)).trans le
  refine ge_of_tendsto' (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) δ1).const_mul ‖w‖).mul_const M) fun m => ?_
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
  have pr := congrArg (Polynomial.eval (w + 1)) (Polynomial.X_pow_sub_one_eq_prod (pow_pos hp.pos m) hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at pr
  refine (key _ g h (fun z u => ?_) w s).trans (pr ▸ mul_le_mul_of_nonneg_right (sm m) ((norm_nonneg _).trans (h 0)))
  have u := (Polynomial.mem_nthRootsFinset (pow_pos hp.pos m) _).1 u
  exact ⟨PadicSimpsonCocycles.kf_root u, (a2 _ (PadicSimpsonCocycles.kf_root u) _).unique (r z m u)⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {a b : Fin 1 → Q} (hP : ProP p Q) (f : SurfaceActionLimitTower.F2 p a b)
omit [Fact p.Prime] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem isFreeProPOn_sum_elim (f : SurfaceActionLimitTower.F2 p a b) : IsFreeProPOn₄ p (Sum.elim a b) := fun P _ _ h α => by
  simpa only [funext_iff, Sum.forall, Function.comp, Sum.elim_inl, Sum.elim_inr] using f P h (α ∘ .inl) (α ∘ .inr)
theorem cocycle_relator_eq {G R : Type} [Group G] [CommRing R] (a b : Fin 1 → G) (ψ : G →* R) {c : G → R} (h : ∀ y z, c (y * z) = c y + ψ y * c z) :
    c (rel a b) = (ψ (a 0) - 1) * c (b 0) - (ψ (b 0) - 1) * c (a 0) := by
  have e : rel a b * (b 0 * a 0) = a 0 * b 0 := by simp [rel]
  have k : ψ (rel a b) = 1 := ((Group.isUnit (b 0 * a 0)).map ψ).mul_right_cancel (by rw [← map_mul, e, one_mul, map_mul, map_mul, mul_comm])
  have := congrArg c e
  rw [h, h, h, k] at this
  linear_combination this
include hP f
omit [T2Space Q] in
theorem mem_of_isClosed_mul_mem_generators (S : Set Q) (c : IsClosed S) (o : 1 ∈ S) (m : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (u : a 0 ∈ S) (v : b 0 ∈ S) (y) : y ∈ S :=
  mem_closed_submonoid_of_generators₂ hP (isFreeProPOn_sum_elim f) ⟨⟨S, fun h k => m _ h _ k⟩, o⟩ c (by rintro (i | i) <;> rw [Subsingleton.elim i 0] <;> assumption) y
theorem exists_acts_on_characters_by_congruent_matrix : ∃ (l m : Q →* Multiplicative ℤ_[p]) (e : Multiplicative ℤ_[p] →* Q), Continuous l ∧ Continuous m ∧ Continuous e ∧ e (ofAdd 1) = a 0 ∧ (l (a 0) = ofAdd 1 ∧ l (b 0) = 1 ∧ m (a 0) = 1 ∧ m (b 0) = ofAdd 1) ∧
    (∀ k : Q →* Multiplicative ℤ_[p], Continuous k → ∀ q, (k q).toAdd = (k (a 0)).toAdd * (l q).toAdd + (k (b 0)).toAdd * (m q).toAdd) ∧
    ∀ G : Set (MulAut Q), (∀ g ∈ G, Continuous g) → HasOpenImageGenusOne p a b G → ∃ N : ℕ, ∀ α β γ δ : ℤ_[p], α * δ - γ * β = 1 → (p : ℤ_[p]) ^ N ∣ α - 1 → (p : ℤ_[p]) ^ N ∣ β → (p : ℤ_[p]) ^ N ∣ γ → (p : ℤ_[p]) ^ N ∣ δ - 1 →
      ∃ g ∈ G, ∀ q, (l (g q)).toAdd = α * (l q).toAdd + γ * (m q).toAdd ∧ (m (g q)).toAdd = β * (l q).toAdd + δ * (m q).toAdd := by
  obtain ⟨l, cl, hl⟩ := exists_continuous_hom_padicInt_eq hP (isFreeProPOn_sum_elim f) (Sum.elim 1 0)
  obtain ⟨m, cm, hm⟩ := exists_continuous_hom_padicInt_eq hP (isFreeProPOn_sum_elim f) (Sum.elim 0 1)
  have l1 : (l (a 0)).toAdd = 1 := hl (.inl 0)
  have l2 : (l (b 0)).toAdd = 0 := hl (.inr 0)
  have m1 : (m (a 0)).toAdd = 0 := hm (.inl 0)
  have m2 : (m (b 0)).toAdd = 1 := hm (.inr 0)
  obtain ⟨pw, cw, -, hw⟩ := MarkedLine.padicPowers_holds₄ p Q fun U => by
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨n, e⟩ := hP _ (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
    exact ((Nat.dvd_prime_pow Fact.out).1 (e ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)).imp fun _ h => h.2
  have pk (k : Q →* Multiplicative ℤ_[p]) (c : Continuous k) (y s) : (k (pw y s)).toAdd = s * (k y).toAdd := PadicInt.denseRange_intCast.induction_on s
    (isClosed_eq (c.comp (cw.comp (.prodMk_right y))) (by fun_prop)) fun n => by rw [(hw y).2.1, map_zpow, toAdd_zpow, zsmul_eq_mul]
  have fm (k : Q →* Multiplicative ℤ_[p]) (c : Continuous k) := mem_of_isClosed_mul_mem_generators hP f {q | (k q).toAdd = (k (a 0)).toAdd * (l q).toAdd + (k (b 0)).toAdd * (m q).toAdd} (isClosed_eq c (by fun_prop)) (by simp)
    (fun x u y v => by simp only [Set.mem_setOf_eq, map_mul, toAdd_mul] at *; rw [u, v]; ring) (by simp [l1, m1]) (by simp [l2, m2])
  refine ⟨l, m, .mk' (fun s => pw (a 0) s.toAdd) fun s t => ((hw _).2.2 _ _).1, cl, cm, cw.comp (.prodMk_right _), by simpa using (hw (a 0)).2.1 1, ⟨l1, l2, m1, m2⟩, fm, fun G cG ⟨N, hN⟩ => ⟨N, fun α β γ δ d h1 h2 h3 h4 => ?_⟩⟩
  obtain ⟨g, mg, e⟩ := hN (fun _ => pw (a 0) α * pw (b 0) β) (fun _ => pw (a 0) γ * pw (b 0) δ) (fun k k' c c' => by
    simp only [om, Fin.sum_univ_one, map_mul, toAdd_mul, pk k c, pk k' c']; linear_combination ((k (a 0)).toAdd * (k' (b 0)).toAdd - (k (b 0)).toAdd * (k' (a 0)).toAdd) * d) fun k c i => by
    simp only [Subsingleton.elim i 0, map_div, map_mul, toAdd_div, toAdd_mul, pk k c]
    exact ⟨by convert (h1.mul_right (k (a 0)).toAdd).add (h2.mul_right (k (b 0)).toAdd) using 1; ring, by convert (h3.mul_right (k (a 0)).toAdd).add (h4.mul_right (k (b 0)).toAdd) using 1; ring⟩
  refine ⟨g, mg, fun q => ⟨(fm (l.comp g.toMonoidHom) (cl.comp (cG g mg)) q).trans ?_, (fm (m.comp g.toMonoidHom) (cm.comp (cG g mg)) q).trans ?_⟩⟩
  · simp [e l cl 0, pk l cl, l1, l2]
  · simp [e m cm 0, pk m cm, m1, m2]
omit [T2Space Q] in
theorem norm_character_cocycle_coeff_le_one₂ {ch : Q →* PS p Unit} {c : Q → PS p Unit} (t : ∀ I, (Continuous fun y => ch y I) ∧ Continuous fun y => c y I) (h1 : ch (a 0) = 1 + MvPowerSeries.X ()) (h2 : ch (b 0) = 1) (h3 : c (a 0) = 0) (h4 : c (b 0) = 1)
    (h : ∀ y z, c (y * z) = c y + ch y * c z) (q) : ∀ I, ‖ch q I‖ ≤ 1 ∧ ‖c q I‖ ≤ 1 := by
  classical
  have o (I) : ‖(1 : PS p Unit) I‖ ≤ 1 := by rw [show (1 : PS p Unit) I = _ from MvPowerSeries.coeff_one I]; split_ifs <;> simp
  have x (I) : ‖(MvPowerSeries.X () : PS p Unit) I‖ ≤ 1 := by rw [show (MvPowerSeries.X () : PS p Unit) I = _ from MvPowerSeries.coeff_X I ()]; split_ifs <;> simp
  have z (I) : ‖(0 : PS p Unit) I‖ ≤ 1 := show ‖(0 : ℂ_[p])‖ ≤ 1 by simp
  refine Set.mem_iInter.1 (mem_of_isClosed_mul_mem_generators hP f (⋂ I, {q | ‖ch q I‖ ≤ 1 ∧ ‖c q I‖ ≤ 1}) (isClosed_iInter fun I => (isClosed_le (t I).1.norm continuous_const).inter (isClosed_le (t I).2.norm continuous_const)) ?_ ?_ ?_ ?_ q) <;>
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
  · rw [map_one, show c 1 = 0 by simpa using h 1 1]; exact fun I => ⟨o I, z I⟩
  · intro x u y v I
    rw [map_mul, h]
    exact ⟨one_mul (1 : ℝ) ▸ B.id_mul (fun J => (u J).1) (fun J => (v J).1) I, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u I).2 (one_mul (1 : ℝ) ▸ B.id_mul (fun J => (u J).1) (fun J => (v J).2) I))⟩
  · rw [h1, h3]; exact fun I => ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (o I) (x I)), z I⟩
  · rw [h2, h4]; exact fun I => ⟨o I, o I⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
