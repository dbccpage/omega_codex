import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Parts.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.InducedGroupMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A₀ : Cu X P} {A : Cu X Q}
  {u : (Q → ℂ_[p]) → P → ℂ_[p]} {n : ℕ} {l : Fin n → Q → ℂ_[p]} {g : Fin n → X.Ω}
theorem mem_span_of_eval_eq_sum (hp : p ≠ 2) (h : ∀ i (V : A.P), g i ∈ V.1) {G : X.Ω} {b : Fin n → ℂ_[p]} (m : ∀ V : A.P, G ∈ V.1) (e : ∀ V : A.P, X.ev V G = ∑ i, b i * X.ev V (g i)) :
    G ∈ Submodule.span (Qb p) (Set.range g) := by
  obtain ⟨φ, k⟩ := (Algebra.linearMap (Qb p) ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap (Qb p) ℂ_[p]).injective)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => φ (b i), sub_eq_zero.1 (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V v => ?_)⟩
  have a := eval_sum_smul_of_mem v.1 (fun i => φ (b i)) fun i => h i ⟨V, v⟩
  rw [place_ev_sub v.1 a.1 (m ⟨V, v⟩), a.2, ← show φ (X.ev V G) = X.ev V G from LinearMap.congr_fun k _, e ⟨V, v⟩, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [coe_Qb_eq_algebraMap, mul_comm (b i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2)
include hp
theorem isInjectiveLinearOnHoms_map_sum (q : IsInjectiveLinearOnHoms A₀ A u) {I : Type} (T : Finset I) {l : I → Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) (b : I → ℂ_[p]) : u (∑ i ∈ T, b i • l i) = ∑ i ∈ T, b i • u (l i) := by
  induction T using Finset.cons_induction with
  | empty => simpa using (q.1 0 (d1_zero _)).2.2 1 0 (d1_zero _)
  | cons i T _ o => rw [Finset.sum_cons, Finset.sum_cons, (q.1 _ (z i)).2.2 _ _ (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ T z b).1, o]
theorem eventually_exists_galois_action (tg : A.IsProPGroupOfCurve₂) : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ (⊤ : Subgroup Q) := ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1
theorem weight_map_of_isInjectiveLinearOnHoms (tg : A.IsProPGroupOfCurve₂) (q : IsInjectiveLinearOnHoms A₀ A u) {k : ℕ} {l : Q → ℂ_[p]} (w : A.HasWeight₂ ⊤ k l) : A₀.HasWeight₂ ⊤ k (u l) := by
  refine ⟨(q.1 l w.1).1, nearOne_mono (nearOne_and (nearOne_and q.2 w.2) (eventually_exists_galois_action hp tg)) fun s ⟨⟨a, b⟩, κ, c, _⟩ μ d v _ => ?_⟩
  obtain ⟨k1, k2⟩ := a μ κ d c l w.1
  have := (q.1 (X.res s • l) (e1_gal _ w.1 fun u _ => (map_one (galoisRingHom₂ _)).symm)).2.2 (zC p (X.χ s) ^ k) 0 (d1_zero _)
  rw [add_zero, show u 0 = 0 by simpa using (q.1 0 (d1_zero _)).2.2 1 0 (d1_zero _), add_zero, k2, ← show l ∘ κ = zC p (X.χ s) ^ k • X.res s • l from funext fun v => b κ c v trivial, k1] at this
  exact congrFun this v
theorem wv_sum_smul_and_bz_eq_ev (h : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) (a : Fin n → Qb p) :
    A.HasWeight₂ ⊤ 1 (∑ i, (a i : ℂ_[p]) • l i) ∧ ∀ V, A.bz 1 (∑ i, (a i : ℂ_[p]) • l i) V = X.ev V (∑ i, a i • g i) := by
  obtain ⟨z, b⟩ := cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (h i).1.1) fun i => (a i : ℂ_[p])
  refine ⟨⟨z, nearOne_mono (nearOne_and (nearOne_forall fun i => (h i).1.2) (nearOne_forall fun i => nearOne_res_smul_eq (a i))) fun s o κ k u m => ?_⟩, fun V => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [galois_smul_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [o.1 i κ k u m, o.2 i]; ring
  · rw [b, (eval_sum_smul_of_mem V.2.1 a fun i => (h i).2.1.2.1 V).2]
    simp [(h _).2.2, PadicComplex.coe_eq, Algebra.smul_def]
theorem eq_zero_of_weight_one_of_form_eq_zero₂ (tg : A.IsProPGroupOfCurve₂) {c} (w : A.HasWeight₂ ⊤ 1 c) (z : A.bz 1 c = 0) : c = 0 := by
  obtain ⟨m, n, e, l, G, li, lw, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨b, hb⟩ := exists_eq_sum_mul_of_wv hp (eventually_exists_galois_action hp tg) (fun i => (he i).1) (fun i => (hl i).1) un w
  have s := (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (hl i).1.1) b).2
  rw [show ∑ i, b i • l i = c from funext fun u => by simpa using (hb u trivial).symm, z] at s
  have := coefficient_eq_zero_of_values_sum_eq_zero hp A li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) b fun V => by simpa [(hl _).2] using (congrFun s V).symm
  exact funext fun u => by simp [hb u trivial, this]
variable (A) in
theorem exists_weight_one_basis_lifting_forms (tg : A.IsProPGroupOfCurve₂) : ∃ (n : ℕ) (l : Fin n → Q → ℂ_[p]) (g : Fin n → X.Ω), LinearIndependent (Qb p) g ∧ (∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g)) ∧
    (∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) ∧ (∀ c, A.HasWeight₂ ⊤ 1 c → ∃ b : Fin n → Qb p, c = ∑ i, (b i : ℂ_[p]) • l i) ∧
    ((∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → l = 0) → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], c = ∑ i, b i • l i) := by
  obtain ⟨m, n, e, l, g, li, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  refine ⟨n, l, g, li, sp, fun i => ⟨(hl i).1, (sp _).2 (Submodule.subset_span ⟨i, rfl⟩), (hl i).2⟩, fun c w => (exists_eq_sum_of_wv hp (eventually_exists_galois_action hp tg) (fun i => (he i).1) (fun i => (hl i).1) un w).imp
    fun b k => funext fun u => by simpa using k u, fun inj c z => ?_⟩
  obtain ⟨⟨a, b⟩, k, -⟩ := un c z
  exact ⟨b, funext fun u => by simpa [fun i => inj _ (he i).1.1 (he i).2] using k u trivial⟩
variable {r : ℕ} {x : Fin (r + 1) → Q}
theorem hom_ext_of_isFreeProP (r1 : 1 ≤ r) (fr : Fr p ⊤ x) {c c' : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c') (e : c ∘ x = c' ∘ x) : c = c' := by
  have k := ((exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1 1 (c' ∘ x) (d1_zero _)).2.2.2 1
  exact funext fun v => ((k c z rfl e).2 trivial).trans ((k c' z' rfl rfl).2 trivial).symm
theorem exists_hom_comp_eq_of_isFreeProP (r1 : 1 ≤ r) (fr : Fr p ⊤ x) (w : Fin (r + 1) → ℂ_[p]) : ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c ∧ c ∘ x = w :=
  let k := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1 1 w (d1_zero _); ⟨_, k.1, k.2.1⟩
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
theorem surjective_of_isInjectiveLinearOnHoms (r1 : 1 ≤ r) (fr : Fr p ⊤ x) {y : Fin (r + 1) → P} (fr₀ : Fr p ⊤ y) (q : IsInjectiveLinearOnHoms A₀ A u) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c) : ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c' ∧ u c' = c := by
  choose E zE hE using fun k => exists_hom_comp_eq_of_isFreeProP hp r1 fr (Pi.single k 1)
  have zs := fun w => (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ zE w).1
  have e : ∀ w : Fin (r + 1) → ℂ_[p], u (∑ k, w k • E k) ∘ y = ∑ k, w k • (u (E k) ∘ y) := fun w => by
    rw [isInjectiveLinearOnHoms_map_sum hp q _ zE]; exact funext fun j => by simp
  have li : LinearIndependent ℂ_[p] fun k => u (E k) ∘ y := Fintype.linearIndependent_iff.2 fun w o j => by
    have := congrFun ((q.1 _ (zs w)).2.1 (hom_ext_of_isFreeProP hp r1 fr₀ (q.1 _ (zs w)).1 (d1_zero _) ((e w).trans o))) (x j)
    simpa [fun k => show E k (x j) = _ from congrFun (hE k) j, Pi.single_apply] using this
  obtain ⟨w, o⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((li.span_eq_top_of_card_eq_finrank (by simp)).ge (x := c ∘ y) trivial)
  exact ⟨_, zs w, hom_ext_of_isFreeProP hp r1 fr₀ (q.1 _ (zs w)).1 z ((e w).trans o)⟩
end
theorem z5b_of (zg : Z5G) : Z5B := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj P _ _ _ _ _ _ A₀ y u t0 fr₀ q
  obtain ⟨n, l, g, li, sp, h, -, gen⟩ := exists_weight_one_basis_lifting_forms A hp tg
  replace gen := gen inj
  obtain ⟨m, l', g', -, sp', h', rt, -⟩ := exists_weight_one_basis_lifting_forms A₀ hp t0
  have zl := fun i => (h i).1.1
  choose b e using fun i => rt _ (weight_map_of_isInjectiveLinearOnHoms hp tg q (h i).1)
  have k : ∀ i, A₀.HasWeight₂ ⊤ 1 (u (l i)) ∧ A₀.Lw ⊤ (∑ j, b i j • g' j) ∧ ∀ V, A₀.bz 1 (u (l i)) V = X.ev V (∑ j, b i j • g' j) := fun i =>
    ⟨weight_map_of_isInjectiveLinearOnHoms hp tg q (h i).1, (sp' _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩), e i ▸ (wv_sum_smul_and_bz_eq_ev hp h' _).2⟩
  obtain ⟨G, k⟩ : ∃ G : Fin n → X.Ω, ∀ i, A₀.HasWeight₂ ⊤ 1 (u (l i)) ∧ A₀.Lw ⊤ (G i) ∧ ∀ V, A₀.bz 1 (u (l i)) V = X.ev V (G i) := ⟨_, k⟩
  have gen₀ : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], c = ∑ i, b i • u (l i) := fun c z => by
    obtain ⟨c', z', rfl⟩ := surjective_of_isInjectiveLinearOnHoms hp r1 fr fr₀ q z
    obtain ⟨b, rfl⟩ := gen c' z'
    exact ⟨b, isInjectiveLinearOnHoms_map_sum hp q _ zl b⟩
  have li₀ : LinearIndependent (Qb p) G := Fintype.linearIndependent_iff.2 fun a o => Fintype.linearIndependent_iff.1 li a (by
    obtain ⟨w, c⟩ := wv_sum_smul_and_bz_eq_ev hp k a
    obtain ⟨w', c'⟩ := wv_sum_smul_and_bz_eq_ev hp h a
    have := eq_zero_of_weight_one_of_form_eq_zero₂ hp t0 w (funext fun V => by rw [c, o, place_ev_zero V.2.1]; simp)
    rw [← isInjectiveLinearOnHoms_map_sum hp q _ zl] at this
    rw [(q.1 _ w'.1).2.1 this] at c'
    refine eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V m => (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 ((c' ⟨V, m⟩).symm.trans ?_)
    simpa using congrFun (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ ∅ zl 0).2 _)
  have bs : ∀ (b : Fin n → ℂ_[p]) V, A₀.bz 1 (∑ i, b i • u (l i)) V = ∑ i, b i * X.ev V (G i) := fun b V => by
    rw [(cocycle_finset_sum_and_form_sum (A := A₀) hp co_holds ⊤ .univ (fun i => (k i).1.1) b).2]; simp [(k _).2.2]
  refine ⟨zg p X hp Q A _ r x r1 fr rfl tg r5 inj, zg p X hp P A₀ _ r y r1 fr₀ rfl t0 r5 fun c z o => ?_, n, l, g, G, ?_, ⟨li, sp, h, gen⟩, li₀, fun f => ⟨fun o => ?_, fun o => ?_⟩, k, gen₀⟩
  · obtain ⟨b, rfl⟩ := gen₀ c z
    simp [coefficient_eq_zero_of_values_sum_eq_zero hp A₀ li₀ (fun i => (k i).2.1.2.1) b fun V => by rw [← bs, o]; rfl]
  · have := finrank_le_of_span_eq_top (R := ℂ_[p]) (v := fun i => l i ∘ x) (eq_top_iff.2 fun w _ => by
      obtain ⟨c, z, rfl⟩ := exists_hom_comp_eq_of_isFreeProP hp r1 fr w
      obtain ⟨b, rfl⟩ := gen c z
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, funext fun j => by simp⟩)
    simp at this
    omega
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp' f).1 o)
    obtain ⟨w, c⟩ := wv_sum_smul_and_bz_eq_ev hp h' a
    obtain ⟨b, e⟩ := gen₀ _ w.1
    exact mem_span_of_eval_eq_sum (b := b) hp (fun i => (k i).2.1.2.1) o.2.1 fun V => by rw [← c, e, bs]
  · exact (sp' _).2 (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (sp' _).1 (k i).2.1) o)
end ProPGrothendieck.HyperbolicCurves
