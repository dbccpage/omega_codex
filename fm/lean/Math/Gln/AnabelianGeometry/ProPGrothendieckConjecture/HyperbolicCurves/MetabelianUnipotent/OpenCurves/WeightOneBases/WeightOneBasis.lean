import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Surjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.WeightOneInjective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.GenericForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A₀ : Cu X P} {A : Cu X Q} {u : (Q → ℂ_[p]) → P → ℂ_[p]}
variable (A₀ A u) in
def u5_B {n : ℕ} (l : Fin n → Q → ℂ_[p]) (g G : Fin n → X.Ω) : Prop := LinearIndependent (Qb p) g ∧ (∀ f, A.Lw ⊤ f ↔ f ∈ span (Qb p) (Set.range g)) ∧
  (∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) ∧ (∀ c, A.HasWeight₂ ⊤ 1 c → ∃ b : Fin n → Qb p, c = ∑ i, (b i : ℂ_[p]) • l i) ∧ LinearIndependent (Qb p) G ∧
  (∀ f ∈ span (Qb p) (Set.range G), A₀.Lw ⊤ f) ∧ (∀ i, A₀.HasWeight₂ ⊤ 1 (u (l i)) ∧ A₀.Lw ⊤ (G i) ∧ ∀ V, A₀.bz 1 (u (l i)) V = X.ev V (G i)) ∧
  ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], (∀ V, A.bz 1 c V = ∑ i, b i * X.ev V (g i)) ∧ ∀ V, A₀.bz 1 (u c) V = ∑ i, b i * X.ev V (G i)
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂)
include tg
omit [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem u5_pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e := by
  obtain ⟨M, C, k, G, -⟩ := tg
  have := G.1.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)
  exact exists_index_openSubgroup_eq_pow_of_proP Fact.out hP
include hp
theorem form_eq_zero_of_weightZero {e} (w : A.HasWeight₂ ⊤ 0 e) : A.bz 1 e = 0 := by
  have rc := affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ w.1
  refine funext fun V => f1_holds p X hp _ _ _ (e ∘ A.π) rc (nearOne_mono (nearOne_and (eventually_exists_galois_action hp tg) w.2) ?_) V V.2
  rintro s ⟨⟨κ, g, -⟩, h⟩
  refine (rc.2.2.2.2.2.1 1 one_pos).imp fun S a => ⟨a.1, fun u b => ?_⟩
  simpa [(g.2 u (a.2 u b).1.1).2.2] using h κ g _ trivial
theorem u5_ind {Φ : (Q → ℂ_[p]) → ℂ_[p]} (h : ∀ a l m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → Φ (a • l + m) = a * Φ l + Φ m) (k : ∀ l, A.HasWeight₂ ⊤ 0 l → Φ l = 0) (k' : ∀ l, A.HasWeight₂ ⊤ 1 l → Φ l = 0) {c}
    (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c) : Φ c = 0 := by
  obtain ⟨m, n, e, l, g, -, -, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨⟨a, b⟩, o, -⟩ := un c z
  rw [show c = ∑ i, Sum.elim a b i • Sum.elim e l i from funext fun u => by simpa using o u trivial]
  exact (cocycle_sum_smul_and_map_eq_zero h _ _ fun i => i.rec (fun i => ⟨(he i).1.1, k _ (he i).1⟩) fun i => ⟨(hl i).1.1, k' _ (hl i).1⟩).2
theorem line_of_good_form {L : Q → ℂ_[p]} {G : X.Ω} {m : ℕ} {V : Fin m → A.P} (hb : IsBoundedHom ⊤ L) (wv : A.HasWeight₂ ⊤ 1 L) (e : ∀ W, A.bz 1 L W = X.ev W G) (gd : A.Gd ⊤ G) (ze : ∀ W : A.P, X.ev W G = 0 ↔ ∃ i, A.AreConjugatePlaces₂ ⊤ (V i) W)
    (key : ∀ (i : Fin 4 → Fin m), ∀ c ∈ L '' (⊤ : Subgroup Q), A.IsBoundaryOfFourPointClass ⊤ L (V ∘ i) c → i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3) : A.StableLineWithZeros ⊤ L V := by
  refine ⟨⟨hb, wv, fun i => ?_⟩, fun j z ψ c ow nz zc h => ?_, key⟩
  · obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
    have e2 : ∀ W : A.P, jt D ![G] ![1] W 0 = A.bz 1 L W := fun W => by simp [jt, e]
    obtain ⟨ρ, b, sh, bd⟩ := orderOfZeroOfForms_holds p X hp _ _ _ _ _ (co_mp A.mp ⊤ (q := id) continuousOn_id fun _ _ _ _ => rfl) 1 ![G] ![1] D 1 hD
      (fun i => by simpa using ⟨gd.1.1, fun W o => gd.1.2.1 ⟨W, o⟩, fun W w w' o => (gd.1.2.2 W w w' o).1⟩) (V i) (V i).2 fun j hj => by
        obtain rfl : j = 0 := by omega
        rw [e2, e, (ze _).2 ⟨i, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩]; simp
    exact ⟨ρ, b, sh, fun W o => e2 W ▸ bd W o⟩
  · have e4 : ∀ W, A.bz ψ.1 (ψ.1 - 1) W = z * X.ev W G := fun W => by
      rw [(j_R.2.2.2.2 p X hp _ A ⟨⊤, Subgroup.normal_top⟩ tg).2 L j z ψ hb ow, ← e]; rfl
    refine unramifiedParameter_statement_holds p X hp _ A ⊤ _ ψ.1 c z tg gd nz zc e4 fun W o => ?_
    obtain ⟨i, cj⟩ := (ze W).1 o
    exact form_zero_at_conjugate_place hp co_holds ⊤ zc cj (h i) (by rw [e4, o]; simp)
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
theorem u5_b (t0 : A₀.IsProPGroupOfCurve₂) (q : IsInjectiveLinearOnHoms A₀ A u) {r} (rk : A.HasRank₂ ⊤ r) : ∃ (n : ℕ) (l : Fin n → Q → ℂ_[p]) (g G : Fin n → X.Ω), r ≤ n ∧ u5_B A₀ A u l g G := by
  obtain ⟨m, n, e, l, g, li, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  have h : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i) := fun i => ⟨(hl i).1, (sp _).2 (subset_span ⟨i, rfl⟩), (hl i).2⟩
  obtain ⟨m, l', g', -, sp', h', rt, -⟩ := exists_weight_one_basis_lifting_forms A₀ hp t0
  have zl := fun i => (h i).1.1
  choose b e' using fun i => rt _ (weight_map_of_isInjectiveLinearOnHoms hp tg q (h i).1)
  have k : ∀ i, A₀.HasWeight₂ ⊤ 1 (u (l i)) ∧ A₀.Lw ⊤ (∑ j, b i j • g' j) ∧ ∀ V, A₀.bz 1 (u (l i)) V = X.ev V (∑ j, b i j • g' j) := fun i =>
    ⟨weight_map_of_isInjectiveLinearOnHoms hp tg q (h i).1, (sp' _).2 ((mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩), e' i ▸ (wv_sum_smul_and_bz_eq_ev hp h' _).2⟩
  obtain ⟨G, k⟩ : ∃ G : Fin n → X.Ω, ∀ i, A₀.HasWeight₂ ⊤ 1 (u (l i)) ∧ A₀.Lw ⊤ (G i) ∧ ∀ V, A₀.bz 1 (u (l i)) V = X.ev V (G i) := ⟨_, k⟩
  have dc : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], (∀ V, A.bz 1 c V = ∑ i, b i * X.ev V (g i)) ∧ ∀ V, A₀.bz 1 (u c) V = ∑ i, b i * X.ev V (G i) := fun c z => by
    obtain ⟨⟨a, b⟩, o, -⟩ := un c z
    have z' : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (Sum.elim e l i) := fun i => i.rec (fun i => (he i).1.1) zl
    rw [show c = ∑ i, Sum.elim a b i • Sum.elim e l i from funext fun u => by simpa using o u trivial, isInjectiveLinearOnHoms_map_sum hp q _ z', (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ _ z' _).2,
      (cocycle_finset_sum_and_form_sum (A := A₀) hp co_holds ⊤ _ (fun i => (q.1 _ (z' i)).1) _).2]
    exact ⟨b, by simp [(he _).2, (hl _).2], by simp [fun i => form_eq_zero_of_weightZero hp t0 (weight_map_of_isInjectiveLinearOnHoms hp tg q (he i).1), (k _).2.2]⟩
  refine ⟨n, l, g, G, ?_, li, sp, h, fun c w => (exists_eq_sum_of_wv hp (eventually_exists_galois_action hp tg) (fun i => (he i).1) (fun i => (hl i).1) un w).imp fun b k => funext fun u => by simpa using k u,
    Fintype.linearIndependent_iff.2 fun a o => Fintype.linearIndependent_iff.1 li a ?_, fun f o => (sp' _).2 (span_le.2 (Set.range_subset_iff.2 fun i => (sp' _).1 (k i).2.1) o), k, dc⟩
  · obtain ⟨c, z, o⟩ := rk
    choose b b1 _ using fun i => dc _ (z i)
    simpa using (Fintype.linearIndependent_iff.2 fun a y => Fintype.linearIndependent_iff.1 o a (funext fun V => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b1, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, show ∑ i, a i * b i j = 0 by simpa using congrFun y j, zero_mul]) : LinearIndependent ℂ_[p] b).fintype_card_le_finrank
  obtain ⟨w, c⟩ := wv_sum_smul_and_bz_eq_ev hp k a
  obtain ⟨w', c'⟩ := wv_sum_smul_and_bz_eq_ev hp h a
  have := eq_zero_of_weight_one_of_form_eq_zero₂ hp t0 w (funext fun V => by rw [c, o, place_ev_zero V.2.1]; simp)
  rw [← isInjectiveLinearOnHoms_map_sum hp q _ zl] at this
  rw [(q.1 _ w'.1).2.1 this] at c'
  refine eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V m => (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 ((c' ⟨V, m⟩).symm.trans ?_)
  simpa using congrFun (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ ∅ zl 0).2 _
end ProPGrothendieck.HyperbolicCurves
