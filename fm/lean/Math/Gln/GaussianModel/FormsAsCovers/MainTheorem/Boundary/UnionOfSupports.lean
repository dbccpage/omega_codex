import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.DivisorCut
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.DeepBounds

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Finset Transport Layers Layers.Family
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {F : Family X} {t : F.Tests} {D : F.I → Set (P → ℝ)} {G M : P → ℝ} {a c : ℝ}

set_option maxHeartbeats 1600000 in
theorem on_of_cover (s : F.Small D) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (mG : G ∈ F.base) (mM : M ∈ F.base) (M0 : 0 ≤ M)
    (crude : ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (F.H i)⦄, IsThick E → |value (t i) E| ≤ c * size (F.h i) E)
    (cover : ∀ ε > (0 : ℝ), ∃ (m k : ℕ) (U : ℕ → P → ℝ), (∀ j, U j ∈ F.base ∧ F.HasDeepNormOnLayer t D (U j) a) ∧ G ≤ k • ∑ j ∈ range m, (U j)⁺ + ε • M) :
    F.HasDeepNormOnLayer t D G (290 * price d ^ 5 * a) := by
  have C1 := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 3
  have s0 : 0 < lastPiecesConstCost (price d) := by unfold lastPiecesConstCost; positivity
  have γ0 : 0 < (80 * price d)⁻¹ := by positivity
  obtain ⟨x, x0, small⟩ := (eventually_dom (F.posPart mG) γ0).exists
  refine ⟨x, x0, fun ω lim ε ε0 => ?_⟩
  have pick (x : ℝ) {s : ℝ} (p : 0 < s) : ∃ δ ∈ Set.Ioc 0 s, δ ∈ Set.Ioc 0 ε ∧ x * ω δ ≤ ε / 3 :=
    (Eventually.and (Ioc_mem_nhdsGT p) (Eventually.and (Ioc_mem_nhdsGT ε0) ((lim.const_mul x).eventually_le_const (by simpa)))).exists
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 11 * lastPiecesConstCost (price d) * cost d 1 * price d ^ 3 * (c * (1 + cost d 3)) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨δ, ⟨δ0, δ1⟩, mδ, hδ⟩ := pick (Λ * (1 + cost d 1)) (slight_pos d)
  obtain ⟨y, y0, narrow⟩ := (eventually_dom mM δ0).exists
  obtain ⟨m, k, U, each, le⟩ := cover (y / x) (by positivity)
  let S (j : ℕ) := if j ≤ m then G⁺ ⊓ k • ∑ j ∈ range j, (U j)⁺ else G⁺
  have mS (j) : S j ∈ F.base := by
    unfold S; split_ifs; exacts [inf_mem (F.posPart mG) (nsmul_mem (sum_mem fun j _ => F.posPart (each j).1) k), F.posPart mG]
  have top : S (m + 1) = G⁺ := by simp [S]
  have gap {j} (l : j < m) : S (j + 1) - S j ∈ Set.Icc 0 (k • (U j)⁺) := by
    have pos := nsmul_nonneg (posPart_nonneg (U j)) k
    simp only [S, l.le, Nat.add_one_le_of_lt l, ite_true, sum_range_succ, smul_add]
    generalize k • (U j)⁺ = A at pos; generalize k • ∑ j ∈ range j, (U j)⁺ = B; generalize G⁺ = C
    constructor <;> intro p <;> have := pos p <;> dsimp at this ⊢ <;> clear * - this <;> grind
  have last : S (m + 1) - S m ∈ Set.Icc 0 ((y / x) • M) := by
    have pos := nsmul_nonneg (sum_nonneg (s := range m) fun j _ => posPart_nonneg (U j)) k
    have pos' := smul_nonneg (div_pos y0 x0).le M0
    simp only [top, S, le_rfl, ite_true]
    generalize k • ∑ j ∈ range m, (U j)⁺ = B at pos le; generalize (y / x) • M = A at pos' le
    constructor <;> intro p <;> have := And.intro (le p) (And.intro (pos p) (pos' p)) <;> dsimp [PosPart.posPart] at this ⊢ <;> clear * - this <;> grind
  have mono : Monotone S := monotone_nat_of_le_succ fun j => by
    obtain l | rfl | l := lt_trichotomy j m
    exacts [sub_nonneg.1 (gap l).1, sub_nonneg.1 last.1, by simp [S, l.not_ge, l.not_gt]]
  obtain ⟨z, z0, thin⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j : Fin m => (eventually_dom (F.posPart (each j).1) (slight_pos d)).and
    (s.eventually (each j).2 (F.posPart (each j).1) (posPart_nonneg _) (one_smul ..).ge))).exists
  replace z0 : 0 < z := z0
  obtain ⟨K, K0, tiny, fine⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const x0)).eventually
    (((Set.finite_Iic (m + 1)).eventually_all.2 fun j _ => eventually_dom (mS j) γ0).and (eventually_mul k z0)))).exists
  simp only [Function.comp, inv_div] at tiny fine
  obtain ⟨θ, ⟨θ0, θ1⟩, mθ, hθ⟩ := pick ((K * (m + 1) : ℕ) * (c * (1 + cost d 3) * cost d 1 * lastPiecesConstCost (price d))) one_pos
  obtain ⟨η, η0, ⟨η1, η2⟩, η3, η4⟩ := (eventually_mem_nhdsWithin.and (((eventually_mul 2 one_pos).and (eventually_mul 2 ε0)).and
    ((eventually_mul (290 * price d ^ 5) ε0).and (eventually_mul m (div_pos ε0 three_pos))))).exists
  replace η0 : 0 < η := η0
  obtain ⟨W, hW⟩ : ∃ W, W = (K * (m + 1) : ℕ) * (4 * price d * lastPiecesConstCost (price d)) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  choose ι _ b φ w sum bound using fun j => (thin j).2 (tendsto_stretch lim W two_pos) η η0
  refine ⟨Fin 2 ⊕ Σ j, ι j, inferInstance, Sum.elim ![Λ * (1 + cost d 1), (K * (m + 1) : ℕ) * (c * (1 + cost d 3) * cost d 1 * lastPiecesConstCost (price d))] fun j => W * b j.1 j.2,
    Sum.elim ![δ, θ] fun j => 2 * φ j.1 j.2, ⟨Sum.rec (fun j => by fin_cases j <;> dsimp <;> positivity) fun j => mul_nonneg W0 ((w _).1 _),
      Sum.rec (Fin.forall_fin_two.2 ⟨δ0, θ0⟩) fun j => mul_pos two_pos ((w _).2 _), Sum.rec (Fin.forall_fin_two.2 ⟨mδ.2, mθ.2⟩) fun j => ((w _).mul two_pos η2.le).3 _⟩, ?_, ?_⟩
  · have := sum_le_sum (s := univ) fun j _ => sum j
    simp only [mul_left_comm _ W, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_sigma]; dsimp; simp only [mul_assoc W]
    linarith only [this, hδ, hθ, η4]
  filter_upwards [crude, eventually_all.2 bound] with i crude bound Y E f
  obtain ⟨σ, r⟩ := (frames d).2 (F.big i) (F.ample i) Y
  have N0 := F.pos i; have nef := (F.ample i).nef
  have dom (j) := (Dom.smul (F := F) (F.scaled (mS j)).choose_spec.2 x0.le)
  obtain ⟨T, eT⟩ : ∃ T : ℕ → Deg (F.H i), ∀ j, (T j).1 = F.N i • x • S j := ⟨(dom · |>.deg i), fun _ => rfl⟩
  have step (j) : ((K : ℝ)⁻¹ • (T (j + 1) - T j)).1 = (F.N i * (x / K)) • (S (j + 1) - S j) := by
    change (K : ℝ)⁻¹ • ((T (j + 1)).1 - (T j).1) = _; rw [eT, eT]; module
  have eq : T (m + 1) = small.deg i := Subtype.ext (by rw [eT, top]; rfl)
  have root : K • (K : ℝ)⁻¹ • narrow.deg i = narrow.deg i := Subtype.ext (show K • (K : ℝ)⁻¹ • (narrow.deg i).1 = _ by match_scalars; field_simp)
  have g0 (j) := ((w j).mul two_pos η2.le).gauges_nonneg (h := F.h i) (E := E)
  have main := abs_le_of_parts r.toIsFrame nef f.regular (S := T) (m := m) (v := (K : ℝ)⁻¹ • narrow.deg i) K0 (Subtype.ext (by simp [eT, S]))
    (fun _ _ l => by simp only [eT]; gcongr; exact mono l)
    (eq ▸ s.killedByEquation_of_isFine (smul_nonneg x0.le (posPart_nonneg G)) (small.mono (by unfold slight; gcongr; norm_num)) f) (eq ▸ small.dom i)
    (fun j l => Eq.subst (motive := Transport.Dom _ _) (Subtype.ext (show F.N i • _ = (K : ℝ)⁻¹ • (T j).1 by rw [eT]; module)) ((tiny j l).2.dom i))
    ⟨δ0.le, δ1⟩ ⟨θ0.le, θ1⟩ (show 0 ≤ (K : ℝ)⁻¹ • F.N i • y • M by positivity) (root.symm ▸ narrow.dom i)
    ((Model.Effective.of_convex (Divisors.smul_mem θ0.le nef)).mono (by
      rw [posPart_of_nonpos, sub_zero]; · rfl
      rw [step, sub_nonpos]
      exact (smul_le_smul_of_nonneg_left last.2 (by positivity)).trans_eq (show _ = (K : ℝ)⁻¹ • F.N i • y • M by match_scalars; field_simp)))
    (τ := value (t i)) ⟨c0, fun _ _ _ e _ _ => additive_value (t i) e, fun I k => crude (share_thick (F.ample i) k s0.le f.thick)⟩ (a := price d * (a + η))
    (b := 2 * price d * (2 * lastPiecesConstCost (price d) * ∑ j, gauges (F.h i) (b j) (2 * φ j ·) E)) (by positivity)
    (by have := sum_nonneg (s := univ) fun j _ => g0 j; positivity) fun j l I share _ kills => by
      have slim := (thin ⟨j, l⟩).1.2
      have p := smul_nonneg z0.le (posPart_nonneg (U j))
      grw [share_le (Z := slim.deg i) (F.ample i) r (s.add p slim i) (f.fewer (Set.subset_insert ..)) share s0.le
        (kills.mono (step j ▸ smul_nonneg (by positivity) (gap l).1) ?_) ((w ⟨j, l⟩).mono (by linarith only [η1])) (by positivity) (bound ⟨j, l⟩),
        ← single_le_sum (fun j _ => g0 j) (mem_univ ⟨j, l⟩)]
      change _ ≤ F.N i • z • (U j)⁺
      grw [step, (gap l).2, ← smul_le_smul_of_nonneg_right fine.le (posPart_nonneg (U j))]
      exact le_of_eq (by module)
  have E0 := size_nonneg (F.h i) E
  have first : along (F.h i) (narrow.deg i) E + δ * size (F.h i) E ≤ (1 + cost d 1) * gauge (F.h i) δ E := by
    grw [along_le_thinAt (Y := Y) nef (Z := narrow.deg i) (show 0 ≤ F.N i • y • M by positivity) (narrow.dom i) (δ1.trans (by grw [slight, ← C1]; norm_num)), Transport.gauge]
    linarith only [show 0 ≤ cost d 1 * δ * size (F.h i) E by positivity]
  rw [root, ← hΛ] at main
  grw [main, first]
  simp only [gauges, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_sigma]; dsimp
  simp only [mul_assoc W, ← mul_sum]
  rw [hW]; linarith only [mul_le_mul_of_nonneg_right η3.le E0]

end FormsAsCovers.Summit.Boundary
