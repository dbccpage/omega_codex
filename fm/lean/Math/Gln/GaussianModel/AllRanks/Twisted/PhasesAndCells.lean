import Gln.GaussianModel.AllRanks.Twisted.KernelGluing
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function MeasureTheory

variable {G : HaarGroup} [Points G G] [Waves G] {J K : Type} [AddCommGroup J] [Fintype J] [Fintype K] {V : Set G} {W δ : ℝ} {N : Set Circle}

def Fine (θ : AddChar J Circle) (N : Set Circle) : Prop := ∀ z, ∃ j, z * θ j ∈ N

theorem exists_fine (h : N ∈ 𝓝 1) : ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (θ : AddChar J Circle), Fine θ N ∧
    ∑ j, (θ j : ℂ) = 0 ∧ ∑ j, (θ j : ℂ) ^ 2 = 0 := by
  obtain ⟨ε, p, e⟩ := Metric.eventually_nhds_iff.1 ((show Continuous fun t : ℝ => Circle.exp (2 * Real.pi * t) by fun_prop).tendsto' 0 1 (by simp) h)
  obtain ⟨m, l⟩ := exists_nat_one_div_lt p
  have k (n : ℕ) (a : 0 < n) (b : n ≤ 2) : ∑ j : ZMod (m + 3), (ZMod.toCircle j : ℂ) ^ n = 0 := by
    refine eq_zero_of_mul_eq_self_left (b := (ZMod.toCircle (1 : ZMod (m + 3)) : ℂ) ^ n) (fun e => ?_) ?_
    · have : n • (1 : ZMod (m + 3)) = 0 := ZMod.injective_toCircle (by rw [AddChar.map_nsmul_eq_pow]; ext; simpa using e)
      rw [nsmul_one, ZMod.natCast_eq_zero_iff] at this; have := Nat.le_of_dvd a this; omega
    · rw [Finset.mul_sum]; exact Fintype.sum_equiv (.addLeft 1) _ _ fun j => by simp [AddChar.map_add_eq_mul, mul_pow]
  refine ⟨ZMod (m + 3), inferInstance, inferInstance, ZMod.toCircle, fun z => ?_, by simpa using k 1, k 2 two_pos le_rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * (t / (m + 3))) = z :=
    ⟨(z : ℂ).arg / (2 * Real.pi) * (m + 3), Eq.trans (congrArg _ (by field_simp)) z.exp_arg⟩
  refine ⟨(-round t : ℤ), ?_⟩
  convert e (y := (t - round t) / (m + 3)) (lt_of_le_of_lt ?_ l) using 1
  · congr! 1; ext; rw [Circle.coe_mul, ZMod.toCircle_intCast, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]; push_cast; congr 1; ring
  · rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (a := (m + 3 : ℝ)) (by positivity)]; gcongr <;> linarith [abs_sub_round t]

structure Cells (V : Set G) (W δ : ℝ) (S : Finset (PhaseProfile G)) (θ : AddChar J Circle) (α E : Profile G) (A : J → PhaseProfile G) : Prop extends Transport V W δ α E where
  star : α.star = α
  parts : ∀ᶠ ξ in cocompact G, Parts α δ fun j => (A j).profileAtFrequency ξ
  room : ∀ᶠ ξ in cocompact G, ∀ χ ∈ S, ∀ i, ((χ.turn (θ i)).profileAtFrequency ξ).mass + α.mass ≤ W
  turns : ∀ χ ∈ S, ∀ ξ i j, Slides ((A j).profileAtFrequency ξ) (δ ^ 2 * W) ((χ.turn (θ (i + j))).profileAtFrequency ξ) ((χ.turn (θ i)).profileAtFrequency ξ)

theorem exists_cells (hV : V ∈ 𝓝 1) (S : Finset (PhaseProfile G)) (hS : ∀ χ ∈ S, χ.mass < W) (w : 0 < W) (p : 0 < δ) (l : δ ≤ 1 / 2) :
    ∃ N ∈ 𝓝 (1 : Circle), ∀ (J : Type) [AddCommGroup J] [Fintype J] (θ : AddChar J Circle), Fine θ N → ∃ (α : Profile G) (A : J → PhaseProfile G),
      α.mass = 1 ∧ (∀ j ξ, (A j).profileAtFrequency ξ ≤ α) ∧ ∀ B : Profile G, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ E, Disjoint E B ∧ Cells V W δ S θ (ε • α) E (ε • A ·) := by
  obtain ⟨E, mE⟩ := exists_profile_mass G w.le
  have sq : 0 < δ ^ 2 * W := by positivity
  obtain ⟨M, m, nar, sE, sS⟩ := ((eventually_narrow hV).and (((PhaseProfile.flat E).eventually_slides sq).and
    (S.eventually_all.2 fun χ _ => χ.eventually_slides sq))).exists_mem_of_smallSets
  obtain ⟨M₁, m₁, M', m', sub⟩ := mem_nhds_prod_iff.1 m
  obtain ⟨M₂, m₂, N, m₃, sub'⟩ := mem_nhds_prod_iff.1 m'
  refine ⟨interior N, interior_mem_nhds.2 m₃, fun J _ _ θ fine => ?_⟩
  obtain ⟨α, one, star, supp⟩ : ∃ α : Profile G, α.mass = 1 ∧ α.star = α ∧ ∀ v, 0 < α v → v ∈ M₂ := by
    obtain ⟨ψ, a, b, -⟩ := exists_profile_nhds m₂
    have z : 0 < (ψ ⊓ ψ.star).mass := Divisor.mass_pos.2 (DFunLike.ne_iff.2 ⟨1, by simp [a.self_of_nhds]⟩)
    exact ⟨(ψ ⊓ ψ.star).mass⁻¹ • (ψ ⊓ ψ.star), by simp [z.ne'], by ext; simp [min_comm], fun v k => b ((pos_of_smul k).trans_le (min_le_left ..)).ne'⟩
  obtain ⟨A, a, d, big⟩ := exists_parts α (O := fun j => (· * θ j) ⁻¹' interior N) (fun j => isOpen_interior.preimage (by fun_prop)) fine p
  refine ⟨α, A, one, fun j ξ u => (a j u _).1, fun B => ?_⟩
  obtain ⟨g, dj⟩ := (E.eventually_disjoint B).exists
  rw [show E.about g = g • E by ext; simp [Waves.comm]] at dj
  obtain ⟨c, bd⟩ := α.exists_apply_le
  obtain ⟨r, r₀, ball⟩ := Metric.mem_nhds_iff.1 m₁
  obtain ⟨t, t₀, tc⟩ := exists_pos_mul_lt r₀ c
  filter_upwards [Ioo_mem_nhdsGT t₀, Ioo_mem_nhdsGT sq, Ioo_mem_nhdsGT w, S.eventually_all.2 fun χ m => Ioo_mem_nhdsGT (sub_pos.2 (hS χ m))]
    with ε ⟨z, e₁⟩ ⟨_, e₂⟩ ⟨_, e₃⟩ e₄
  have ms : (ε • α).mass = ε := by simp [z.le, one]
  have wi {β : Profile G} {ξ θ} (le : β ≤ α) (h : ∀ v, 0 < β v → wave ξ v * θ ∈ N) : Within M ξ θ (ε • β) := fun v k => by
    have k' := pos_of_smul k
    refine sub ⟨ball ?_, sub' ⟨supp v (k'.trans_le (le v)), h v k'⟩⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg k.le, Divisor.smul_apply, max_eq_left z.le]
    nlinarith [show β v ≤ c from (le v).trans (bd v)]
  have q : 0 ≤ 1 - ε / W := sub_nonneg.2 ((div_le_one w).2 e₃.le)
  have w₁ : Within M 1 1 (ε • α) := wi le_rfl fun v _ => by simpa [left_eq_mul.1 (mul_one (1 : G) ▸ mul_character₂ 1 1 v)] using mem_of_mem_nhds m₃
  refine ⟨(1 - ε / W) • g • E, Divisor.disjoint_def.2 fun x => (Divisor.disjoint_def.1 dj x).imp_left (mul_eq_zero_of_right _),
    ⟨p, l, nar w₁, ms.trans_le e₂.le, (sE w₁ 1).translate g q (sub_le_self _ (by positivity)), by rw [ms]; simp [q, mE]; field_simp; ring⟩,
    by ext v; exact congrArg (max ε 0 * ·) (DFunLike.congr_fun star v), ?_, S.eventually_all.2 fun χ m => eventually_all.2 fun i => ?_, fun χ m ξ i j => ?_⟩
  · filter_upwards [(tendsto_finsetSum .univ fun j _ => (A j).tendsto_mass).eventually_const_le big] with ξ h
    exact Parts.smul ⟨fun j u => (a j u _).1, d ξ, by simpa [one] using h⟩ z.le
  · exact ((χ.turn (θ i)).tendsto_mass.add_const _).eventually_le_const (by rw [ms, χ.mass_turn]; linarith [(e₄ χ m).2])
  · rw [θ.map_add_eq_mul]; exact sS χ m (wi (β := (A j).profileAtFrequency ξ) (fun u => (a j u _).1) fun v k => interior_subset ((a j v _).2 k)) _

def Rigid (V : Set G) (W ε : ℝ) (A : J → PhaseProfile G) (S : Finset (PhaseProfile G)) (δ' δ : ℝ) (ξ : G) : Prop :=
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] [IsRich Ω] ⦃C : Curve Ω G G⦄, Plain V C → ∀ ⦃T U U'⦄, Whole C W T → Whole C ε U → Whole C ε U' →
    Disjoint T.sites U.sites → Disjoint T.sites U'.sites → (∀ χ ∈ S, dist (U.K (ε • χ.profileAtFrequency ξ)) (U'.K (ε • χ.profileAtFrequency ξ)) ≤ δ') →
      ∑ j, dist (T.D U (ε • (A j).profileAtFrequency ξ)) (T.D U' (ε • (A j).profileAtFrequency ξ)) ≤ δ

omit [AddCommGroup J] in
theorem exists_rigid (V) (A : J → PhaseProfile G) (h : ∀ j ξ, ((A j).profileAtFrequency ξ).mass ≤ 1) (w : 0 < W) (p : 0 < δ) :
    ∃ S, ∃ δ' > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ ξ in cocompact G, Rigid V W ε A S δ' δ ξ := by
  classical
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt p (10 * Fintype.card J)
  choose n γ χ cl using fun j => exists_isDisjointBoxFamily (A j) 0 η⁻¹ z
  refine ⟨Finset.univ.biUnion fun j => Finset.univ.image (χ j), η, z, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < η ^ 2 * W by positivity)] with ε ⟨e₀, e₁⟩
  filter_upwards [eventually_all.2 cl] with ξ cl Ω _ _ _ C pl T U U' t u u' d d' near
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => ((cl j).1.smul e₀.le).rigid pl t u u' d d' z (by simpa [e₀, e₀.le] using h j ξ) e₁.le
    fun i => near _ (Finset.mem_biUnion.2 ⟨j, by simp⟩)).trans (by rw [Finset.card_univ, nsmul_eq_mul]; linarith)

structure Marks (W δ : ℝ) (S : Finset (PhaseProfile G)) (B : K → PhaseProfile G) (ϑ : K → Circle) : Prop where
  mass (k) : ∀ χ ∈ S, (B k).mass + χ.mass < W
  near : ∃ (h : ℝ) (A : Profile G), 0 ≤ h ∧ 2 * (h * A.mass) ≤ δ * W ∧ ∀ χ ∈ S, ∀ u z, (0 < χ u z → 1 ≤ A u) ∧
    (∀ k, 0 < B k u z → ∀ z', |χ u (z' * ϑ k) - χ u (z' * z)| ≤ h) ∧ ∃ k, ∀ z', χ u z' ≤ B k u z

omit [Points G G] [Waves G] in
theorem exists_bound (S : Finset (PhaseProfile G)) : ∃ A : Profile G, ∀ χ ∈ S, ∀ u z, χ u z ≤ A u := by
  choose A h using PhaseProfile.bounded (G := G)
  exact ⟨S.sup A, fun χ m u z => (h χ u z).trans (Finset.le_sup (f := A) m u)⟩

omit [Waves G] in
theorem exists_marks (S : Finset (PhaseProfile G)) (hS : ∀ χ ∈ S, χ.mass < W) (w : 0 < W) (p : 0 < δ) :
    ∃ (K : Type) (_ : Fintype K) (B : K → PhaseProfile G) (ϑ : K → Circle), Marks W δ S B ϑ := by
  obtain ⟨M, bd⟩ := exists_bound S
  obtain ⟨A, cut⟩ := M.exists_cutoff
  obtain ⟨h, h₀, l⟩ := exists_pos_mul_lt (mul_pos p w) (2 * A.mass)
  obtain ⟨t, room, t₀⟩ := ((S.eventually_all.2 fun χ m => ((show Continuous fun t : ℝ => M.mass * t + χ.mass by fun_prop).tendsto 0).eventually_lt_const
    (u := W) (by simpa using hS χ m)).and_frequently (frequently_gt_nhds 0)).exists
  have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
  obtain ⟨O, one, op, small⟩ := Set.exists_isOpen_lt_of_lt (μ := phases) {1} (.ofReal t) (by simpa)
  obtain ⟨O', sub, op', one'⟩ := mem_nhds_iff.1 ((((Continuous.prodMk_right (1 : G)).tendsto (1 : Circle)).eventually
    (S.eventually_all.2 fun χ _ => χ.uniform h₀)).and (op.mem_nhds (one rfl)))
  obtain ⟨F, nF, sF, cF⟩ := local_compact_nhds (op'.mem_nhds one')
  obtain ⟨f, f₀, f₁, fI⟩ := exists_continuous_zero_one_of_isClosed op'.isClosed_compl cF.isClosed (Set.disjoint_compl_left_iff_subset.2 sF)
  obtain ⟨K, cov⟩ := finite_cover_nhds (U := fun ϑ : Circle => (· * ϑ⁻¹) ⁻¹' F) fun ϑ => (continuous_mul_const _).tendsto' ϑ 1 (by simp) nF
  let B : PhaseProfile G := ⟨fun u z => M u * f z, fun u z => mul_nonneg (by simp) (fI z).1, by fun_prop, M, fun u z => mul_le_of_le_one_right (by simp) (fI z).2⟩
  refine ⟨K, inferInstance, fun k => B.turn k.1⁻¹, (·.1), fun k χ m => lt_of_le_of_lt ?_ (room χ m), h, A, h₀.le, by linarith,
    fun χ m u z => ⟨fun k => (cut u (k.trans_le (bd χ m u z))).ge, fun k b z' => ?_, ?_⟩⟩
  · rw [B.mass_turn, show B.mass = M.mass * ∫ z, f z ∂phases by simp [PhaseProfile.mass, B, integral_const_mul, integral_mul_const, M.mass_eq_integral]]
    have := M.mass_nonneg
    gcongr
    exact (ENNReal.ofReal_le_ofReal_iff t₀.le).1 ((integral_le_measure (fun z _ => (fI z).2) fun z n => (f₀ fun m => n (sub m).2).le).trans small.le)
  · have := (sub (by_contra fun n => b.ne' (mul_eq_zero_of_right _ (f₀ n)))).1 χ m u (z' * k)
    rwa [one_mul, show z * k.1⁻¹ * (z' * k) = z' * z by rw [mul_mul_mul_comm, inv_mul_cancel, mul_one, mul_comm], abs_sub_comm] at this
  · obtain ⟨k, i, e⟩ := Set.mem_iUnion₂.1 (cov.ge (Set.mem_univ z))
    exact ⟨⟨k, i⟩, fun z' => by simpa [B, f₁ e] using bd χ m u z'⟩

theorem Marks.dist_le {S : Finset (PhaseProfile G)} {B : K → PhaseProfile G} {ϑ} (mk : Marks W δ S B ϑ) {χ} (m : χ ∈ S) {Ω : Lin} [Tensor Ω] {C : Curve Ω G G} {T}
    (t : Whole C W T) {ξ b : G} {θ θ' : Circle} (room : ∀ k, (((B k).turn θ).profileAtFrequency ξ).mass + (((χ.turn (ϑ k)).turn θ').profileAtFrequency b).mass ≤ W) :
    dist (glue (fun k => T.K (((χ.turn (ϑ k)).turn θ').profileAtFrequency b)) fun k => T.K (((B k).turn θ).profileAtFrequency ξ)) (T.K ((χ.turn (θ * θ')).profileAtFrequency (ξ * b))) ≤ δ := by
  obtain ⟨h, A, h₀, l, near⟩ := mk.near
  have near := near χ m
  let F (k) := ((B k).turn θ).profileAtFrequency ξ ⊓ ((χ.turn (ϑ k)).turn θ').profileAtFrequency b
  rw [show glue _ _ = T.K (Finset.univ.sup F) from (Finset.inf_congr rfl fun k _ => (T.K_inf (by
    grw [t.width, ← room k, ← Divisor.mass_sup_add_inf]; simp)).symm).trans (Finset.apply_sup_eq_sup_comp (γ := (Ω.Sub Unit)ᵒᵈ) T.K T.K_sup t.top).symm]
  have ev (u) : (χ.turn (θ * θ')).profileAtFrequency (ξ * b) u = χ u (wave b u * θ' * (wave ξ u * θ)) := congrArg (χ u) (by rw [mul_character₂]; ac_rfl)
  have key {X Y : Profile G} (k : ∀ u, 0 < X u → X u ≤ Y u + h ∧ 1 ≤ A u) : (X - Y).mass ≤ h * A.mass := by
    simpa using mass_le_of_bound (A := X - Y) (A' := 0) h₀ fun u z => (k u (z.trans_le ((tsub_le_self : X - Y ≤ X) u))).imp_left fun l => by simpa [h₀, add_comm] using l
  have := t.pos
  grw [dist_eq_excess_add_excess, T.excess_kernel_le, T.excess_kernel_le, t.unit, key (Y := Finset.univ.sup F) fun u z => ?_, key fun u z => ?_]
  · rw [← mul_add, inv_mul_le_iff₀ this]; linarith
  · revert z; refine Finset.sup_induction (p := fun X : Profile G => 0 < X u → X u ≤ _ ∧ _) (by simp) (fun X x Y y => ?_) fun k _ z => ?_
    · obtain e | e := max_choice (X u) (Y u) <;> rwa [Divisor.sup_apply, e]
    · obtain ⟨a, c⟩ := lt_min_iff.1 z
      exact ⟨(min_le_right ..).trans (ev u ▸ sub_le_iff_le_add'.1 (abs_le.1 ((near u _).2.1 k a _)).2), (near u _).1 c⟩
  · rw [ev] at z ⊢
    obtain ⟨k, top⟩ := (near u (wave ξ u * θ)).2.2
    have a := (abs_le.1 ((near u _).2.1 k (z.trans_le (top _)) (wave b u * θ'))).1
    have c : χ u (wave b u * θ' * ϑ k) ≤ _ := (le_min (top _) le_rfl).trans (Finset.le_sup (f := F) (Finset.mem_univ k) u)
    exact ⟨by linarith, (near u _).1 z⟩

theorem PhaseProfile.eventually_even (B : PhaseProfile G) (p : 0 < δ) : ∀ᶠ N in (𝓝 (1 : Circle)).smallSets, ∀ (J : Type) [AddCommGroup J] [Fintype J] (θ : AddChar J Circle),
    Fine θ N → ∀ ξ ξ' (χ : Profile G), ∑ i, ((B.turn (θ i)).profileAtFrequency ξ ⊓ χ).mass ≤ ∑ i, ((B.turn (θ i)).profileAtFrequency ξ' ⊓ χ).mass + Fintype.card J * δ := by
  obtain ⟨A, a⟩ := B.exists_board
  obtain ⟨h, z, l⟩ := exists_pos_mul_lt p A.mass
  filter_upwards [(((Continuous.prodMk_right (1 : G)).tendsto (1 : Circle)).eventually (B.uniform z)).smallSets] with N n J _ _ θ fine ξ ξ' χ
  rw [← Divisor.mass_sum, ← Divisor.mass_sum]
  refine (mass_le_of_bound (h := Fintype.card J * h) (B := A) (by positivity) fun u k => ?_).trans (add_le_add le_rfl (by linear_combination (Fintype.card J : ℝ) * l.le))
  simp only [Divisor.sum_apply] at k ⊢
  obtain ⟨i, -, k⟩ := Finset.exists_lt_of_sum_lt (Finset.sum_const_zero.trans_lt k)
  obtain ⟨j, m⟩ := fine (wave ξ' u / wave ξ u)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine ⟨(Finset.sum_le_sum fun i _ => ?_).trans (Equiv.sum_comp (.addLeft j) _).le, a u _ (lt_min_iff.1 k).1⟩
  have := (abs_le.1 (n _ m u (wave ξ u * θ i))).1
  rw [one_mul, mul_mul_mul_comm, div_mul_cancel, ← θ.map_add_eq_mul] at this
  simp only [Divisor.inf_apply, PhaseProfile.frequency_apply, PhaseProfile.turn_apply, Equiv.coe_addLeft, ← min_add_add_right]
  exact min_le_min (by linarith) (by linarith)

end Grand.Twisted
