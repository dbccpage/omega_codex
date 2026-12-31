import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.Banach
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.OrthogonalLattices

open Filter Topology WittVector

noncomputable section
namespace ArtinSoluble.P.Bdry
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}
  {m n : ℕ} {ι : Type} [Fintype ι] {e : ι → C}

theorem emb_boundary_j (B : Boundary p C) : Emb B.j := ⟨B.norm_j, B.norm_prime_eq_inv₈⟩
theorem emb_boundary_witt (B : Boundary p C) : Emb B.wit := ⟨B.norm_witt_le_one, by rw [← map_natCast (algebraMap C B.F), norm_algebraMap', B.norm_prime_eq_inv₈]⟩

omit [Fintype ι] in
theorem Orth.toF (o : Orth p e) (B : Boundary p C) : Orth p fun i => algebraMap C B.F (e i) :=
  ⟨by simpa only [norm_algebraMap'] using o.1, by simpa only [Dist, norm_algebraMap'] using o.2⟩

theorem norm_jT_le_one (a : B.k) : ‖B.jT a‖ ≤ 1 := by rw [← B.norm_sharp, B.sharp_tiltMap_eq_teichmuller]; exact B.norm_j _

theorem root_map (f : B.k →+* B.T) (a : B.k) :
    (iterateFrobeniusEquiv B.T p n).symm (f a) = f ((iterateFrobeniusEquiv B.k p n).symm a) := by
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def, ← map_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

theorem frobenius_jT (a : B.k) : B.fr (B.jT a) = B.jT a := by
  have s : ∀ a, B.sharp (B.fr.toRingHom.comp B.jT a) = B.sharp (B.jT a) := fun a => B.ς.injective <| (B.sharp_fr _).trans <| by
    rw [B.sharp_tiltMap_eq_teichmuller, B.ς_j, frobenius_eq_map_frobenius, map_teichmuller, frobenius_def, map_pow, map_pow]
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_inv_prime_pow_zero₃ (p := p)) fun n =>
    norm_sub_of_sharp (x := B.fr.toRingHom.comp B.jT a) ?_ (norm_jT_le_one a) ?_))
  · rw [← B.norm_sharp, s, B.norm_sharp]; exact norm_jT_le_one a
  · rw [root_map, root_map, s, sub_self, norm_zero]; exact q0.le

theorem teichmuller_succ_frobenius (x : B.T) : B.tm (n + 1) (B.fr x) = B.tm n x := by
  rw [B.teichmuller_apply, pow_succ]; exact congrArg (B.tm n) (B.fr.symm_apply_apply x)

theorem tm_jT_eq_j_teichmuller (a : B.k) : B.tm n (B.jT a) = B.j (teichmuller p a) := by
  induction n with
  | zero => exact B.sharp_tiltMap_eq_teichmuller a
  | succ n ih => rw [← frobenius_jT, teichmuller_succ_frobenius, ih]

theorem bd_j (w : WittVector p B.k) : Bd n ‖B.j w‖ (WittVector.map B.jT w) := by
  have := B.ultraC
  obtain rfl | h := eq_or_ne w 0
  · simpa using Bd.zero (B := B) le_rfl
  obtain ⟨a, u, rfl⟩ := exists_eq_pow_p_mul' w h
  have : Bd n 1 (WittVector.map B.jT u.1) := fun i => term_eq.trans_le <|
    mul_le_one₀ (pow_le_one₀ q0.le q1.le) (norm_nonneg _) (norm_tm_le_one_iff.2 (root_le_one.2 (norm_jT_le_one _)))
  rw [(emb_boundary_j B).pow_mul, (emb_boundary_j B).unit]
  simpa [mul_comm] using this.mul_mon 1 a

theorem gr_j (w : WittVector p B.k) : ConvergentRingGraph n (WittVector.map B.jT w) (B.j w) := by
  have := B.ultraC
  have : ∀ k, ∃ y, ‖B.j (w - y)‖ ≤ (p : ℝ)⁻¹ ^ k ∧ ConvergentRingGraph n (WittVector.map B.jT y) (B.j y) := fun k => by
    refine ⟨_, ((emb_boundary_j B).dvd_iff.1 (dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff w k)).trans (qle k.le_succ), ?_⟩
    rw [map_sum, map_sum]
    refine ConvergentRingGraph.sum _ fun i => ?_
    generalize ((_root_.frobeniusEquiv B.k p).symm ^ i) (w.coeff i) = a
    simpa [tm_jT_eq_j_teichmuller] using (ConvergentRingGraph.one (n := n)).mul_mon (B.jT a) i
  choose y l g using this
  obtain ⟨c, t⟩ := conv_of_lim (x := WittVector.map B.jT w) g fun ε e =>
    ((tendsto_inv_prime_pow_zero₃ (p := p)).eventually_le_const e).mono fun k h => by rw [← map_sub]; exact (bd_j _).mono ((l k).trans h)
  simp only [map_sub, norm_sub_rev (B.j w)] at l
  rw [← tendsto_nhds_unique t (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm l tendsto_inv_prime_pow_zero₃))]; exact gr c

theorem ConvergentRingGraph.mem {x : WittVector p B.T} {a : C} (g : ConvergentRingGraph n x a) : (B.wit x, a) ∈ B.graph n :=
  Algebra.subset_adjoin ⟨x, g.conv, by simp only [g.eq]⟩

theorem sum_mem_graph {ι : Type} (s : Finset ι) (e : ι → C) {x : ι → B.F} {a : ι → C} (g : ∀ i, (x i, a i) ∈ B.graph n) :
    (∑ i ∈ s, algebraMap C B.F (e i) * x i, ∑ i ∈ s, e i * a i) ∈ B.graph n := by
  rw [prod_mk_sum]; exact sum_mem fun i _ => (B.graph n).mul_mem ((B.graph n).algebraMap_mem (e i)) (g i)

theorem exists_rep {x : B.F} {c : C} (h : (x, c) ∈ B.graph n) : ∃ (ι : Type) (_ : Fintype ι) (e a : ι → C) (z : ι → WittVector p B.T),
    Orth p e ∧ (∀ i, ConvergentRingGraph n (z i) (a i)) ∧ x = comb B.wit (fun i => algebraMap C B.F (e i)) z ∧ c = ∑ i, e i * a i := by
  classical
  have := B.ultraC
  rw [← Subalgebra.mem_toSubmodule, Boundary.graph, Algebra.adjoin_eq_span, Submodule.mem_span_set'] at h
  obtain ⟨N, f, g, h⟩ := h
  have : ∀ k, ∃ z a, ConvergentRingGraph n z a ∧ (g k).1 = (B.wit z, a) := fun k => by
    refine Submonoid.closure_induction ?_ ⟨1, 1, .one, by rw [map_one]; rfl⟩ ?_ (g k).2
    · rintro _ ⟨z, c, rfl⟩; exact ⟨z, _, gr c, rfl⟩
    · rintro _ _ - - ⟨z, a, g, rfl⟩ ⟨z', a', g', rfl⟩; exact ⟨_, _, g.mul g', by simp⟩
  choose z a hz eq using this
  obtain ⟨ι, _, e, o, -, sp⟩ := (emb_boundary_j B).exists_orth ((emb_boundary_j B).residue B.dense) ⊤ (fun _ => trivial) trivial (Finset.univ.image f) fun _ _ => trivial
  choose w hw using fun k => sp (f k) (by simp)
  simp only [eq, Prod.smul_mk, ← prod_mk_sum, Prod.mk.injEq, ← hw, comb_apply, Finset.sum_smul] at h
  refine ⟨ι, inferInstance, e, _, _, o, fun i => ConvergentRingGraph.sum .univ fun k => (gr_j (w k i)).mul (hz k), ?_, ?_⟩
  · rw [← h.1, Finset.sum_comm, comb_apply]
    simp only [map_sum, map_mul, B.witt_map_eq_algebraMap, Finset.mul_sum, Algebra.smul_def, mul_assoc]
  · rw [← h.2, Finset.sum_comm]
    simp only [Finset.mul_sum, smul_eq_mul, mul_assoc]

theorem graph_unique {x : B.F} {c d : C} (h : (x, c) ∈ B.graph n) (h' : (x, d) ∈ B.graph n) : c = d := by
  obtain ⟨ι, _, e, a, z, o, g, h0, hc⟩ := exists_rep (x := x - x) (c := c - d) (sub_mem h h')
  refine sub_eq_zero.1 (hc.trans (Finset.sum_eq_zero fun i _ => ?_))
  have l := (o.toF B).le (emb_boundary_witt B) z i
  rw [← h0, sub_self, norm_zero] at l
  have : z i = 0 := by_contra fun n => ((emb_boundary_witt B).exists_norm n).elim fun k h => (pow_pos q0 k).not_ge (h ▸ l)
  rw [← (g i).eq, this, ConvergentRingGraph.zero.eq, mul_zero]

theorem ι_eq {b : B.F × C} {x : B.F} {y : C} (hb : b ∈ B.graph n) (b0 : b.2 ≠ 0) (h : b * (x, y) ∈ B.graph n) : B.ι n x = y := by
  obtain ⟨d, hd, d0, h'⟩ : ∃ d ∈ B.graph n, d.2 ≠ 0 ∧ d * (x, B.ι n x) ∈ B.graph n :=
    Classical.epsilon_spec (p := fun y => ∃ b ∈ B.graph n, b.2 ≠ 0 ∧ b * (x, y) ∈ B.graph n) ⟨y, b, hb, b0, h⟩
  have k := mul_mem hd h
  rw [mul_left_comm] at k
  exact mul_left_cancel₀ d0 (mul_left_cancel₀ b0 (graph_unique (mul_mem hb h') k))

theorem ι_of_mem {x : B.F} {y : C} (h : (x, y) ∈ B.graph n) : B.ι n x = y := ι_eq (b := 1) (one_mem _) one_ne_zero (by rwa [one_mul])

theorem mem_graph_iff {x : B.F} {c : C} : (x, c) ∈ B.graph n ↔ x ∈ B.R n ∧ B.ι n x = c := by
  have : B.R n = (B.graph n).map (AlgHom.fst C B.F C) := by rw [Boundary.graph, AlgHom.map_adjoin, Set.image_image]; rfl
  rw [this]
  refine ⟨fun h => ⟨⟨_, h, rfl⟩, ι_of_mem h⟩, ?_⟩
  rintro ⟨⟨⟨x, y⟩, h, rfl⟩, e⟩
  rwa [← (ι_of_mem h).symm.trans e]

theorem R_mono : Monotone B.R := fun _ _ h => Algebra.adjoin_mono (Set.image_mono fun _ => conv_mono h)

theorem tendsto_ιW {x : WittVector p B.T} (c : B.Conv m x) : Tendsto (fun n => ‖B.ιW n x‖) atTop (𝓝 ‖B.wit x‖) := by
  have := B.ultraC
  obtain rfl | h := eq_or_ne x 0
  · simp [ConvergentRingGraph.zero.eq]
  obtain ⟨a, u, rfl⟩ := exists_eq_pow_p_mul' x h
  clear h
  induction a with
  | succ a ih =>
    rw [pow_succ, mul_right_comm] at c ⊢
    rw [map_mul, norm_mul, map_natCast, (emb_boundary_witt B).norm_p]
    refine ((ih (conv_of_mul_p c)).mul_const _).congr' ((eventually_ge_atTop m).mono fun n l => ?_)
    simp only [(gr (conv_mono l (conv_of_mul_p c))).mul_p.eq, norm_mul, B.norm_prime_eq_inv₈]
  | zero =>
    rw [pow_zero, one_mul] at c ⊢
    obtain ⟨y, e, -⟩ := exists_shift u.1
    have d0 : B.digit u.1 0 ≠ 0 := digit_nil (B := B) ▸ (u.isUnit.map constantCoeff).ne_zero
    generalize B.digit u.1 0 = d at e d0
    have cy : B.Conv m y := conv_of_mul_p (sub_eq_of_eq_add' e ▸ ((gr c).sub (.tch d)).conv)
    have t : Tendsto (fun n => ‖B.tm n d‖) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := ‖d‖)).rpow ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)) (.inl (norm_ne_zero_iff.2 d0))
      rw [Real.rpow_zero] at this
      exact this.congr fun n => ((B.teich n).normTeichmuller₂ d).symm
    obtain ⟨M, M1, Mp⟩ := exists_between (pR (p := p))
    rw [(emb_boundary_witt B).unit]
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop m, ev_bd cy M1, t.eventually_const_lt ((div_lt_one pR0).2 Mp)] with n l b h
    have g := (gr (conv_mono l cy)).mul_p
    rw [e, ((ConvergentRingGraph.tch d).add g).eq]
    exact (neq (by rw [add_sub_cancel_left]; exact (b.mul_p.norm g).trans_lt h)).symm

theorem tendsto_R {x : B.F} (h : x ∈ B.R m) : Tendsto (fun n => ‖B.ι n x‖) atTop (𝓝 ‖x‖) := by
  have := B.ultraC
  obtain ⟨ι, _, e, a, z, o, g, rfl, -⟩ := exists_rep (mem_graph_iff.2 ⟨h, rfl⟩)
  obtain rfl | hz := eq_or_ne z 0
  · simp [fun n => ι_of_mem (x := 0) (y := 0) (B.graph n).zero_mem]
  obtain ⟨i, d⟩ := (o.toF B).exists_dom (emb_boundary_witt B) hz
  have t : ∀ j, Tendsto (fun n => ‖e j * B.ιW n (z j)‖) atTop (𝓝 ‖algebraMap C B.F (e j) * B.wit (z j)‖) := fun j => by
    simpa only [norm_mul, norm_algebraMap'] using (tendsto_ιW (g j).conv).const_mul ‖e j‖
  rw [comb_apply, norm_sum_dom d]
  refine (t i).congr' ?_
  filter_upwards [eventually_ge_atTop m, (Set.toFinite {j | j ≠ i}).eventually_all.2 fun j n => (t j).eventually_lt (t i) (d j n)] with n l d
  rw [ι_of_mem (sum_mem_graph .univ e fun j => (gr (conv_mono l (g j).conv)).mem), norm_sum_dom (i := i) d]

theorem exists_den {x : B.F} (h : x ∈ B.dagger) : ∃ m b, b ∈ B.R m ∧ b * x ∈ B.R m ∧ b ≠ 0 ∧
    ∀ᶠ n in atTop, (b, B.ι n b) ∈ B.graph n ∧ B.ι n b ≠ 0 ∧ (b, B.ι n b) * (x, B.ι n x) ∈ B.graph n := by
  obtain ⟨m, b, hb, ha, b0⟩ : ∃ m b, b ∈ B.R m ∧ b * x ∈ B.R m ∧ b ≠ 0 := by
    have e := Subalgebra.coe_iSup_of_directed (R_mono (B := B)).directed_le
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 h
    rw [← e, Algebra.adjoin_eq, ← SetLike.mem_coe, e, Set.mem_iUnion] at ha hb
    obtain ⟨i, ha⟩ := ha; obtain ⟨j, hb⟩ := hb
    obtain rfl | b0 := eq_or_ne b 0
    · exact ⟨0, 1, one_mem _, by simp, one_ne_zero⟩
    exact ⟨max i j, b, R_mono le_sup_right hb, by rw [mul_div_cancel₀ _ b0]; exact R_mono le_sup_left ha, b0⟩
  refine ⟨m, b, hb, ha, b0, ?_⟩
  filter_upwards [eventually_ge_atTop m, (tendsto_R hb).eventually_ne (norm_ne_zero_iff.2 b0)] with n l h
  rw [norm_ne_zero_iff] at h
  have g := mem_graph_iff.2 ⟨R_mono l hb, rfl⟩
  have g' : (b, B.ι n b) * (x, B.ι n (b * x) / B.ι n b) ∈ B.graph n := mem_graph_iff.2 ⟨R_mono l ha, (mul_div_cancel₀ _ h).symm⟩
  exact ⟨g, h, by rwa [ι_eq g h g']⟩

theorem ev_ι_add_mul {x y : B.F} (hx : x ∈ B.dagger) (hy : y ∈ B.dagger) :
    ∀ᶠ n in atTop, B.ι n (x + y) = B.ι n x + B.ι n y ∧ B.ι n (x * y) = B.ι n x * B.ι n y := by
  obtain ⟨_, b, -, -, -, h⟩ := exists_den hx
  obtain ⟨_, d, -, -, -, k⟩ := exists_den hy
  filter_upwards [h, k] with n ⟨hb, b0, h⟩ ⟨hd, d0, k⟩
  constructor <;> refine ι_eq (mul_mem hb hd) (mul_ne_zero b0 d0) ?_
  · convert add_mem (mul_mem hd h) (mul_mem hb k) using 1
    rw [← Prod.mk_add_mk]; ring
  · convert mul_mem h k using 1
    rw [← Prod.mk_mul_mk]; ring

theorem tendsto_dagger {x : B.F} (hx : x ∈ B.dagger) : Tendsto (fun n => ‖B.ι n x‖) atTop (𝓝 ‖x‖) := by
  obtain ⟨m, b, hb, ha, b0, h⟩ := exists_den hx
  have := (tendsto_R ha).div (tendsto_R hb) (norm_ne_zero_iff.2 b0)
  rw [← norm_div, mul_div_cancel_left₀ _ b0] at this
  refine this.congr' (h.mono fun n h => ?_)
  rw [Pi.div_apply, ι_of_mem (x := b * x) h.2.2, ← norm_div, mul_div_cancel_left₀ _ h.2.1]

theorem takes_of_graph {x : B.F} {u : ℕ → C} (h : ∀ᶠ n in atTop, (x, u n) ∈ B.graph n) : B.Takes atTop x u :=
  ⟨IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 (h.exists.imp fun _ h => (mem_graph_iff.1 h).1)), h.mono fun _ => ι_of_mem⟩

end ArtinSoluble.P.Bdry
