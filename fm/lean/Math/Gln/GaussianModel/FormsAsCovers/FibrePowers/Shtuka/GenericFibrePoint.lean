import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.LowerBound
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Codes
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Refinement
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Points

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Growth Grand.Far Filter Topology Real Finset 𝔸
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {e θ u : ℝ}

structure Base.Hom (B' B : Base) where
  toFun : ℕ → ℕ
  tendsto : Tendsto toFun B'.𝒰 B.𝒰
  same : ∀ᶠ i in B'.𝒰, B.ξ (toFun i) = B'.ξ i

theorem Values.exists_countable {K : Lin} [Tensor K] [Complete K] (𝒱 : Values K (ℕ × FarPoint n)) (W : Set (ℕ × FarPoint n)) : ∃ T : Set (ℕ × FarPoint n), T.Countable ∧
    ∀ U, ∀ G ∈ generic (matrices L) n, 𝒱.Sparse e θ (T ∩ (U ×ˢ G ∩ W)) → ∃ G' ∈ generic (matrices L) n, 𝒱.Sparse e θ (U ×ˢ G' ∩ W) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝔸) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝔸))
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) 𝔸)).symm.secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) 𝔸) := Units.isEmbedding_embedProduct.secondCountableTopology
  have : Countable Motives.Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ _).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  choose S sub c dense using fun (C a β Λ : ℕ) (s : Finset (Fin Λ)) (α : Fin Λ → ℕ × (Fin n → Motives.Qbar)) => (TopologicalSpace.IsSeparable.of_separableSpace
    {g : Fin Λ → GL (Fin n) 𝔸 | letI x b : ℕ × FarPoint n := ((α b).1, ⟨g b, (α b).2⟩); (∀ b ∈ s, (x b).2.IsLinear ∧ x b ∈ W ∧ 𝒱.base (x b) = β) ∧
      ¬1 - rk (s.inf fun b => 𝒱.run a (x b)) ≤ C * exp (e * a) * 𝒱.ρ ^ a + #s * (θ * 𝒱.ρ ^ a)}).exists_countable_dense_subset
  refine ⟨⋃ (C) (a) (β) (Λ) (s) (α : Fin Λ → ℕ × _) (b), (fun g => ((α b).1, ⟨g b, (α b).2⟩)) '' S C a β Λ s α, ?_, fun U G m ⟨C, few⟩ => ?_⟩
  · (iterate 7 refine Set.countable_iUnion fun _ => ?_); exact (c ..).image _
  obtain ⟨V, v, G', g, near⟩ := eventually_prod_iff.1 <| eventually_inf_principal.1 <|
    (tendsto_generic_near (matrices L) (l := 𝓝 1 ×ˢ generic (matrices L) n ⊓ 𝓟 {q | FarPoint.IsLinear ⟨q.1 * q.2.g, q.2.α⟩}) (tendsto_inf_left tendsto_fst)
      (tendsto_inf_left tendsto_snd) (mem_inf_of_right (mem_principal_self _))).eventually_mem m
  refine ⟨_, g.and (eventually_isLinear _), C, few.mono fun a few Λ x s β mem => by_contra fun bad => ?_⟩
  obtain ⟨y, v, m⟩ := mem_closure_iff_nhds.1 (@dense C a β Λ s (fun b => ((x b).1, (x b).2.α)) (x · |>.2.g) ⟨fun b k => ⟨(mem b k).1.1.2.2, (mem b k).1.2, (mem b k).2⟩, bad⟩)
    {y | ∀ b, V (y b * (x b).2.g⁻¹)}
    (eventually_all.2 fun b => ((continuous_apply (A := fun _ => GL (Fin n) 𝔸) b).mul_const (x b).2.g⁻¹).tendsto' (fun b => (x b).2.g) 1 (mul_inv_cancel _) v)
  have ⟨good, bad⟩ := sub _ _ _ _ _ _ m
  exact bad (few Λ _ s β fun b k => ⟨⟨by simp only [Set.mem_iUnion]; exact ⟨_, _, _, _, _, _, b, y, m, rfl⟩,
    ⟨(mem b k).1.1.1, by simpa using near (v b) (mem b k).1.1.2.1 (by simpa using (good b k).1)⟩, (good b k).2.1⟩, (good b k).2.2⟩)

def Base.near (B : Base) (m : ℕ) : Set (ℕ × FarPoint n) := {p | |log (density p.2.g) - B.ξ p.1| ≤ 1 / (m + 1) ∧ IsPlain p.2}

variable {Y : FarRule L n Unit} {A : (Sht (matrices L) n).Sub Unit} (ne : A ≠ ⊤)

variable (Y u) in
abbrev values : Values (Kbar L).lin (ℕ × FarPoint n) where
  sites := Y.sites
  countable := Y.countable
  v x := (Kbar L).field.toLin (Y.val (constants L).incl (x.2.model (matrices L)))
  on x := (Kbar L).incl.on_iff.1 (((Kbar L).field.incl_toLin (x.2.intClosure_invariant (Y.invariants_val _ _))).symm ▸ Y.on_val _ _)
  ψ i := (Kbar L).flow (i * u)
  ψ_add i j X := by simp [add_mul, add_comm]
  base := Prod.fst
  ρ := 1 - rk A
  pos := corank_pos ne
  le_one := by simp

theorem incl_v (x) : (Kbar L).incl ((values u Y ne).v x) = Y.val (constants L).incl (x.2.model (matrices L)) := (Kbar L).field.incl_toLin (x.2.intClosure_invariant (Y.invariants_val _ _))

theorem incl_run (a x) : (Kbar L).incl ((values u Y ne).run a x) = ((values u Y ne).copies a).far (matrices L) (fun i => i * u) x.2 := by
  rw [Values.run, Factors.map_join]
  exact congrArg _ (funext fun i => ((Kbar L).incl_flow ..).trans (by rw [incl_v]; simpa using Y.frob_val x.2 (i * u) 0))

variable [NeZero n] (gives : Y.Gives A)
include gives

theorem exists_not_sparse (B : Base) (fin : Sht.FiniteOnLegs A) {g : ℝ} (u0 : 0 ≤ u) (e0 : 0 ≤ e) (lt : 2 * u + e < g)
    (h : ∀ a : ℕ, g * a ≤ ent (Sht.consts _ n) ((Sht.scaling _ n).run (sys ⊤ A) u.exp a)) :
    ∃ θ > 0, θ ≤ 1 ∧ ∀ m, ∀ U ∈ B.𝒰, ∀ G ∈ generic (matrices L) n, ¬(values u Y ne).Sparse e θ (U ×ˢ G ∩ B.near m) := by
  obtain ⟨j, near, j0⟩ := ((((((tendsto_const_div_atTop_nhds_zero_nat (21 : ℝ)).add_const 1).pow 2).mul_const (2 * u + e)).eventually_lt_const (u := g)
    (by simpa)).and (eventually_gt_atTop 0)).exists
  replace near : (21 + j) ^ 2 * (2 * u + e) < j ^ 2 * g := (mul_lt_mul_of_pos_left near (by positivity)).trans_eq' (by field_simp)
  obtain ⟨θ, θ0, θ1, small⟩ := ((eventually_le_nhds one_pos).and (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (g := fun _ => j ^ 2 * g)
    (f := fun θ : ℝ => (21 + j) ^ 2 * (2 * u + e + 5 * θ) + 32 * j ^ 4 * -log (1 - rk A) * θ) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ⟨θ / 2, half_pos θ0, by linarith, fun m U mem G gen ⟨C, N, N0, few⟩ => ?_⟩
  obtain ⟨t, ⟨le, big, long⟩, t0⟩ := (((tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero N0))).eventually
    ((ent_le_of_counts gives ne fin j0).and ((eventually_ge_atTop θ⁻¹).and ((tendsto_id.atTop_mul_const (sub_pos.2 small)).eventually_gt_atTop
      (2 + (21 + j) ^ 2 * (log ((⌊(1 / (m + 1 : ℝ))⁻¹⌋₊ + 1) * (C + 1)) - 5 * log θ)))))).and (eventually_ne_atTop 0)).exists
  have a0 := mul_ne_zero N0 t0
  replace few := few _ a0 (dvd_mul_right ..)
  dsimp only [Function.comp, id] at le big long
  generalize N * t = a at *
  have := NeZero.mk a0
  obtain ⟨G', gen', count⟩ := counts_of_frequently (Y := Y) ((values u Y ne).copies a) gives ne (ξ := fun i : Fin a => i * u)
    (ν := C * exp (e * a) * (1 - rk A) ^ a) (fun _ => by dsimp; positivity)
    (Nat.one_div_pos_of_nat (n := m)) (mul_pos (half_pos θ0) (pow_pos (corank_pos ne) a)) gen <| B.tendsto.frequently <| Eventually.frequently <| mem_of_superset mem fun i k Λ x h => by
      simpa only [← (Kbar L).incl.rk_eq, Hom.map_finsetInf, incl_run ne, card_fin] using few Λ (i, x ·) univ i fun b _ => ⟨⟨⟨k, (h b).1⟩, (h b).2⟩, rfl⟩
  have one := one_le_exp (mul_nonneg e0 a.cast_nonneg)
  have := le ((values u Y ne).copies a) (ξ := fun i => i * u) (u := a * u) (ν := (⌊(1 / (m + 1 : ℝ))⁻¹⌋₊ + 1) * (C + 1) * exp (e * a)) (by simp)
    (fun i => ⟨by positivity, by grw [i.2.le]⟩) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) (by simp)) one)
    (inv_le_of_inv_le₀ θ0 big) θ1 ⟨G', gen', fun Λ => (count Λ).mono fun X count x h => (count x h).trans <| by
      have := corank_pos ne
      rw [Fintype.card_fin]; linear_combination (⌊(1 / (m + 1 : ℝ))⁻¹⌋₊ + 1) * (1 - rk A) ^ a * ((half_le_self θ0.le).trans (θ1.trans one))⟩
  grw [log_mul (by positivity) (by positivity), log_exp, Fintype.card_fin, exp_nat_mul,
    show ∏ i : Fin a, sys ⊤ (Sht.flow _ n (i * u) A) = (Sht.scaling _ n).run (sys ⊤ A) u.exp a by simp [Scaling.run, prod_range], Scaling.run_run _ u.exp_pos, ← h] at this
  push_cast at this
  linarith [mul_le_mul_of_nonneg_left (log_le_linear θ0 (show (0 : ℝ) < a by positivity)) (sq_nonneg (21 + j : ℝ))]

theorem emb_values {B : Base} (x : B.Point L n) (f : ℕ → ℕ) : x.emb A = ulim B.𝒰 fun i => (values u Y ne).v (f i, x.pt i) :=
  ((Kbar L).incl.upow B.𝒰).isometry.injective <| (x.incl_emb A).trans <| (gives x.generic.isGeneric).trans <| (Y.ultralimit_val_eq_val_comp ..).symm.trans <| by
    have e (v : ℕ → (Kbar L).lin.Sub Unit) : (Kbar L).incl.upow B.𝒰 (ulim _ v) = ulim B.𝒰 fun i => (Kbar L).incl (v i) := by simp
    rw [e]; exact congrArg _ (funext fun i => (incl_v (u := u) ne (f i, x.pt i)).symm)

include ne in
theorem exists_fast_plain (B₀ : Base) (fin : Sht.FiniteOnLegs A) {g : ℝ} (u0 : 0 ≤ u) (e0 : 0 ≤ e) (lt : 2 * u + e < g)
    (h : ∀ a : ℕ, g * a ≤ ent (Sht.consts _ n) ((Sht.scaling _ n).run (sys ⊤ A) u.exp a)) :
    ∃ (B : Base) (_ : B.Hom B₀) (x : B.Point L n), (∀ᶠ i in B.𝒰, IsPlain (x.pt i)) ∧ Fast (B.base L) (fun a => sysMap x.emb ((Sht.scaling _ n).run (sys ⊤ A) u.exp a)) e := by
  obtain ⟨e', l, l'⟩ := exists_between (lt_sub_iff_add_lt'.2 lt)
  obtain ⟨θ, θ0, θ1, many⟩ := exists_not_sparse ne gives B₀ fin u0 (e0.trans l.le) (lt_sub_iff_add_lt'.1 l') h
  choose T c witness using fun m => (values u Y ne).exists_countable (L := L) (e := e') (θ := θ) (B₀.near m)
  have basis := ((B₀.𝒰.toFilter.basis_sets.prod (generic (matrices L) n).basis_sets).inf
    (Metric.nhds_basis_closedBall_inv_nat_succ (x := (0 : ℝ)) |>.comap fun p : ℕ × FarPoint n => log (density p.2.g) - B₀.ξ p.1)).inf_principal {p | IsPlain p.2}
  obtain ⟨f, 𝒰, t, many⟩ := Values.exists_ultrafilter (𝒱 := values u Y ne) (e := e') (θ := θ)
    (l := B₀.𝒰.toFilter ×ˢ generic (matrices L) n ⊓ comap (fun p => log (density p.2.g) - B₀.ξ p.1) (𝓝 0) ⊓ 𝓟 {p | IsPlain p.2}) (Set.countable_iUnion c) fun S mem few => by
    obtain ⟨⟨⟨U, G⟩, m⟩, ⟨⟨a, b⟩, -⟩, sub⟩ := basis.mem_iff.1 mem
    obtain ⟨G, b, few⟩ := witness m U G b (few.mono fun p h => ⟨Set.mem_iUnion_of_mem m h.1, sub ⟨⟨h.2.1, mem_closedBall_zero_iff.2 h.2.2.1⟩, h.2.2.2⟩⟩)
    exact many m U a G b few
  obtain ⟨η, η0, sparse⟩ := (values u Y ne).exists_sparse e0 l θ0 θ1
  rw [tendsto_inf, tendsto_inf, tendsto_comap_iff, tendsto_principal] at t
  obtain ⟨t, plain⟩ := t
  let B : Base := ⟨𝒰, _, B₀.tendsto.comp t.1.fst⟩
  let x : B.Point L n := ⟨(f · |>.2), t.1.snd, t.2⟩
  refine ⟨B, ⟨_, t.1.fst, .of_forall fun _ => rfl⟩, x, plain, η / 2, half_pos η0, -1, sparse.mono fun a sparse => not_lt.1 fun few => ?_⟩
  have eq : sysMap x.emb ((Sht.scaling _ n).run (sys ⊤ A) u.exp a) = sys ⊤ (ulim B.𝒰 fun i => (values u Y ne).run a (f i)) := by
    trans sys ⊤ (((values u Y ne).copies a).join fun i => x.emb ((Sht.scaling _ n).emb (u.exp ^ i.1) A))
    · rw [Factors.sys_join _ fun _ => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ gives.on)]; simp [Scaling.run, prod_range]
    · simp only [x.emb_flow, emb_values (u := u) ne gives x (f · |>.1)]; simp [Values.run, Factors.join, Base.flow, x]
  have o := eq ▸ over_emb (k := B.base L) (σ := x.emb) (by rintro _ _ _ ⟨C, -, rfl⟩; exact B.consts_le ⟨C, trivial, (x.emb_const C).symm⟩)
    ((Sht.scaling _ n).over_run (over_top.2 ne) u.exp a)
  have rank := congr(Sys.rank $eq)
  simp only [rank_sysMap, Scaling.rank_run, Sys.rank_sys, Count.excess_top_eq_one_sub_rk] at rank
  obtain ⟨_, m, co, sh⟩ := hasRelations_top.1 (hasRelations_of_above o (x := e * a + -1) (η := η / 2) (by rw [← eq]; exact few.le))
  obtain ⟨Z, rfl⟩ := B.base_iff.1 m
  have R := pow_pos (corank_pos ne) a
  rw [← rank] at co sh
  refine many _ ((((tendsto_rk_ultralimit B.𝒰 _).const_sub 1).eventually_le_const (rank.symm.trans_lt (lt_two_mul_self R))).and <|
    (((tendsto_rk_ultralimit B.𝒰 _).const_sub 1).eventually_le_const (u := exp (e * a) * (1 - rk A) ^ a) (co.trans_lt (by gcongr exp ?_ * _; simp))).and <|
      (tendsto_exc_ultralimit B.𝒰 _ _).eventually_le_const (sh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self η0) R))) (sparse _ (Set.forall_mem_image.2 fun _ h => h.1) fun β => ?_)
  by_cases small : 1 - rk (Z (B₀.ξ β)) ≤ exp (e * a) * (1 - rk A) ^ a
  · exact ⟨_, small, by rintro _ ⟨i, m, rfl⟩ rfl; exact m.2.2⟩
  · exact ⟨⊤, by rw [← Count.excess_top_eq_one_sub_rk, excess_self₃]; positivity, by rintro _ ⟨i, m, rfl⟩ rfl; exact absurd m.2.1 small⟩

include ne in
theorem exists_fast (B₀ : Base) (fin : Sht.FiniteOnLegs A) {g : ℝ} (u0 : 0 ≤ u) (e0 : 0 ≤ e) (lt : 2 * u + e < g)
    (h : ∀ a : ℕ, g * a ≤ ent (Sht.consts _ n) ((Sht.scaling _ n).run (sys ⊤ A) u.exp a)) :
    ∃ (B : Base) (_ : B.Hom B₀) (x : B.Point L n), Fast (B.base L) (fun a => sysMap x.emb ((Sht.scaling _ n).run (sys ⊤ A) u.exp a)) e :=
  let ⟨B, hom, x, _, f⟩ := exists_fast_plain ne gives B₀ fin u0 e0 lt h; ⟨B, hom, x, f⟩

end FormsAsCovers.Powers.Shtuka
