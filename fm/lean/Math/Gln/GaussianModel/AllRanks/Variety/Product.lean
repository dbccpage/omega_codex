import Gln.GaussianModel.AllRanks.Variety.FreePolytopes
import Gln.GaussianModel.AllRanks.Variety.Amalgam
import Gln.GaussianModel.AllRanks.Variety.Rays
import Gln.GaussianModel.AllRanks.Families.Product.Main
import Gln.GaussianModel.AllRanks.Toric.Exactness

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open Grand.ParametrisedFamilies (pair)
open Toric (lin seg)
open scoped Pointwise

variable {I K F F' G E E' : Type} [OpField K] [OpField F] [OpField F'] [OpField G] [Consts K F] [Consts K F'] [Consts K G] [AddCommGroup E] [Module ℚ E]
  [AddCommGroup E'] [Module ℚ E'] {d d' : ℕ} {Λ r r' : ℝ} {U : Ultrafilter I} {κ κ' : I → ℕ}

theorem DimLe.image {A B : I → Set F} (h : DimLe K U κ A B r) (i : F →ₒ G) (c : ∀ a, i (emb K F a) = emb K G a) : DimLe K U κ (i '' A ·) (i '' B ·) r :=
  fun Λ p ε q => (h Λ p ε q).mono fun _ => le_trans (mul_le_mul_of_nonneg_left (excess_image_le (.id K) i.toRingHom c ..) p.le)

theorem dimLe_image_oddEmbedding_iff {A B : I → Set F} (a : ∀ i, (A i).Finite) (b : ∀ i, (B i).Finite) : DimLe K U κ (od '' A ·) (od '' B ·) r ↔ DimLe K U κ A B r := by
  simp only [DimLe, excess_image_oddEmbedding (a _) (b _)]

theorem DimLe.tens {A B A' B' : I → Set F} (h : DimLe K U κ A B r) (k : DimLe K U κ' A' B' r') (p : 0 ≤ r) (p' : 0 ≤ r') :
    DimLe K U (κ * κ') (fun i => tens (A i) (A' i)) (fun i => tens (B i) (A' i) ∪ tens (A i) (B' i)) (r * r') := .of_near (by positivity) fun ε q => by
  obtain ⟨δ, l, z, s⟩ := ((((by fun_prop : Continuous fun δ => (r + δ) * (r' + δ)).continuousWithinAt (s := Ioi 0) (x := 0)).eventually_le_const
    (u := r * r' + ε) (by simpa)).and (Ioo_mem_nhdsGT (half_pos q))).exists
  filter_upwards [h.near z, k.near z] with i ⟨y, n, h⟩ ⟨y', n', k⟩
  obtain ⟨w, a, b, nw⟩ := exists_ideal_sup K (ev y) (od y')
  refine ⟨w, by simp at nw; linarith, (Rk_tens_le_of_span (Y := span Kᵐᵒᵖ (B i) ⊔ ideal K y) (fun x m v n => ?_) (fun x n v m => ?_) k).trans ?_⟩
  · obtain ⟨s, i, t, j, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, add_mul]
    exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => subset_span (.inl (mul_mem_tens m n))) i) (a ((map_dvd ev j).mul_right _))
  · obtain ⟨s, i, t, j, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, mul_add]
    exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => mul_oddEmbedding_mem_of_mem_span (fun _ n => subset_span (.inr (mul_mem_tens m n))) i) n)
      (b ((commute_evenEmbedding_oddEmbedding x t).eq ▸ (map_dvd od j).mul_right _))
  · grw [h, ← ENNReal.ofReal_mul (by positivity), ← l]; exact ENNReal.ofReal_le_ofReal (by simp; linarith)

structure Pads.Hom (X : Pads K E) (Y : Pads K E') (f : E →+ E') where
  hom : X.F →ₒ Y.F
  const (a : K) : hom (emb K _ a) = emb K _ a
  x (φ) : hom (X.x φ) = Y.x (f φ)
  mem {D : Val E → ℝ} {s : X.Lim} : s ∈ X.𝒜 D → UltraPower.map late hom s ∈ Y.𝒜 fun G => D (G.comp f)

namespace Pads

variable {X : Pads K E} {D D' : Val E → ℝ}

variable (X) in
def dim (D : Val E → ℝ) : ℝ := (Rk (X.space D) ⊥).toReal

theorem Axioms.Rk_eq (h : X.Axioms) {Z} (l : Z ≤ X.space D) : (Rk (X.space D) Z).toReal = X.dim D - (Rk Z ⊥).toReal := by
  have f := Rk_ne_top (h.fg_space D)
  rw [dim, ← Rk.add_of_le l bot_le, ENNReal.toReal_add (f _) (ne_top_of_le_ne_top (f _) (Rk.mono_left l)), add_sub_cancel_right]

theorem Axioms.tendsto_dim (h : X.Axioms) (D) : Tendsto (fun t : ℝ => X.dim (D + t • X.H)) (𝓝[>] 0) (𝓝 (X.vol D)) :=
  tendsto_const_nhds.squeeze' (h.tendsto_vol D) (eventually_mem_nhdsWithin.mono fun _ p =>
    ENNReal.toReal_mono (Rk_ne_top (h.fg_space _) _) (Rk.mono_left (X.Γ_le_space p fun _ => le_rfl)))
      (.of_forall fun _ => ENNReal.toReal_mono (Rk_ne_top (h.fg_Γ _) _) (Rk.mono_left (X.space_le_Γ _)))

theorem Axioms.dimLe_sub (h : X.Axioms) (l : X.space D ≤ X.space D') : DimLe K iteratedPairUltrafilter (X.κ ·.2) (X.pad D' ·.2) (X.pad D ·.2) (X.dim D' - X.dim D) := by
  rw [← dimLe_image_oddEmbedding_iff (fun _ => X.finite_pad ..) fun _ => X.finite_pad .., dim.eq_1 X D, ← h.Rk_eq l]
  refine Ambient.dimLe_of_Rk (fun _ => X.κ_pos _) (fun _ => (X.finite_pad ..).image _) (fun _ => (X.finite_pad ..).image _) (h.dimLe D').choose_spec (by simp) ?_
  rw [ENNReal.ofReal_toReal (Rk_ne_top (h.fg_space _) _), space_eq, space_eq]

@[simp] theorem pad_neg (i) : X.pad (-1) i = ∅ := eq_empty_of_forall_notMem <| by rintro _ ⟨_, ⟨_, m, -⟩, -⟩; exact absurd (m.2 0) (by simp)

@[simp] theorem space_neg : X.space (-1) = ⊥ := by simpa only [space_eq, pad_neg, image_empty] using Ambient.of_empty

@[simp] theorem dim_neg : X.dim (-1) = 0 := by simp [dim]

theorem Axioms.price_exists_eventually_excess_pad_le (h : X.Axioms) (D) {ε} (p : 0 < ε) : ∃ Λ ≥ 1, ∀ᶠ i in late, excess K (X.κ i * Λ) (od '' X.pad D i) ∅ ≤ ε := by
  obtain ⟨r, k⟩ := h.dimLe D
  obtain ⟨Λ, a, b⟩ := exists_ge_ge 1 ((r + 1) / ε)
  refine ⟨Λ, a, (eventually_pair_iff_eventually_eventually.1 (k Λ (by positivity) 1 one_pos)).exists.choose_spec.mono fun i l => ?_⟩
  exact le_of_mul_le_mul_left (l.trans ((div_le_iff₀ p).1 b)) (by positivity)

variable (X) in
theorem exists_le (p : IsPolytope D) : ∃ n : ℕ, D ≤ (n : ℝ) • X.H := by
  obtain ⟨s, -, h⟩ := isPolytope_iff.1 p
  choose c z k using X.absorbs
  refine ⟨⌈∑ φ ∈ s, c φ⌉₊, fun G => ?_⟩
  obtain ⟨φ, m, e⟩ := h G
  exact e ▸ (k φ G).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun φ _ => (z φ).le) m).trans (Nat.le_ceil _)) (X.H_nonneg G))

variable (X) in
theorem Γ_le_iSup (p : IsPolytope D) {t : ℝ} (z : 0 < t) : X.Γ D ≤ ⨆ u ∈ Toric.points D, X.Γ (lin u + t • X.H) := by
  obtain ⟨n, q, l⟩ := (tendsto_inv_nat.eventually (Ioo_mem_nhdsGT (half_pos z))).exists
  obtain ⟨s, sub, h⟩ := X.exists_cover (D + (n : ℝ)⁻¹ • X.H) q
  have e : s.sup (fun φ => X.space (lin φ + (n : ℝ)⁻¹ • X.H)) = Ambient.of K _ _ fun q => ⋃ φ ∈ s, od '' X.pad (lin φ + (n : ℝ)⁻¹ • X.H) q.2 := by
    classical
    clear sub h
    induction s using Finset.induction with
    | empty => simpa using Ambient.of_empty.symm
    | insert _ _ _ i => rw [Finset.sup_insert, i]; simp only [Finset.set_biUnion_insert, space_eq, Ambient.of, image_union, Submodule.span_union, Ambient.lim_sup]
  refine (X.Γ_le_space (D' := D + (n : ℝ)⁻¹ • X.H) q fun _ => le_rfl).trans (le_trans ?_ (e.ge.trans (Finset.sup_le fun φ m => ?_)))
  · rw [space_eq]
    refine Ambient.of_le_of fun ε z => (tendsto_snd_pairFilter.eventually ((eventually_all_finset s).2 fun φ _ => X.mem_grid φ)).mono fun i g =>
      (excess_eq_zero ?_).trans_le z.le
    rintro _ ⟨_, ⟨_, ⟨ψ, m, rfl⟩, b, j, rfl⟩, rfl⟩
    obtain ⟨φ, k, l⟩ := h ψ m.2
    exact subset_span (mem_biUnion k ⟨_, ⟨_, ⟨ψ, ⟨m.1, fun G => by simpa [add_comm] using l G⟩, rfl⟩, b, j, rfl⟩, rfl⟩)
  obtain ⟨u, i, v, j, rfl⟩ := (Toric.points_add p (X.isPolytope_narrow n)).le (sub φ m)
  exact le_iSup₂_of_le u i ((X.space_le_Γ _).trans (X.Γ_mono fun G => by have := j G; simp at this ⊢; nlinarith [X.H_nonneg G]))

end Pads

theorem vol_smul (X : Variety K E d) {D} (p : IsPolytope D) {q : ℚ} (z : 0 ≤ q) : X.vol ((q : ℝ) • D) = q ^ d * X.vol D := by
  rw [X.vol_eq p, X.vol_eq (p.ratCast_smul z), Chow.of_ratCast_smul p.toric, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]

structure Product (X : Pads K E) (X' : Pads K E') where
  G : Type
  [field : OpField G]
  [consts : Consts K G]
  [points : HasPoints K G]
  inl : X.F →ₒ G
  inr : X'.F →ₒ G
  inl_emb (a) : inl (emb K _ a) = emb K G a
  inr_emb (a) : inr (emb K _ a) = emb K G a
  le {V V'} {Λ Λ' t : ℝ} : V.Finite → V'.Finite → 0 < Λ → 0 < Λ' → t ∈ Ioo 0 1 →
    excess K Λ V ∅ ≤ excess K (t * (Λ * Λ')) (tens (inl '' V) (inr '' V')) ∅ + (1 - excess K Λ' V' ∅) / (1 - t)

namespace Product

attribute [instance] field consts points

variable {X : Pads K E} {X' : Pads K E'} (P : Product X X') {D B : Val E → ℝ} {D' B' : Val E' → ℝ}

instance instNonempty : Nonempty (Product X X') :=
  let ⟨G, _, _, _, i, _, a, b, l⟩ := exists_product K X.F X'.F
  ⟨G, i, emb X'.F G, a, b, fun f f' p p' t => (l _ f _ p).trans (le_excess_tens b (f.image i) f' p p' t)⟩

omit [Module ℚ E] [Module ℚ E'] in
theorem smul_pair (t : ℝ) : t • pair D D' = pair (t • D) (t • D') := funext fun _ => mul_add ..

omit [Module ℚ E] [Module ℚ E'] in
theorem pair_add : pair D D' + pair B B' = pair (D + B) (D' + B') := funext fun _ => add_add_add_comm ..

theorem excess_inl (S T) : excess K Λ (P.inl '' S) (P.inl '' T) ≤ excess K Λ S T := excess_image_le (.id K) P.inl.toRingHom P.inl_emb S T

theorem excess_inr (S T) : excess K Λ (P.inr '' S) (P.inr '' T) ≤ excess K Λ S T := excess_image_le (.id K) P.inr.toRingHom P.inr_emb S T

theorem excess_pair {Λ'} (p : 0 ≤ Λ') (S T S' T') : excess K (Λ * Λ') (tens (tens (P.inl '' S) (P.inr '' S')) (tens (P.inl '' T) (P.inr '' T'))) ∅ ≤
    excess K Λ (tens S T) ∅ + excess K Λ' (tens S' T') ∅ := by
  grw [← P.excess_inl, ← P.excess_inr, image_empty P.inr, ← excess_tens_le p]
  simpa [image_tens] using (excess_middle (K := K) (Λ := Λ * Λ') (P.inl '' S) (P.inr '' S') (P.inl '' T) (P.inr '' T') ∅ ∅ ∅ ∅).le

abbrev pads : Pads K (E × E') where
  F := P.G
  finite := have := X.finite; have := X'.finite; inferInstance
  x := ⟨fun φ => ev (P.inl (X.x φ.1)) * od (P.inr (X'.x φ.2)), by simp, fun _ _ => by
    simpa [AddChar.map_add_eq_mul] using (commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm ..⟩
  smul_x g φ := by simp only [AddChar.coe_mk, ← map_ev, ← map_oddEmbedding, Pads.ev_x, Pads.oddEmbedding_variety_scalar, smul_mul', ← map_smul, Pads.smul_x]
  H := pair X.H X'.H
  polytope := (X.polytope.comp _).fun_add (X'.polytope.comp _)
  absorbs φ := let ⟨c, p, h⟩ := X.absorbs φ.1; let ⟨c', p', k⟩ := X'.absorbs φ.2
    ⟨c + c', add_pos p p', fun G => (Grand.ParametrisedFamilies.val_prod G φ).trans_le <| (add_le_add (h (G.comp (.inl E E'))) (k (G.comp (.inr E E')))).trans <| by
      rw [pair]; nlinarith [X.H_nonneg (G.comp (.inl E E')), X'.H_nonneg (G.comp (.inr E E'))]⟩
  grid i := (X.grid i).prod (X'.grid i)
  mem_grid φ := (X.mem_grid φ.1).and (X'.mem_grid φ.2)
  finite_grid i D := ((X.finite_grid i (D <| ·.coprod 0)).prod (X'.finite_grid i (D <| .coprod 0 ·))).subset fun φ m =>
    ⟨⟨m.1.1, fun G => by simpa using m.2 (G.coprod 0)⟩, m.1.2, fun G => by simpa using m.2 (.coprod 0 G)⟩
  base i := tens (P.inl '' X.base i) (P.inr '' X'.base i)
  finite_base i := finite_tens ((X.finite_base i).image _) ((X'.finite_base i).image _)
  κ i := X.κ i * X'.κ i
  κ_pos i := mul_pos (X.κ_pos i) (X'.κ_pos i)
  κ_top := tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (X'.κ_pos i)) X.κ_top

theorem tens_subset_pad (i) : tens (P.inl '' X.pad D i) (P.inr '' X'.pad D' i) ⊆ P.pads.pad (pair D D') i := tens_subset.2 <| by
  rintro _ ⟨_, ⟨_, ⟨φ, m, rfl⟩, b, j, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨ψ, n, rfl⟩, c, k, rfl⟩, rfl⟩
  exact ⟨_, ⟨(φ, ψ), ⟨⟨m.1, n.1⟩, fun G => (Grand.ParametrisedFamilies.val_prod G _).trans_le (add_le_add (m.2 (G.comp (.inl E E'))) (n.2 (G.comp (.inr E E'))))⟩, rfl⟩,
    _, mul_mem_tens ⟨b, j, rfl⟩ ⟨c, k, rfl⟩, by simpa using (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm ..⟩

theorem pad_eq (z : D 0 = 0) (z' : D' 0 = 0) (i) : P.pads.pad (pair D D') i = tens (P.inl '' X.pad D i) (P.inr '' X'.pad D' i) := by
  refine subset_antisymm ?_ (P.tens_subset_pad i)
  rintro _ ⟨_, ⟨φ, m, rfl⟩, _, ⟨_, ⟨_, ⟨b, j, rfl⟩, rfl⟩, _, ⟨_, ⟨c, k, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  exact mem_tens.2 ⟨_, ⟨_, ⟨_, ⟨φ.1, ⟨m.1.1, fun G => by simpa [pair, z'] using m.2 (G.coprod 0)⟩, rfl⟩, b, j, rfl⟩, rfl⟩,
    _, ⟨_, ⟨_, ⟨φ.2, ⟨m.1.2, fun G => by simpa [pair, z] using m.2 (.coprod 0 G)⟩, rfl⟩, c, k, rfl⟩, rfl⟩, by simpa using (commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm ..⟩

theorem space_eq (p : IsPolytope D) (p' : IsPolytope D') :
    P.pads.space (pair D D') = Ambient.of K _ _ fun q => od '' tens (P.inl '' X.pad D q.2) (P.inr '' X'.pad D' q.2) := by
  simp only [Pads.space_eq, P.pad_eq p.toric.map_zero p'.toric.map_zero]

theorem space_mono (l : D ≤ B) (l' : D' ≤ B') : P.pads.space (pair D D') ≤ P.pads.space (pair B B') := P.pads.space_mono fun _ => add_le_add (l _) (l' _)

theorem isStable {v v'} (p : IsPolytope D) (p' : IsPolytope D') (s : IsStable K late X.κ (X.pad D) v) (s' : IsStable K late X'.κ (X'.pad D') v') (z : 0 < v)
    (z' : 0 < v') : IsStable K late P.pads.κ (P.pads.pad (pair D D')) (v * v') := fun Λ q => by
  simp only [P.pad_eq p.toric.map_zero p'.toric.map_zero]
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · obtain ⟨c, lt, m⟩ := ((((by fun_prop : Continuous fun c => min 1 (c * (v * v') / Λ)).continuousWithinAt (s := Iio 1) (x := 1)).eventually_const_lt
      (u := a) (by simpa using l)).and (Ioo_mem_nhdsLT one_pos)).exists
    have c0 := m.1
    have w : 0 < min 1 (c * (v * v') / Λ) := by positivity
    filter_upwards [(((s v z).sub (((s' v' z').const_sub 1).div_const (1 - c))).const_mul (min 1 (c * (v * v') / Λ))).eventually_const_lt
      (u := a) (by simpa [z.ne', z'.ne'] using lt)] with i l
    have := X.κ_pos i; have := X'.κ_pos i
    refine l.trans_le ((le_inv_mul_iff₀ w).1 ((sub_le_iff_le_add.2 (P.le (X.finite_pad ..) (X'.finite_pad ..) (by positivity) (by positivity) m)).trans ?_))
    grw [excess_le_mul ((one_le_inv₀ w).2 (min_le_left ..))]
    refine mul_le_mul_of_nonneg_left (excess_mono ?_ subset_rfl subset_rfl) (by positivity)
    grw [le_mul_inv_iff₀ w, min_le_right]; exact le_of_eq (by push_cast; field_simp)
  obtain l | l := min_lt_iff.1 l
  · exact .of_forall fun _ => excess_le_one.trans_lt l
  rw [div_lt_iff₀ q] at l
  filter_upwards [((IsStable.dimLe s).image _ P.inl_emb).tens ((IsStable.dimLe s').image _ P.inr_emb) z.le z'.le Λ q _ (half_pos (sub_pos.2 l))] with i k
  simp only [image_empty, empty_tens, tens_empty, union_self, Pi.mul_apply] at k
  exact lt_of_mul_lt_mul_left (k.trans_lt (by linarith)) q.le

variable (h : X.Axioms) (h' : X'.Axioms)
include h h'

theorem tendsto_pair : Tendsto (fun N => tens (P.inl '' N.1) (P.inr '' N.2)) (X.sections D ×ˢ X'.sections D') (P.pads.sections (pair D D')) := by
  obtain ⟨f, a⟩ := X.tendsto_sections.1 (tendsto_id (x := X.sections D))
  obtain ⟨f', a'⟩ := X'.tendsto_sections.1 (tendsto_id (x := X'.sections D'))
  refine P.pads.tendsto_sections.2 ⟨(f.prod_mk f').mono fun _ h => finite_tens (h.1.image _) (h.2.image _), fun t p ε q => ?_⟩
  obtain ⟨Λ, l, b⟩ := h.price_exists_eventually_excess_pad_le (D + (2 * t) • X.H) (ε := ε / 5) (by positivity)
  obtain ⟨Λ', l', b'⟩ := h'.price_exists_eventually_excess_pad_le (D' + (2 * t) • X'.H) (ε := ε / 5) (by positivity)
  filter_upwards [(a t p (ε / 5 / Λ') (by positivity)).prod_mk (a' t p (ε / 5 / Λ) (by positivity))] with ⟨N, N'⟩ ⟨a, a'⟩
  filter_upwards [a, a', b, b'] with i a a' b b'
  have z : (t • X.H) 0 = 0 ∧ (t • X'.H) 0 = 0 := by simp [X.polytope.toric.map_zero, X'.polytope.toric.map_zero]
  simp only [Pads.defect, smul_pair, pair_add, P.pad_eq z.1 z.2, id, ← one_tens] at a a' b b' ⊢
  grw [← P.tens_subset_pad, show (1 : Set P.G) = tens (P.inl '' 1) (P.inr '' 1) by simp [tens, singleton_one], excess_middle]
  simp only [← image_tens]
  generalize tens N _ = S, tens N' _ = S', tens 1 (X.pad _ i) = T, tens 1 (X'.pad _ i) = T' at *
  have x := excess_tens_le (K := K) (Λ := X.κ i / Λ') (Λ' := X'.κ i * Λ') (by positivity) (P.inl '' S) (P.inl '' T) (P.inr '' S')
  have y := excess_tens_le' (K := K) (Λ := X'.κ i / Λ) (Λ' := X.κ i * Λ) (by positivity) (P.inr '' S') (P.inr '' T') (P.inl '' T)
  grw [← image_empty P.inr, excess_inl, excess_inr, excess_le_mul l' (S := S), div_mul_cancel₀ _ (by positivity), a, excess_triangle S' T', b',
    excess_mono (le_mul_of_one_le_right (X'.κ i).cast_nonneg l') (subset_refl S') subset_rfl, a', div_le_self (by positivity) l] at x
  grw [← image_empty P.inl, excess_inl, excess_inr, excess_le_mul l (S := S'), div_mul_cancel₀ _ (by positivity), a', b] at y
  grw [excess_triangle _ (tens (P.inl '' T) (P.inr '' S'))]
  convert add_le_add x y using 2 <;> push_cast <;> field_simp; ring

theorem Rk_le (z : D 0 = 0) (z' : D' 0 = 0) (l : X.space B ≤ X.space D) (l' : X'.space B' ≤ X'.space D') :
    (Rk (P.pads.space (pair D D')) (Ambient.of K _ _ (fun q => od '' tens (P.inl '' X.pad B q.2) (P.inr '' X'.pad D' q.2)) ⊔
      Ambient.of K _ _ fun q => od '' tens (P.inl '' X.pad D q.2) (P.inr '' X'.pad B' q.2))).toReal ≤ (X.dim D - X.dim B) * (X'.dim D' - X'.dim B') := by
  have p : 0 ≤ X.dim D - X.dim B := ENNReal.toReal_nonneg.trans_eq (h.Rk_eq l)
  have p' : 0 ≤ X'.dim D' - X'.dim B' := ENNReal.toReal_nonneg.trans_eq (h'.Rk_eq l')
  have f D D' i := finite_tens ((X.finite_pad D i).image P.inl) ((X'.finite_pad D' i).image P.inr)
  have := Ambient.Rk_of_le ((dimLe_image_oddEmbedding_iff (fun _ => f ..) fun _ => (f ..).union (f ..)).2
    (((h.dimLe_sub l).image _ P.inl_emb).tens ((h'.dimLe_sub l').image _ P.inr_emb) p p'))
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg p p') ?_
  simpa only [Pads.space_eq, P.pad_eq z z', Ambient.of, image_union, Submodule.span_union, Ambient.lim_sup] using! this

theorem axioms : P.pads.Axioms := by
  have zero : pair (0 : Val E → ℝ) (0 : Val E' → ℝ) = 0 := funext fun _ => add_zero 0
  have lim := P.tendsto_pair h h' (D := 0) (D' := 0)
  rw [zero] at lim
  refine ⟨fun t p => ?_, (lim.comp (h.narrow.prodMk h'.narrow) :), fun {U} u n δ p => ?_⟩
  · obtain ⟨v, z, s⟩ := h.stable t p
    obtain ⟨v', z', s'⟩ := h'.stable t p
    simp only [smul_pair]
    exact ⟨_, mul_pos z z', P.isStable (X.polytope.ratCast_smul p.le) (X'.polytope.ratCast_smul p.le) s s' z z'⟩
  obtain ⟨_, a, _, a', sub⟩ := eventually_prod_iff.1 (lim.eventually ((P.pads.eventually_finite 0).and (P.pads.eventually_span u)))
  obtain ⟨e, C, g⟩ := h.growth a n (δ / 3) (by positivity)
  obtain ⟨e', C', g'⟩ := h'.growth a' n (δ / 3) (by positivity)
  refine ⟨e + e', 2 * |C| * |C'|, ?_⟩
  filter_upwards [g, g'] with i ⟨μ, l, R, m, few⟩ ⟨μ', l', R', m', few'⟩
  obtain ⟨W, le⟩ := R.exists_tens R' P.inl P.inr (by positivity) (by positivity) p P.le
  refine ⟨_, le_max_left .., W, (sub m m').2 1 _ ((sub m m').1.subset le) (by simpa using le.trans subset_span), ?_⟩
  simp (disch := simp [X.polytope.toric.map_zero, X'.polytope.toric.map_zero]) only [smul_pair, P.pad_eq]
  refine (excess_mono (Λ' := |C| * μ * (|C'| * μ')) (by grw [← le_max_right]; linarith) (tens_mono subset_rfl le) subset_rfl).trans ?_
  grw [P.excess_pair (by positivity), ← le_abs_self C, ← le_abs_self C', few, few']; linarith

variable (p : IsPolytope D) (p' : IsPolytope D')
include p p'

theorem dim_pair : P.pads.dim (pair D D') = X.dim D * X'.dim D' := by
  obtain ⟨t, z, l, l'⟩ : ∃ t : ℚ, 0 < t ∧ D ≤ (t : ℝ) • X.H ∧ D' ≤ (t : ℝ) • X'.H :=
    let ⟨n, l⟩ := X.exists_le p; let ⟨n', l'⟩ := X'.exists_le p'
    ⟨n + n' + 1, by positivity, l.trans (smul_le_smul_of_nonneg_right (by norm_cast; omega) X.H_nonneg),
      l'.trans (smul_le_smul_of_nonneg_right (by norm_cast; omega) X'.H_nonneg)⟩
  obtain ⟨v, v0, s⟩ := h.stable t z
  obtain ⟨v', v0', s'⟩ := h'.stable t z
  have q := X.polytope.ratCast_smul z.le
  have q' := X'.polytope.ratCast_smul z.le
  have e : P.pads.dim (pair ((t : ℝ) • X.H) ((t : ℝ) • X'.H)) = X.dim ((t : ℝ) • X.H) * X'.dim ((t : ℝ) • X'.H) := by
    simp only [Pads.dim, Pads.Rk_space s, Pads.Rk_space s', Pads.Rk_space (P.isStable q q' s s' v0 v0'), ENNReal.ofReal_mul v0.le, ENNReal.toReal_mul]
  have a := P.Rk_le h h' (B := -1) (B' := -1) p.toric.map_zero p'.toric.map_zero (by simp) (by simp)
  have b := P.Rk_le h h' (B' := -1) q.toric.map_zero q'.toric.map_zero (X.space_mono l) (by simp)
  have c := P.Rk_le h h' (B := -1) p.toric.map_zero q'.toric.map_zero (by simp) (X'.space_mono l')
  simp only [Pads.pad_neg, image_empty, tens_empty, empty_tens, Ambient.of_empty, sup_bot_eq, bot_sup_eq, Pads.dim_neg] at a b c
  rw [← P.space_eq p q', (P.axioms h h').Rk_eq (P.space_mono l le_rfl)] at b
  rw [← P.space_eq p p', (P.axioms h h').Rk_eq (P.space_mono le_rfl l')] at c
  change P.pads.dim _ ≤ _ at a
  simp only [← Pads.dim.eq_1] at b c; linarith

theorem vol_pair : P.pads.vol (pair D D') = X.vol D * X'.vol D' :=
  tendsto_nhds_unique (((P.axioms h h').tendsto_dim _).comp tendsto_inv_nat) <| (((h.tendsto_dim D).mul (h'.tendsto_dim D')).comp tendsto_inv_nat).congr fun n => by
    simp only [comp_apply, smul_pair, pair_add, P.dim_pair h h' (p.add (X.isPolytope_narrow n)) (p'.add (X'.isPolytope_narrow n))]

theorem stairs (q : IsPolytope B) (q' : IsPolytope B') (l : D ≤ B) (l' : D' ≤ B') :
    P.pads.space (pair D B') ⊓ P.pads.space (pair B D') ≤ P.pads.space (pair D D') := by
  have k := P.axioms h h'
  have f D := Rk_ne_top (k.fg_space D) ⊥
  have g : Rk (P.pads.space (pair D B') ⊓ P.pads.space (pair B D')) ⊥ ≠ ⊤ := ne_top_of_le_ne_top (f _) (Rk.mono_left inf_le_left)
  have a := P.Rk_le h h' q.toric.map_zero q'.toric.map_zero (X.space_mono l) (X'.space_mono l')
  rw [← P.space_eq p q', ← P.space_eq q p', k.Rk_eq (sup_le (P.space_mono l le_rfl) (P.space_mono le_rfl l'))] at a
  have b := congrArg ENNReal.toReal (Rk.sup_add_inf (X := P.pads.space (pair D B')) (Y := P.pads.space (pair B D')) bot_le)
  rw [ENNReal.toReal_add (f _) (f _), ENNReal.toReal_add (Rk_ne_top ((k.fg_space _).sup (k.fg_space _)) _) g] at b
  refine (Gauge.Closed.eq_of_le (Y := P.pads.space _) (Rk.closed_closure _) (le_inf (P.space_mono le_rfl l') (P.space_mono l le_rfl)) bot_le ?_ (f _)).ge
  rw [← ENNReal.toReal_le_toReal g (f _)]
  simp (disch := assumption) only [← Pads.dim.eq_1, P.dim_pair h h'] at a b ⊢; linarith

omit p p' in
theorem mem_pair {s : ℕ → X.F} {s' : ℕ → X'.F} (m : UltraPower.mk late s ∈ X.𝒜 D) (m' : UltraPower.mk late s' ∈ X'.𝒜 D') :
    UltraPower.mk late (fun n => ev (P.inl (s n)) * od (P.inr (s' n))) ∈ P.pads.𝒜 (pair D D') :=
  P.pads.mk_mem (((P.tendsto_pair h h').comp ((h.mk_mem_iff.1 m).prodMk (h'.mk_mem_iff.1 m'))).congr (by simp [tens]))

end Product

open Product in
theorem exists_prod (X : Variety K E d) (X' : Variety K E' d') : ∃ Y : Variety K (E × E') (d + d'), Nonempty (X.Hom Y.toPads (.inl E E')) ∧
    Nonempty (X'.Hom Y.toPads (.inr E E')) ∧ ∀ D D', IsPolytope D → IsPolytope D' →
      Y.vol (fun G => D (G.comp (.inl E E')) + D' (G.comp (.inr E E'))) = X.vol D * X'.vol D' := by
  obtain ⟨P⟩ : Nonempty (Product X.toPads X'.toPads) := inferInstance
  have := X.finite
  have := X'.finite
  have k := P.axioms X.axioms X'.axioms
  have vol {D D'} := P.vol_pair (D := D) (D' := D') X.axioms X'.axioms
  have prod : Grand.ParametrisedFamilies.IsProduct P.pads.Γ X.H X'.H := by
    refine ⟨X.polytope, X'.polytope, P.pads.absorbs, P.pads.Γ_mono, (P.pads.Γ_le_iSup · ·), fun {D D' u} p p' e => ?_, fun p q p' q' l l' => le_iInf₂ fun t z => ?_⟩
    · refine le_trans (inf_le_inf le_rfl (P.pads.Γ_mono fun G => by simp [seg])) (k.Γ_inf (D := pair D D') (φ := u) ((p.comp _).fun_add (p'.comp _)) ?_).le
      obtain ⟨φ, ψ⟩ := u
      obtain rfl | rfl := e
      · have := congrArg (X.vol D * ·) (X'.vol_affine p' ψ)
        simp (disch := fun_prop) only [mul_add, ← vol] at this
        unfold pair at this ⊢; simpa [add_assoc] using this
      · have := congrArg (· * X'.vol D') (X.vol_affine p φ)
        simp (disch := fun_prop) only [add_mul, ← vol] at this
        unfold pair at this ⊢; simpa [add_right_comm _ (D' _)] using this
    obtain ⟨n, z, lt⟩ := (tendsto_inv_nat.eventually (Ioo_mem_nhdsGT z)).exists
    have a := X.isPolytope_narrow n
    have a' := X'.isPolytope_narrow n
    refine le_trans ?_ ((P.stairs X.axioms X'.axioms (p.add a) (p'.add a') (q.add a) (q'.add a') (by simpa) (by simpa)).trans ?_) <;> simp only [← Product.pair_add, ← smul_pair]
    · exact inf_le_inf (P.pads.Γ_le_space z fun _ => le_rfl) (P.pads.Γ_le_space z fun _ => le_rfl)
    · exact P.pads.space_mono fun G => add_le_add le_rfl (mul_le_mul_of_nonneg_right lt.le (P.pads.H_nonneg G))
  have exact : Toric.SegExact P.pads.Γ := ⟨fun _ _ l => P.pads.Γ_mono l,
    fun p φ => P.pads.le_Γ ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).mono fun t z => (prod.exact p φ z).1).frequently,
    fun φ p => le_trans (P.pads.Γ_mono fun G => by simp [seg, add_assoc]) ((k.Γ_sup p φ).ge.trans (sup_le_sup le_rfl (P.pads.Γ_mono fun G => by simp [seg])))⟩
  have f D := Rk_ne_top (k.fg_Γ D) ⊥
  have mono : Monotone P.pads.vol := fun _ _ l => ENNReal.toReal_mono (f _) (Rk.mono_left (P.pads.Γ_mono l))
  have val : Toric.IsValuation P.pads.vol := exact.isValuation (r := fun Z => (Rk Z ⊥).toReal) (fun D φ _ => by
      erw [← P.pads.map_Γ, Rk.map_bot, LinearMap.ker_eq_bot.2 (P.pads.unit.val_isUnit φ).smul_bijective.1]) fun _ _ _ _ => by
    rw [← ENNReal.toReal_add (Rk_ne_top ((k.fg_Γ _).sup (k.fg_Γ _)) _) (ne_top_of_le_ne_top (f _) (Rk.mono_left inf_le_left)), Rk.sup_add_inf bot_le,
      ENNReal.toReal_add (f _) (f _)]
  obtain ⟨Y, e⟩ := val.exists_numbers (d := d + d') (fun _ _ _ _ l => mono l) fun D p => by
    obtain ⟨n, l⟩ := P.pads.exists_le p
    refine ⟨X.vol ((n : ℝ) • X.H) * X'.vol ((n : ℝ) • X'.H), fun t z => ENNReal.abs_toReal.trans_le ((mono (smul_le_smul_of_nonneg_left l (by positivity))).trans ?_)⟩
    have a := X.polytope.natCast_smul n
    have a' := X'.polytope.natCast_smul n
    rw [smul_pair, smul_pair, vol (a.ratCast_smul z.le) (a'.ratCast_smul z.le), X.vol_smul a z.le, X'.vol_smul a' z.le, pow_add]; linarith
  have back {J s D} (m : move J s ∈ P.pads.𝒜 D) : s ∈ P.pads.𝒜 D := let ⟨g, e⟩ := exists_move_eq J s; by simpa [e] using k.copy_mem g⁻¹ m
  refine ⟨⟨P.pads, k, Y, fun p => (e _ p).symm⟩, ⟨P.inl, P.inl_emb, by simp [← map_ev], fun {D s} m => ?_⟩,
    ⟨P.inr, P.inr_emb, by simp [← map_oddEmbedding], fun {D s} m => ?_⟩, fun _ _ => vol⟩ <;> obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  · refine back (J := GaussianFoundations.TestsBoundedBy.even) (P.pads.𝒜_mono (a := pair D 0) (fun _ => (add_zero _).le) ?_)
    simpa [move_mk] using! P.mem_pair X.axioms X'.axioms m (s' := 1) (D' := 0) (by simpa using X'.const_mem 1)
  · refine back (J := GaussianFoundations.TestsBoundedBy.odd) (P.pads.𝒜_mono (a := pair 0 D) (fun _ => (zero_add _).le) ?_)
    simpa [move_mk] using! P.mem_pair X.axioms X'.axioms (s := 1) (D := 0) (by simpa using X.const_mem 1) m

end Grand.Variety
