import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.QuasiLogarithmZeros
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Main
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

namespace TateModuleBases
open Filter Topology
variable {ι κ ν Y : Type} [Fintype ι] [Fintype κ] [Fintype ν] {G : Cover p K ι} {G' : Cover p K κ} {H : Cover p K ν}

theorem tendsto_iff {l : Filter Y} {x : Y → G.X} {y : G.X} :
    (∀ i b, Tendsto (fun s => G.D.T (x s) i b) l (𝓝 (G.D.T y i b))) ↔ Tendsto (fun s => G.D.rad (x s - y)) l (𝓝 0) := by
  have add : ∀ {x : Y → G.X} {y} z, (∀ i b, Tendsto (fun s => G.D.T (x s) i b) l (𝓝 (G.D.T y i b))) →
      ∀ i b, Tendsto (fun s => G.D.T (x s + z) i b) l (𝓝 (G.D.T (y + z) i b)) := fun {x y} z h i b =>
    Disc.tendsto_of_T (x := fun s => (x s, z)) (y := (y, z)) (Disc.mem_hol (G.add_mor i b))
      (Sum.forall.2 ⟨h, fun i b => tendsto_const_nhds (x := G.D.T z i b)⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← G.rad_zero, ← add_neg_cancel y]
    simp only [sub_eq_add_neg]
    exact (tendsto_pi_nhds.2 fun i => add (-y) h i 1).norm
  simpa using @add (x · - y) 0 y fun i b => by
    obtain rfl | hb := eq_or_ne b 0; · simpa using tendsto_const_nhds
    have z : (0 : ℝ) ^ ((b : ℚ) : ℝ) = 0 := Real.zero_rpow (by simpa)
    have : G.D.T 0 i b = 0 := by
      rw [← norm_eq_zero, norm_addChar, ((Ser.norm_T_le 0 i).trans G.rad_zero.le).antisymm (norm_nonneg _), z]
    rw [this, tendsto_zero_iff_norm_tendsto_zero, ← z]
    simp only [norm_addChar _ b]
    exact (squeeze_zero (fun _ => norm_nonneg _) (fun _ => Ser.norm_T_le _ i) h).rpow_const (.inr (Ser.exponent_nonneg₂ b))

variable [Nonempty ι] [Nonempty κ] [Nonempty ν]

variable (G) in
theorem size_le_iff : ∃ e > (0 : ℝ), ∀ t > 0, ∀ x, G.size x ≤ t ^ e ↔ G.D.rad x ≤ Real.exp (-t⁻¹) := by
  have e : 0 < (Fintype.card ι / Module.finrank ℚ_[p] K : ℝ) := div_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Module.finrank_pos)
  refine ⟨_, e, fun t ht x => ?_⟩
  have r : 0 ≤ G.D.rad x := norm_nonneg _
  rw [Cover.size, Real.rpow_le_rpow_iff (by simpa using Real.log_nonpos r (G.D.rad_lt x).le) ht.le e]
  obtain r | r := r.eq_or_lt
  · simp [← r, ht.le, Real.exp_nonneg]
  · rw [inv_le_comm₀ (neg_pos.2 (Real.log_neg r (G.D.rad_lt x))) ht, le_neg, Real.log_le_iff_le_exp r]

variable (G) in
theorem of_size {s : ℝ} (h : 0 < s) : ∃ r > 0, r < 1 ∧ ∀ x, G.size x ≤ s ↔ G.D.rad x ≤ r := by
  obtain ⟨e, he, k⟩ := size_le_iff G
  have t := Real.rpow_pos_of_pos h e⁻¹
  specialize k _ t
  rw [Real.rpow_inv_rpow h.le he.ne'] at k
  exact ⟨_, Real.exp_pos _, by simpa, k⟩

variable (G) in
theorem of_rad {r : ℝ} (h : 0 < r) (h1 : r < 1) : ∃ s > 0, ∀ x, G.size x ≤ s ↔ G.D.rad x ≤ r := by
  obtain ⟨e, he, k⟩ := size_le_iff G
  have t := inv_pos.2 (neg_pos.2 (Real.log_neg h h1))
  exact ⟨_, Real.rpow_pos_of_pos t e, fun x => by rw [k _ t, inv_inv, neg_neg, Real.exp_log h]⟩

def IsSizeDominated (f : Y → G.X) (g : Y → G'.X) : Prop := ∃ C > 0, ∀ y, G.size (f y) ≤ C * G'.size (g y)

theorem IsSizeDominated.bound {f : Y → G.X} {g : Y → G'.X} (h : IsSizeDominated f g) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ r < 1, ∀ y, G'.D.rad (g y) ≤ ρ → G.D.rad (f y) ≤ r := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨_, a, b, c⟩ := Ser.exists_rho hρ
  obtain ⟨s, hs, a⟩ := of_rad G' a b
  obtain ⟨r, -, hr, b⟩ := of_size G (mul_pos hC hs)
  exact ⟨r, hr, fun y k => (b _).1 ((h y).trans (mul_le_mul_of_nonneg_left ((a _).2 (k.trans c)) hC.le))⟩

theorem IsSizeDominated.tendsto {m : G.X →ₗ[K] G'.X} (h : IsSizeDominated id m) {l : Filter Y} {x : Y → G.X} {y}
    (t : ∀ i b, Tendsto (fun s => G'.D.T (m (x s)) i b) l (𝓝 (G'.D.T (m y) i b))) :
    ∀ i b, Tendsto (fun s => G.D.T (x s) i b) l (𝓝 (G.D.T y i b)) := by
  obtain ⟨C, hC, h⟩ := h
  refine tendsto_iff.2 (tendsto_order.2 ⟨fun _ a => .of_forall fun _ => a.trans_le (norm_nonneg _), fun e he => ?_⟩)
  obtain ⟨_, a, c⟩ := exists_between (lt_min he one_pos)
  rw [lt_min_iff] at c
  obtain ⟨s, hs, a⟩ := of_rad G a c.2
  obtain ⟨r, hr, -, b⟩ := of_size G' (div_pos hs hC)
  refine ((tendsto_iff.1 t).eventually_le_const hr).mono fun y k => ((a _).1 ((h _).trans ?_)).trans_lt c.1
  rwa [← le_div_iff₀' hC, b, map_sub]

theorem IsSizeDominated.inj {m : G.X →ₗ[K] G'.X} (h : IsSizeDominated id m) : Function.Injective m := fun x y e =>
  G.D.inj (funext fun i => AddChar.ext _ _ fun b =>
    tendsto_const_nhds_iff.1 (h.tendsto (l := pure ()) (x := fun _ => x) (by simp [e]) i b))

theorem le_mul (M : Mul H G G') {u} (hu : 0 < H.D.rad u) : IsSizeDominated id (M.map u) ∧ IsSizeDominated (M.map u) id := by
  obtain ⟨r, a, b⟩ := exists_between hu
  obtain ⟨s, hs, k⟩ := of_rad H a (b.trans (H.D.rad_lt u))
  have pos := hs.trans (not_le.1 (mt (k u).1 b.not_ge))
  obtain ⟨B, hB, h⟩ := M.size_map
  exact ⟨⟨_, div_pos hB pos, fun y => by rw [div_mul_eq_mul_div, le_div_iff₀' pos]; exact (h u y).1⟩,
    _, mul_pos hB pos, fun y => (h u y).2.trans (mul_assoc _ _ _).ge⟩

theorem zeros (M : Mul H G G') {u v} (hu : 0 < H.D.rad u) {I : ι → Emb p K} {J : κ → Emb p K}
    (hJ : ∀ j, H.q (J j) u = 0 ∨ ∃ i, J j = I i) (hv : ∀ i, G.q (I i) v = 0)
    (z : G'.D.IsZeros (fun i => G'.q (J i)) fun a : K => a • M.map u v) : G.D.IsZeros (fun i => G.q (I i)) fun a : K => a • v := by
  obtain ⟨l1, l2⟩ := le_mul M hu
  simp only [← map_smul] at z
  have c : ∀ i b, Continuous fun a : K => G.D.T (a • v) i b := fun i b =>
    continuous_iff_continuousAt.2 fun a => l1.tendsto (fun i b => (z.cont i b).tendsto a) i b
  refine ⟨fun _ => Disc.mem_hol (G.q_mem _), by simp [G.q_smul, hv], .of_comp (f := M.map u) z.inj, c,
    fun ρ h => ?_, fun ρ h U b t => ?_⟩ <;> obtain ⟨r, hr, k⟩ := l2.bound h
  · exact (z.proper r hr).of_isClosed_subset (isClosed_le (continuous_pi (c · 1)).norm continuous_const) fun _ => k _
  refine (z.near r hr (U.map (M.map u)) (b.mono k) fun j => ?_).imp fun a h => l1.tendsto (x := id) h
  simp only [Ultrafilter.coe_map, tendsto_map'_iff, Function.comp_def, M.q_map]
  obtain e | ⟨i, e⟩ := hJ j
  · simp [e]
  · simpa [e] using (t i).const_mul (H.q (I i) u)

end TateModuleBases

theorem TateModuleBases.q_prod {U : Unif p K} {N : ℕ} (T : Tower U N) (τ j h x) :
    (T.G j h).q τ (T.prod j h x) = ∏ i, (T.G 0 N.zero_le).q τ (x i) := by
  induction j with
  | zero => simp [T.prod_zero]
  | succ j ih => rw [T.prod_succ j h x 0, Mul.q_map, ih]; exact (Fin.prod_univ_succAbove (fun i => (T.G 0 _).q τ (x i)) 0).symm

theorem Tower.exists_bases {U : Unif p K} {N : ℕ} (T : Tower U N) : ∃ v : Emb p K → (T.G 0 N.zero_le).X,
    ∀ j (h : j ≤ N) (I : Fin (j + 1) → Emb p K), Function.Injective I → (T.G j h).IsBase I (T.prod j h (v ∘ I)) := by
  choose ne v pos hv using TateModuleBases.exists_zero (T.isStd 0 T.pos)
  have q0 : ∀ j h I i, (T.G j h).q (I i) (T.prod j h (v ∘ I)) = 0 := fun j h I i =>
    (TateModuleBases.q_prod ..).trans (Finset.prod_eq_zero (Finset.mem_univ i) (hv _))
  have inj := fun j h τ => (TateModuleBases.le_mul (T.mul j h) (pos τ)).1.inj
  have n0 : ∀ j h I, T.prod j h (v ∘ I) ≠ 0 := fun j h I => by
    induction j with
    | zero => rw [T.prod_zero]; exact fun e => (pos (I 0)).ne' ((congrArg _ e).trans (Cover.rad_zero _))
    | succ j ih => rw [T.prod_succ j h _ 0]; exact (map_ne_zero_iff _ (inj j h _)).2 (ih _ (I ∘ _))
  have z : ∀ j h I, Function.Injective I →
      (T.G j h).D.IsZeros (fun i => (T.G j h).q (I i)) fun a : K => a • T.prod j h (v ∘ I) := fun j h => by
    have card := card_emb.trans T.rank
    induction h using Nat.decreasingInduction with
    | self => exact fun I hI => (T.isMult.isBase hI (n0 _ _ I)
        (((Fintype.bijective_iff_injective_and_card I).2 ⟨hI, by rw [card, Fintype.card_fin]⟩).2.forall.2 (q0 _ _ I))).zeros
    | of_succ j h ih =>
      intro I hI
      obtain ⟨τ, n⟩ := not_forall.1 (mt (Fintype.card_le_of_surjective I) (by rw [card, Fintype.card_fin]; omega))
      have := ih _ (Fin.cons_injective_of_injective n hI)
      rw [T.prod_succ j h _ 0] at this
      exact TateModuleBases.zeros (T.mul j h) (pos τ) (J := Fin.cons τ I) (Fin.cases (.inl (hv τ)) fun i => .inr ⟨i, rfl⟩) (q0 _ _ I) this
  refine ⟨v, fun j h I hI => ⟨hI, z j h I hI, fun τ n => (TateModuleBases.q_prod ..).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ e => ?_)⟩⟩
  obtain ⟨x, hx⟩ := ne τ
  let y := (T.mul 0 T.pos).map (v (I i)) x
  have k : ∀ σ, (T.G 0 N.zero_le).q σ (v (I i)) = 0 → Filter.Tendsto ((T.G 1 T.pos).q σ) (pure y) (nhds 0) := fun σ e =>
    ((T.mul 0 T.pos).q_map σ (v (I i)) x).trans (mul_eq_zero_of_left e _) ▸ tendsto_pure_nhds _ _
  obtain ⟨a, ha⟩ := (z 1 T.pos ![I i, τ] (injective_pair_iff_ne.2 fun e => n ⟨i, e⟩)).near _
    ((T.G 1 T.pos).D.rad_lt y) (pure y) (by simp) (Fin.forall_fin_two.2 ⟨k _ (hv _), k _ e⟩)
  have : y = _ := (T.G 1 T.pos).D.inj (funext fun i => AddChar.ext _ _ fun b =>
    tendsto_nhds_unique (tendsto_pure_nhds ((T.G 1 T.pos).D.T · i b) y) (ha i b))
  rw [T.prod_succ 0 T.pos _ 0, T.prod_zero, ← map_smul] at this
  exact hx (by rw [show x = a • v τ from inj 0 T.pos _ this, Cover.q_smul, hv, mul_zero])

end ArtinSoluble.C.Rec
