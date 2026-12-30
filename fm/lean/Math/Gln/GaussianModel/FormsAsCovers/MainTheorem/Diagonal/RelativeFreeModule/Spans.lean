import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SiuSection

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Model
open AddSubmonoid (subset_closure closure_induction)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {D R U V W W' : P → ℝ} {ε δ : ℝ}

local notation "𝔽" => X.self.Fn

def Spans (A : (P → ℝ) → AddSubgroup 𝔽) (g : 𝔽) (Z : Set 𝔽) (D W : P → ℝ) : Prop :=
  ∀ ⦃R⦄, IsConvex R → ∀ s ∈ A (D + R), g * s ∈ AddSubmonoid.closure (Z * (A (W + R) : Set 𝔽))

namespace Spans

variable {A : (P → ℝ) → AddSubgroup X.self.Fn} {g h : X.self.Fn} {Z Z' : Set X.self.Fn}

theorem one_iff : Spans A g 1 D W ↔ ∀ ⦃R⦄, IsConvex R → ∀ s ∈ A (D + R), g * s ∈ A (W + R) := by
  simp only [Spans, one_mul, ← AddSubgroup.coe_toAddSubmonoid, AddSubmonoid.closure_eq, AddSubgroup.mem_toAddSubmonoid]

theorem mono (a : Spans A g Z D W) (l : Z ⊆ Z') : Spans A g Z' D W := fun _ c s m => AddSubmonoid.closure_mono (mul_subset_mul_right l) (a c s m)

theorem add (a : Spans A g Z D W) (c : IsConvex R) : Spans A g Z (D + R) (W + R) := fun _ e => by simpa only [add_assoc] using a (Divisors.add_mem c e)

theorem trans (a : Spans A g Z D W) (b : Spans A h Z' W W') (comm : ∀ z ∈ Z, Commute h z) : Spans A (h * g) (Z * Z') D W' := fun R c s m => by
  rw [mul_assoc h]
  refine closure_induction (forall_mem_image2.2 fun z i t k => ?_) (by simp) (fun _ _ _ _ u v => mul_add h .. ▸ add_mem u v) (a c s m)
  rw [(comm z i).left_comm]
  exact closure_induction (forall_mem_image2.2 fun w j u n => subset_closure ⟨_, mul_mem_mul i j, u, n, mul_assoc ..⟩) (by simp)
    (fun _ _ _ _ u v => mul_add z .. ▸ add_mem u v) (b c t k)

theorem pow (a : Spans A 1 Z (W + U) W) (c : IsConvex U) : ∀ k : ℕ, Spans A 1 (Z ^ k) (W + (k : ℝ) • U) W
  | 0 => one_iff.2 (by simp)
  | k + 1 => by
    convert (a.add (Divisors.smul_mem k.cast_nonneg c)).trans (a.pow c k) fun _ _ => .one_left _ using 1
    exacts [(mul_one 1).symm, pow_succ' .., by push_cast; module]

theorem copy (a : Spans A g Z D W) (keep : ∀ (γ : 𝔖) {D s}, s ∈ A D → γ • s ∈ A D) (fix : ∀ z ∈ Z, ∀ γ : 𝔖, γ • z = z) (γ : 𝔖) : Spans A (γ • g) Z D W := fun R c s m => by
  rw [← smul_inv_smul γ s, ← smul_mul']
  exact closure_induction (forall_mem_image2.2 fun z i t k => subset_closure ⟨z, i, _, keep γ k, by rw [smul_mul', fix z i]⟩) (by simp)
    (fun x y _ _ u v => smul_add γ x y ▸ add_mem u v) (a c _ (keep γ⁻¹ m))

end Spans

variable (X) in
abbrev exact (D : P → ℝ) : AddSubgroup 𝔽 := (X.self.secs D).toAddSubgroup

theorem _root_.FormsAsCovers.Summit.Model.Over.Lowers.spans : X.self.Lowers D V U → ∃ g ∈ X.self.secs U, IsUnit g ∧ Spans (exact X) g 1 D (V + U) := by
  simp only [Spans.one_iff]; exact id

theorem mem_products [Fintype ι] {x : ι → 𝔽} {A : AddSubgroup 𝔽} {s} : s ∈ AddSubmonoid.closure (range x * (A : Set 𝔽)) ↔ ∃ c : ι → 𝔽, (∀ j, c j ∈ A) ∧ ∑ j, x j * c j = s := by
  classical
  refine ⟨closure_induction (forall_mem_image2.2 (forall_mem_range.2 fun j a m => ⟨Pi.single j a, fun i => ?_, by simp [Pi.single_apply]⟩)) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨a, m, e⟩ ⟨b, n, f⟩ => ⟨a + b, fun j => add_mem (m j) (n j), by simp [mul_add, Finset.sum_add_distrib, e, f]⟩),
    fun ⟨c, m, e⟩ => e ▸ sum_mem fun j _ => subset_closure (mul_mem_mul ⟨j, rfl⟩ (m j))⟩
  rw [Pi.single_apply]; split; exacts [m, zero_mem _]

theorem _root_.FormsAsCovers.Summit.Model.Over.IsCleared.isNearly {N} {a : 𝔽} (h : X.self.IsCleared ε U V N) (m : a ∈ N) (l : ε ≤ δ) (u : U ≤ δ • X.first)
    (v : V ≤ D + δ • X.first) : X.self.IsNearly δ D a := by
  obtain ⟨T, count, lies⟩ := exists_lies a
  obtain ⟨_, ⟨τ, i, rfl⟩, off, y, large, small, k⟩ := ((h.of_span (singleton_subset_iff.2 (Submodule.subset_span m))).weaken l u v).fresh (countable_singleton a) count
  obtain ⟨_, ⟨β, j, rfl⟩, e⟩ := mem_share.1 (k a rfl)
  rw [← (commute_of_lies lies off).eq] at e
  exact ⟨τ, i, β, j, large, (norm_le_of_dvd e).trans small⟩

theorem _root_.FormsAsCovers.Summit.Model.IsSystem.isNearly {N a} (h : X.IsSystem ε D N) (m : a ∈ N) : X.self.IsNearly ε D (X.self.embed a) := h.2.isNearly ⟨a, m, rfl⟩ le_rfl le_rfl le_rfl

theorem _root_.FormsAsCovers.Summit.Model.Over.IsCleared.products {N : Set 𝔽} (W) :
    X.self.IsCleared ε U V N → X.self.IsCleared ε U (V + W) (AddSubmonoid.closure (N * (X.self.secs W : Set 𝔽))) := fun ⟨σ, m, y, a, b, h⟩ => by
  refine ⟨σ, m, y, a, b, fun _ => closure_induction (forall_mem_image2.2 fun x i t k => ?_) (by simp) fun _ _ _ _ u v => by simpa only [map_add, add_mul] using add_mem u v⟩
  obtain ⟨β, j, e⟩ := mem_share.1 (h x i)
  exact mem_share.2 ⟨β * ev t, Over.mul_mem_sections_add j (Over.move_mem_sections_of_mem _ k), by rw [map_mul, (commute_evenEmbedding_oddEmbedding t σ).right_comm, ← sub_mul]; exact e.mul_right _⟩

theorem exists_divide (c : IsConvex D) {A} (m : A ∈ X.self.nearby D) :
    ∃ δ > 0, ∀ ⦃t s r : 𝔽⦄, X.self.IsNearly δ 0 t → X.self.IsNearly δ D s → ‖t * r - 1‖ ≤ δ → s * r ∈ A := by
  by_contra! no
  choose t s r a b e out using fun n => no _ (Nat.one_div_pos_of_nat (n := n))
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have near {D} {s : ℕ → 𝔽} (h : ∀ n : ℕ, X.self.IsNearly (1 / (n + 1)) D (s n)) : Tendsto s atTop (X.self.nearby D) :=
    (Over.hasBasis_nearby D).tendsto_right_iff.2 fun _ p => (lim.eventually_le_const p).mono fun n l => (h n).mono l le_rfl
  have := Over.nearby_mul c convex_zero (near b) (Over.nearby_inv (near a) (squeeze_zero (fun _ => norm_nonneg _) e lim))
  exact not_exists.2 out (((add_zero D ▸ this).eventually m).exists)

theorem eventually_terms (c : IsConvex D) {A} (m : A ∈ X.self.nearby D) : ∀ᶠ a in X.self.nearby D, ∀ z, mk₂ z = a → ∀ᶠ i in iteratedPairUltrafilter, X.self.embed (z i) ∈ A := by
  suffices Tendsto (fun p : (ℕ × ℕ → X.F) × ℕ × ℕ => X.self.embed (p.1 p.2)) (((X.self.nearby D).comap (mk₂ (R := X.F))).curry iteratedPairUltrafilter.1) (X.self.nearby D) from
    eventually_comap.1 (eventually_curry_iff.1 (this.eventually m))
  refine Over.nearby_of_fractions c fun U u V v ε p => ?_
  obtain ⟨t, u, v, pos, small⟩ := ((Over.eventually_mem_nearby convex_zero X.isConvex_first u).and ((Over.eventually_mem_nearby c X.isConvex_first v).and
    (Ioo_mem_nhdsGT (half_pos p)))).exists
  rw [zero_add] at u
  rw [eventually_curry_iff]
  filter_upwards [preimage_mem_comap ((Over.hasBasis_nearby (Y := X.self) D).mem_of_mem pos)] with z ⟨τ, i, β, j, large, near⟩
  obtain ⟨⟨x, ex⟩, y, ey⟩ := And.intro (mk₂_surjective (X.self.fn τ)) (mk₂_surjective (X.self.fn β))
  have late {D s z} (c : IsConvex D) (m : s ∈ X.self.all.sec D) (e : mk₂ z = X.self.fn s) := (mk_mem_secs' c).1 (mem_secs_of_mem_self_secs c ⟨s, m, e.symm⟩)
  rw [← ex] at large near
  rw [← ey, ← map_mul, ← map_sub] at near
  filter_upwards [late (convex_first X pos.le) i ex u, late (Divisors.add_mem c (convex_first X pos.le)) j ey v,
    (tendsto_mk₂ x).eventually_const_le (u := 1 - ε / 2) (by linarith), (tendsto_mk₂ _).eventually_le_const (near.trans_lt small)] with q a b large near
  obtain ⟨k, l, w, e⟩ := exists_isUnit_add X.k (x q)
  have inv : ‖x q * w⁻¹.1 - 1‖ ≤ ε / 2 := by grw [← w.mul_inv, ← sub_mul, rank_mul_le_left, e, sub_add_cancel_left, norm_neg, OpHom.rank_map]; linarith
  have : ‖z q - y q * w⁻¹.1‖ ≤ ε := by
    grw [show z q - y q * w⁻¹.1 = (z * x - y) q * w⁻¹.1 - z q * (x q * w⁻¹.1 - 1) by dsimp; noncomm_ring, norm_sub_le, rank_mul_le_right (z q), inv, rank_mul_le_left, near, add_halves]
  exact ⟨_, a, _, b, X.self.embed w⁻¹.1, (congrArg _ (by simp only [map_sub, map_mul, map_one])).trans_le ((X.self.embed.rank_map _).trans_le (inv.trans (half_le_self p.le))),
    .inl ((congrArg _ (by simp only [map_sub, map_mul])).trans_le ((X.self.embed.rank_map _).trans_le this))⟩

end FormsAsCovers.Summit.Diagonal.Seeds
