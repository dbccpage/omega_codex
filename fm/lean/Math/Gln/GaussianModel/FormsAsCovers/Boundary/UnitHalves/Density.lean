import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.ProductDegree

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Set Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι] {K Ω Ω' : Set (ι → Fin n → 𝔸)} {G : Set (ι → Fin n → 𝔸) → Prop} {f : (ι → Fin n → 𝔸) → ℝ} {v : ι → Fin n → 𝔸}

theorem exists_narrow {K N : Set (Fin n → 𝔸)} (k : IsCompact K) (o : N ∈ 𝓝 0) : ∃ (β : Type) (_ : Fintype β) (ω : β → Test (Fin n) ℝ),
    (∀ b v, 0 ≤ ω b v) ∧ (∀ v, ∑ b, ω b v ≤ 1) ∧ (∀ v ∈ K, ∑ b, ω b v = 1) ∧ ∀ b u v, ω b u ≠ 0 → ω b v ≠ 0 → u - v ∈ N := by
  refine k.induction_on ⟨Empty, inferInstance, 0, by simp⟩ (fun s t l ⟨β, i, ω, a, b, c, d⟩ => ⟨β, i, ω, a, b, fun v m => c v (l m), d⟩)
    (fun s t ⟨β, _, ω, a, b, c, d⟩ ⟨β', _, ω', a', b', c', d'⟩ => ?_) fun v _ => ?_
  · refine ⟨β ⊕ β', inferInstance, Sum.elim ω fun i => ω' i - (ω' i).mul (∑ b, ω b), ?_⟩
    simp only [Sum.forall, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Test.sub_apply, Test.mul_apply, Test.sum_apply, smul_eq_mul,
      ← mul_one_sub, ← Finset.sum_mul]
    exact ⟨⟨a, fun i v => mul_nonneg (a' i v) (sub_nonneg.2 (b v))⟩, fun v => by nlinarith [b v, b' v], by rintro v (m | m) <;> simp [c v, c' v, m], d,
      fun i u v x y => d' i u v (left_ne_zero_of_mul x) (left_ne_zero_of_mul y)⟩
  obtain ⟨A, a, B, b, H⟩ := mem_nhds_prod_iff.1 (continuous_sub.tendsto' (v, v) _ (sub_self v) o)
  obtain ⟨U, u, φ, h⟩ := Chain.exists_bump_nhds (inter_mem a b)
  exact ⟨U, mem_nhdsWithin_of_mem_nhds u, Unit, inferInstance, fun _ => φ, fun _ => h.nonneg, by simpa using h.le_one, fun v m => by simpa using h.eq_one m,
    fun _ u v x y => H (a := (u, v)) ⟨(not_imp_comm.1 h.eq_zero x).1, (not_imp_comm.1 h.eq_zero y).2⟩⟩

theorem exists_partition (k : IsCompact K) (loc : ∀ v ∈ K, ∃ U ∈ 𝓝 v, G U) : ∃ (β : Type) (_ : Fintype β) (ω : β → Test (Fin n) ℝ),
    (∀ b v, 0 ≤ ω b v) ∧ (∀ v, ∑ b, ω b v ≤ 1) ∧ (∀ v ∈ K, ∀ i, ∑ b, ω b (v i) = 1) ∧
    ∀ b : ι → β, ∀ v ∈ K, tensor (ω ∘ b) v ≠ 0 → ∃ U, G U ∧ ∀ y, tensor (ω ∘ b) y ≠ 0 → y ∈ U := by
  obtain ⟨N, o, H⟩ : ∃ N ∈ 𝓝 (0 : Fin n → 𝔸), ∀ v ∈ K, ∃ U, G U ∧ ∀ y, (∀ i, y i - v i ∈ N) → y ∈ U := by
    refine k.induction_on ⟨_, univ_mem, by simp⟩ (fun s t l ⟨N, o, h⟩ => ⟨N, o, fun v m => h v (l m)⟩) (fun s t ⟨N, o, h⟩ ⟨N', o', h'⟩ =>
      ⟨_, inter_mem o o', fun v m => m.elim (fun m => (h v m).imp fun _ => .imp_right fun h y a => h y (a · |>.1))
        fun m => (h' v m).imp fun _ => .imp_right fun h y a => h y (a · |>.2)⟩) fun v m => ?_
    obtain ⟨U, o, g⟩ := loc v m
    obtain ⟨A, a, B, b, H⟩ := mem_nhds_prod_iff.1 (continuous_add.tendsto' (v, 0) _ (add_zero v) o)
    rw [nhds_pi, mem_pi'] at b
    obtain ⟨_, N, o, sub⟩ := b
    exact ⟨A, mem_nhdsWithin_of_mem_nhds a, _, iInter_mem.2 o, fun u m => ⟨U, g, fun y d => by
      simpa using H (a := (u, y - u)) ⟨m, sub fun i _ => mem_iInter.1 (d i) i⟩⟩⟩
  obtain ⟨β, i, ω, a, b, c, d⟩ := exists_narrow (isCompact_iUnion fun i => k.image (continuous_apply i)) o
  exact ⟨β, i, ω, a, b, fun v m i => c _ (mem_iUnion.2 ⟨i, v, m, rfl⟩), fun b v m z => (H v m).imp fun _ => .imp_right fun h y z' =>
    h y fun i => d _ _ _ (Finset.prod_ne_zero_iff.1 z' i (by simp)) (Finset.prod_ne_zero_iff.1 z i (by simp))⟩

theorem exists_near (k : IsCompact K) (h : IsWeight K f) (loc : ∀ v ∈ K, ∃ U ∈ 𝓝 v, G U) {ε : ℝ} (hε : 0 < ε) {R : Submodule ℝ ((ι → Fin n → 𝔸) → ℝ)}
    (mem : ∀ U g, G U → (∀ v, tensor g v ≠ 0 → v ∈ U) → tensor g ∈ R) : ∃ F ∈ R, ∀ v, |f v - F v| ≤ ε := by
  classical
  obtain ⟨β, _, ω, pos, le, one, H⟩ := exists_partition (G := fun U => (∃ V, G V ∧ U ⊆ V) ∧ ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ ε) k fun v m =>
    have ⟨U, o, g⟩ := loc v m
    ⟨_, inter_mem o (h.continuous.tendsto v (Metric.closedBall_mem_nhds _ (half_pos hε))), ⟨U, g, inter_subset_left⟩,
      fun x a y b => (dist_triangle_right _ _ (f v)).trans ((add_le_add a.2 b.2).trans_eq (add_halves ε))⟩
  have all (b : ι → β) : ∃ t : ℝ, t • tensor (ω ∘ b) ∈ R ∧ ∀ v, tensor (ω ∘ b) v ≠ 0 → |f v - t| ≤ ε := by
    by_cases! e : ∃ v ∈ K, tensor (ω ∘ b) v ≠ 0
    · obtain ⟨v, m, z⟩ := e
      obtain ⟨U, ⟨⟨V, g, l⟩, near⟩, s⟩ := H b v m z
      exact ⟨f v, R.smul_mem _ (mem V _ g fun y z => l (s y z)), fun y z' => near _ (s y z') _ (s v z)⟩
    · exact ⟨0, by simp, fun v z => by simp [h.eq_zero (mt (e v) z), hε.le]⟩
  choose t m near using all
  refine ⟨_, R.sum_mem (t := .univ) fun b _ => m b, fun v => ?_⟩
  have e : ∑ b : ι → β, tensor (ω ∘ b) v = ∏ i, ∑ b, ω b (v i) := (Fintype.prod_sum fun i b => ω b (v i)).symm
  calc _ = |∑ b, (f v - t b) * tensor (ω ∘ b) v| := by
        by_cases m : v ∈ K <;> simp [sub_mul, ← Finset.mul_sum, e, one v, h.eq_zero, m]
    _ ≤ ∑ b : ι → β, ε * tensor (ω ∘ b) v := (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun b _ => by
        obtain z | z := (show 0 ≤ tensor (ω ∘ b) v from Finset.prod_nonneg fun _ _ => pos ..).eq_or_lt
        · simp [← z]
        · grw [abs_mul, near b v z.ne', abs_of_pos z]
    _ ≤ ε := by
        rw [← Finset.mul_sum, e]
        exact mul_le_of_le_one_right hε.le (Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pos ..) fun _ _ => le _)

def onSet (K : Set (ι → Fin n → 𝔸)) : Submodule ℝ ((ι → Fin n → 𝔸) → ℝ) where
  carrier := {f | IsWeight K f}
  zero_mem' := .of_zero continuous_const fun _ _ => rfl
  add_mem' a b := .of_zero (a.1.add b.1) fun _ m => by simp [IsWeight.eq_zero a m, IsWeight.eq_zero b m]
  smul_mem' t _ a := IsWeight.smul a (continuous_const (y := t))

theorem tensor_mem {g : ι → Test (Fin n) ℝ} (s : ∀ v, tensor g v ≠ 0 → v ∈ K) : tensor g ∈ onSet K := ⟨by unfold tensor; fun_prop, s _⟩

def shrinking (v : ι → Fin n → 𝔸) : Filter (ι → Test (Fin n) ℝ) := (𝓝 v).smallSets.comap fun g => Function.support (tensor g)

theorem eventually_shrinking {Q : (ι → Test (Fin n) ℝ) → Prop} :
    (∀ᶠ g in shrinking v, Q g) ↔ ∃ U ∈ 𝓝 v, ∀ g, (∀ y, tensor g y ≠ 0 → y ∈ U) → Q g := ((hasBasis_smallSets _).comap _).eventually_iff

variable {E : Type*} [Values E] {L L' : ((ι → Fin n → 𝔸) → ℝ) →ₗ[ℝ] E}

def IsBounded (Ω : Set (ι → Fin n → 𝔸)) (L : ((ι → Fin n → 𝔸) → ℝ) →ₗ[ℝ] E) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∃ C, ∀ f, IsWeight K f → (∀ v, |f v| ≤ 1) → |L f| ≤ C

namespace IsBounded

theorem mono (h : IsBounded Ω L) (l : Ω' ⊆ Ω) : IsBounded Ω' L := fun K s => h K (s.trans l)

protected theorem zero : IsBounded Ω (0 : _ →ₗ[ℝ] E) := fun _ _ _ => ⟨0, by simp⟩

protected theorem add (h : IsBounded Ω L) (h' : IsBounded Ω' L') : IsBounded (Ω ∩ Ω') (L + L') := fun K s k =>
  have ⟨_, a⟩ := h K (s.trans inter_subset_left) k
  have ⟨_, b⟩ := h' K (s.trans inter_subset_right) k
  ⟨_, fun f x y => (abs_add_le ..).trans (add_le_add (a f x y) (b f x y))⟩

protected theorem smul (h : IsBounded Ω L) (r : ℝ) : IsBounded Ω (r • L) := fun K s k =>
  have ⟨_, a⟩ := h K s k
  ⟨_, fun f x y => (Values.abs_smul_le ..).trans (smul_le_smul_of_nonneg_left (a f x y) (abs_nonneg r))⟩

theorem ext (h : IsBounded Ω L) (h' : IsBounded Ω' L') (o : IsOpen Ω) (o' : IsOpen Ω') (k : IsCompact K) (w : IsWeight K f)
    (loc : ∀ v ∈ K, v ∈ Ω ∧ v ∈ Ω' ∧ ∀ᶠ g in shrinking v, L (tensor g) = L' (tensor g)) : L f = L' f := by
  obtain ⟨K', k', a, b⟩ := exists_compact_between k (o.inter o') fun v m => ⟨(loc v m).1, (loc v m).2.1⟩
  obtain ⟨C, B⟩ := h.add (h'.smul (-1)) K' b k'
  refine sub_eq_zero.1 (Values.eq_zero (y := C) fun ε hε => ?_)
  obtain ⟨F, ⟨m : IsWeight K' F, e : L F = L' F⟩, near⟩ := exists_near k w (fun v m => eventually_shrinking.1 <|
    (eventually_shrinking.2 ⟨K', mem_interior_iff_mem_nhds.1 (a m), fun _ => tensor_mem⟩).and (loc v m).2.2) hε (R := onSet K' ⊓ L.eqLocus L') fun _ g h => h g
  simpa [e, sub_eq_add_neg] using ((w.mono (a.trans interior_subset)).sub m).abs_le B hε.le near

end IsBounded
end FormsAsCovers.Boundary.Half
