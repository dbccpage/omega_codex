import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.TraceFactorization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.PointSums
noncomputable section
open Classical MvPolynomial Filter
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PartialFrobeniusOrbits
open HE ProductConstantExtension ProductIrreducibleLimit TwistedCharacters
variable {k : Type} [Field k] {kb : Type} [Field kb] [Algebra k kb] {τ : Type} [Finite τ] {l : ℕ} {Y : Set (τ → kb)} [Irr Y]
theorem orb (hb : Base k kb l) (h : IsFrobeniusStableSet k Y) {B : ℕ} (hB : 1 ≤ B) {ι : Type} [Fintype ι] (g : ι → MvPolynomial τ k) : ∀ᶠ y : Y in gen Y, ∀ κ : ι → kb,
    (∀ m, ∑ i, κ i * aeval (fun u => y.1 u ^ Nat.card k ^ (B * m)) (g i) = 0) → ∀ y' : Y, ∑ i, κ i * aeval y'.1 (g i) = 0 := by
  have := hb.1
  obtain ⟨ι', a, a1, a2, a3⟩ := exists_linearIndependent' kb fun i (y : Y) => aeval y.1 (g i)
  have := Fintype.ofInjective a a1
  have hf : {c : ι' → kb | (∀ i, c i ^ Nat.card k ^ B = c i) ∧ c ≠ 0}.Finite := (Set.Finite.pi' fun _ => PointSums.fin1 hB).subset fun c hc => hc.1
  have : ∀ᶠ y : Y in gen Y, ∀ c ∈ {c : ι' → kb | (∀ i, c i ^ Nat.card k ^ B = c i) ∧ c ≠ 0}, ∑ i, c i * aeval y.1 (g (a i)) ≠ 0 := (eventually_all_finite hf).2 fun c hc => by
    have e : ∀ y, aeval y (∑ i, C (c i) * map (algebraMap k kb) (g (a i))) = ∑ i, c i * aeval y (g (a i)) := fun y => by
      simp only [map_sum, map_mul, aeval_map_algebraMap, aeval_C]; rfl
    refine ⟨_, ?_, fun y hy => by rwa [e] at hy⟩
    by_contra hn
    refine hc.2 (funext (Fintype.linearIndependent_iff.1 a3 c (funext fun y => ?_)))
    by_contra h0
    exact hn ⟨y, y.2, by rw [e]; simpa using h0⟩
  filter_upwards [this] with y hy κ hκ y'
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun kb).1 (a2.ge ((Submodule.mem_span_range_iff_exists_fun kb).2 ⟨κ, rfl⟩))
  have hμ : ∀ z : Y, ∑ i, μ i * aeval z.1 (g (a i)) = ∑ i, κ i * aeval z.1 (g i) := fun z => by simpa using congrFun hμ z
  by_contra h0
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hμ y' ▸ h0)
  obtain ⟨F, hF⟩ := ex_fr k kb B
  obtain ⟨N, hN, hp⟩ := per hb y.1
  obtain ⟨c, ⟨j, -, c1⟩, c2, c3⟩ := desc (O := Set.range fun m u => y.1 u ^ Nat.card k ^ (B * m)) F.toRingHom
    (fun z => ⟨fun u => z.1 u ^ Nat.card k ^ B, by
      obtain ⟨_, m, rfl⟩ := z
      exact ⟨m + 1, by simp only [mul_add, mul_one, pow_add, pow_mul (y.1 _)]⟩⟩)
    (by
      rintro ⟨_, m, rfl⟩
      refine ⟨⟨_, m + (N - 1), rfl⟩, Subtype.ext (funext fun u => ?_)⟩
      obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      simp only [← pow_mul, ← pow_add, Nat.add_sub_cancel]
      rw [show B * (m + N) + B = (N + 1) * B + B * m by ring, pow_add, pow_mul, GeometricSubgroupClosure.fix_mul (hp u)])
    (fun i z => aeval z.1 (g (a i))) (fun i z => (ev_pow k B _ _).trans (hF _).symm) Finset.univ μ ⟨i, Finset.mem_univ _, left_ne_zero_of_mul hi⟩
    (by rintro ⟨_, m, rfl⟩; exact (hμ ⟨_, h.it y.2 _⟩).trans (hκ m))
  refine hy c ⟨fun i => (hF _).symm.trans (c2 i (Finset.mem_univ _)), fun e => c1 (congrFun e j)⟩ ?_
  simpa using c3 ⟨_, 0, rfl⟩
omit [Finite τ] in
theorem one {p : CartesianPowerSet Y 1 → Prop} (H : ∀ᶠ x in gen _, p x) : ∀ᶠ y in gen Y, ∀ x, pr 0 x = y → p x := by
  let o : CartesianPowerSet Y 0 := ⟨0, fun i => i.elim0⟩
  have e : ∀ x, cn (pr 0 x) o = x := fun x => by rw [Subsingleton.elim o (tl x), cn_pr_zero_tl]
  filter_upwards [((pm_cn_left o).tend fun x => ⟨_, e x⟩).eventually H] with y hy x hx
  rwa [← e x, hx]
theorem two (hb : Base k kb l) (h : IsFrobeniusStableSet k Y) {B : ℕ} (hB : 1 ≤ B) {s : ℕ} (hs : s ≤ 2) {p : CartesianPowerSet Y s → Prop} (H : ∀ᶠ x in gen _, p x) :
    ∃ q : Y → Prop, (∀ᶠ y in gen Y, q y) ∧ ∀ x, (∀ i, q (pr i x)) → p x ∨ ∃ i m, p (fr h (Pi.single i (B * m)) x) := by
  interval_cases s
  · obtain ⟨_, ⟨x, hx, h0⟩, h1⟩ := H
    exact ⟨fun _ => True, Eventually.of_forall fun _ => trivial, fun y _ => Or.inl (Subsingleton.elim y ⟨x, hx⟩ ▸ h1 ⟨x, hx⟩ h0)⟩
  · exact ⟨_, one H, fun x hx => Or.inl (hx 0 x rfl)⟩
  obtain ⟨a, a0, a1⟩ := H
  have := Fintype.ofFinite τ
  obtain ⟨y₀, hy⟩ := slice (s := 1) (p := fun x => aeval x.1 a ≠ 0) ⟨a, a0, fun _ h => h⟩
  let g : a.support → MvPolynomial τ k := fun d => ∏ u, X u ^ d.1 (0, u)
  have e : ∀ x : Fin 2 × τ → kb, aeval x a = ∑ d : a.support, (a.coeff d.1 * ∏ u, x (1, u) ^ d.1 (1, u)) * aeval (fun u => x (0, u)) (g d) := fun x => by
    rw [aeval_eq_eval, eval_eq', ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [g, Fintype.prod_prod_type]; ring
  refine ⟨_, (one hy).and (orb hb h hB g), fun x hx => Or.inr ⟨0, ?_⟩⟩
  by_contra hn
  refine (hx 1).1 (tl x) rfl ((e _).trans ((hx 0).2 _ (fun m => ?_) y₀))
  by_contra h0
  refine hn ⟨m, a1 _ fun h1 => h0 ?_⟩
  rw [e] at h1
  simp only [fr, Pi.single_eq_same, Pi.single_eq_of_ne (one_ne_zero (α := Fin 2)), pow_zero, pow_one] at h1
  exact h1
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PartialFrobeniusOrbits
