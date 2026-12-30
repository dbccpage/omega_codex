import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.PartialFrobenius

namespace ArthurParameters.Spectator.Round.Plane

open Function Filter Line

variable {k K ι κ : Type} [Field k] [CommRing K] [Algebra k K] [Fintype ι] [Fintype κ] {c n : ℕ} {P : Plane k K c} {i : Chart} {x z : K} {L M N : P.Line}
  {g : ι → P.Line} {s : ι → K} {t : κ → K}

theorem Line.pow_on (h : x ∈ L i) : ∀ n : ℕ, x ^ n ∈ ((n : ℤ) • L) i
  | 0 => by simpa using one_mem
  | n + 1 => pow_succ x n ▸ mul_mem (pow_on h n) h

variable (P i) in
structure Point where
  ideal : Submodule k K
  mul {x z : K} : x ∈ ideal → z ∈ (0 : P.Line) i → x * z ∈ ideal
  prime {x z : K} : x ∈ (0 : P.Line) i → z ∈ (0 : P.Line) i → x ∉ ideal → z ∉ ideal → x * z ∉ ideal
  one : 1 ∉ ideal

theorem exists_dual_of_points (W : ι → Submodule k K) (mul : ∀ a, ∀ x ∈ W a, ∀ z ∈ (0 : P.Line) i, x * z ∈ W a)
    (H : ∀ p : P.Point i, ∃ a, ∃ σ ∈ W a, s a * σ ∈ (0 : P.Line) i ∧ s a * σ ∉ p.ideal) : ∃ σ : ι → K, (∀ a, σ a ∈ W a) ∧ s ⬝ᵥ σ = 1 := by
  classical
  let J : Ideal (P.ring i) :=
    { carrier := {r | ∃ σ : ι → K, (∀ a, σ a ∈ W a) ∧ s ⬝ᵥ σ = r}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨σ, a, e⟩ ⟨τ, b, f⟩ => ⟨σ + τ, fun j => add_mem (a j) (b j), by simp [e, f]⟩
      smul_mem' := fun r _ ⟨σ, a, e⟩ => ⟨r.1 • σ, fun j => by simpa [mul_comm] using mul j _ (a j) r r.2, by simp [e]⟩ }
  by_contra n
  obtain ⟨m, hm, le⟩ := J.exists_le_maximal ((Ideal.ne_top_iff_one J).2 n)
  let I := (m.restrictScalars k).map (P.ring i).val.toLinearMap
  have mem (x : P.ring i) : x.1 ∈ I ↔ x ∈ m := Subtype.val_injective.mem_set_image
  obtain ⟨a, σ, h, r, ne⟩ := H ⟨I, by rintro _ z ⟨x, h, rfl⟩ hz; exact ⟨_, m.mul_mem_right ⟨z, hz⟩ h, rfl⟩,
    fun {x z} a b u v => mt (mem (⟨x, a⟩ * ⟨z, b⟩)).1 (hm.isPrime.mul_notMem (mt (mem _).2 u) (mt (mem _).2 v)), mt (mem 1).1 m.one_notMem⟩
  exact ne ((mem ⟨_, r⟩).2 (le ⟨Pi.single a σ, fun b => by by_cases e : b = a <;> simp [e, h], by simp⟩))

namespace Point

variable (p : P.Point i)

noncomputable def zero (L : P.Line) : Submodule k K := p.ideal / (-L) i

variable {p}

theorem zero_mul (h : x ∈ p.zero L) (m : z ∈ M.Γ) (e : L + M = N := by lines) : x * z ∈ p.zero N := e ▸ fun σ hσ =>
  mul_assoc x z σ ▸ h _ (mul_mem (mem_Γ.1 m i) hσ)

theorem mul_ne (hx : x ∈ L.Γ) (hz : z ∈ M.Γ) (a : x ∉ p.zero L) (b : z ∉ p.zero M) : x * z ∉ p.zero (L + M) := fun h =>
  a fun σ hσ => by_contra fun u => b fun τ hτ => by_contra fun v =>
    p.prime (mul_mem (mem_Γ.1 hx i) hσ) (mul_mem (mem_Γ.1 hz i) hτ) u v (mul_mul_mul_comm x z σ τ ▸ h _ (mul_mem hσ hτ))

theorem pow_ne (h : x ∈ L.Γ) (a : x ∉ p.zero L) : ∀ n : ℕ, x ^ n ∉ p.zero ((n : ℤ) • L)
  | 0 => fun z => p.one (by simpa using z 1 (Line.cast one_mem))
  | n + 1 => by simpa [pow_succ, add_smul] using mul_ne (pow_Γ h n) h (pow_ne h a n) a

variable (p) in
def ring : Subalgebra k K where
  carrier := {x | ∃ r ∈ (0 : P.Line) i, r ∉ p.ideal ∧ r * x ∈ (0 : P.Line) i}
  algebraMap_mem' c := ⟨1, one_mem, p.one, mul_mem (M := 0) one_mem ((P.ring i).algebraMap_mem c)⟩
  mul_mem' := fun ⟨r, a, u, x⟩ ⟨s, b, v, z⟩ => ⟨r * s, mul_mem a b, p.prime a b u v, by rw [mul_mul_mul_comm]; exact mul_mem x z⟩
  add_mem' := fun ⟨r, a, u, x⟩ ⟨s, b, v, z⟩ => ⟨r * s, mul_mem a b, p.prime a b u v, by
    rw [mul_add, mul_right_comm, mul_assoc r s]; exact add_mem (mul_mem x b) (mul_mem a z)⟩

theorem mem_ring (h : x ∈ (0 : P.Line) i) : x ∈ p.ring := ⟨1, one_mem, p.one, by simpa⟩

end Point

abbrev Gens (L : P.Line) (s : ι → K) : Prop := Spans (fun _ => L) s

theorem exists_gens (H : ∀ i (p : P.Point i), ∃ σ, (∀ a, s a * σ ∈ (0 : P.Line) i) ∧ ∃ a, s a * σ ∉ p.ideal) : ∃ L : P.Line, Gens L s := by
  let V := Submodule.span k (.range s)
  have mem (a) : s a ∈ V := Submodule.subset_span ⟨a, rfl⟩
  choose σ hσ one using fun i => exists_dual_of_points (s := s) (i := i) (fun _ => P.R i / V)
    (fun _ x h z m v hv => mul_right_comm x v z ▸ mul_mem (L := 0) (N := 0) (h v hv) m) fun p =>
    let ⟨σ, h, a, n⟩ := H i p
    ⟨a, σ, fun _ m => (Submodule.span_le (p := (P.R i).comap (.mulLeft k σ))).2 (Set.range_subset_iff.2 fun a => by simpa [mul_comm] using! h a) m, h a, n⟩
  have le (i) : P.R i / V * (V * P.R i) ≤ P.R i := by
    rw [← mul_assoc]
    exact (mul_le_mul' (Submodule.le_div_iff_mul_le.1 le_rfl) le_rfl).trans (P.R_mul le_rfl).le
  have mem' (a i) : s a ∈ V * P.R i := mul_one (s a) ▸ Submodule.mul_mem_mul (mem a) one_mem
  let L : P.Line := ⟨fun i => V * P.R i, fun l => by rw [mul_assoc, P.R_mul l], fun i => ⟨_, (mul_comm ..).trans ((le i).antisymm fun x h => by
    rw [← one_mul x, ← one i, dotProduct_comm, dotProduct, Finset.sum_mul]
    exact sum_mem fun a _ => mul_assoc _ (s a) x ▸ Submodule.mul_mem_mul (hσ i a) (Submodule.mul_mem_mul (mem a) h))⟩⟩
  refine ⟨L, fun a => mem_Γ.2 (mem' a), fun i => ⟨σ i, fun a => ?_, one i⟩⟩
  rw [← mul_one (σ i a)]
  exact Submodule.mul_induction_on (Line.cast one_mem : 1 ∈ (L + -L) i)
    (fun x h z m => mul_assoc _ x z ▸ mul_mem (L := 0) (le i (Submodule.mul_mem_mul (hσ i a) h)) m) (by simp +contextual [mul_add, add_mem])

namespace Spans

theorem of_points (mem : ∀ a, s a ∈ (g a).Γ) (H : ∀ i (p : P.Point i), ∃ a, s a ∉ p.zero (g a)) : Spans g s :=
  ⟨mem, fun i => exists_dual_of_points (i := i) (P := P) _ (fun _ _ a _ b => mul_mem a b) fun p => (H i p).imp fun a h => by
    by_contra! n
    exact h fun σ m => n σ m (mul_mem (mem_Γ.1 (mem a) i) m)⟩

theorem point (h : Spans g s) (p : P.Point i) : ∃ a, s a ∉ p.zero (g a) := by
  by_contra! n
  obtain ⟨σ, m, e⟩ := h.one i
  exact p.one (e ▸ sum_mem fun a _ => n a _ (m a))

theorem mem_of (h : Spans g s) (H : ∀ a, x * s a ∈ (M + g a).Γ) : x ∈ M.Γ := mem_Γ.2 fun i => by
  obtain ⟨σ, m, e⟩ := h.one i
  rw [← mul_one x, ← e, dotProduct, Finset.mul_sum]
  exact sum_mem fun a _ => mul_assoc x _ _ ▸ mul_mem (mem_Γ.1 (H a) i) (m a)

theorem sub (h : Gens L s) (H : ∀ a, s a ∈ M.Γ) : 1 ∈ (M - L).Γ := h.mem_of (by simpa)

theorem pow (h : Gens L s) (n : ℕ) : Gens ((n : ℤ) • L) (s ^ n) :=
  of_points (fun a => pow_Γ (h.mem a) n) fun _ p => (h.point p).imp fun a e => p.pow_ne (h.mem a) e n

theorem factor {f : ι × κ → K} (h : Gens N f) (u : Kˣ) (e : ∀ a b, s a * t b = u * f (a, b)) : ∃ L : P.Line, Gens L t := exists_gens fun i p => by
  obtain ⟨⟨a, b⟩, n⟩ := h.point p
  obtain ⟨σ, m, n⟩ := not_forall₂.1 n
  have E (b) : t b * (s a * u⁻¹.1 * σ) = f (a, b) * σ := by linear_combination u⁻¹.1 * σ * e a b + f (a, b) * σ * u.mul_inv
  exact ⟨_, fun b => (E b).symm ▸ mul_mem (mem_Γ.1 (h.mem _) i) m, b, (E b).symm ▸ n⟩

theorem sim {F : K →+* K} {a b} (h : Gens L s) (d : P.RaisesCoordinatesToPowers F a b) (h' : Gens M (F ∘ s)) : Sim F L M := by
  have reg {i x} (m : x ∈ (0 : P.Line) i) : F x ∈ (0 : P.Line) i := Line.cast (d.res (j := 0) (m := 0) (Line.cast m))
  refine ⟨1, fun i x m => ?_, fun i x m => ?_⟩
  · obtain ⟨σ, hσ, e⟩ := h.one i
    rw [Units.val_one, ← map_one F, ← e, dotProduct, map_sum, Finset.sum_mul]
    exact sum_mem fun a _ => by simpa [mul_assoc] using mul_mem (N := M) (mem_Γ.1 (h'.mem a) i) (reg (mul_mem (hσ a) m))
  · obtain ⟨σ, hσ, e⟩ := h'.one i
    rw [inv_one, Units.val_one, ← e, dotProduct_comm, dotProduct, Finset.sum_mul]
    exact sum_mem fun a _ => by simpa [mul_assoc] using mul_mem (N := -M) (hσ a) (reg (mul_mem (mem_Γ.1 (h.mem a) i) m))

end Spans

def Line.Trivial (L : P.Line) : Prop := ∃ u : Kˣ, u.1 ∈ L.Γ ∧ u⁻¹.1 ∈ (-L).Γ

theorem Sim.trivial {F : K →+* K} (h : Sim F L M) (t : N.Trivial) : ∀ n : ℕ, Sim F L (M - (n : ℤ) • N)
  | 0 => h.cast
  | n + 1 => by
    obtain ⟨v, f, g⟩ := h.trivial t n
    obtain ⟨u, a, b⟩ := t
    refine ⟨u⁻¹ * v, fun i x m => ?_, fun i x m => ?_⟩ <;> simp only [mul_inv, inv_inv, Units.val_mul, mul_assoc]
    exacts [mul_mem (mem_Γ.1 b i) (f i x m), mul_mem (mem_Γ.1 a i) (g i x m)]

variable [Infinite k] (p : P.Part)

theorem Line.Trivial.dot : L.Trivial → p.dot L = 0 := fun ⟨_, a, b⟩ => p.dot_eq_zero a b (by simpa using p.ne_zero) (by simpa using p.ne_zero)

theorem Part.dot_le (g : N.Gen) (h : 1 ∈ (M - L).Γ) : p.dot N L ≤ p.dot N M := by simpa using p.dot_nonneg g h (by simpa using p.ne_zero)

theorem Spans.dot_congr {t : ι → K} (a : Gens L s) (b : Gens M t) (e : ∀ i, p.ε * s i = p.ε * t i) : p.dot L = p.dot M := by
  have H {L M N : P.Line} {s t : ι → K} (a : Gens L s) (b : Gens M t) (e : ∀ i, p.ε * s i = p.ε * t i) (g : N.Gen) : p.dot L N ≤ p.dot M N := by
    refine sub_nonneg.1 (slope_nonneg (p.pole * p.dot N P.h₁) (.of_forall fun n => ?_))
    have E (i) : p.ε * (s ^ n) i = p.ε * t i ^ n := by rcases n with _ | n; exacts [by simp, by rw [← p.idem.pow_succ_eq n, Pi.pow_apply, ← mul_pow, e, mul_pow]]
    have := p.dot_nonneg g ((a.pow n).mem_of (x := p.ε) (M := (p.pole : ℤ) • P.h₁ + (n : ℤ) • (M - L)) fun i => E i ▸ mul_Γ (S_le_Γ p.mem rfl) (pow_Γ (b.mem i) n))
      (p.idem.eq.symm ▸ p.ne_zero)
    simpa [p.dot_comm _ N, mul_sub] using this
  replace H {N} (g) := (H (N := N) a b e g).antisymm (H b a (fun i => (e i).symm) g)
  ext N
  obtain ⟨n, g, l⟩ := (N.eventually_gen.and (eventually_ge_atTop 0)).exists
  simpa [H gen₁, H gen₂] using H g

end ArthurParameters.Spectator.Round.Plane
