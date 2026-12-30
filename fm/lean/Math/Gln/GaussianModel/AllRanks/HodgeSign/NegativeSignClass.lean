import Gln.GaussianModel.AllRanks.HodgeSign.ClassGroups

namespace Grand.Sign
open Pointwise Submodule Filter Topology Finset
variable {A : Type*} [CommRing A] [Algebra ℝ A] {F : Cone A} {H w x y pt : A} {k : ℕ} {V : Submodule ℝ A}

structure Seed (F : Cone A) (ρ : ℝ) (ξ H : A) {ι : Type} [Fintype ι] (L : ι → Fin (k + 1) → A) (c : ι → ℝ) : Prop where
  free (a i) : L a i ∈ F
  rest : H - ∑ a, ∑ i, L a i ∈ F
  prim : H * ξ = 0
  sum : H ∣ ρ • ξ - ∑ a, c a • ∏ i, L a i
  apart (a b) : L a 0 * L b 0 = 0
  key (a) : (∏ i, L a i) * ((1 - ρ) • ξ + c a • ∏ i, (L a i - H)) = 0

def HasSeed (F : Cone A) (ρ : ℝ) (ξ : A) : Prop := ∃ (H : A) (ι : Type) (_ : Fintype ι) (k : ℕ) (L : ι → Fin (k + 1) → A) (c : ι → ℝ), Seed F ρ ξ H L c

theorem HasSeed.map {B : Type*} [CommRing B] [Algebra ℝ B] {F' : Cone B} {ρ ξ} (h : HasSeed F ρ ξ) (f : A →ₐ[ℝ] B) (m : ∀ x ∈ F, f x ∈ F') :
    HasSeed F' ρ (f ξ) :=
  let ⟨H, ι, _, k, L, c, s⟩ := h
  ⟨f H, ι, ‹_›, k, fun a i => f (L a i), c, fun a i => m _ (s.free a i), by simpa using m _ s.rest, by simpa using congr(f $s.prim),
    by simpa using map_dvd f s.sum, fun a b => by simpa using congr(f $(s.apart a b)), fun a => by simpa using congr(f $(s.key a))⟩

theorem prod_mem_submodule {a : Fin k → A} (h : ∀ i, a i ∈ V) : ∏ i, a i ∈ V ^ k := V.pow_subset_pow (prod_mem_pow h)

theorem eventually_pos (ν : A →ₗ[ℝ] ℝ) (v : Fin k → A) (p : 0 < ν (w * H ^ k)) : ∀ᶠ ε : ℚ in 𝓝[>] 0, 0 < ν (w * ∏ i, (H + (ε : ℝ) • v i)) := by
  have c (s : Finset (Fin k)) : ∀ w, Continuous fun ε : ℝ => ν (w * ∏ i ∈ s, (H + ε • v i)) := by
    induction s using cons_induction with
    | empty => simp [continuous_const]
    | cons i s _ ih =>
      refine fun w => ((ih (w * H)).add (continuous_id.mul (ih (w * v i)))).congr fun ε => ?_
      simp [-cons_eq_insert, mul_add, add_mul, mul_assoc]
  exact nhdsWithin_le_nhds ((((c univ w).comp Rat.continuous_coe_real).tendsto 0).eventually_const_lt (by simpa))

theorem Piece.exists_cycles (P : Piece F (2 * k + 1) V H pt) (ν ℓ : A →ₗ[ℝ] ℝ) (one : ν pt = 1) (prim : ∀ w, ℓ (H * w) = 0) (m : x ∈ V ^ k)
    (p : 0 < ℓ x) : ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℝ) (L : ι → Fin k → A), (∀ a i, L a i ∈ V) ∧ (∀ a i, L a i ∈ F) ∧
      H - ∑ a, ∑ i, L a i ∈ F ∧ H ∣ x - ∑ a, b a • ∏ i, L a i ∧ (∀ a, 0 < b a * ℓ (∏ i, L a i)) ∧ ∀ a, 0 < ν (H * (∏ i, L a i) * ∏ i, (H - L a i)) := by
  let G := V.toAddSubgroup ⊓ F.below H
  obtain ⟨ι, _, b, v, g, pos, rfl⟩ : ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℝ) (v : ι → Fin k → A), (∀ a i, v a i ∈ G) ∧
      (∀ a, 0 < b a * ℓ (∏ i, v a i)) ∧ x = ∑ a, b a • ∏ i, v a i := by
    have n : x ∈ span ℝ ((G : Set A) ^ k) := span_pow (R := ℝ) (G : Set A) k ▸ pow_le_pow_left' P.ample k m
    apply monomial_induction G ℓ _ _ n p
    · rintro _ _ ⟨ι, _, b, v, g, p, rfl⟩ ⟨ι', _, b', v', g', p', rfl⟩
      exact ⟨ι ⊕ ι', inferInstance, Sum.elim b b', Sum.elim v v', Sum.forall.2 ⟨g, g'⟩, Sum.forall.2 ⟨p, p'⟩, by simp⟩
    · intro z m b p
      obtain ⟨v, g, rfl⟩ := Set.mem_pow_iff_prod.1 m
      exact ⟨Unit, inferInstance, fun _ => b, fun _ => v, fun _ => g, fun _ => p, by simp⟩
  obtain ⟨h, ph, eh⟩ := P.pos
  obtain ⟨ε, (pε : 0 < ε), fε, bε⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 fun a => eventually_all.2 fun i =>
    Cone.eventually_mem P.free (g a i).2).and (eventually_all.2 fun a => eventually_pos (w := H ^ (k + 1)) (H := H) ν (v a) (by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, eh]; simpa [one])))).exists
  have low (a i) : H + (ε : ℝ) • v a i ∈ F.below H := by
    obtain ⟨n, -, q⟩ := (g a i).2
    obtain ⟨N, l⟩ := exists_nat_ge (ε * n + 1)
    refine ⟨N, add_mem (nsmul_mem P.free N) (fε a i), ?_⟩
    convert add_mem (F.smul_mem pε.le q) (F.smul_mem (sub_nonneg.2 l) P.free) using 1
    push_cast
    module
  obtain ⟨θ, (pθ : 0 < θ), fθ, bθ⟩ := (eventually_mem_nhdsWithin.and ((Cone.eventually_mem P.free (neg_mem (sum_mem (t := univ) fun a _ =>
    sum_mem (t := univ) fun i _ => low a i))).and (eventually_all.2 fun a =>
      eventually_pos (w := H * ∏ i, (H + (ε : ℝ) • v a i)) (H := H) ν (fun i => -(H + (ε : ℝ) • v a i)) (by convert bε a using 2; ring)))).exists
  have dv (a) : H ∣ ∏ i, (θ : ℝ) • (H + (ε : ℝ) • v a i) - (θ * ε : ℝ) ^ k • ∏ i, v a i := by
    convert dvd_prod_sub (d := H) (s := univ) (a := fun i => (θ : ℝ) • (H + (ε : ℝ) • v a i)) (b := fun i => (θ * ε : ℝ) • v a i)
      fun i => ⟨(θ : ℝ) • 1, by rw [mul_smul_one]; module⟩
    simp [prod_smul]
  refine ⟨ι, ‹_›, fun a => b a / (θ * ε) ^ k, fun a i => (θ : ℝ) • (H + (ε : ℝ) • v a i),
    fun a i => V.smul_mem _ (add_mem P.mem (V.smul_mem _ (g a i).1)), fun a i => F.smul_mem pθ.le (fε a i), ?_, ?_, fun a => ?_, fun a => ?_⟩
  · simpa only [smul_neg, smul_sum, ← sub_eq_add_neg] using fθ
  · rw [dvd_sub_comm, ← sum_sub_distrib]
    refine dvd_sum fun a _ => ?_
    convert dvd_smul_of_dvd (b a / (θ * ε) ^ k) (dv a) using 1
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ (by positivity)]
  · obtain ⟨w, e⟩ := dv a
    rw [eq_add_of_sub_eq e, map_add, prim, map_smul, zero_add, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact pos a
  · have := bθ a
    simp only [smul_neg, ← sub_eq_add_neg] at this
    rw [prod_smul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
    positivity

theorem Piece.hasSeed (P : Piece F (2 * k + 1) V H pt) {s : ℝ} (m : x ∈ V ^ k) (prim : H ^ 2 * x = 0) (sq : H * x * x = s • pt)
    (neg : (-1) ^ k * s < 0) (y2 : y ^ 2 = 0) (real : ∀ t ≥ (0 : ℝ), t • y ∈ F) :
    ∀ᶠ ρ in 𝓝[>] 0, ∃ ξ, HasSeed F ρ ξ ∧ ξ ^ 2 = (-2 * s) • (pt * y) := by
  obtain rfl | n := eq_or_ne pt 0
  · exact .of_forall fun ρ => ⟨0, ⟨0, Empty, inferInstance, 0, 0, 0, by constructor <;> simp⟩, by simp⟩
  obtain ⟨ν, one⟩ := Module.Projective.exists_dual_eq_one ℝ n
  obtain ⟨ι, _, b, L, mem, free, rest, ⟨γ, eγ⟩, pos, pβ⟩ := P.exists_cycles ν (-(-1 : ℝ) ^ k • ν ∘ₗ .mulLeft ℝ (H * x)) one
    (fun w => by simp [-LinearMap.mulLeft_mul, show H * x * (H * w) = 0 by linear_combination w * prim]) m
    (by simpa [-LinearMap.mulLeft_mul, sq, one])
  have top {u v} (a : u ∈ V ^ k) (b : v ∈ V ^ k) : ∃ r : ℝ, H * u * v = r • pt :=
    P.exists_smul (by convert mul_mem_mul (mul_mem_mul P.mem a) b using 1; ring)
  choose σ eσ using fun a => top m (prod_mem_submodule (mem a))
  choose β eβ using fun a => top (prod_mem_submodule (mem a)) (prod_mem_submodule fun i => sub_mem P.mem (mem a i))
  replace pβ (a) : 0 < β a := by simpa [eβ, one] using pβ a
  replace pos (a) : 0 < b a * (-(-1) ^ k * σ a) := by simpa [-LinearMap.mulLeft_mul, eσ, one] using pos a
  let τ (a) := 2 * β a * (b a / (-(-1) ^ k * σ a))
  have pτ (a) : 0 < τ a := mul_pos (mul_pos two_pos (pβ a)) (div_pos_iff.2 (mul_pos_iff.1 (pos a)))
  have ct : ContinuousAt (fun ρ : ℝ => ∑ a, ρ / (1 - ρ) * τ a) 0 := by fun_prop (disch := simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (one_pos (α := ℝ))),
    nhdsWithin_le_nhds (ct.tendsto.eventually_le_const (u := 1) (by simp))] with ρ (pρ : 0 < ρ) (lρ : ρ < 1) (small : _ ≤ _)
  have qρ := sub_pos.2 lρ
  obtain ⟨t, c, pt', lt, ec, et⟩ : ∃ t c : ι → ℝ, (∀ a, 0 ≤ t a) ∧ ∑ a, t a ≤ 1 ∧ (∀ a, (1 - ρ) * σ a + c a * (-1) ^ k * β a = 0) ∧
      ∀ a, c a * t a = 2 * ρ * b a := by
    refine ⟨_, fun a => (1 - ρ) * (-(-1) ^ k * σ a) / β a, fun a => by have := pτ a; positivity, small, fun a => ?_, fun a => ?_⟩
    · have := pβ a
      obtain e | e := neg_one_pow_eq_or ℝ k <;> simp only [e] <;> field_simp <;> ring
    · have := pβ a
      have := right_ne_zero_of_mul (right_ne_zero_of_mul (pos a).ne')
      simp only [τ]
      field_simp
  refine ⟨x * y - H * x, ⟨H + y, ι, ‹_›, k, fun a => Fin.cons (t a • y) (L a), c, fun a => Fin.cases (real _ (pt' a)) (free a), ?_, ?_, ?_,
    fun a b => by simp [← pow_two, y2], fun a => ?_⟩, ?_⟩
  · convert add_mem rest (real _ (sub_nonneg.2 lt)) using 1
    simp only [Fin.sum_cons, sum_add_distrib, ← sum_smul]
    module
  · linear_combination x * y2 - prim
  · have e : ∑ a, c a • ∏ i, Fin.cons (t a • y) (L a) i = (2 * ρ) • (y * ∑ a, b a • ∏ i, L a i) := by
      simp only [Fin.prod_cons, mul_sum, smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, et]
    rw [e, show ∑ a, b a • ∏ i, L a i = x - H * γ by rw [← eγ]; ring]
    refine ⟨ρ • (2 * y * γ - x), ?_⟩
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    linear_combination -2 * algebraMap ℝ A ρ * γ * y2
  · obtain ⟨g, e⟩ : y ∣ ∏ i, (L a i - (H + y)) - ∏ i, -(H - L a i) := dvd_prod_sub fun i => ⟨-1, by ring⟩
    have e₁ := eσ a
    have e₂ := eβ a
    have e₃ := congr(algebraMap ℝ A $(ec a))
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, eq_add_of_sub_eq e, prod_neg, card_fin, Algebra.smul_def, map_add, map_mul,
      map_pow, map_neg, map_one, map_zero] at e₁ e₂ e₃ ⊢
    linear_combination algebraMap ℝ A (t a) * (-y * (algebraMap ℝ A (1 - ρ) * e₁ + algebraMap ℝ A (c a) * (-1) ^ k * e₂ + pt * e₃) + (∏ i, L a i) *
      (algebraMap ℝ A (1 - ρ) * x + algebraMap ℝ A (c a) * ((algebraMap ℝ A (t a) - 1) * (y * g + (-1) ^ k * ∏ i, (H - L a i)) - H * g)) * y2)
  · simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat] at sq ⊢
    linear_combination x ^ 2 * y2 + x * prim - 2 * y * sq

theorem Piece.hasSeed_even (P : Piece F (2 * k) V H pt) {s : ℝ} (m : x ∈ V ^ k) (prim : H * x = 0) (sq : x ^ 2 = s • pt)
    (neg : (-1) ^ k * s < 0) (w2 : w ^ 2 = 0) (free : w ∈ F) (y2 : y ^ 2 = 0) (real : ∀ t ≥ (0 : ℝ), t • y ∈ F) :
    ∀ᶠ ρ in 𝓝[>] 0, ∃ ξ, HasSeed F ρ ξ ∧ ξ ^ 2 = (-2 * s) • (pt * w * y) :=
  (P.line free w2).hasSeed (pow_le_pow_left' (le_sup_left (a := V)) k m) (by linear_combination (H + 2 * w) * prim + x * w2)
    (by rw [← smul_mul_assoc]; linear_combination x * prim + w * sq) neg y2 real

end Grand.Sign
