import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ResidueTheorem
noncomputable section
open Filter Topology Function Matrix
namespace ArtinSoluble.L.Vec
open C.Rec Loc
namespace Res
variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] {D : Disc p I X} {ρ ρ' : I → ℝ}
  [DecidableEq I] {V : Type} [TopologicalSpace V]

theorem sum_roots {M : ℕ} (hM : 0 < M) (a b : ℕ) :
    ∑ ζ ∈ Polynomial.nthRootsFinset M (1 : ℂ_[p]), ζ⁻¹ ^ a * ζ ^ b = if a ≡ b [MOD M] then (M : ℂ_[p]) else 0 := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] M
  have w0 := hω.ne_zero hM.ne'
  split_ifs with e
  · rw [Finset.sum_congr rfl (g := fun _ => 1) fun ζ h => ?_]
    · simp [hω.card_nthRootsFinset]
    rw [← pow_eq_pow_of_modEq e ((Polynomial.mem_nthRootsFinset hM _).1 h), ← mul_pow,
      inv_mul_cancel₀ (Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero h), one_pow]
  · refine eq_zero_of_mul_eq_self_left (b := ω⁻¹ ^ a * ω ^ b) (fun h => e ?_) ?_
    · rwa [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ w0), (hω.isOfFinOrder hM.ne').pow_eq_pow_iff_modEq, ← hω.eq_orderOf] at h
    · rw [Finset.mul_sum]
      exact Finset.sum_equiv (Equiv.mulLeft₀ ω w0) (by simp [Polynomial.mem_nthRootsFinset hM, mul_pow, hω.pow_eq_one])
        fun _ _ => by simp; ring

theorem exists_fourier {M : ℕ} (hM : 0 < M) {h : (I → ℕ) → ℂ_[p]} (per : ∀ k k', (∀ i, k i ≡ k' i [MOD M]) → h k = h k') :
    ∃ c : (I → ℂ_[p]) →₀ ℂ_[p], (∀ ζ, c ζ ≠ 0 → ∀ i, ζ i ^ M = 1) ∧ (∀ k : I →₀ ℕ, (c.sum fun ζ b => b * mon ζ k) = h k) ∧
      ∀ ζ : I → ℂ_[p], (∀ i, ζ i ^ M = 1) → c ζ = avg M fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i := by
  let S := Fintype.piFinset fun _ : I => Polynomial.nthRootsFinset M (1 : ℂ_[p])
  have mem (ζ) : ζ ∈ S ↔ ∀ i, ζ i ^ M = 1 := by simp [S, Polynomial.mem_nthRootsFinset hM]
  refine ⟨.indicator S fun ζ _ => avg M fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i,
    fun ζ k => (mem ζ).1 (Finsupp.support_indicator_subset _ _ (Finsupp.mem_support_iff.2 k)), fun k => ?_,
    fun ζ k => Finsupp.indicator_of_mem ((mem ζ).2 k) _⟩
  rw [Finsupp.sum_indicator_index _ (by simp)]
  simp only [avg, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  have (a : I → Fin M) : ∑ ζ ∈ S, (∏ i, (ζ i)⁻¹ ^ (a i : ℕ)) * mon ζ k =
      if a = fun i => ⟨k i % M, Nat.mod_lt _ hM⟩ then (M : ℂ_[p]) ^ Fintype.card I else 0 := by
    simp only [mon, ← Finset.prod_mul_distrib]
    rw [← Finset.prod_univ_sum _ fun i (ζ : ℂ_[p]) => ζ⁻¹ ^ (a i : ℕ) * ζ ^ k i]
    simp only [sum_roots hM]
    simp [Finset.prod_ite_zero, funext_iff, Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, this]
  simpa [hM.ne'] using per _ k fun i => Nat.mod_modEq _ _

theorem spectrum_le (c : (I → ℂ_[p]) →₀ ℂ_[p]) {z : I → ℂ_[p]} {s : ℝ} (hs : 0 < s)
    (h : ∀ m, ‖mahlerCoefficient z (fun k => c.sum fun ζ b => b * mon ζ k) m‖ ≤ s ^ m.degree) {ζ} (hζ : c ζ ≠ 0) (i) : ‖ζ i - z i‖ ≤ s := by
  classical
  have e (P) : pair (fun k => c.sum fun ζ b => b * mon ζ k) P = ∑ ζ ∈ c.support, c ζ * P.eval ζ := by
    induction P using MvPolynomial.induction_on' with
    | add P Q h k => simp [h, k, mul_add, Finset.sum_add_distrib]
    | monomial k a => simp [pair_monomial, MvPolynomial.eval_monomial, Finsupp.sum, mon, Finset.mul_sum, mul_left_comm]
  have key (S : Finset (I → ℂ_[p])) (hS : ζ ∉ S) : ∃ (w : (I → ℂ_[p]) → ℂ_[p]) (K : ℝ), w ζ ≠ 0 ∧ (∀ ξ ∈ S, w ξ = 0) ∧
      ∀ m, ‖∑ ξ ∈ c.support, w ξ * mon (ξ - z) m‖ ≤ K * s ^ m.degree := by
    induction S using Finset.induction with
    | empty => exact ⟨c, 1, hζ, by simp, fun m => by have := h m; rw [mahlerCoefficient, e] at this; simpa [mon] using this⟩
    | insert η S _ ih =>
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨w, K, h1, h2, h3⟩ := ih hS.2
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hS.1
      refine ⟨fun ξ => w ξ * (ξ j - η j), K * (s + ‖z j - η j‖), mul_ne_zero h1 (sub_ne_zero.2 hj), by simp +contextual [h2], fun m => ?_⟩
      convert norm_add_le_of_le (h3 (m + .single j 1)) (norm_mul_le_of_le (le_refl ‖z j - η j‖) (h3 m)) using 1
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ => by simp [mon_add]; ring)
      · simp; ring
  obtain ⟨w, K, h1, h2, h3⟩ := key (c.support.erase ζ) (by simp)
  by_contra! l
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / ‖w ζ‖) ((one_lt_div hs).2 l)
  have := h3 (.single i n)
  rw [Finset.sum_eq_single_of_mem ζ (by simpa) fun ξ a b => by rw [h2 ξ (Finset.mem_erase.2 ⟨b, a⟩), zero_mul]] at this
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  simp at this; linarith

variable (D) in
def locAt (w : D.hol) : Subring (X → ℂ_[p]) where
  carrier := {g | ∀ᶠ n in atTop, g * w.1 ^ n ∈ D.hol}
  zero_mem' := by simp
  one_mem' := Eventually.of_forall fun n => (1 * w ^ n).2
  neg_mem' := by simp
  add_mem' h k := (Eventually.and h k).mono fun _ h => by rw [add_mul]; exact add_mem h.1 h.2
  mul_mem' h k := by
    obtain ⟨m, h, k⟩ := (Eventually.and h k).exists
    refine (eventually_ge_atTop (m + m)).mono fun n hl => ?_
    obtain ⟨l, rfl⟩ := exists_add_of_le hl
    convert mul_mem (mul_mem h k) (pow_mem w.2 l) using 1; ring

theorem hol_le_locAt (w : D.hol) : D.hol ≤ locAt D w := fun _ h => Eventually.of_forall fun n => mul_mem h (pow_mem w.2 n)

theorem inv_mem_locAt {d w : D.hol} (h : d ∣ w) : d.1⁻¹ ∈ locAt D w := (eventually_ge_atTop 2).mono fun n hl => by
  obtain ⟨⟨l, rfl⟩, u, rfl⟩ := And.intro (exists_add_of_le hl) h
  convert (d ^ (l + 1) * u ^ (2 + l)).2 using 1
  ext x; by_cases e : d.1 x = 0 <;> simp [e]; field_simp; ring

theorem root_near {M : ℕ} {ζ : ℂ_[p]} (h : ζ ^ p ^ M = 1) : ‖ζ - 1‖ < 1 ∧ P.padicLogarithm ζ = 0 := by
  have h0 : p ^ M ≠ 0 := NeZero.ne _
  have n : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])
  have := (MultiplicativeGroup.frob_near (u := ζ - 1) (by simpa [n, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max ζ (-1)) M).trans_lt Disc.ReciprocityFractions.p_lt
  have lt : ‖ζ - 1‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) h0).1 (by simpa [h] using this)
  exact ⟨lt, by simpa [h, MultiplicativeGroup.padicLog_eq_tail_mul (u := (1 : ℂ_[p])), NeZero.ne p] using (FExp.padicLog_prod₃ (.range (p ^ M)) fun _ => lt).2⟩

theorem Setting.residue_periodic (S : Setting D ρ V) {C : ℝ} {κ} (hκ : IsKernel D ρ (fun i => (S.W i - cst (S.z i)).1) (S.W₀ * ∏ i, S.W i).1 C κ)
    (hC : 0 ≤ C) (hsC : S.s * C < 1) {x₀ : X} (h₀ : at' x₀ S.A.det ≠ 0) {h : (I → ℕ) → ℂ_[p]} {M : ℕ}
    (per : ∀ k k', (∀ i, k i ≡ k' i [MOD p ^ M]) → h k = h k') (hW : ∀ a, S.v a ∈ box D S.ρ' → ∀ i, at' (S.v a) (S.W i) ^ p ^ M = 1)
    (hm : ∀ m, ‖mahlerCoefficient S.z (fun k => h k) m‖ ≤ S.s ^ m.degree) {T : Type} [Fintype T] {g : T → X → ℂ_[p]}
    (hg : ∀ t, g t ∈ locAt D S.A.det) (Pt : T → MvPolynomial I ℂ_[p]) (Q : (I →₀ ℕ) → ℂ_[p])
    (hQ : ∀ x, at' x S.A.det ≠ 0 → ∀ k, Q k = at' x S.A.det * ∑ t, g t x * (Pt t).eval ((S.k₀ + fun i => (k i : ℂ_[p])) ᵥ* S.A.map (at' x))) (a) :
    HasSum (fun m => mahlerCoefficient S.z (fun k => h k * Q k) m * κ m a)
      (∑ t, D.dfrac (fun i => (S.f i).1) S.v (S.Ψ fun ζ => avg (p ^ M) fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i) (g t) (Pt t) a) := by
  obtain ⟨c, h1, h2, h3⟩ := exists_fourier (NeZero.pos (p ^ M)) per
  obtain ⟨n, n0, hn⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 hg)).exists
  obtain ⟨Q', hQ'⟩ : ∃ Q' : MvPolynomial I ℂ_[p], ∀ k : I →₀ ℕ, Q'.eval (fun i => (k i : ℂ_[p])) = Q k := by
    refine ⟨.C (at' x₀ S.A.det) * ∑ t, .C (g t x₀) * (Pt t).eval₂ MvPolynomial.C fun j => ∑ i, (.C (S.k₀ i) + .X i) * .C (at' x₀ (S.A i j)), fun k => ?_⟩
    rw [hQ x₀ h₀]
    simp only [map_mul, map_sum, MvPolynomial.eval_C, ← MvPolynomial.eval_assoc, Function.comp_def, map_add, MvPolynomial.eval_X]
    rfl
  have := S.residue (g := g) (G := fun t => ⟨_, hn t⟩) (n := n) (Pt := Pt) (Q := Q') hκ hC hsC (fun _ _ _ => rfl) (fun k x => by
    have this (t) : at' x ⟨_, hn t⟩ = g t x * at' x S.A.det ^ n := rfl
    by_cases e : at' x S.A.det = 0
    · simp [e, n0]
    simp only [hQ', hQ x e, Finset.mul_sum, this]
    exact Finset.sum_congr rfl fun _ _ => by ring) c
    (fun ζ k => ⟨fun i => (root_near (h1 ζ k i)).1, fun i => (root_near (h1 ζ k i)).2, spectrum_le c S.pos (by simpa only [h2]) k⟩) a
  simp only [h2, hQ'] at this
  rwa [show (S.Ψ fun ζ => avg (p ^ M) fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i) = S.Ψ c from funext fun a => ?_]
  by_cases e : a ∈ S.v ⁻¹' box D S.ρ'
  · simp only [Setting.Ψ, Pi.mul_apply, h3 _ (hW a e)]
  · simp [Setting.Ψ, e]

end Res

end ArtinSoluble.L.Vec
