import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.LocalIntegrality

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
variable {p : ℕ} [Fact p.Prime] {σ : Type} {io : ℂ →+* ℂ_[p]}

def PW (σ : Type) (S : Subring ℂ) : Subring (MP σ ℂ) := (MvPolynomial.map S.subtype).range

theorem mem_coeffSubring_iff {S : Subring ℂ} {Q : MP σ ℂ} : Q ∈ PW σ S ↔ ∀ d, Q.coeff d ∈ S := by
  constructor
  · rintro ⟨Q, rfl⟩ d
    rw [coeff_map]; exact (Q.coeff d).2
  · intro h
    rw [Q.as_sum]
    exact sum_mem fun d _ => ⟨monomial d ⟨_, h d⟩, map_monomial _ _ _⟩
theorem C_mem_coeffSubring₂ {S : Subring ℂ} {a : ℂ} (h : a ∈ S) : C a ∈ PW σ S := ⟨C ⟨a, h⟩, map_C _ _⟩
theorem X_mem_coeffSubring₂ {S : Subring ℂ} (i : σ) : X i ∈ PW σ S := ⟨X i, map_X _ _⟩
theorem coeffSubring_mono {S S' : Subring ℂ} (h : S ≤ S') : PW σ S ≤ PW σ S' := fun _ k => mem_coeffSubring_iff.2 fun d => h (mem_coeffSubring_iff.1 k d)
theorem aeval_mem_of_mem_coeffSubring {S : Subring ℂ} {F : Type} [CommRing F] [Algebra ℂ F] (A : Subring F) (h : ∀ a ∈ S, algebraMap ℂ F a ∈ A)
    {v : σ → F} (hv : ∀ i, v i ∈ A) {Q} (hQ : Q ∈ PW σ S) : aeval v Q ∈ A := by
  rw [aeval_def]
  exact eval₂_mem (fun d _ => h _ (mem_coeffSubring_iff.1 hQ d)) hv

theorem gauss_aux (x : σ → ℂ) (Q : MP σ ℂ) : ∃ k : ℕ, ∀ ε ∈ W io, ∀ L : σ → MP σ ℂ, (∀ i, L i ∈ PW σ (W io)) →
    ∃ R ∈ PW σ (W io), (p : MP σ ℂ) ^ k * (aeval (fun i => C (x i) + C ε * L i) Q - C (eval x Q)) = C ε * R := by
  have hp : ∀ k, (p : MP σ ℂ) ^ k ∈ PW σ (W io) := fun k => pow_mem (natCast_mem _ _) k
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ _ _ _ => ⟨0, zero_mem _, by simp⟩⟩
  | add P Q hP hQ =>
    obtain ⟨k, hP⟩ := hP
    obtain ⟨k', hQ⟩ := hQ
    refine ⟨k + k', fun ε h L hL => ?_⟩
    obtain ⟨R, m, e⟩ := hP ε h L hL
    obtain ⟨R', m', e'⟩ := hQ ε h L hL
    refine ⟨_, add_mem (mul_mem (hp k') m) (mul_mem (hp k) m'), ?_⟩
    simp only [map_add]
    linear_combination (p : MP σ ℂ) ^ k' * e + (p : MP σ ℂ) ^ k * e'
  | mul_X P i hP =>
    obtain ⟨k, hP⟩ := hP
    obtain ⟨a, ha⟩ := pow_W (io := io) (x i)
    obtain ⟨b, hb⟩ := pow_W (io := io) (eval x P)
    refine ⟨k + a + b, fun ε h L hL => ?_⟩
    obtain ⟨R, m, e⟩ := hP ε h L hL
    refine ⟨_, add_mem (mul_mem (mul_mem (hp b) m) (add_mem (C_mem_coeffSubring₂ ha) (mul_mem (hp a) (mul_mem (C_mem_coeffSubring₂ h) (hL i)))))
      (mul_mem (hp (k + a)) (mul_mem (C_mem_coeffSubring₂ hb) (hL i))), ?_⟩
    simp only [map_mul, map_pow, map_natCast, aeval_X, eval_X]
    linear_combination (p : MP σ ℂ) ^ (a + b) * (C (x i) + C ε * L i) * e

theorem gauss {x : σ → ℂ} {Q : MP σ ℂ} (h : eval x Q ∈ W io) : ∃ k : ℕ, ∀ N ≥ k, ∀ L : σ → MP σ ℂ, (∀ i, L i ∈ PW σ (W io)) →
    aeval (fun i => C (x i) + C ((p : ℂ) ^ N) * L i) Q ∈ PW σ (W io) := by
  obtain ⟨k, hk⟩ := gauss_aux (io := io) x Q
  refine ⟨k, fun N hN L hL => ?_⟩
  obtain ⟨R, m, e⟩ := hk _ (pow_mem (natCast_mem _ p) N) L hL
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h0 : (p : MP σ ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have e1 : (C ((p : ℂ) ^ (k + r)) : MP σ ℂ) * R = p ^ k * (p ^ r * R) := by rw [map_pow, map_natCast]; ring
  rw [sub_eq_iff_eq_add.1 (mul_left_cancel₀ h0 (e.trans e1))]
  exact add_mem (mul_mem (pow_mem (natCast_mem _ _) r) m) (C_mem_coeffSubring₂ h)

theorem near (hD : Dense (io '' Qb)) (x : ℂ) {e : ℂ} (he : e ≠ 0) : ∃ y ∈ Qb, ‖io (e⁻¹ * (x - y))‖ < 1 := by
  have h0 : 0 < ‖io e‖ := norm_pos_iff.2 ((map_ne_zero io).2 he)
  obtain ⟨_, ⟨y, hy, rfl⟩, k⟩ := hD.exists_dist_lt (io x) h0
  refine ⟨y, hy, ?_⟩
  rwa [map_mul, map_inv₀, norm_mul, norm_inv, map_sub, ← dist_eq_norm, inv_mul_lt_one₀ h0]

theorem adj_fin (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {J : Type} [Finite J] (y : J → ℂ) (hy : ∀ i, y i ∈ Qb) :
    ∃ K₁ ≥ K, FiniteDimensional ℚ K₁ ∧ ∀ i, y i ∈ K₁ := by
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range y)
    (by rintro _ ⟨i, rfl⟩; exact (mem_algebraicClosure_iff.1 (hy i)).isIntegral)
  exact ⟨K ⊔ IntermediateField.adjoin ℚ (Set.range y), le_sup_left, inferInstance,
    fun i => (le_sup_right : _ ≤ K ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩

abbrev sr (K : IntermediateField ℚ ℂ) : Subring ℂ := K.toSubalgebra.toSubring
def sb (y₀ : σ → ℂ) (s : ℂ) : MP σ ℂ →ₐ[ℂ] MP σ ℂ := aeval fun i => C (y₀ i) + C s * X i

theorem eval_affineSubst (y₀ y : σ → ℂ) {s : ℂ} (hs : s ≠ 0) (Q : MP σ ℂ) : eval (s⁻¹ • (y - y₀)) (sb y₀ s Q) = eval y Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [sb]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, hP]
    simp [sb, hs]

theorem coords [Finite σ] (hD : Dense (io '' Qb)) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (x : σ → ℂ) {S : Set (MP σ ℂ)}
    (hS : S.Finite) (h : ∀ Q ∈ S, Q ∈ PW σ (sr K) ∧ eval x Q ∈ W io) (N₀ : ℕ) : ∃ N ≥ N₀, ∃ K₁ ≥ K, FiniteDimensional ℚ K₁ ∧
    ∃ (y₀ : σ → ℂ) (κ : ℂ), (∀ i, y₀ i ∈ K₁ ∧ ((p : ℂ) ^ (N + 1))⁻¹ * (x i - y₀ i) ∈ W io) ∧ κ ∈ IntegersAwayFrom₂ K₁ 1 ∧ ‖io κ‖ = 1 ∧
      ∀ Q ∈ S, C κ * sb y₀ (p ^ N) Q ∈ PW σ (IntegersAwayFrom₂ K₁ 1) := by
  haveI := hS.to_subtype
  choose k hk using fun Q : S => gauss (h Q.1 Q.2).2
  obtain ⟨M, hM⟩ := (Set.finite_range k).bddAbove
  have h0 : ∀ k, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k p_ne
  choose y₀ hy e using fun i => near hD (x i) (h0 (M + N₀ + 1))
  obtain ⟨K₁, le, fin, m⟩ := adj_fin K y₀ hy
  have h1 : ∀ Q ∈ S, sb y₀ (p ^ (M + N₀)) Q ∈ PW σ (W io) := by
    intro Q hQ
    have := hk ⟨Q, hQ⟩ (M + N₀) ((hM ⟨_, rfl⟩).trans (Nat.le_add_right _ _)) _ fun i =>
      sub_mem (X_mem_coeffSubring₂ i) (C_mem_coeffSubring₂ (mul_mem (natCast_mem _ p) (mem_W.2 (e i).le)))
    convert this using 2
    unfold sb
    congr 1
    funext i
    have : (p : ℂ) ^ (M + N₀) * (p * (((p : ℂ) ^ (M + N₀ + 1))⁻¹ * (x i - y₀ i))) = x i - y₀ i := by
      rw [← mul_assoc, ← pow_succ, mul_inv_cancel_left₀ (h0 _)]
    rw [mul_sub (C _), ← map_mul, this, map_sub]; ring
  have h2 : ∀ Q ∈ S, sb y₀ (p ^ (M + N₀)) Q ∈ PW σ (sr K₁) := fun Q hQ =>
    aeval_mem_of_mem_coeffSubring _ (fun a ha => C_mem_coeffSubring₂ (le ha)) (fun i => add_mem (C_mem_coeffSubring₂ (m i)) (mul_mem (C_mem_coeffSubring₂ (pow_mem (natCast_mem _ _) _)) (X_mem_coeffSubring₂ i))) (h Q hQ).1
  obtain ⟨κ, k1, k2, k3⟩ := kappa (K := K₁) (io := io) (S := ⋃ Q ∈ S, ((sb y₀ (p ^ (M + N₀)) Q).coeffs : Set ℂ))
    (hS.biUnion fun _ _ => Finset.finite_toSet _) fun a ha => by
      obtain ⟨Q, hQ, ha⟩ := Set.mem_iUnion₂.1 ha
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨mem_coeffSubring_iff.1 (h2 Q hQ) d, mem_coeffSubring_iff.1 (h1 Q hQ) d⟩
  refine ⟨M + N₀, Nat.le_add_left _ _, K₁, le, fin, y₀, κ, fun i => ⟨m i, (e i).le⟩, k1, k2, fun Q hQ => mem_coeffSubring_iff.2 fun d => ?_⟩
  rw [coeff_C_mul]
  by_cases hd : (sb y₀ (p ^ (M + N₀)) Q).coeff d = 0
  · rw [hd, mul_zero]; exact zero_mem _
  · exact k3 _ (Set.mem_iUnion₂.2 ⟨Q, hQ, coeff_mem_coeffs d hd⟩)

end MumfordTateTateForms.LG.LevelRing.L
