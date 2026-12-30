import Gln.GaussianModel.AllRanks.HodgeSign.UniversalGenericFamily
import Gln.GaussianModel.AllRanks.HodgeSign.ClassRing

namespace Grand.Sign
open Chow (of)
open Finset Pointwise Toric Nullity
variable {E : Type} [AddCommGroup E] {H D : Val E → ℝ} {d : ℕ}

def dominated (H : Val E → ℝ) (T : Set (Val E → ℝ)) : Set (Chow E) := of '' {u ∈ T | Dominates H u}

theorem isToric_of_dominates (p : IsPolytope H) (h : Dominates H D) : IsToric D := ⟨_, _, h.1, p, by simp⟩

theorem abs_num_le (Y : Numbers E d) (p : IsPolytope H) {T} (j : ℕ) {z}
    (pos : ∀ k (P : Fin k → Val E → ℝ), (∀ i, IsPolytope (P i)) → 0 ≤ Y.num (z * ∏ i, of (P i))) :
    ∀ m ∈ dominated H T ^ j, |Y.num (z * m)| ≤ Y.num (z * of H ^ j) := by
  induction j generalizing z with
  | zero => simpa using (abs_of_nonneg (pos 0 0 (by simp))).le
  | succ j ih =>
    rw [pow_succ', pow_succ']
    rintro _ ⟨_, ⟨u, ⟨-, h⟩, rfl⟩, m, n, rfl⟩
    have step {Q} (q : IsPolytope Q) := abs_le.1 (ih (z := z * of Q) (fun k P p => by
      simpa [Fin.prod_univ_succ, mul_assoc] using pos _ (Fin.cons Q P) (Fin.cases q p)) m n)
    have a := step h.1
    have b := step h.2
    simp only [Chow.of_add p.toric (isToric_of_dominates p h), Chow.of_sub p.toric (isToric_of_dominates p h), mul_add, add_mul, mul_sub, sub_mul,
      map_add, map_sub, mul_assoc] at a b ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_num_le_volume (Y : Numbers E (d + 1)) (p : IsPolytope H) {T m j} (h : m ∈ dominated H T ^ j) : |Y.num m| ≤ Y.num (of H ^ j) := by
  refine one_mul m ▸ one_mul (of H ^ j) ▸ abs_num_le Y p j (fun k P q => ?_) m h
  rw [one_mul]
  cases k
  exacts [(Y.graded P (by omega)).ge, Y.prod_nonneg univ_nonempty fun i _ => q i]

theorem mem_degree_of_dominated {T m} (h : m ∈ dominated H T ^ d) : m ∈ degree E d := by
  obtain ⟨v, n, rfl⟩ := Set.mem_pow_iff_prod.1 h
  choose u _ e using fun i => (Set.mem_image ..).1 (n i)
  simpa only [e] using prod_mem_degree u

theorem exists_fibres (Y : Numbers E (d + 1)) (p : IsPolytope H) (pos : 0 < Y.num (of H ^ (d + 1))) :
    ∃ (a : E) (u : Fin d → E), Y.num (fibre a * ∏ i, fibre (u i)) ≠ 0 := by
  obtain ⟨s, -, h⟩ := isPolytope_iff.1 p
  have := Y.prod_mono (s := (univ : Finset (Fin (d + 1)))) (fun _ _ => p) (fun _ _ => .sum (s := s) fun φ _ => isPolytope_poles φ) fun _ _ G => by
    obtain ⟨φ, m, e⟩ := h G
    exact e ▸ (le_max_left ..).trans (single_le_sum (fun φ _ => poles_nonneg φ) m G)
  rw [prod_const, card_fin, Chow.of_sum fun φ _ => isToric_poles φ, prod_univ_sum, map_sum] at this
  obtain ⟨u, -, n⟩ := exists_ne_zero_of_sum_ne_zero (pos.trans_le this).ne'
  exact ⟨u 0, (u ·.succ), by rwa [Fin.prod_univ_succ] at n⟩

variable [Module ℝ E]

theorem IsSteady.num_smul {Y : Numbers E d} (h : IsSteady Y) (φ : E) {k} (u : Fin k → E) {t : ℝ} (p : 0 ≤ t) :
    Y.num (fibre (t • φ) * ∏ i, fibre (u i)) = t * Y.num (fibre φ * ∏ i, fibre (u i)) := by
  obtain ⟨C, h⟩ := h φ k u
  have mul (n : ℕ) (ψ : E) : Y.num (fibre (n • ψ) * ∏ i, fibre (u i)) = n * Y.num (fibre ψ * ∏ i, fibre (u i)) := by
    rw [fibre, show poles (n • ψ) = n • poles ψ by ext; simp [poles, mul_max_of_nonneg], Chow.of_nsmul (isToric_poles ψ), smul_mul_assoc, map_nsmul,
      nsmul_eq_mul, fibre]
  by_contra ne
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_sub_pos.2 ne) (C + Y.num (fibre φ * ∏ i, fibre (u i)))
  have fr : n * t - ⌊n * t⌋₊ ∈ Set.Icc (0 : ℝ) 1 := ⟨Nat.zero_le_self_sub_floor (by positivity), (Nat.self_sub_floor_lt_one _).le⟩
  have a := num_fibre_add Y (⌊n * t⌋₊ • φ) ((n * t - ⌊n * t⌋₊) • φ) u
  have b := num_fibre_add Y (n • t • φ) (-((n * t - ⌊n * t⌋₊) • φ)) u
  rw [show ⌊n * t⌋₊ • φ + (n * t - ⌊n * t⌋₊) • φ = n • t • φ by module, mul, mul] at a
  rw [show n • t • φ + -((n * t - ⌊n * t⌋₊) • φ) = ⌊n * t⌋₊ • φ by module, mul, mul, fibre_neg] at b
  have x := h _ fr
  have y := num_fibre_nonneg Y φ u
  rw [← abs_nsmul, nsmul_eq_mul] at l
  exact l.not_ge (abs_le.2 ⟨by nlinarith [fr.2], by nlinarith [fr.1]⟩)

theorem HasPowers.exists_curves {Y : Numbers E (d + 1)} (h : HasPowers Y) (steady : IsSteady Y) {a : E} {u : Fin d → E}
    (n : Y.num (fibre a * ∏ i, fibre (u i)) ≠ 0) (I C : Type) [Fintype I] [Fintype C] [Nonempty C] :
    ∃ (U : Type) (_ : AddCommGroup U) (N : Nullity U) (f : I → E →+ U) (z : C → U), N.HasGenericMembers ∧ (∀ i, N.IsCopy Y (f i)) ∧
      (∀ c, ∀ t ≥ (0 : ℝ), t • N.cl (poles (z c)) ∈ N.cone) ∧
      (∏ i, N.proj (Chow.map (f i) (fibre a * ∏ i, fibre (u i)))) * ∏ c, N.cl (poles (z c)) ∉ N.kernel := by
  obtain ⟨U, _, N, f, rich, top, ne⟩ := h.exists_rich_family n (ι := I ⊕ C) (Sum.elim 1 fun _ => ∏ i, fibre (u i))
    (Sum.elim (fun _ => fibre a * ∏ i, fibre (u i)) fun _ => fibre a) (Sum.forall.2 ⟨fun _ => one_mem _, fun _ => prod_mem fun _ _ => fibre_mem _⟩) (by simp)
  refine ⟨U, ‹_›, N, fun i => f (.inl i), fun c => f (.inr c) a, rich, fun i z => by simpa using top (.inl i) z, fun c t p => ?_, ?_⟩
  · have := top (.inr c) (t • fibre a - fibre (t • a))
      (by simpa [sub_mul] using sub_mem (Submodule.smul_mem _ t (mul_mem_degree a u)) (mul_mem_degree (t • a) u)) (by simp [sub_mul, steady.num_smul a u p])
    simp only [← proj_eq_zero, map_sub, map_smul, map_fibre, sub_eq_zero] at this
    exact (show t • N.cl (poles _) = _ from this) ▸ cl_mem_cone (isPolytope_poles _)
  · rw [← proj_mem_kernel, map_prod, Fintype.prod_sum_type] at ne
    simp only [Sum.elim_inl, Sum.elim_inr, map_fibre] at ne
    exact ne

end Grand.Sign
