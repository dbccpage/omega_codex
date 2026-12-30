import Gln.GaussianModel.AllRanks.Heights.Pencil.MonomialModel
import Gln.GaussianModel.AllRanks.Heights.Pencil.Operations
import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortDirection

noncomputable section
namespace Grand.Pencil
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} {n : ℕ}

def solutions (F : Frame W Q) (w : ℝ) (S : Finset (Fin n → ℤ)) (ψ : (Fin n → ℤ) → ℝ) (M : (Fin n → ℤ) → L.Sub Unit) (a : Fin n → Qbar) : L.Sub Unit :=
  F.polys Unit w ⊓ S.inf fun t => F.kernel Unit 1 (a ⬝ᵥ (t ·)) (ψ t) ⊔ M t

variable [Q.Linear] (F : Frame W Q) (w : ℝ) {S : Finset (Fin n → ℤ)} {ψ : (Fin n → ℤ) → ℝ} {M : (Fin n → ℤ) → L.Sub Unit}

theorem rk_solutions_smul_le (o : ∀ t ∈ S, On F.sitesᶜ (M t)) {c : Qbar} (z : c ≠ 0) (a) : rk (solutions F w S ψ M (c • a)) ≤ rk (solutions F w S ψ M a) := by
  rw [← Lin.Map.rk_image_eq _ _ (F.bijective_affine (c := 0) z (by simp) (by simp) (by simp)).1]
  refine rk_mono (Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 ?_)
  simp only [solutions, Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf, Lin.Sub.mem_sup, F.kernel_eq_model (Powers.adm _)] at h ⊢
  refine ⟨by simpa using F.affine_mem_model (S := (∅ : Finset Unit)) (s := 0) (ψ := 0) (by simp) (by simp) (by simp) (by simpa using h.1), fun t m => ?_⟩
  obtain ⟨y, k, u, l, rfl⟩ := h.2 t m
  exact ⟨_, F.affine_mem_model (by simp) (by simp) (by simp) (by simpa using k), _,
    by simpa [Acts.affine] using F.oper_mem (κ := Unit) (κ' := Unit) (x := u) (.affine (.adm c) (.adm 0)) (F.stable (o t m)) (by simpa), (map_add ..).symm⟩

theorem steady_solutions (p : 0 < Q.scale) (z : ∀ t ∈ S, 0 ≤ ψ t) (o : ∀ t ∈ S, On F.sitesᶜ (M t)) {ν ε : ℝ} (e : 0 < ε)
    (l : 8 * (∑ t ∈ S, ψ t) * #S ≤ ν * ε ^ 2) : Steady ν ε fun a => rk (solutions F w S ψ M a) := by
  refine ⟨fun {c} a n => (rk_solutions_smul_le F w o n a).antisymm (by simpa [n] using rk_solutions_smul_le F w o (inv_ne_zero n) (c • a)), fun a b s h => ?_⟩
  let Z (t : S) (c : Qbar) := F.kernel Unit 1 ((a + c • b) ⬝ᵥ (t.1 ·)) (ψ t) ⊔ M t
  have key (t : S) : ∃ Y, (line W).Member .univ (Q.scale * ψ t) (2 / Q.scale) (Z t) Y := by
    obtain ⟨Y, m⟩ := exists_member F p 1 {()} (fun _ => a ⬝ᵥ (t.1 ·)) (fun _ => b ⬝ᵥ (t.1 ·)) fun _ => ψ t
    exact ⟨_, by simpa [Z, F.kernel_eq_model, z] using m.sup_const (o t t.2) disjoint_compl_right⟩
  choose Y m using key
  let f : Mat Unit S := .pull fun _ => ()
  have count (c) : rk (solutions F w S ψ M (a + c • b)) = rk (F.polys Unit w ⊓ .ker f) + rk (directSumSub₂ (Z · c) ⊓ (F.polys Unit w).map f) := by
    have : solutions F w S ψ M (a + c • b) = F.polys Unit w ⊓ (directSumSub₂ (Z · c)).comap f := by
      ext; simp only [solutions, Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf, Lin.Sub.mem_comap, mem_directSumSub₂, Subtype.forall]; simp [f, Z]
    rw [this, ← rk_exact f, Lin.Sub.map_inf_comap, inf_comm (directSumSub₂ _), inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)]
  refine le_of_mul_le_mul_right (le_trans ?_ l) (by positivity)
  refine ((Line.Member.member_directSumSub m).card_le_of_point ((F.polys Unit w).map f) e 0 fun c n => ?_).trans_eq ?_
  · linarith [count c, h c n, show rk (solutions F w S ψ M a) = _ by simpa only [zero_smul, add_zero] using count 0]
  · simp [← mul_sum, sum_attach S ψ]; field_simp; ring

omit [Q.Linear] in
theorem card_le_of_cube {X : ℝ} (one : 1 ≤ X) (h : ∀ t ∈ S, ∀ i, |(t i : ℝ)| ≤ X) : #S ≤ (3 * X) ^ n := by
  have : S ⊆ Fintype.piFinset fun _ => Icc (-⌊X⌋₊ : ℤ) ⌊X⌋₊ := fun t m => Fintype.mem_piFinset.2 fun i => mem_Icc.2 <| abs_le.1 <| by
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor]; simpa using h t m i
  grw [card_le_card this]
  simp only [Fintype.card_piFinset_const, Int.card_Icc, show (⌊X⌋₊ + 1 - -⌊X⌋₊ : ℤ).toNat = 2 * ⌊X⌋₊ + 1 by omega]
  push_cast; gcongr; linarith [Nat.floor_le (zero_le_one.trans one)]

theorem exists_short_marks (n : ℕ) (μ : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ C : ℝ, ∀ {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear]
    (F : Frame W Q), 0 < Q.scale → ∀ (X w : ℝ) (S : Finset (Fin n → ℤ)) (ψ M), 1 ≤ X → (∀ t ∈ S, ∀ i, |(t i : ℝ)| ≤ X) → (∀ t ∈ S, 0 ≤ ψ t) →
    ∑ t ∈ S, ψ t ≤ μ → (∀ t ∈ S, On F.sitesᶜ (M t)) → ∀ a : Fin n → Qbar, Set.InjOn (fun t : Fin n → ℤ => a ⬝ᵥ (t ·)) S →
      ∃ α : Fin n → ℤ, Set.InjOn (α ⬝ᵥ ·) S ∧ (∀ t ∈ S, |((α ⬝ᵥ t : ℤ) : ℝ)| ≤ C * X ^ n) ∧
        rk (solutions F w S ψ M (α ·)) ≤ rk (solutions F w S ψ M a) + ε := by
  obtain ⟨C, c, short⟩ := exists_short n
  obtain ⟨B, b₁, b₂, b₃⟩ : ∃ B : ℝ, 1 ≤ B ∧ 6 ^ n ≤ B ∧ 8 * μ * 3 ^ n / (ε / (n + 1)) ^ 2 ≤ B :=
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  refine ⟨n * (C * B ^ (n - 1)), fun F p X w S ψ M one cube z l o a inj => ?_⟩
  obtain ⟨α, le, ne, size⟩ := short (ν := B * X ^ n) (one_le_mul_of_one_le_of_one_le b₁ (one_le_pow₀ one))
    (steady_solutions F w p z o (ε := ε / (n + 1)) (by positivity) (by
      have := (sum_nonneg z).trans l
      grw [l, card_le_of_cube one cube, ← b₃, mul_pow]; exact le_of_eq (by field_simp))) a ((image₂ (· - ·) S S).erase 0)
    ((card_le_of_cube (X := 2 * X) (by linarith) fun _ m i => by
      obtain ⟨t, m, u, k, rfl⟩ := mem_image₂.1 (mem_of_mem_erase m)
      grw [Pi.sub_apply, Int.cast_sub, abs_sub, cube t ‹_›, cube u k, two_mul]).trans (by grw [← b₂, ← mul_pow, ← mul_assoc]; norm_num))
    fun _ h e => by
      obtain ⟨t, m, u, k, rfl⟩ := mem_image₂.1 (mem_of_mem_erase h)
      exact ne_of_mem_erase h (sub_eq_zero.2 (inj m k (by simpa [dotProduct, mul_sub, sub_eq_zero] using e)))
  refine ⟨α, fun t m u k e => by_contra fun h => ne (t - u) (mem_erase.2 ⟨sub_ne_zero.2 h, mem_image₂_of_mem m k⟩) (by simpa [sub_eq_zero]),
    fun t m => ?_, le.trans (add_le_add le_rfl (by field_simp; linarith))⟩
  rw [dotProduct, Int.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (C * B ^ (n - 1) * X ^ n) fun i _ => ?_).trans (by simp [mul_assoc]))
  have : |(α i : ℝ)| ≤ C * B ^ (n - 1) * X ^ (n - 1) := le_of_pow_le_pow_left₀ i.pos.ne' (by positivity) <| (size i).trans <| by
    grw [mul_pow, mul_pow, ← le_self_pow₀ (one_le_mul_of_one_le_of_one_le c (one_le_pow₀ b₁)) i.pos.ne', pow_right_comm, mul_assoc]
  grw [Int.cast_mul, abs_mul, this, cube t m, mul_assoc, pow_sub_one_mul i.pos.ne']

end Grand.Pencil
