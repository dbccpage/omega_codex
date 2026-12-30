import Gln.GaussianModel.FormsAsCovers.HallTheorem.PigeonholePrinciple

namespace FormsAsCovers.Hall.Leibniz

open GaussianFoundations GaussianFoundations.Laurent Finset

variable {B : Type*} [Ring B] [Norm B] [IsRank B] {R : Type} [OpField R] {J A : Type} [Fintype A] {ρ : R →+* B} {φ D : B} {z : J → R} {η : ℝ}
  {S T U V : Set Site}

def Splits (ρ : R →+* B) (φ : B) (z : J → R) (η : ℝ) : Prop :=
  ∃ (U T : Set Site) (κ : Type) (_ : Fintype κ) (a b : κ → R) (w : κ → B), U.Countable ∧ T.Countable ∧ Disjoint U T ∧ (∀ k, w k ∈ wild ρ U) ∧
    ‖φ - ∑ k, ρ (a k) * w k * ρ (b k)‖ ≤ η ∧
      ∀ x : κ → R, (∀ k, Lies Tᶜ (x k)) → ∀ l, ‖(∑ k, a k * x k * b k) * z l - z l * ∑ k, a k * x k * b k‖ ≤ η

theorem Splits.conj (t : Rˣ) (h : Splits ρ (ρ t * φ * ρ ↑t⁻¹) (fun l => t * z l * ↑t⁻¹) η) : Splits ρ φ z η := by
  obtain ⟨U, T, κ, _, a, b, w, u, c, d, m, near, comm⟩ := h
  have e (x) : ρ ↑t⁻¹ * (ρ t * x) = x := by simp [← mul_assoc, ← map_mul]
  refine ⟨U, T, κ, ‹_›, (↑t⁻¹ * a ·), (b · * t), w, u, c, d, m, le_trans ?_ ((IsRank.mid (ρ ↑t⁻¹) _ (ρ t)).trans near),
    fun x o l => le_trans ?_ ((IsRank.mid (↑t⁻¹ : R) _ t).trans (comm x o l))⟩
  · simp [mul_sub, sub_mul, mul_sum, sum_mul, mul_assoc, e, mul_one (ρ t) ▸ e 1]
  · simp [mul_sub, sub_mul, mul_sum, sum_mul, mul_assoc]

theorem exists_tiling (c : S.Countable) {P : R} (o : Lies Sᶜ P) (pos : 0 < ‖P‖) :
    ∃ (n : ℕ) (a b : Fin n → R), n * ‖P‖ ≤ 2 ∧ Lies Sᶜ (a, b) ∧ ∑ i, a i * P * b i = 1 := by
  obtain ⟨E, -, s, r⟩ := Laurent.exists_matrix_units R (Fin (⌊‖P‖⁻¹⌋₊ + 1))
  have this (i) : ∃ a b, a * P * b = E i i := Laurent.exists_factor ((r i i).trans_le (inv_le_of_inv_le₀ pos (by simpa using (Nat.lt_floor_add_one _).le)))
  choose a b e using this
  obtain ⟨g, f, l⟩ := o.exists_copy c (Nominal.lies (a, b))
  refine ⟨_, g • a, g • b, ?_, l, by simpa [← e, smul_sum, f] using congrArg (g • ·) s⟩
  push_cast; grw [Nat.floor_le (by simp), add_mul, inv_mul_cancel₀ pos.ne']; linarith [rank_le_one P]

theorem splits_of_corner (s : S.Countable) (u : U.Countable) (sub : T ⊆ S) (d : Disjoint U T) (m : φ ∈ wild ρ S) (oz : ∀ l, Lies T (z l)) {P : R} (o : Lies Sᶜ P)
    (pos : 0 < ‖P‖) (η0 : 0 ≤ η) {Ψ : Bool → R} {W : Bool → B} (w : ∀ s, W s ∈ wild ρ U) (comm : ∀ s l, ‖Ψ s * z l - z l * Ψ s‖ ≤ η * ‖P‖)
    (near : ‖φ * ρ P + W true - ρ (Ψ false) * W false * ρ (Ψ true)‖ ≤ 4 * (η * ‖P‖)) : Splits ρ φ z (8 * η) := by
  obtain ⟨n, a, b, few, o, one⟩ := exists_tiling s o pos
  simp only [lies_prod, lies_pi] at o
  refine ⟨U, T, Fin n × Bool, inferInstance, fun k => a k.1 * cond k.2 (-1) (Ψ false), fun k => cond k.2 1 (Ψ true) * b k.1, (W ·.2), u, s.mono sub, d,
    fun _ => w _, ?_, fun x ox l => ?_⟩
  · refine le_of_eq_of_le (congrArg _ ?_) ((IsRank.sum_le_card fun i => (IsRank.mid (ρ (a i)) _ (ρ (b i))).trans near).trans (by simp; nlinarith))
    conv_lhs => rw [← mul_one φ, ← ρ.map_one]; enter [1]; rw [← one]
    rw [map_sum, mul_sum, Fintype.sum_prod_type, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp; linear_combination (norm := noncomm_ring) -(mem_wild.1 m _ (o.1 i)).eq * (ρ P * ρ (b i))
  have c {y : R} (o : Lies Tᶜ y) := ((oz l).apart o disjoint_compl_right).commute.eq
  have k (i) : ‖Ψ false * x (i, false) * (Ψ true * z l - z l * Ψ true) + (Ψ false * z l - z l * Ψ false) * (x (i, false) * Ψ true)‖ ≤ _ :=
    norm_add_le_of_le ((rank_mul_le_right ..).trans (comm ..)) ((rank_mul_le_left ..).trans (comm ..))
  refine le_of_eq_of_le (congrArg _ ?_) ((IsRank.sum_le_card fun i => (IsRank.mid (a i) _ (b i)).trans (k i)).trans (by simp; nlinarith))
  rw [Fintype.sum_prod_type, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have sub := Set.compl_subset_compl.2 sub
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  linear_combination (norm := noncomm_ring) a i * c (ox (i, true)) * b i - a i * Ψ false * c (ox (i, false)) * (Ψ true * b i) -
    a i * (Ψ false * x (i, false) * Ψ true - x (i, true)) * c ((o.2 i).mono sub) - c ((o.1 i).mono sub) * ((Ψ false * x (i, false) * Ψ true - x (i, true)) * b i)

theorem _root_.FormsAsCovers.Hall.Relation.splits {u : J → A → R} (r : Relation V u η) (s : S.Countable) (cU : U.Countable) (sub : T ⊆ S) (d : Disjoint U T) (m : φ ∈ wild ρ S)
    (oz : ∀ l, Lies T (z l)) (oS : ∀ s a, Lies Sᶜ (r.q s a)) (oU : ∀ s a, Lies U (r.q s a)) (τ : A → Rˣ) (cq : ∀ s a b, Commute (r.q s a) (τ b))
    (carry : ∀ l a, τ a * u l a = z l * τ a) {D' : A → B} (rest : ∀ a, D' a ∈ wild ρ U)
    (leibniz : ∀ a, ρ (τ a) * D = (cond (r.side a) φ 0 + D' a) * ρ (τ a)) (dq : ∀ s, ∑ a, ‖D * ρ (r.q s a) - ρ (r.q s a) * D‖ ≤ η * ‖∑ a, r.q true a‖)
    (dΦ : ‖D * ρ (r.Φ true) - ρ (r.Φ true) * D‖ ≤ η * ‖∑ a, r.q true a‖) : Splits ρ φ z (8 * η) := by
  classical
  have pos := (norm_nonneg _).trans_lt (r.inverse true)
  have η0 := (pos_of_mul_pos_left pos (norm_nonneg _)).le
  have cz (s a l) := ((oS s a).apart ((oz l).mono sub) disjoint_compl_left).commute
  have ci (s a b) := (cq s a b).units_inv_right
  have back (l a) : u l a = ↑(τ a)⁻¹ * (z l * τ a) := by simp [← carry]
  have mix (s) (x y : A → R) (c : ∀ a b, Commute (r.q s a) (y b)) : (∑ a, x a * r.q s a) * ∑ a, y a * r.q s a = ∑ a, x a * y a * r.q s a := by
    simp [sum_mul_sum, mul_assoc, (c _ _).left_comm, (r.idem s).mul_eq]
  obtain ⟨F, f⟩ : ∃ F : Bool → R, ∀ s, F s = ∑ a, τ a * r.q s a := ⟨_, fun _ => rfl⟩
  obtain ⟨G, g⟩ : ∃ G : Bool → R, ∀ s, G s = ∑ a, ↑(τ a)⁻¹ * r.q s a := ⟨_, fun _ => rfl⟩
  have fg (s) : F s * G s = ∑ a, r.q s a := by rw [f, g, mix _ _ _ (ci s)]; simp
  have gf (s) : G s * F s = ∑ a, r.q s a := by rw [f, g, mix _ _ _ (cq s)]; simp
  have fp (s) : F s * ∑ a, r.q s a = F s := by simpa [f] using mix s (τ ·) 1 (by simp)
  have fz (s l) : F s * ∑ a, u l a * r.q s a = z l * F s := by
    rw [f, mix _ _ _ fun a b => back l b ▸ (ci ..).mul_right ((cz ..).mul_right (cq ..))]; simp only [carry]; simp only [mul_sum, mul_assoc]
  have gz (s l) : (∑ a, u l a * r.q s a) * G s = G s * z l := by rw [g, mix _ _ _ (ci s)]; simp [back, sum_mul, mul_assoc, (cz _ _ _).eq]
  let W (s) := ∑ a, ρ (r.q s a) * D' a * ρ (r.q s a)
  have near (s) : ‖cond s φ 0 * ρ (∑ a, r.q s a) + W s - ρ (F s) * D * ρ (G s)‖ ≤ η * ‖∑ a, r.q true a‖ := by
    refine le_of_eq_of_le (congrArg _ ?_) ((IsRank.sum_le ..).trans ((sum_le_sum fun a _ => IsRank.mid (ρ (r.q s a) * ρ (τ a)) _ (ρ (G s))).trans (dq s)))
    rw [f, map_sum, map_sum, mul_sum, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    obtain e | n := eq_or_ne (r.side a) s; swap; simp [r.zero n]
    have k : ρ (τ a) * (ρ (r.q s a) * ρ (G s)) = ρ (r.q s a) := by
      rw [← map_mul, ← map_mul]; congr 1; rw [g, mul_sum]; simp [(ci _ _ _).left_comm, (r.idem s).mul_eq]
    have i := ((r.idem s).idem a |>.map ρ).eq
    have c := ((cq s a a).map ρ).eq
    have p : ρ (r.q s a) * cond s φ 0 = cond s φ 0 * ρ (r.q s a) := by cases s; simp; exact mem_wild.1 m _ (oS ..)
    have l := leibniz a; rw [e] at l; rw [map_mul]
    linear_combination (norm := noncomm_ring) -(ρ (r.q s a) * l * (ρ (r.q s a) * ρ (G s))) - ρ (r.q s a) * (cond s φ 0 + D' a) * k -
      p * ρ (r.q s a) - cond s φ 0 * i + (c * ρ (r.q s a) + ρ (τ a) * i) * (D * ρ (G s))
  refine splits_of_corner (P := ∑ a, r.q true a) (Ψ := fun s => F (!s) * r.Φ s * G s) (W := W) s cU sub d m oz ((lying R _).sum_mem fun _ _ => oS ..)
    (pos_of_mul_pos_right pos η0) η0 (fun s => sum_mem fun a _ => mul_mem (mul_mem (wild_of_lies (oU ..)) (rest a)) (wild_of_lies (oU ..))) (fun s l => ?_) ?_
  · refine le_of_eq_of_le (congrArg _ ?_) ((rank_mul_le_mid (F !s) _ (G s)).trans (r.comm s l).le)
    linear_combination (norm := noncomm_ring) fz (!s) l * (r.Φ s * G s) - F (!s) * r.Φ s * gz s l
  have ii (s) := ((r.idem s).isIdempotentElem_sum (s := univ)).eq
  have a : r.Φ false * (G false * F false) = r.Φ false := by rw [gf, ← r.corner]; simp only [mul_assoc, ii]
  have b : G false * F false * r.Φ true = r.Φ true := by rw [gf, ← r.corner]; simp only [← mul_assoc, Bool.not_true, ii]
  have n1 := near true
  have n2 := (IsRank.mid (ρ (F true * r.Φ false * G false)) _ (ρ (F false * r.Φ true * G true))).trans (near false)
  have n3 := (IsRank.mid (ρ (F true * r.Φ false)) _ (ρ (G true))).trans dΦ
  have n4 := (IsRank.mid (ρ (F true)) _ (D * ρ (G true))).trans ((norm_act ρ _).trans_le (r.inverse true).le)
  have sub {x y : B} {p q} (h : ‖x‖ ≤ p) (k : ‖y‖ ≤ q) := (IsRank.sub_le x y).trans (add_le_add h k)
  refine le_of_eq_of_le (congrArg _ ?_) ((sub (sub (sub n1 n2) n3) n4).trans_eq (by ring))
  replace a := congrArg ρ a; replace b := congrArg ρ b; have c := congrArg ρ (fp true)
  simp only [map_mul, map_sub, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, zero_mul, zero_add] at a b c ⊢
  linear_combination (norm := noncomm_ring) -(c * (D * ρ (G true))) - ρ (F true) * a * (D * ρ (G false) * ρ (F false) * ρ (r.Φ true) * ρ (G true)) -
    ρ (F true) * ρ (r.Φ false) * D * b * ρ (G true)

end FormsAsCovers.Hall.Leibniz
