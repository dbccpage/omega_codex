import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Matrix
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {d : ℕ} (τ : G →* Matrix (Fin d) (Fin d) ℤ_[p]) (v : Fin d → ℤ_[p]) (n : ℕ)
def o2S : Subgroup G where
  carrier := {x | ∃ w, τ x *ᵥ v = v + (p : ℤ_[p]) ^ n • w}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := fun {x _} ⟨a, s⟩ ⟨b, t⟩ => ⟨a + τ x *ᵥ b, by rw [map_mul, ← mulVec_mulVec, t, mulVec_add, s, mulVec_smul, smul_add, add_assoc]⟩
  inv_mem' := fun {x} ⟨a, s⟩ => ⟨-(τ x⁻¹ *ᵥ a), by
    have := congrArg (τ x⁻¹ *ᵥ ·) s
    simp only [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec, mulVec_add, mulVec_smul] at this
    rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← this]⟩
theorem o2_mem (x : G) : x ∈ o2S τ v n ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ (τ x *ᵥ v - v) i :=
  ⟨fun ⟨w, e⟩ i => ⟨w i, by simp [e]⟩, fun h => by
    choose w e using h
    exact ⟨w, eq_add_of_sub_eq' (funext e)⟩⟩
abbrev o2K : Subgroup G := ((PadicInt.toZMod (p := p)).mapMatrix.toMonoidHom.comp τ).ker
def hasTwoIndependentDirections : Prop := ∃ x ∈ o2K τ, ∃ y ∈ o2K τ, ∃ a b i j, τ x *ᵥ v = v + (p : ℤ_[p]) ^ n • a ∧ τ y *ᵥ v = v + (p : ℤ_[p]) ^ n • b ∧
  PadicInt.toZMod (a i) = 1 ∧ PadicInt.toZMod (b i) = 0 ∧ PadicInt.toZMod (b j) = 1
variable {τ v n}
theorem o2_step (h : hasTwoIndependentDirections τ v n) : p ^ 2 * (o2S τ v n).relIndex (o2K τ) ∣ (o2S τ v (n + 1)).relIndex (o2K τ) := by
  obtain ⟨x, x1, y, y1, a, b, i, j, x2, y2, h1, h2, h3⟩ := h
  have le : o2S τ v (n + 1) ≤ o2S τ v n := fun _ ⟨w, e⟩ => ⟨(p : ℤ_[p]) • w, by rw [e, smul_smul, pow_succ]⟩
  rw [← inf_eq_left.2 le, ← Subgroup.relIndex_inf_mul_relIndex]
  refine mul_dvd_mul_right ?_ _
  choose w e using fun x : (o2S τ v n ⊓ o2K τ : Subgroup G) => x.2.1
  have u : ∀ x c, τ x.1 *ᵥ v = v + (p : ℤ_[p]) ^ n • c → w x = c := fun x c t => smul_right_injective _ (pow_ne_zero n (NeZero.ne (p : ℤ_[p]))) (add_left_cancel ((e x).symm.trans t))
  have m : ∀ x y l, PadicInt.toZMod (w (x * y) l) = PadicInt.toZMod (w x l) + PadicInt.toZMod (w y l) := fun x y l => by
    rw [u (x * y) (w x + τ x *ᵥ w y) (by rw [Subgroup.coe_mul, map_mul, ← mulVec_mulVec, e, mulVec_add, e, mulVec_smul, smul_add, add_assoc]), Pi.add_apply, map_add, RingHom.map_mulVec,
      show (τ x).map PadicInt.toZMod = 1 from x.2.2, one_mulVec]
    rfl
  let f : (o2S τ v n ⊓ o2K τ : Subgroup G) →* Multiplicative (ZMod p × ZMod p) := .mk' (fun x => .ofAdd (PadicInt.toZMod (w x i), PadicInt.toZMod (w x j))) fun x y => by rw [m, m]; rfl
  have s : f.range = ⊤ := eq_top_iff.2 fun z _ => ⟨⟨x, ⟨a, x2⟩, x1⟩ ^ z.toAdd.1.val * ⟨y, ⟨b, y2⟩, y1⟩ ^ (z.toAdd.2 - z.toAdd.1 * PadicInt.toZMod (a j)).val, by
    rw [map_mul, map_pow, map_pow]
    apply Multiplicative.toAdd.injective
    ext <;> simp [f, u ⟨x, ⟨a, x2⟩, x1⟩ a x2, u ⟨y, ⟨b, y2⟩, y1⟩ b y2, h1, h2, h3]⟩
  refine .trans (by rw [Subgroup.index_ker, s]; simp [sq]) (Subgroup.index_dvd_of_le (K := f.ker) fun z ⟨c, t⟩ => ?_)
  simp [f, u z ((p : ℤ_[p]) • c) (by rw [smul_smul, ← pow_succ]; exact t)]
theorem o2_count {N k : ℕ} (h : ∀ n ≥ N, hasTwoIndependentDirections τ v n) (l : 2 * N + k ≤ n) : p ^ (n + k) ∣ (o2S τ v n).index := by
  have a : ∀ t, p ^ (2 * t) ∣ (o2S τ v (N + t)).relIndex (o2K τ) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => exact .trans (by rw [mul_add, pow_add, mul_comm]; exact mul_dvd_mul_left _ ih) (o2_step (h _ (Nat.le_add_right N t)))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  refine ((pow_dvd_pow p (by omega)).trans (a t)).trans ?_
  generalize o2S τ v (N + t) = S
  have e := (Subgroup.relIndex_mul_index (inf_le_right (a := S) (b := o2K τ))).trans (Subgroup.relIndex_mul_index inf_le_left).symm
  obtain ⟨c, f⟩ := (o2K τ).relIndex_dvd_index_of_normal S
  have z : (o2K τ).index ≠ 0 := by rw [o2K, ← MonoidHom.ker_toHomUnits, Subgroup.index_ker]; exact Nat.card_pos.ne'
  rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_left, f, mul_left_comm] at e
  exact ⟨c, (mul_left_cancel₀ (left_ne_zero_of_mul (f ▸ z)) e).symm⟩
abbrev integralVectorCoe (v : Fin d → ℤ_[p]) : Fin d → ℚ_[p] := fun i => v i
theorem o2_mod {a b : ℤ_[p]} (h : ‖(a : ℚ_[p]) - b‖ < 1) : PadicInt.toZMod a = PadicInt.toZMod b := by
  obtain ⟨c, e⟩ := (PadicInt.norm_lt_one_iff_dvd (a - b)).1 h
  rw [← sub_eq_zero, ← map_sub, e]; simp
theorem o2_p : Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
omit [Group G] in
theorem o2_seq {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]} {A : Matrix (Fin d) (Fin d) ℚ_[p]} (h : ∃ c : ℝ, ∀ᶠ s : ℚ_[p] in 𝓝 0, ∃ x, ∀ i k, ‖(ρ x - 1 - s • A) i k‖ ≤ c * ‖s‖ ^ 2) :
    ∃ (x : ℕ → G) (B : ℕ → _), Tendsto B atTop (𝓝 A) ∧ (∀ n, ρ (x n) = 1 + (p : ℚ_[p]) ^ n • B n) ∧ Tendsto (fun n => ρ (x n)) atTop (𝓝 1) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨x, h⟩ := (o2_p.eventually h).choice
  have z : ∀ n, (p : ℚ_[p]) ^ n ≠ 0 := fun n => pow_ne_zero n (NeZero.ne _)
  have e : ∀ n, ρ (x n) = 1 + (p : ℚ_[p]) ^ n • ((p : ℚ_[p]) ^ n)⁻¹ • (ρ (x n) - 1) := fun n => by rw [smul_inv_smul₀ (z n), add_sub_cancel]
  have t : Tendsto (fun n => ((p : ℚ_[p]) ^ n)⁻¹ • (ρ (x n) - 1)) atTop (𝓝 A) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h.mono fun n l => le_of_mul_le_mul_left (a := ‖(p : ℚ_[p]) ^ n‖) (by
      rw [← norm_mul, mul_left_comm, ← sq]
      refine le_of_eq_of_le (congrArg _ ?_) (l i k)
      simp [mul_sub, z n]) (norm_pos_iff.2 (z n))) (show Tendsto (fun n => c * ‖(p : ℚ_[p]) ^ n‖) _ _ by simpa only [norm_zero, mul_zero] using o2_p.norm.const_mul c))
  exact ⟨x, _, t, e, .congr (fun n => (e n).symm) (by simpa only [zero_smul, add_zero] using ((o2_p (p := p)).smul t).const_add 1)⟩
theorem eventually_exists_mulVec_eq_add_pow_smul {A : Matrix (Fin d) (Fin d) ℚ_[p]} (h : ∃ c : ℝ, ∀ᶠ s : ℚ_[p] in 𝓝 0, ∃ x, ∀ i k, ‖((τ x).map PadicInt.Coe.ringHom - 1 - s • A) i k‖ ≤ c * ‖s‖ ^ 2) {c : Fin d → ℤ_[p]} (e : A *ᵥ (integralVectorCoe v) = (integralVectorCoe c)) :
    ∀ᶠ z in atTop ×ˢ 𝓝 v, ∃ x ∈ o2K τ, ∃ a, τ x *ᵥ z.2 = z.2 + (p : ℤ_[p]) ^ (z.1 : ℕ) • a ∧ ∀ l, PadicInt.toZMod (a l) = PadicInt.toZMod (c l) := by
  obtain ⟨x, B, t, f, o⟩ := o2_seq (ρ := fun x => (τ x).map PadicInt.Coe.ringHom) h
  have u : Tendsto (fun z : ℕ × (Fin d → ℤ_[p]) => B z.1 *ᵥ (integralVectorCoe z.2)) (atTop ×ˢ 𝓝 v) (𝓝 (integralVectorCoe c)) := by
    have k : Continuous (integralVectorCoe : (Fin d → ℤ_[p]) → _) := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    have := ((continuous_fst.matrix_mulVec (k.comp continuous_snd)).tendsto (A, v)).comp ((t.comp tendsto_fst).prodMk_nhds tendsto_snd)
    simpa only [Function.comp_def, e] using this
  filter_upwards [eventually_all.2 fun l => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 u l)).eventually (gt_mem_nhds one_pos),
    tendsto_fst.eventually (eventually_all.2 fun i => eventually_all.2 fun k => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 o i) k)).eventually (gt_mem_nhds one_pos))] with z a b
  refine ⟨x z.1, Matrix.ext fun i k => (o2_mod (b := (1 : Matrix _ _ ℤ_[p]) i k) ?_).trans ?_, fun l => ⟨(B z.1 *ᵥ integralVectorCoe z.2) l, by simpa only [integralVectorCoe, sub_add_cancel] using (Padic.nonarchimedean _ _).trans (max_le (a l).le (c l).2)⟩, funext fun l => Subtype.ext ?_, fun l => o2_mod (a l)⟩
  · refine lt_of_eq_of_lt (congrArg (‖_ - ·‖) ?_) (b i k)
    simp only [one_apply]; split_ifs <;> rfl
  · simp only [one_apply]; split_ifs <;> simp
  · refine (RingHom.map_mulVec PadicInt.Coe.ringHom _ _ l).trans ((congrArg (fun M => (M *ᵥ fun i => (z.2 i : ℚ_[p])) l) (f z.1)).trans ?_)
    show _ = (z.2 l : ℚ_[p]) + ((p : ℤ_[p]) ^ z.1 : ℤ_[p]) * (B z.1 *ᵥ fun i => (z.2 i : ℚ_[p])) l
    simp [add_mulVec, smul_mulVec]
theorem o2_nrm {w : Fin d → ℚ_[p]} (h : w ≠ 0) : ∃ (i : _) (a : Fin d → ℤ_[p]), (w i)⁻¹ • w = (integralVectorCoe a) ∧ a i = 1 := by
  obtain ⟨k, h⟩ := Function.ne_iff.1 h
  have : Nonempty (Fin d) := ⟨k⟩
  obtain ⟨i, m⟩ := Finite.exists_max fun i => ‖w i‖
  have z := (norm_pos_iff.2 h).trans_le (m k)
  exact ⟨i, fun l => ⟨(w i)⁻¹ * w l, by rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (m l) z.le⟩, rfl, Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.1 z))⟩
theorem o2_two {g : Submodule ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p])} (h : ∀ A ∈ g, ∃ c : ℝ, ∀ᶠ s : ℚ_[p] in 𝓝 0, ∃ x, ∀ i k, ‖((τ x).map PadicInt.Coe.ringHom - 1 - s • A) i k‖ ≤ c * ‖s‖ ^ 2)
    (o : ∀ Y ∈ g, ∃ X ∈ g, ∀ c : ℚ_[p], (X - c • Y) *ᵥ (integralVectorCoe v) ≠ 0) : ∀ᶠ z in atTop ×ˢ 𝓝 v, hasTwoIndependentDirections τ z.2 z.1 := by
  obtain ⟨X, m, e⟩ := o 0 g.zero_mem
  obtain ⟨i, a, a1, a2⟩ := o2_nrm (e 0)
  rw [← smul_mulVec] at a1
  have m' := g.smul_mem (((X - (0 : ℚ_[p]) • 0) *ᵥ (integralVectorCoe v)) i)⁻¹ (g.sub_mem m (g.smul_mem 0 g.zero_mem))
  obtain ⟨Z, n, f⟩ := o _ m'
  obtain ⟨j, b, b1, b2⟩ := o2_nrm (f ((Z *ᵥ (integralVectorCoe v)) i))
  have b3 : b i = 0 := Subtype.ext ((congrFun b1 i).symm.trans (by rw [sub_mulVec Z, smul_mulVec, a1]; simp [a2, integralVectorCoe]))
  rw [← smul_mulVec] at b1
  filter_upwards [eventually_exists_mulVec_eq_add_pow_smul (h _ m') a1, eventually_exists_mulVec_eq_add_pow_smul (h _ (g.smul_mem _ (g.sub_mem n (g.smul_mem _ m')))) b1] with z ⟨x, x1, s, x2, x3⟩ ⟨y, y1, t, y2, y3⟩
  exact ⟨x, x1, y, y1, s, t, i, j, x2, y2, by simp [x3, a2], by simp [y3, b3], by simp [y3, b2]⟩
end ProPGrothendieck.MarkedExtensions₂.B
