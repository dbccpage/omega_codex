import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.WeightedChart

namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function Real Matrix

variable {s N lo hi : ℕ} {L : Lin} [World L] {C : Constants L} {G : Gauss C}

namespace RampLaws

theorem exists_stair (M : Model G (Point s N)) (p : lo ≤ hi) (q : hi ≤ N) :
    ∃ (ϱ : L.SubspaceFlag) (y : Fin s → L.SubspaceFlag), (∀ t ≥ (0 : ℝ), SlidingFunctions.IsOrthogonalStaircase (t • ϱ) y) ∧ Inside G ϱ ∧ (∀ i, Inside G (y i)) ∧
      ∀ i d b, (ϱ + M.flag fun v => bits lo hi (number (Pi.single i 1 + (2 : ℤ_[2]) • d) b v)) = ϱ + √(hi - lo) • y i := by
  let w : Axis s → ℕ → ℕ := Sum.elim (fun _ l => N - l) fun _ _ => N + 1
  let u (i : Fin s) (c : Axis s) (l : ℕ) := if c = .inl i ∧ lo ≤ l ∧ l < hi then 1 else 0
  refine ⟨weightedFlag₂ M w, fun i => chart M ((√(hi - lo))⁻¹ • fun p : Axis s × Fin N => (u i p.1 p.2 : ℝ)), fun t n =>
    ⟨⟨_, flat_chart M, ⟨_, chart_smul M _ n⟩, fun _ => ⟨_, rfl⟩⟩, fun i => ?_, fun i j n => ?_⟩, inside_chart .., fun _ => inside_chart .., fun i d b => ?_⟩
  · have : ‖weightedFlag₂ M (u i)‖ = √(hi - lo) := by
      rw [← ent_bits (a := Pi.single i 1) ⟨i, by simp⟩ 0 p q, ← M.norm_flag]; refine congrArg norm (flag_eq_ramp_indicator M ?_).symm
      simp [number, Pi.single_apply, apply_ite, bits_iff, Agree, bit]; grind
    rw [chart_smul _ _ (by positivity), Flag.norm_smul _ (by positivity), ← weightedFlag₂, this]; exact inv_mul_le_one
  · refine (pair_chart ..).trans (Finset.sum_eq_zero fun x _ => ?_)
    by_cases e : x.1 = .inl i <;> simp [u, e, n]
  obtain ⟨γ, e⟩ := exists_replace (a := Pi.single i 1 + (2 : ℤ_[2]) • d) (i := i) (by simpa using isUnit_odd _) b N
  have K {w} (F : Falls N w) (top : ∀ j l j' l', w (.inl j) l ≤ w (.inr j') l') : M.gate γ • weightedFlag₂ M w = weightedFlag₂ M w := Keeps.gate M <| by
    rintro (j | j) l lt - v v' a; swap
    · simpa [bit, e] using a (.inr j) l le_rfl
    refine F.bit_eq lt a ?_
    rcases ne_or_eq j i with n | rfl; · simp [e, n]
    have r : v.2 = v'.2 := funext fun m => ZMod.val_injective _ (Nat.eq_of_testBit_eq fun _ => a (.inr m) _ (top ..))
    have := Finset.dvd_sum (s := .univ) fun m _ => mul_dvd_mul_left 2 (((dvd_iff lt.le).2 (F.low lt a m)).mul_left ((d m).toZModPow N))
    simpa [e, number_sub r, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite, map_ofNat, pow_succ', mul_assoc] using this
  have f : (M.gate γ • M.flag fun v => bits lo hi (number (Pi.single i 1 + (2 : ℤ_[2]) • d) b v)) = weightedFlag₂ M (u i) := by
    have (v : Point s N) : number (Pi.single i 1 + (2 : ℤ_[2]) • d) b (γ.symm v) = v.1 i := by simpa using congrArg (·.1 i) (e (γ.symm v)).symm
    rw [M.gate_smul_flag_eq_flag_comp_symm]; refine flag_eq_ramp_indicator M ?_; simp [this, bits_iff, Agree, bit]; grind
  have n : √(hi - lo) • chart M ((√(hi - lo))⁻¹ • fun p : Axis s × Fin N => (u i p.1 p.2 : ℝ)) = weightedFlag₂ M (u i) := by
    rw [← chart_smul _ _ (sqrt_nonneg _)]; refine congrArg (chart M) ?_
    rcases p.eq_or_lt with rfl | p
    · ext; simp [u, eq_comm (a := (0 : ℝ))]
    · exact smul_inv_smul₀ (sqrt_ne_zero'.2 (by simpa)) _
  rw [n, ← smul_left_cancel_iff (M.gate γ), aut_add, f, ← weightedFlag_add, K, K, weightedFlag_add]
  all_goals simp [Falls, w, u]; grind

theorem exists_perm {V T : Type} [AddCommGroup V] [Finite V] (F : V →+ V) (t : T → V) (h : ∀ v, ∃ r u, v = F u + t r) :
    ∃ (γ : Equiv.Perm V) (ρ : V → T), ∀ u, γ u = F u + t (ρ u) := by
  obtain ⟨φ⟩ : Nonempty (F.ker ≃ V ⧸ F.range) := Finite.card_eq.1 (AddSubgroup.index_range (f := F)).symm
  have mk u v : ((F u + v : V) : V ⧸ F.range) = v := by simp
  choose r e using show ∀ q : V ⧸ F.range, ∃ r, t r = q from fun q => q.induction_on fun v => by obtain ⟨r, u, rfl⟩ := h v; exact ⟨r, (mk ..).symm⟩
  let ρ u := r (φ ⟨u - invFun F (F u), by simp [apply_invFun_apply]⟩)
  refine ⟨.ofBijective (fun u => F u + t (ρ u)) (Finite.injective_iff_bijective.1 fun u v q => ?_), ρ, fun _ => rfl⟩
  have := congrArg (QuotientAddGroup.mk (s := F.range)) q
  simp only [mk, ρ, e] at this
  simp only [ρ, this, add_left_inj] at q
  simpa [q] using this

theorem exists_adjugate {a : Matrix (Fin s) (Fin s) ℤ_[2]} (h : LinearIndependent ℤ_[2] a.row) :
    ∃ (c : ℕ) (B : Matrix (Fin s) (Fin s) ℤ_[2]), a * B = (2 ^ c : ℤ_[2]) • 1 ∧ B * a = (2 ^ c : ℤ_[2]) • 1 := by
  have n : a.det ≠ 0 := fun z => let ⟨v, n, e⟩ := exists_vecMul_eq_zero_iff.2 z; n (vecMul_injective_iff.2 h (by simpa using e))
  have := (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec n)
  exact ⟨a.det.valuation, (PadicInt.unitCoeff n)⁻¹.1 • a.adjugate, by rw [Matrix.mul_smul, mul_adjugate, smul_smul, this]; rfl, by
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, this]; rfl⟩

end RampLaws
open RampLaws

variable (G) in
theorem exists_staircase {a : Fin s → Fin s → ℤ_[2]} (h : LinearIndependent ℤ_[2] a) : ∃ c : ℕ, ∀ {N lo hi : ℕ} (M : Model G (Point s N)),
    lo ≤ hi → hi ≤ N → ∃ (ϱ : L.SubspaceFlag) (y : Fin s → L.SubspaceFlag), (∀ t ≥ (0 : ℝ), SlidingFunctions.IsOrthogonalStaircase (t • ϱ) y) ∧ Inside G ϱ ∧ (∀ i, Inside G (y i)) ∧
      ∀ i a' b, Cong c a' (a i) → d2 (ϱ + M.flag fun v => bits lo hi (number a' b v)) (ϱ + √(hi - lo) • y i) ≤ c := by
  obtain ⟨c, B, right, left⟩ := exists_adjugate (a := .of a) h
  refine ⟨c + 1 + 2 * (c * s + 1), fun {N lo hi} M p q => ?_⟩
  let r := PadicInt.toZModPow (p := 2) N
  obtain ⟨γ, ρ, e⟩ := exists_perm ((of a).map r).mulVecLin.toAddMonoidHom (fun (t : Fin s → ZMod (2 ^ c)) j => (t j).val) fun v =>
    ⟨fun j => (v j).val, r ∘ (B *ᵥ fun j => ((v j).val / 2 ^ c : ℕ)), funext fun j => by
      rw [Pi.add_apply, LinearMap.toAddMonoidHom_coe, mulVecLin_apply, ← r.map_mulVec, mulVec_mulVec, right, smul_mulVec, one_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat, map_natCast, ZMod.val_natCast]
      norm_cast; rw [Nat.div_add_mod, ZMod.natCast_zmod_val]⟩
  obtain ⟨ϱ, y, S, I, J, H⟩ := exists_stair (M.restrict (.ofEquiv (γ.prodCongr (.refl _)))) p q
  refine ⟨ϱ, y, S, I, J, fun i a' b h => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, a' = (Pi.single i 1 + (2 : ℤ_[2]) • d) ᵥ* of a := by
    obtain ⟨d, rfl⟩ := h.exists_eq
    refine ⟨(2 ^ (2 * (c * s + 1)) : ℤ_[2]) • d ᵥ* B, ?_⟩
    rw [add_vecMul, smul_vecMul, smul_vecMul, vecMul_vecMul, left, vecMul_smul]; ext; simp; ring
  grw [← H i d b, add_comm ϱ, add_comm ϱ, Flag.d2_add_le, M.flag_restrict, M.d2_flag_le]
  generalize Pi.single i 1 + (2 : ℤ_[2]) • d = x
  let f (t : Fin s → ZMod (2 ^ c)) := (r ∘ x) ⬝ᵥ fun j => (t j).val
  have E (v : Point s N) : number x b ((Lens.ofEquiv (γ.prodCongr (.refl _))).get v) = number (x ᵥ* of a) b v + f (ρ v.1) := by
    change (r ∘ x) ⬝ᵥ γ v.1 - _ = (fun j => r ((x ᵥ* of a) j)) ⬝ᵥ v.1 - _ + _
    simp only [r.map_vecMul, e, dotProduct_add, LinearMap.toAddMonoidHom_coe, mulVecLin_apply, dotProduct_mulVec]
    exact add_sub_right_comm ..
  have few : ent (fun v : Point s N => ρ v.1) ≤ c * s := (ent_le_card _).trans (by simp [logb_pow, mul_comm])
  grw [given_bits_le p q _ f E, given_bits_le p q (fun v : Point s N => ρ v.1) (-f) (fun v => by rw [E]; simp), few,
    sqrt_le_self_iff.2 (.inr (by simp; positivity))]
  push_cast; linarith [c.cast_nonneg (α := ℝ)]

end FiniteCoverTheory.Converse
