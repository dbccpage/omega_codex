import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LevelStatements


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Vb
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
def IsPointPlusNilpotent {κ : Type} [Fintype κ] [DecidableEq κ] (i : ℕ) (s : κ → ℤ) (M : Matrix κ κ K) : Prop :=
  (∀ x y, M x y ≠ 0 → (s x : K) = s y) ∧ (M - diagonal fun x => (s x : K)) ^ i = 0
def Cv1 (z : ℤ → W.M.F) (ν i : ℕ) (ε R : ℝ) : Prop := ∀ (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype κ'] [DecidableEq κ'] [Nonempty κ']
  (s : κ → ℤ) (s' : κ' → ℤ) (M : Matrix κ κ K) (M' : Matrix κ' κ' K) (θ : Matrix κ' κ K) (η : ℝ), IsPointPlusNilpotent i s M → IsPointPlusNilpotent i s' M' → Bij θ →
  ν * (θ * M - M' * θ).rank ≤ η * card κ → dist (op θ (ds fun x => z (s x))) (ds fun x => z (s' x)) ≤ ε + R * √η
section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
theorem nilpotentBlock_diagonal {i : ℕ} (h : i ≠ 0) (s : κ → ℤ) : IsPointPlusNilpotent i s (diagonal fun x => (s x : K)) :=
  ⟨fun x y n => by rw [by_contra fun e : x ≠ y => n (diagonal_apply_ne _ e)], by rw [sub_self, zero_pow h]⟩
theorem comm_pow (M : Matrix κ κ K) (M' : Matrix κ' κ' K) (θ : Matrix κ' κ K) (ν : ℕ) : ∃ U : Submodule K (κ → K),
    card κ ≤ Module.finrank K U + ν * (θ * M - M' * θ).rank ∧ ∀ k ≤ ν, ∀ u ∈ U, θ *ᵥ (M ^ k) *ᵥ u = (M' ^ k) *ᵥ θ *ᵥ u := by
  induction ν with
  | zero => exact ⟨⊤, by simp, fun k h u _ => by simp [Nat.le_zero.1 h]⟩
  | succ n ih =>
    obtain ⟨U, a, b⟩ := ih
    refine ⟨U ⊓ LinearMap.ker ((θ * M - M' * θ) * M ^ n).mulVecLin, ?_, fun k h u hu => ?_⟩
    · have c := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker ((θ * M - M' * θ) * M ^ n).mulVecLin)
      have d := LinearMap.finrank_range_add_finrank_ker ((θ * M - M' * θ) * M ^ n).mulVecLin
      have e : Module.finrank K (LinearMap.range ((θ * M - M' * θ) * M ^ n).mulVecLin) ≤ _ := rank_mul_le_left (θ * M - M' * θ) (M ^ n)
      have f := Submodule.finrank_le (U ⊔ LinearMap.ker ((θ * M - M' * θ) * M ^ n).mulVecLin)
      rw [Nat.succ_mul]; omega
    · rcases Nat.of_le_succ h with l | rfl
      · exact b k l u hu.1
      have c : ((θ * M - M' * θ) * M ^ n) *ᵥ u = 0 := hu.2
      rw [← mulVec_mulVec, sub_mulVec, sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, b n le_rfl u hu.1] at c
      rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, c]
def ph (M : Matrix κ κ K) : MvPolynomial Unit ℤ →ₐ[ℤ] Matrix κ κ K := (Polynomial.aeval M).comp (MvPolynomial.aeval fun _ => Polynomial.X)
theorem matrixEval_X (M : Matrix κ κ K) (v) : ph M (.X v) = M := by simp [ph]
theorem matrixEval_monomial (M : Matrix κ κ K) (m c) : ph M (.monomial m c) = c • M ^ m () := by
  simp [ph, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
def md1 [Nonempty κ] {i s} {M : Matrix κ κ K} (h : IsPointPlusNilpotent i s M) : PointNilpotentModule K Unit i where
  κ := κ
  w x _ := s x
  φ := ph M
  blk v x y n _ := h.1 x y (matrixEval_X M v ▸ n)
  nil v := (congrArg (fun a => (a - _) ^ i) (matrixEval_X M v)).trans h.2
end
theorem matrixEval_intertwine {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {M : Matrix κ κ K} {M' : Matrix κ' κ' K} {θ : Matrix κ' κ K} {ν u}
    (d : ∀ k ≤ ν, θ *ᵥ (M ^ k) *ᵥ u = (M' ^ k) *ᵥ θ *ᵥ u) (P : MvPolynomial Unit ℤ) (p : P.degreeOf () ≤ ν) : θ *ᵥ ph M P *ᵥ u = ph M' P *ᵥ θ *ᵥ u := by
  rw [P.as_sum, map_sum, map_sum, sum_mulVec, sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [matrixEval_monomial, matrixEval_monomial, smul_mulVec, smul_mulVec, mulVec_smul, d _ ((MvPolynomial.monomial_le_degreeOf () hm).trans p)]
theorem cv1 {z : (Unit → ℤ) → W.M.F} {ν i ε R} (h : Cv z ν i ε R) : Cv1 (fun s => z fun _ => s) ν i ε R := by
  intro κ κ' _ _ _ _ _ _ s s' M M' θ η a a' b r
  obtain ⟨U, c, d⟩ := comm_pow M M' θ ν
  refine h (md1 a) (md1 a') θ η b ⟨U, ?_, fun P p u hu => ?_⟩
  · have : (card κ : ℝ) ≤ Module.finrank K U + ν * (θ * M - M' * θ).rank := by exact_mod_cast c
    change (1 - η) * (card κ : ℝ) ≤ (Module.finrank K U : ℝ)
    linarith
  · exact matrixEval_intertwine (fun k l => d k l u hu) P (p ())
def m01 : Finset (Unit → ℕ) := {0, 1}
def e01 : Fin 2 ≃ m01 where
  toFun := ![⟨0, by simp [m01]⟩, ⟨1, by simp [m01]⟩]
  invFun m := if m.1 () = 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv := by rintro ⟨m, h⟩; rcases Finset.mem_insert.1 h with rfl | h; · simp
                  obtain rfl := Finset.mem_singleton.1 h; simp
theorem tay01 {R : Type} [CommRing R] (G : m01 → R) (s : ℤ) (x) : tay G (fun _ => s) (e01 x) = ![G (e01 0) + s * G (e01 1), G (e01 1)] x := by
  rw [tay, ← e01.sum_comp, Fin.sum_univ_two]
  generalize G (e01 0) = a, G (e01 1) = b
  fin_cases x <;> simp [e01]
theorem lines_as_modules (hZ : JetSumStatement) (hC : JetWindowStatement) (w c : ℕ) : ∃ C : ℕ, AtP w C fun p _ _ _ 𝒥 t a b => ∀ (j ν i : ℕ) (E E' : NameSampleSpace → ZMod (p ^ w)), j ≤ w →
    b * t ^ C ≤ ν → ν < p → i * t ^ C ≤ a → JetTheory.Unif (pair E E') → ∀ r > 0,
    Cv1 (fun s => zt 𝒥 a b ![j, j - 1] ![fun ω => E ω + s * E' ω, E']) ν i (t⁻¹ ^ c + C * 2 ^ (j - 1) * t / r) r := by
  obtain ⟨C, h⟩ := hC w c
  refine ⟨C + 1, fun p _ _ W 𝒥 t a b n h₁ h₂ h₃ j ν i E E' k₁ k₂ k₃ k₄ u r r0 => ?_⟩
  push_cast at h₁
  have C0 := C.cast_nonneg (α := ℝ)
  have t1 : 1 ≤ t := by linarith
  have pw : t ^ C ≤ t ^ (C + 1) := pow_le_pow_right₀ t1 C.le_succ
  have lo : IsLowerSet (m01 : Set (Unit → ℕ)) := fun x y l hx => by
    have : y () ≤ 1 := (l ()).trans (by rcases Finset.mem_insert.1 hx with rfl | h; · simp
                                        rw [Finset.mem_singleton.1 h]; rfl)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with e | e <;> simp [m01, funext_iff, e]
  have uG := FiniteVariables.unif_equiv u ((finTwoArrowEquiv _).symm.trans (Equiv.arrowCongr e01 (.refl _)))
  have := cv1 (h p W 𝒥 t a b n (by linarith) h₂ (pw.trans h₃) Unit m01 1 j ν i _ (by simpa) lo
    (fun m hm v => by rcases Finset.mem_insert.1 hm with rfl | h; · simp
                      rw [Finset.mem_singleton.1 h]; rfl) k₁
    (by rw [Nat.cast_one, one_mul]; rcases le_total b 0 with l | l
        · exact (mul_nonpos_of_nonpos_of_nonneg l (by positivity)).trans ν.cast_nonneg
        · exact (mul_le_mul_of_nonneg_left pw l).trans k₂) k₃ ((mul_le_mul_of_nonneg_left pw i.cast_nonneg).trans k₄) uG r r0)
  intro κ κ' _ _ _ _ _ _ s s' M M' θ η a₁ a₂ a₃ a₄
  have e : ∀ s : ℤ, zt 𝒥 a b ![j, j - 1] ![fun ω => E ω + s * E' ω, E'] = zj 𝒥 a b j
      (fun ω => ((finTwoArrowEquiv _).symm.trans (Equiv.arrowCongr e01 (.refl _))) (pair E E' ω)) fun _ => s := fun s => by
    rw [zj, (hZ.2 p w W 𝒥 a b).sub e01.toEmbedding _ _ (by convert ((hZ.2 p w W 𝒥 a b).jet _ j (fun _ => s) 0 lo uG k₁).1 using 1) fun α _ => e01.surjective α]
    congr 1
    · ext x; fin_cases x <;> simp [e01]
    · ext x ω; refine Eq.trans ?_ (tay01 _ s x).symm; fin_cases x <;> simp
  simp only [e]
  refine (this κ κ' s s' M M' θ η a₁ a₂ a₃ a₄).trans ?_
  simp only [card_unit, Nat.cast_one, one_add_one_eq_two]
  push_cast; gcongr; linarith
end Vb

end JetModuleSystems.U
