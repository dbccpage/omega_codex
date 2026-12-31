import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part18

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Module Polynomial
theorem commute_conj_of_left_inverse {R : Type} [Monoid R] {a b x z : R} (h : b * a = 1) (c : Commute x z) : Commute (a * x * b) (a * z * b) := by
  show a * x * b * (a * z * b) = a * z * b * (a * x * b)
  calc _ = a * (x * (b * a) * z) * b := by simp only [mul_assoc]
    _ = a * (z * (b * a) * x) * b := by rw [h, mul_one, mul_one, c.eq]
    _ = _ := by simp only [mul_assoc]
theorem k1_id {R : Type} [Monoid R] {a b x : R} (h : b * a = 1) (e : IsIdempotentElem x) : IsIdempotentElem (a * x * b) := by
  show a * x * b * (a * x * b) = a * x * b
  calc _ = a * (x * (b * a) * x) * b := by simp only [mul_assoc]
    _ = _ := by rw [h, mul_one, e.eq]
variable {K N W : Type} [Field K] [IsAlgClosed K] [Group N] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
omit [IsAlgClosed K] [FiniteDimensional K W] in
theorem k1_eig {e : End K W} (h : IsIdempotentElem e) (μ : K) : e.maxGenEigenspace μ = e.eigenspace μ := by
  have sq : Squarefree (X ^ 2 - X : K[X]) := Separable.squarefree ⟨-4, 2 * X - 1, by simp; ring⟩
  exact (End.isSemisimple_of_squarefree_aeval_eq_zero sq (by simp [pow_two, h.eq])).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
theorem k1_per (τ : N →* End K W) (y : N) {π : End K W} (hπ : IsIdempotentElem π) {n : ℕ} (hn : finrank K W ≤ n)
    (hc : ∀ i : ℤ, Commute π (τ (y ^ i) * π * τ (y ^ (-i)))) : Commute π (τ (y ^ n.factorial)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℤ → End K W, ∀ i, P i = τ (y ^ i) * π * τ (y ^ (-i)) := ⟨_, fun _ => rfl⟩
  have tt : ∀ i j : ℤ, τ (y ^ i) * τ (y ^ j) = τ (y ^ (i + j)) := fun i j => by rw [← map_mul, zpow_add]
  have t0 : τ (y ^ (0 : ℤ)) = 1 := by simp
  have e1 : ∀ i : ℤ, τ (y ^ (-i)) * τ (y ^ i) = 1 := fun i => by rw [tt, neg_add_cancel, t0]
  have p0 : P 0 = π := by rw [hP]; simp
  have sh : ∀ i k : ℤ, P i * τ (y ^ k) = τ (y ^ k) * P (i - k) := fun i k => by
    rw [hP, hP, mul_assoc, tt, ← mul_assoc (τ (y ^ k)), ← mul_assoc (τ (y ^ k)), tt, add_sub_cancel, neg_sub, neg_add_eq_sub]
  have cj : ∀ i j : ℤ, P j = τ (y ^ i) * P (j - i) * τ (y ^ (-i)) := fun i j => by rw [← sh, mul_assoc, tt, add_neg_cancel, t0, mul_one]
  have idm : ∀ i, IsIdempotentElem (P i) := fun i => hP i ▸ k1_id (e1 i) hπ
  have cm : ∀ i j, Commute (P i) (P j) := fun i j => by
    rw [cj i j, hP i]
    exact commute_conj_of_left_inverse (e1 i) (hP (j - i) ▸ hc (j - i))
  have mem : ∀ (χ : ℤ → K) v, v ∈ (⨅ i, (P i).maxGenEigenspace (χ i)) ↔ ∀ i, P i v = χ i • v := fun χ v => by
    simp only [Submodule.mem_iInf, k1_eig (idm _), End.mem_eigenspace_iff]
  have ind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo P fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (cm j i) φ
  have top := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo P (fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (cm j i) φ) fun i => End.iSup_maxGenEigenspace_eq_top _
  have := ind.fintypeNeBotOfFiniteDimensional
  have card := ind.subtype_ne_bot_le_finrank
  have key : ∀ (χ : ℤ → K) (a c : ℕ), a < c → c ≤ n → (∀ i : ℤ, χ (i - a) = χ (i - c)) → χ n.factorial = χ 0 := fun χ a c ac cn e => by
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt ac) ((Nat.sub_le c a).trans cn)
    have st : ∀ i : ℤ, χ (i - ((c - a : ℕ) : ℤ)) = χ i := fun i => by
      have := e (i + a)
      rw [add_sub_cancel_right] at this
      rw [this, Nat.cast_sub ac.le]
      congr 1; ring
    have it : ∀ (q : ℕ) (i : ℤ), χ (i - ((c - a : ℕ) : ℤ) * q) = χ i := fun q => by
      induction q with
      | zero => simp
      | succ q ih => intro i; rw [← ih i, ← st (i - ((c - a : ℕ) : ℤ) * q)]; congr 1; push_cast; ring
    have := it q n.factorial
    rw [hq, Nat.cast_mul, sub_self] at this
    rw [hq, Nat.cast_mul]
    exact this.symm
  have per : ∀ χ : ℤ → K, (⨅ i, (P i).maxGenEigenspace (χ i)) ≠ ⊥ → χ n.factorial = χ 0 := fun χ hχ => by
    have ne : ∀ k : ℤ, (⨅ i, (P i).maxGenEigenspace (χ (i - k))) ≠ ⊥ := fun k h => by
      obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
      have m : τ (y ^ k) v ∈ (⨅ i, (P i).maxGenEigenspace (χ (i - k))) := (mem (fun i => χ (i - k)) _).2 fun i => by
        rw [← End.mul_apply, sh, End.mul_apply, (mem χ v).1 hv, map_smul]
      rw [h, Submodule.mem_bot] at m
      have := congrArg (τ (y ^ (-k))) m
      rw [← End.mul_apply, e1, map_zero, End.one_apply] at this
      exact v0 this
    obtain ⟨a, c, hac, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => (⟨fun i => χ (i - ((k : ℕ) : ℤ)), ne _⟩ : {χ : ℤ → K // (⨅ i, (P i).maxGenEigenspace (χ i)) ≠ ⊥}))
      (by simpa using Nat.lt_succ_of_le (card.trans hn))
    have e' : ∀ i : ℤ, χ (i - ((a : ℕ) : ℤ)) = χ (i - ((c : ℕ) : ℤ)) := fun i => congrFun (congrArg Subtype.val e) i
    rcases lt_or_gt_of_ne (fun h => hac (Fin.ext h) : (a : ℕ) ≠ c) with h | h
    · exact key χ a c h (Nat.le_of_lt_succ c.2) e'
    · exact key χ c a h (Nat.le_of_lt_succ a.2) fun i => (e' i).symm
  have fin : ∀ χ : ℤ → K, (⨅ i, (P i).maxGenEigenspace (χ i)) ≤ LinearMap.eqLocus (P n.factorial) (P 0) := fun χ v hv => by
    by_cases h : (⨅ i, (P i).maxGenEigenspace (χ i)) = ⊥
    · rw [h, Submodule.mem_bot] at hv
      simp [hv]
    · show P _ v = P 0 v
      rw [(mem χ v).1 hv, (mem χ v).1 hv, per χ h]
  have eq : P n.factorial = P 0 := LinearMap.ext fun v => iSup_le fin (top ▸ Submodule.mem_top)
  have := sh n.factorial n.factorial
  rwa [eq, sub_self, p0, zpow_natCast] at this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
