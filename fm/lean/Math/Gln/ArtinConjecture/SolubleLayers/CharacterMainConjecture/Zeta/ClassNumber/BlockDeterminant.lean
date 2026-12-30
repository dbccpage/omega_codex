import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.RayClassCharacters
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Matrix Sum
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {μ E U : Type} [Fintype μ] [DecidableEq μ] [Fintype E] [DecidableEq E]

section
variable [CommGroup μ] [CommGroup U]

theorem exists_torsion (z : μ) : ∃ (N : Matrix μ μ ℤ) (k : μ → ℤ), N.det.natAbs * orderOf z = Nat.card μ ∧
    (∀ j, ∏ a, a ^ N j a = z ^ k j) ∧ ∀ {A : Type} [CommRing A] (b : μ → A) (t : A), orderOf z * t = 0 →
      (∀ j, ∑ a, N j a * b a + k j * t = 0) → (∀ x y, b (x * y) = b x + b y) ∧ b z + t = 0 := by
  let π := Fintype.linearCombination ℤ (Additive.ofMul : μ → _)
  let Λ := (Subgroup.zpowers z).toAddSubgroup.comap π.toAddMonoidHom
  have I : Λ.index = (Subgroup.zpowers z).index := AddSubgroup.index_comap_of_surjective _ fun x => ⟨Pi.single x.toMul 1, by simp [π]⟩
  obtain ⟨N, d, m, g⟩ := exists_matrix Λ (I ▸ Subgroup.index_ne_zero_of_finite)
  choose k hk using (m : ∀ j, ∃ k : ℤ, k • Additive.ofMul z = π (N j))
  replace hk : ∀ j, k j • Additive.ofMul z = π (N j) := hk
  refine ⟨N, k, by rw [d, I, ← Nat.card_zpowers, Subgroup.index_mul_card], fun j => (hk j).symm, fun b t ht h => ?_⟩
  let β := Fintype.linearCombination ℤ b
  have key x (l : ℤ) (e : l • Additive.ofMul z = π x) : β x + l * t = 0 := by
    obtain ⟨c, rfl⟩ := g x ⟨l, e⟩
    have hb j : β (N j) = k j • -t := by simpa [β, Fintype.linearCombination_apply] using eq_neg_of_add_eq_zero_left (h j)
    simp only [map_sum, map_smul, ← hk, hb, smul_smul, ← Finset.sum_smul] at e ⊢
    generalize ∑ j, c j * k j = s at *
    obtain ⟨o, ho⟩ := (orderOf_dvd_sub_iff_zpow_eq_zpow (x := z) (a := l) (b := s)).2 e
    rw [eq_add_of_sub_eq ho, zsmul_eq_mul]; push_cast; linear_combination o * ht
  have eq (x y w : μ → ℤ) (e : π x = π y + π w) : β x = β y + β w := by
    simpa [sub_eq_zero] using key (x - (y + w)) 0 (by simp [e])
  exact ⟨fun x y => by simpa [β, sub_eq_zero] using eq (Pi.single (x * y) 1) (Pi.single x 1) (Pi.single y 1) (by simp [π]),
    by simpa [β] using key (Pi.single z 1) 1 (by simp [π])⟩

variable (e : μ × Multiplicative (E → ℤ_[p]) ≃* U)

def gens : E ⊕ μ → U := Sum.elim (fun a => e (1, .ofAdd (Pi.single a 1))) fun z => e (z, 1)
def co (u : U) : E ⊕ μ → ℤ_[p] := Sum.elim (e.symm u).2.toAdd (Pi.single (e.symm u).1 1)

theorem sum_co {n} (b : U →* Multiplicative (ZMod (p ^ n))) (u) : ∑ a, (co e u a).toZModPow n * (b (gens e a)).toAdd = (b u).toAdd := by
  obtain ⟨⟨z, c⟩, rfl⟩ := e.surjective u
  let φ : (E → ℤ_[p]) →+ ZMod (p ^ n) := AddMonoidHom.toMultiplicative.symm ((b.comp e.toMonoidHom).comp (.inr _ _))
  have lin (f : ℤ_[p] →+ ZMod (p ^ n)) (x : ℤ_[p]) : x.toZModPow n * f 1 = f x := by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (x.appr_spec n)
    conv_rhs => rw [show x = (p ^ n) • y + x.appr n • 1 by simp [← hy], map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, zero_add]
    rfl
  conv_rhs => rw [show (z, c) = (1, c) * (z, 1) by simp, map_mul, map_mul, toAdd_mul]
  simp only [Fintype.sum_sum_type, co, gens, e.symm_apply_apply, elim_inl, elim_inr]
  congr 1
  · refine Eq.trans ?_ (congrArg φ (Finset.univ_sum_single c.toAdd))
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ => lin (φ.comp (.single (fun _ => ℤ_[p]) a)) _
  · simp [Pi.single_apply]

theorem exists_rows (z : μ) : ∃ (N : Matrix μ μ ℤ) (k : μ → ℤ), N.det.natAbs * orderOf z = Nat.card μ ∧
    ∀ (n : ℕ) (β : E ⊕ μ → ZMod (p ^ n)) (t : ZMod (p ^ n)), orderOf z * t = 0 → ((∀ j, ∑ a, N j a * β (inr a) + k j * t = 0) ↔
      ∃ b : U →* Multiplicative (ZMod (p ^ n)), (∀ a, (b (gens e a)).toAdd = β a) ∧ (b (e (z, 1))).toAdd + t = 0) := by
  obtain ⟨N, k, d, r, g⟩ := exists_torsion z
  refine ⟨N, k, d, fun n β t ht => ⟨fun h => ?_, fun ⟨b, h, o⟩ j => ?_⟩⟩
  · obtain ⟨m, o⟩ := g (fun a => β (inr a)) t ht h
    have one : β (inr 1) = 0 := by simpa using m 1 1
    refine ⟨.mk' (fun u => .ofAdd (β (inr (e.symm u).1) + ∑ a, ((e.symm u).2.toAdd a).toZModPow n * β (inl a))) fun u v => ?_, ?_, by simpa⟩
    · rw [← ofAdd_add]; congr 1; simp [m, add_mul, Finset.sum_add_distrib]; ring
    · rintro (a | a) <;> simp [gens, Pi.single_apply, one]
  · have := congrArg (fun x => ((b.comp e.toMonoidHom).comp (.inl _ _) x).toAdd) (r j)
    simp only [map_prod, map_zpow] at this
    simp at this
    simp [← h, gens, this, ← mul_add, o]
end

variable {k D R O J : Type} [CommRing k] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]

theorem det_blocks {X : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (M : ∀ j, Matrix (X j) (X j) k) :
    (blockDiagonal' M).det = ∏ j, (M j).det := by
  let _ : LinearOrder J := .lift' _ (Fintype.equivFin J).injective
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype j).symm]
  congr 1; ext a b; exact blockDiagonal'_apply_eq M j a b

def sumRightComm {a b c : Type} : (a ⊕ b) ⊕ c ≃ (a ⊕ c) ⊕ b :=
  ⟨Sum.elim (Sum.map inl id) (inl ∘ inr), Sum.elim (Sum.map inl id) (inl ∘ inr), by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def sw2 {a b c d : Type} : ((a ⊕ b) ⊕ c) ⊕ d ≃ ((a ⊕ c) ⊕ d) ⊕ b := (sumRightComm.sumCongr (.refl _)).trans sumRightComm

def cols : (((D ⊕ R) ⊕ O) ⊕ μ) ⊕ J ≃ (((D ⊕ O) ⊕ μ) ⊕ J) ⊕ R := ((sumRightComm.sumCongr (.refl _)).sumCongr (.refl _)).trans sw2

theorem det_big (c : Matrix (D ⊕ R) (D ⊕ O) k) (c' c'' l') (N : Matrix μ μ k) (L : Matrix J J k) (l : Matrix (D ⊕ R) R k)
    {M : Matrix (D ⊕ O) (D ⊕ O) k} (hM : IsUnit M.det) :
    ((fromBlocks (fromBlocks (fromBlocks c c' 0 N) 0 c'' L) (fromRows (fromRows l 0) l')
      (fromCols (fromCols (M⁻¹.submatrix inr id) 0) 0) 0).submatrix (cols.symm.trans sw2) id).det * M.det =
        N.det * L.det * (fromCols ((c * M).submatrix id inl) l).det := by
  have e : M⁻¹.submatrix inr id * M = (1 : Matrix (D ⊕ O) (D ⊕ O) k).submatrix inr id := by rw [← nonsing_inv_mul M hM]; rfl
  generalize M⁻¹.submatrix inr id = s at *
  have a : (fromBlocks c l s 0).submatrix id sumRightComm * (fromBlocks M 0 0 (1 : Matrix R R k)).submatrix sumRightComm sumRightComm =
      fromBlocks (fromCols ((c * M).submatrix id inl) l) ((c * M).submatrix id inr) 0 1 := by
    rw [submatrix_mul_equiv, fromBlocks_multiply, e]
    ext (i | i) ((j | j) | j) <;> simp [sumRightComm, one_apply]
  replace a := congrArg det a
  rw [det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, mul_one] at a
  trans (fromBlocks (fromBlocks ((fromBlocks c l s 0).submatrix id sumRightComm) (fromRows c' 0) 0 N) 0
    ((fromCols c'' l').submatrix id ((sumRightComm.sumCongr (.refl μ)).trans sumRightComm)) L).det * M.det
  · rw [← det_submatrix_equiv_self cols]; congr 2
    ext ((((i | i) | i) | i) | i) ((((j | j) | j) | j) | j) <;> rfl
  · rw [det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, ← a]; ring

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
