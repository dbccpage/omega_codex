import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFrobeniusTraces
open DworkFibreRepresentation DworkFibreLabels BaseFieldRootsOfUnity

section
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) {c τ : Qb}

abbrev tau (hM : 1 ≤ M) (n u : ℕ) (l : ℕ) [Fact l.Prime] (c τ : Qb) (g : G) (i : ℕ) (ξ : Fin (M + 1) → Qb) : ℚ_[l] :=
  LinearMap.trace ℚ_[l] _ ((EtaleCohomologyTheory.W l).pull (sm (iq hM n u c τ) ξ 1) i * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) i)

theorem tr_gen (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g 1) :
    (gen (DworkFibreRepresentation.R l hM n u j c τ) g).val.trace = LinearMap.trace (Ql l) _ (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) := by
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_matrix hM j h hP hl hc ht (hD c τ hc ht).1
  have hG := h.gq l hM n u c τ hP
  have hN : 1 < M + 1 := by omega
  have hO' : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g⁻¹ 1 := actsOnRootsOfUnityByPow_inv hO (mul_one 1) hN
  have hi : g⁻¹ ∈ Gal (k0 (M := M) n u c τ) := inv_mem hg
  have c1 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g⁻¹ = LinearMap.id := by
    rw [FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← hG.2.1 g hg _ hi, mul_inv_cancel, hG.2.2.1, (h.pl l).1]
  have c2 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g⁻¹ ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← hG.2.1 _ hi g hg, inv_mul_cancel, hG.2.2.1, (h.pl l).1]
  have hs : DworkFamily.MemPowersMod (M + 1) n u 1 := ⟨0, hP.np.pos, by simp⟩
  have sy := sys (l := l) hM h hP hl hc ht (M - 1)
  have key := (h.l3 l j 1 1 _ _ sy hs (mul_one 1) (hG.2.2.2 g hg 1 hO _) (hG.2.2.2 _ hi 1 hO' _) c1 c2
    (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)).2 b
  have e1 : (gen (DworkFibreRepresentation.R l hM n u j c τ) g).val.trace =
      ((mxB l b (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace := by
    unfold gen DworkFibreRepresentation.R
    rw [if_pos ⟨hc, ht⟩, hb]
    rfl
  rw [e1, key, sy.P1, LinearMap.id_comp]

theorem tr_i {i : ℕ} (hf : Module.Finite ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) i)) (g : G) (a : Fin (M + 1) → ℕ) :
    LinearMap.trace (Ql l) _ (FibreGaloisOperator (l := l) hM n u c τ i g ∘ₗ CharacterProjector l j a (FibreDiagonalOperators (l := l) hM n u c τ i)) =
      ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ * ∑ ξ ∈ DiagonalProductOneFinset M, diagonalCharacterValue l j a ξ * algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ g i ξ) := by
  rw [DworkRationalTraces.trace_comp_eigenProjector]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  rw [LinearMap.trace_comp_comm']
  change LinearMap.trace (Ql l) _ (((EtaleCohomologyTheory.W l).pull (sm (iq hM n u c τ) ξ 1) i).baseChange (Ql l) ∘ₗ
    ((EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) i).baseChange (Ql l)) = _
  rw [← LinearMap.baseChange_comp, LinearMap.trace_baseChange]
  rfl

theorem tr_mid (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) (g : G) :
    (-1 : Ql l) ^ (M - 1) * LinearMap.trace (Ql l) _ (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) =
    ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ * ∑ ξ ∈ DiagonalProductOneFinset M, diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ *
      ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i * algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ g i ξ) := by
  have hf : ∀ i, Module.Finite ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) i) := fun i => by
    have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) i) := (sys (l := l) hM h hP hl hc ht i).fd
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (Ql l)
  have e : ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i * LinearMap.trace (Ql l) _
      (FibreGaloisOperator (l := l) hM n u c τ i g ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ i)) =
      (-1 : Ql l) ^ (M - 1) * LinearMap.trace (Ql l) _ (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
        CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) := by
    refine Finset.sum_eq_single (M - 1) (fun i _ hi => ?_) (fun hn => ?_)
    · have e0 : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ i) = 0 := (hD c τ hc ht).2 i hi
      rw [e0, LinearMap.comp_zero, map_zero, mul_zero]
    · exact absurd (Finset.mem_range.2 (by omega)) hn
  rw [← e, Finset.sum_congr rfl fun i _ => by rw [tr_i hM j (hf i)]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun i _ => ?_
  ring
end
end DworkFrobeniusTraces

end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
open DworkFibreRepresentation DworkFibreLabels BaseFieldRootsOfUnity DworkFrobeniusTraces

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem f_frob (h : DworkFibreRepresentation.Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hq : T.DworkLefschetzNumber) :
    T.DworkFibreFrobenius l hM n u j := by
  intro k c τ P cb τb φ r hk hK hck hτk hPm hlP hNP hGd hF hr hQ
  have hc : c ≠ 0 ∧ τ ^ (M + 1) ≠ c := by
    obtain ⟨c', τ', e1, e2, h1, h2, -, -⟩ := hGd
    constructor
    · rintro rfl
      refine h1 ?_
      have : c' = 0 := NumberField.RingOfIntegers.ext e1
      rw [this]; exact P.zero_mem
    · intro e
      refine h2 ?_
      have : τ' ^ (M + 1) - c' = 0 := by
        rw [sub_eq_zero]
        refine NumberField.RingOfIntegers.ext ?_
        change algebraMap Zb Qb _ = algebraMap Zb Qb _
        rw [map_pow]
        change (τ' : Qb) ^ (M + 1) = (c' : Qb)
        rw [e1, e2, e]
      rw [this]; exact P.zero_mem
  obtain ⟨hc0, ht⟩ := hc
  obtain ⟨s, r', hs, hr', rfl, hF', hq'⟩ := frk (M + 1) k P φ r (Nat.succ_pos M) hk hPm hNP hF hr hQ
  have hfc := fd_cyc (Nat.succ_pos M)
  have hk' : FiniteDimensional ℚ (k ⊔ AutomorphyLiftingStatement.cyc (M + 1) : Fld) := inferInstance
  have e0 : φ⁻¹ ^ (s * r') = (φ ^ s)⁻¹ ^ r' := by rw [pow_mul, inv_pow]
  have hQ' : GaloisComparison.qq k P ^ (s * r') = GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' := by rw [hq', pow_mul]
  have hgk : (φ ^ s)⁻¹ ^ r' ∈ Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) := pow_mem (inv_mem hF'.1) r'
  have hk0 : k0 (M := M) n u c τ ≤ k ⊔ AutomorphyLiftingStatement.cyc (M + 1) := by
    refine sup_le (hK.trans le_sup_left) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact (le_sup_left : k ≤ _) hck
    · exact (le_sup_left : k ≤ _) hτk
  have hg0 : (φ ^ s)⁻¹ ^ r' ∈ Gal (k0 (M := M) n u c τ) := mem_Gal.2 fun x hx => mem_Gal.1 hgk x (hk0 hx)
  have hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) ((φ ^ s)⁻¹ ^ r') 1 := by
    intro z hz
    have : Fact (1 < M + 1) := ⟨by have := hP.three; omega⟩
    rw [ZMod.val_one, pow_one]
    exact mem_Gal.1 hgk z ((le_sup_right : AutomorphyLiftingStatement.cyc (M + 1) ≤ _) (IntermediateField.subset_adjoin _ _ hz))
  have hQ2 : 1 < GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' := Nat.one_lt_pow hr'.ne' (one_lt_residueCard₈ _ P)
  have hQ0 : ((GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' : ℕ) : Ql l) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hQ2.ne'
  have hS : ∀ ξ ∈ DiagonalProductOneFinset M, (∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i *
      algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ ((φ ^ s)⁻¹ ^ r') i ξ)) *
      (((GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' : ℕ) : Ql l) - 1) =
      (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.dw (M + 1) cb τb x = 0 ∧
        ∀ i, x i ^ (GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r') = Ideal.Quotient.mk P (et M ξ i) * x i} : Ql l) := by
    intro ξ hξ
    have hm := mem_HF.1 hξ
    have := hq l hM n u (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) c τ P cb τb (φ ^ s) r' ξ (et M ξ) hk'
      (hK.trans le_sup_left) le_sup_right ((le_sup_left : k ≤ _) hck) ((le_sup_left : k ≤ _) hτk) hPm hlP hNP hGd hF' hr'
      (hQ' ▸ hQ) hm.1 (by rw [hm.2, mul_one]) (fun i => by rw [(et_spec hm i).1, inv_mul_cancel₀ (H_ne hm i)])
    have e := congrArg (algebraMap ℚ_[l] (Ql l)) this
    simpa only [map_mul, map_sum, map_pow, map_neg, map_one, map_sub, map_natCast] using e
  rw [e0, tr_gen hM j h hP hl hD hc0 ht hg0 hO, hQ', cnt_eq l hNP j n u cb τb]
  have hm := tr_mid hM j h hP hl hD hc0 ht ((φ ^ s)⁻¹ ^ r')
  have e2 : M + 1 - 2 = M - 1 := by omega
  have e3 : ((-1 : Ql l) ^ (M - 1)) * (-1 : Ql l) ^ (M - 1) = 1 := by
    rw [← mul_pow]; simp
  rw [e2]
  have hne : ((-1 : Ql l) ^ (M - 1)) ≠ 0 := pow_ne_zero _ (by simp)
  apply mul_left_cancel₀ hne
  rw [hm, ← mul_assoc, e3, one_mul, mul_inv, mul_assoc]
  congr 1
  rw [inv_mul_eq_div, eq_div_iff hQ0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [mul_assoc, hS ξ hξ]

end DworkFamily.G

end
end
