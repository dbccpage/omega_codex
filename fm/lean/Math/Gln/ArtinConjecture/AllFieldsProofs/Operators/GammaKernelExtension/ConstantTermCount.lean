import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelExtension.IntegralMatrixLattice
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.BlockIntegralLattice
open ArtinSoluble.L.Op (IsLattice away Witt)

theorem count_aux {L : Type} [Field L] [NumberField L] {a b p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n)
    (Δ : Set (Matrix (Fin a) (Fin b) L))
    (hΔ : ∀ w, w ∈ Δ ↔ ∀ r c, ∃ (i : ℕ) (x : NumberField.RingOfIntegers L), (p : L) ^ i * w r c = n * x)
    (f : Matrix (Fin a) (Fin b) L → Witt p) (hf : ∀ w, f w = (away p (intMat L (Fin a) (Fin b)) : Set _).indicator (fun _ => (1 : Witt p)) w) :
    ∃ N : ℕ, ¬ p ∣ N ∧ ∀ c : Witt p, ∑ᶠ y : Matrix (Fin a) (Fin b) L ⧸ AddSubgroup.closure Δ, c * f (Quotient.out y) = N * c := by
  classical
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set A := intMat L (Fin a) (Fin b) with hA
  set H := AddSubgroup.closure Δ with hHdef
  have hΔA : Δ ⊆ away p A := by
    intro w hw
    rw [hΔ] at hw
    choose i x hx using hw
    refine ⟨∑ r, ∑ c, i r c, fun r c => ?_⟩
    have hle : i r c ≤ ∑ r, ∑ c, i r c :=
      (Finset.single_le_sum (f := fun c => i r c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
        (Finset.single_le_sum (f := fun r => ∑ c, i r c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    refine ⟨(p : NumberField.RingOfIntegers L) ^ (∑ r, ∑ c, i r c - i r c) * n * x r c, ?_⟩
    have hpow : (p : L) ^ (∑ r, ∑ c, i r c) = (p : L) ^ (∑ r, ∑ c, i r c - i r c) * (p : L) ^ i r c := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [Matrix.smul_apply, nsmul_eq_mul]
    push_cast
    rw [hpow]
    linear_combination (-((p : L) ^ (∑ r, ∑ c, i r c - i r c))) * hx r c
  have hH : H ≤ away p A := (AddSubgroup.closure_le _).2 hΔA
  have hnH : ∀ z ∈ away p A, n • z ∈ H := by
    rintro z ⟨i, hi⟩
    apply AddSubgroup.subset_closure
    rw [hΔ]
    intro r c
    obtain ⟨x, hx⟩ := (mem_intMat L).1 hi r c
    refine ⟨i, x, ?_⟩
    rw [Matrix.smul_apply, nsmul_eq_mul] at hx
    rw [Matrix.smul_apply, nsmul_eq_mul, hx]
    push_cast
    ring
  have hAH : ∀ z ∈ away p A, ∃ z' ∈ A, -z' + z ∈ H := by
    rintro z ⟨i, hi⟩
    have hcop : IsCoprime ((p ^ i : ℕ) : ℤ) (n : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u • (p ^ i • z), zsmul_mem hi u, ?_⟩
    have h1 : u • (p ^ i • z) = (u * ((p ^ i : ℕ) : ℤ)) • z := by rw [mul_smul, natCast_zsmul]
    have h2 : v • (n • z) = (v * (n : ℤ)) • z := by rw [mul_smul, natCast_zsmul]
    have h3 : -(u • (p ^ i • z)) + z = v • (n • z) := by
      rw [h1, h2, show v * (n : ℤ) = 1 - u * ((p ^ i : ℕ) : ℤ) by linear_combination huv, sub_smul, one_smul]
      abel
    rw [h3]
    exact zsmul_mem (hnH z ⟨i, hi⟩) v
  set Λ' := (away p A).map (QuotientAddGroup.mk' H) with hΛ'
  have hmem : ∀ y : Matrix (Fin a) (Fin b) L ⧸ H, Quotient.out y ∈ away p A ↔ y ∈ Λ' := by
    intro y
    constructor
    · intro h
      exact ⟨_, h, by simp⟩
    · rintro ⟨z, hz, hzy⟩
      have e1 : ((z : Matrix (Fin a) (Fin b) L) : Matrix (Fin a) (Fin b) L ⧸ H) = ((Quotient.out y : Matrix (Fin a) (Fin b) L) : Matrix (Fin a) (Fin b) L ⧸ H) := by
        rw [QuotientAddGroup.out_eq']; exact hzy
      have h3 := QuotientAddGroup.eq.1 e1
      have := add_mem hz (hH h3)
      simpa using this
  have hΛA : Λ' = A.map (QuotientAddGroup.mk' H) := by
    refine le_antisymm ?_ (AddSubgroup.map_mono fun z hz => ⟨0, by simpa using hz⟩)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', hz', h⟩ := hAH z hz
    refine ⟨z', hz', ?_⟩
    simp only [QuotientAddGroup.mk'_apply]
    exact QuotientAddGroup.eq.2 h
  have hfg : Λ'.FG := by
    rw [hΛA]
    exact isLattice_map_fg _ (isLattice_intMat L _ _).fg
  have hkill : ∀ t : Λ', n • t = 0 := by
    rintro ⟨t, ht⟩
    obtain ⟨z, hz, rfl⟩ := ht
    ext
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, QuotientAddGroup.mk'_apply]
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hnH z hz
  have : AddGroup.FG Λ' := (AddGroup.fg_iff_addSubgroup_fg _).2 hfg
  have htor : IsAddTorsion Λ' := fun t => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn0, hkill t⟩
  have : Finite Λ' := AddCommGroup.finite_of_fg_isAddTorsion Λ' htor
  have hcard : ¬ p ∣ Nat.card Λ' := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
    have := addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
    rw [hx] at this
    exact hn this
  have hfin : (Λ' : Set (Matrix (Fin a) (Fin b) L ⧸ H)).Finite := Set.toFinite _
  refine ⟨hfin.toFinset.card, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    exact hcard
  · intro c
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
    · rw [Finset.sum_congr rfl (g := fun _ => c) ?_, Finset.sum_const, nsmul_eq_mul]
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [hf, Set.indicator_of_mem ((hmem y).2 hy), mul_one]
    · intro y hy
      rw [Function.mem_support] at hy
      rw [Set.Finite.coe_toFinset]
      by_contra h
      apply hy
      rw [hf, Set.indicator_of_notMem (fun h' => h ((hmem y).1 h')), mul_zero]

theorem ratTerm_eq {L : IntermediateField ℚ ArtinSoluble.Qb} [NumberField L] {a b p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n)
    (φ : ArtinAllFields.EF.Op.SquareMatrix₁₃ (a + b) L → Witt p) (g : ArtinAllFields.EF.Op.SquareMatrix₁₃ a L × ArtinAllFields.EF.Op.SquareMatrix₁₃ b L → Witt p)
    (hφ : ∀ l w, φ (ArtinAllFields.EF.Op.tri l w) = g l * (away p (intMat L (Fin a) (Fin b)) : Set _).indicator (fun _ => (1 : Witt p)) w) :
    ∃ N : ℕ, ¬ p ∣ N ∧ ∀ l, ArtinAllFields.EF.Op.ratTerm p n φ l = (N : Witt p) * g l := by
  obtain ⟨N, hN, h⟩ := count_aux (L := L) (a := a) (b := b) hn
    {w : Matrix (Fin a) (Fin b) L | ∀ r c, ∃ (i : ℕ) (x : NumberField.RingOfIntegers L), (p : L) ^ i * w r c = n * x}
    (fun w => Iff.rfl) _ (fun w => rfl)
  refine ⟨N, hN, fun l => ?_⟩
  unfold ArtinAllFields.EF.Op.ratTerm ArtinAllFields.EF.Op.cosetSum
  simp only [hφ]
  exact h (g l)

end ArtinAllFieldsProofs.BlockIntegralLattice
