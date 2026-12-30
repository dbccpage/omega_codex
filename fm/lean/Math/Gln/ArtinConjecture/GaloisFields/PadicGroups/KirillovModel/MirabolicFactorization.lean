import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.RowReduction
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.CompactMirabolicTopology
open ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

variable {x : LocalCorrespondence.LF} {d : ℕ}

theorem one_mem_unitUpperTriangular : (1 : x.G (d+1)) ∈ UTs (d+1) := by
  show (1 : x.G (d+1)).val.BlockTriangular id ∧ ∀ a, (1 : x.G (d+1)).val a a = 1
  rw [Units.val_one]; exact ⟨Matrix.blockTriangular_one, fun a => Matrix.one_apply_eq a⟩

theorem lowBound (ψ : AddChar x.K Circle) {c N K : ℤ} (hN : 1 ≤ N) (hK : K = c + 2 * N)
    (h0 : ∃ z : x.K, ‖z‖ ≤ qq x ^ (c+1) ∧ ψ z ≠ 1) (f : x.G (d+1) → ℂ)
    (hu : ∀ u ∈ UTs (d+1), ∀ g, f (u * g) = (superdiagonalCharacterValue ψ u)⁻¹ * f g)
    (hp : ∀ g, ∀ p ∈ BoundedMirabolicSubgroup x d hN K, f (g * p) = (superdiagonalCharacterValue ψ p)⁻¹ * f g)
    (m : x.G (d+1)) (hf : f m ≠ 0) (i i1 : Fin (d+1)) (hi1 : i.val + 1 = i1.val)
    (hrow : ∀ r c : Fin (d+1), i < r → m.val r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c)
    (k : Fin (d+1)) (hk : k ≤ i) : ‖(m.val - 1) i k‖ ≤ mirabolicEntryRadius x N K i k := by
  have hii1 : i < i1 := Fin.lt_def.2 (by omega)
  have hk1 : k < i1 := lt_of_le_of_lt hk hii1
  have hi1d := i1.isLt
  have key : ∀ t : x.K, ‖t‖ ≤ qq x ^ (-N + K * (((i1 : ℕ) : ℤ) - ((k : ℕ) : ℤ))) →
      ψ ((m.val - 1) i k * t) = 1 := by
    intro t ht
    set g1 : Fin (d+1) → x.K := fun a => if a = k then t else 0 with hg1d
    set g2 : Fin (d+1) → x.K := fun a => t * m.val a k with hg2d
    have hg1 : g1 i1 = 0 := by simp [hg1d, (ne_of_lt hk1).symm]
    have hg2 : g2 i1 = 0 := by simp [hg2d, hrow i1 k hii1, Matrix.one_apply_ne (ne_of_lt hk1).symm]
    set n0 : x.G (d+1) := unitSq (singleColumnMatrix₂ i1 g1) (singleColumnMatrix_mul_self i1 g1 hg1) with hn0d
    set v : x.G (d+1) := unitSq (singleColumnMatrix₂ i1 g2) (singleColumnMatrix_mul_self i1 g2 hg2) with hvd
    have hvm : v * m = m * n0 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hvd, hn0d, unitSq_val, unitSq_val, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one]
      congr 1
      refine Matrix.ext fun a b => ?_
      show ∑ l, singleColumnMatrix₂ i1 g2 a l * m.val l b = ∑ l, m.val a l * singleColumnMatrix₂ i1 g1 l b
      have eL : ∑ l, singleColumnMatrix₂ i1 g2 a l * m.val l b = g2 a * m.val i1 b := by
        simp only [singleColumnMatrix₂, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [eL, hrow i1 b hii1, Matrix.one_apply]
      by_cases hb : b = i1
      · subst hb
        simp only [singleColumnMatrix₂, Matrix.of_apply, if_true, hg1d, hg2d, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, mul_one]
        ring
      · simp only [singleColumnMatrix₂, Matrix.of_apply, hb, if_false, mul_zero, Finset.sum_const_zero, Ne.symm hb]
    have hvU : v ∈ UTs (d+1) := by
      refine ⟨fun a b hba0 => ?_, fun a => ?_⟩
      · have hba : b < a := hba0
        rw [hvd, unitSq_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hba).symm, zero_add]
        simp only [singleColumnMatrix₂, Matrix.of_apply]
        split_ifs with hb
        · rw [hb] at hba
          have hia : i < a := lt_trans hii1 hba
          rw [hg2d]
          show t * m.val a k = 0
          rw [hrow a k hia, Matrix.one_apply_ne (ne_of_gt (lt_of_le_of_lt hk hia)), mul_zero]
        · rfl
      · rw [hvd, unitSq_val, Matrix.add_apply, Matrix.one_apply_eq]
        simp only [singleColumnMatrix₂, Matrix.of_apply]
        split_ifs with ha
        · rw [ha, hg2, add_zero]
        · rw [add_zero]
    have hn0P : n0 ∈ BoundedMirabolicSubgroup x d hN K := by
      refine mem_compactMirabolic_of_entryBound hN K n0 (fun a b ha => ?_) (fun a b => ?_)
      · have hak : a ≠ k := by
          intro h; rw [h] at ha; have := Fin.le_def.1 hk; omega
        rw [hn0d, unitSq_val, Matrix.add_apply, Matrix.one_apply]
        simp [singleColumnMatrix₂, hg1d, hak]
      · rw [hn0d, unitSq_val, add_sub_cancel_left]
        simp only [singleColumnMatrix₂, Matrix.of_apply, hg1d]
        split_ifs with hb ha
        · rw [hb, ha]
          refine ht.trans (le_of_eq ?_)
          unfold mirabolicEntryRadius shp; rw [← zpow_add₀ (residueCard_pos₁₀ x).ne']
        · rw [norm_zero]; exact (zero_lt_rP N K _ _).le
        · rw [norm_zero]; exact (zero_lt_rP N K _ _).le
    have e1 := hp m n0 hn0P
    have e2 := hu v hvU m
    rw [hvm, e1] at e2
    have e3 : superdiagonalCharacterValue ψ n0 = superdiagonalCharacterValue ψ v := inv_inj.1 (mul_right_cancel₀ hf e2)
    rw [genericCharacter_eq, genericCharacter_eq, hn0d, hvd, unitSq_val, unitSq_val, sd_one_add, sd_one_add, superdiagSum_singleColumnMatrix i i1 hi1,
      superdiagSum_singleColumnMatrix i i1 hi1] at e3
    have e4 : ψ (g1 i) = ψ (g2 i) := Circle.ext e3
    have e5 : (m.val - 1) i k * t = g2 i - g1 i := by
      simp only [hg1d, hg2d, Matrix.sub_apply, Matrix.one_apply]
      split_ifs <;> ring
    rw [e5, AddChar.map_sub_eq_div, e4, div_self']
  have := ann h0 _ _ key
  refine this.trans (le_of_eq ?_)
  unfold mirabolicEntryRadius shp; rw [← zpow_add₀ (residueCard_pos₁₀ x).ne']; congr 1
  have : ((i1 : ℕ) : ℤ) = (i : ℕ) + 1 := by exact_mod_cast hi1.symm
  rw [this, hK]; ring

theorem support (ψ : AddChar x.K Circle) {c N K : ℤ} (hN : 1 ≤ N) (hK : K = c + 2 * N) (hK0 : 0 ≤ K)
    (h0 : ∃ z : x.K, ‖z‖ ≤ qq x ^ (c+1) ∧ ψ z ≠ 1) (f : x.G (d+1) → ℂ)
    (hu : ∀ u ∈ UTs (d+1), ∀ g, f (u * g) = (superdiagonalCharacterValue ψ u)⁻¹ * f g)
    (hp : ∀ g, ∀ p ∈ BoundedMirabolicSubgroup x d hN K, f (g * p) = (superdiagonalCharacterValue ψ p)⁻¹ * f g) :
    ∀ m ∈ MirabolicSet (d+1), f m ≠ 0 → ∃ u ∈ UTs (d+1), ∃ p ∈ BoundedMirabolicSubgroup x d hN K, m = u * p := by
  intro m hm hf
  have main : ∀ j : ℕ, j ≤ d → ∃ u m' p : x.G (d+1), m = u * m' * p ∧ u ∈ UTs (d+1) ∧ p ∈ BoundedMirabolicSubgroup x d hN K ∧
      f m' ≠ 0 ∧ ∀ r c : Fin (d+1), d - j ≤ r.val → m'.val r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨1, m, 1, by simp, one_mem_unitUpperTriangular, one_mem _, hf, fun r c hr => ?_⟩
      have := r.isLt
      rw [hm r c (by omega), Matrix.one_apply]
    | succ j ih =>
      intro hj
      obtain ⟨u, m', p, e, hu', hp', hf', hrow'⟩ := ih (by omega)
      have hrow : ∀ r c : Fin (d+1), (⟨d - j - 1, by omega⟩ : Fin (d+1)) < r →
          m'.val r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c := fun r c h =>
        hrow' r c (by have := Fin.lt_def.1 h; simp only at this; omega)
      obtain ⟨w, Q, m'', e2, hw, hQ, -, hrow'', -⟩ := rowStep hN hK0 m' ⟨d - j - 1, by omega⟩
        (by simp only; omega) hrow
        (fun k hk => lowBound ψ hN hK h0 f hu hp m' hf' ⟨d - j - 1, by omega⟩ ⟨d - j, by omega⟩
          (by simp only; omega) hrow k hk)
      refine ⟨u * w, m'', Q * p, by rw [e, e2]; group, ?_, mul_mem hQ hp', ?_,
        fun r c hr => hrow'' r c (Fin.le_def.2 (by simp only; omega))⟩
      · show (u * w).val.BlockTriangular id ∧ ∀ a, (u * w).val a a = 1
        rw [Units.val_mul]; exact unitUpperTriangular_mul hu' hw
      · intro h0'
        apply hf'
        rw [e2, hp _ Q hQ, hu w hw, h0', mul_zero, mul_zero]
  obtain ⟨u, m', p, e, hu', hp', -, hrow⟩ := main d le_rfl
  have : m' = 1 := Units.ext (Matrix.ext fun r c => by rw [hrow r c (by omega), Units.val_one])
  rw [this, mul_one] at e
  exact ⟨u, hu', p, hp', e⟩

theorem factor {N K : ℤ} (hN : 1 ≤ N) (hK0 : 0 ≤ K) : ∀ p ∈ BoundedMirabolicSubgroup x d hN K, ∃ u κ : x.G (d+1),
    u ∈ UTs (d+1) ∧ u ∈ BoundedMirabolicSubgroup x d hN K ∧ κ.val ∈ V0 x d N K ∧ κ ∈ BoundedMirabolicSubgroup x d hN K ∧ p = u * κ := by
  intro p hp
  have main : ∀ j : ℕ, j ≤ d → ∃ W m' L : x.G (d+1), p = W * m' * L ∧ W ∈ UTs (d+1) ∧ W ∈ BoundedMirabolicSubgroup x d hN K ∧
      L ∈ BoundedMirabolicSubgroup x d hN K ∧ L.val ∈ V0 x d N K ∧ m' ∈ BoundedMirabolicSubgroup x d hN K ∧
      ∀ r c : Fin (d+1), d - j ≤ r.val → m'.val r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨1, p, 1, by simp, one_mem_unitUpperTriangular, one_mem _, one_mem _, ?_, hp, fun r c hr => ?_⟩
      · rw [Units.val_one]
        exact ⟨bd_one fun i j => (zero_lt_rP N K i j).le, bd_one fun _ _ => (eps_pos N).le⟩
      · have := r.isLt
        rw [hp.1 r c (by omega), Matrix.one_apply]
    | succ j ih =>
      intro hj
      obtain ⟨W, m', L, e, hW, hWP, hL, hLV, hm', hrow'⟩ := ih (by omega)
      have hrow : ∀ r c : Fin (d+1), (⟨d - j - 1, by omega⟩ : Fin (d+1)) < r →
          m'.val r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c := fun r c h =>
        hrow' r c (by have := Fin.lt_def.1 h; simp only at this; omega)
      obtain ⟨w, Q, m'', e2, hw, hQ, hQV, hrow'', hwP⟩ := rowStep hN hK0 m' ⟨d - j - 1, by omega⟩
        (by simp only; omega) hrow (fun k _ => hm'.2.1 _ k)
      have hwP' := hwP (fun c hc => by
        have := hm'.2.1 ⟨d - j - 1, by omega⟩ c
        rwa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hc), sub_zero] at this)
      have hm'' : m'' = w⁻¹ * m' * Q⁻¹ := by rw [e2]; group
      refine ⟨W * w, m'', Q * L, by rw [e, e2]; group, ?_, mul_mem hWP hwP', mul_mem hQ hL, ?_, ?_,
        fun r c hr => hrow'' r c (Fin.le_def.2 (by simp only; omega))⟩
      · show (W * w).val.BlockTriangular id ∧ ∀ a, (W * w).val a a = 1
        rw [Units.val_mul]; exact unitUpperTriangular_mul hW hw
      · rw [Units.val_mul]; exact v0_mul hN K _ hQV _ hLV
      · rw [hm'']; exact mul_mem (mul_mem (inv_mem hwP') hm') (inv_mem hQ)
  obtain ⟨W, m', L, e, hW, hWP, hL, hLV, -, hrow⟩ := main d le_rfl
  have : m' = 1 := Units.ext (Matrix.ext fun r c => by rw [hrow r c (by omega), Units.val_one])
  rw [this, mul_one] at e
  exact ⟨W, L, hW, hWP, hLV, hL, e⟩

theorem isCompactMirabolicDatum_main (ψ : AddChar x.K Circle) (hψ : Continuous ψ) {c N K : ℤ} (hN : 1 ≤ N)
    (hK : K = c + 2 * N) (hK0 : 0 ≤ K) (hNc : -N ≤ c) (htriv : ∀ z : x.K, ‖z‖ ≤ qq x ^ c → ψ z = 1)
    (h0 : ∃ z : x.K, ‖z‖ ≤ qq x ^ (c+1) ∧ ψ z ≠ 1) :
    IsCompactMirabolicDatum ψ (V0 x d N K) (BoundedMirabolicSubgroup x d hN K) (superdiagonalCharacterValue ψ) :=
  ⟨isCompact_compactMirabolic hN K, exists_isOpen_compactMirabolic_eq_inter hN K, fun κ hκ hpr => mem_compactMirabolic_of_entryBound hN K κ hpr hκ.1, factor hN hK0,
    continuous_genericCharacter₂ ψ hψ, genericCharacter_mul_of_mem_compactMirabolic ψ hN hK htriv, fun p _ => norm_genericCharacter ψ p, fun _ _ _ => rfl,
    fun κ _ hκ => genericCharacter_eq_one_of_mem_nhd ψ hNc htriv κ hκ, fun f hu hp m hm hf => support ψ hN hK hK0 h0 f hu hp m hm hf⟩

end ArtinGaloisProofs.CompactMirabolicTopology
