import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TriangularNilpotentMatrices
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.UnipotentsAndTori
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.HomogeneousFunctions
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.DimensionInequality
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RootElements
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RootSubgroupPermutation
section

open scoped MatrixGroups Matrix
open Module LarsenPink

namespace LarsenPinkRootElements.LongRootSubgroupExists
variable {m : ℕ} {k : Type} [Field k]

theorem linearIndependent_pow_mulVec {N : Mat m k} (h1 : N ^ m = 0) {w : Fin m → k} (h2 : N ^ (m - 1) *ᵥ w ≠ 0) :
    LinearIndependent k fun j : Fin m => N ^ j.val *ᵥ w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices H : ∀ d (j : Fin m), j.val < d → c j = 0 from fun j => H _ j (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro j h; omega
  | succ d ih =>
    intro j hj
    have := congrArg (N ^ (m - 1 - j.val) *ᵥ ·) hc
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
      Matrix.mulVec_zero] at this
    rw [Finset.sum_eq_single j (fun s _ hs => ?_) (by simp),
      show m - 1 - j.val + j.val = m - 1 by omega] at this
    · exact (smul_eq_zero.1 this).resolve_right h2
    · have : s.val ≠ j.val := fun e => hs (Fin.ext e)
      by_cases ht : s.val < j.val
      · rw [ih s (by omega), zero_smul]
      · rw [pow_eq_zero_of_le (by omega) h1]; simp

theorem ex_vec {N : Mat m k} (h : N ≠ 0) : ∃ w, N *ᵥ w ≠ 0 := by
  by_contra hh
  push Not at hh
  exact h (Matrix.ext_of_mulVec_single fun i => by rw [hh, Matrix.zero_mulVec])

def JordanBlock₃ (m : ℕ) (k : Type) [Field k] : Mat m k := Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

theorem rg_JJ_holds : IsRegularStrictUpper (JordanBlock₃ m k) :=
  ⟨fun i j h => if_neg (by omega), fun i j h => by simp [JordanBlock₃, h]⟩

theorem jordan {N : Mat m k} (h1 : N ^ m = 0) (h2 : N ^ (m - 1) ≠ 0) :
    ∃ X : GL (Fin m) k, N = cj X (JordanBlock₃ m k) := by
  obtain ⟨w, hw⟩ := ex_vec h2
  let X : Mat m k := Matrix.of fun i j => (N ^ (Fin.rev j).val *ᵥ w) i
  have hX : IsUnit X :=
    Matrix.linearIndependent_cols_iff_isUnit.1 ((linearIndependent_pow_mulVec h1 hw).comp Fin.rev Fin.rev_injective)
  have e : N * X = X * JordanBlock₃ m k := by
    ext i j
    have : (N * X) i j = (N ^ ((Fin.rev j).val + 1) *ᵥ w) i := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    rw [this, Matrix.mul_apply]
    by_cases hj : j.val = 0
    · rw [pow_eq_zero_of_le (by simp [hj]; omega) h1]; simp [JordanBlock₃, hj]
    · rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin m) (fun s _ hs => ?_) (by simp)]
      · have : (Fin.rev j).val + 1 = (Fin.rev (⟨j.val - 1, by omega⟩ : Fin m)).val := by
          simp only [Fin.val_rev]; omega
        rw [this, JordanBlock₃, Matrix.of_apply, if_pos (by simp; omega), mul_one]; rfl
      · rw [JordanBlock₃, Matrix.of_apply _ s j, if_neg (fun e => hs (Fin.ext (by simp; omega))), mul_zero]
  obtain ⟨Y, hY⟩ := hX
  rw [← hY] at e
  exact ⟨Y, by rw [conjMatrix_apply₂, ← e, Units.mul_inv_cancel_right]⟩

theorem cnt_reg {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ} (h : Big Γ q E) (hm : 0 < m) :
    cnt Γ {y | (y - 1) ^ m = 0 ∧ (y - 1) ^ (m - 1) ≠ 0} * q ^ m ≤ E * q ^ (m ^ 2) := by
  let B := Subalgebra.centralizer k {JordanBlock₃ m k}
  have hB : m ≤ finrank k B := by
    obtain ⟨h1, h2⟩ := (rg_JJ_holds (k := k)).reg hm
    obtain ⟨w, hw⟩ := ex_vec h2
    have : LinearIndependent k fun j : Fin m =>
        (⟨JordanBlock₃ m k ^ j.val, B.pow_mem (by simp [B, Subalgebra.mem_centralizer_iff]) _⟩ : B) :=
      LinearIndependent.of_comp (((Matrix.mulVecBilin k k).flip w).comp B.val.toLinearMap)
        (linearIndependent_pow_mulVec h1 hw)
    simpa using this.fintype_card_le_finrank
  have := h.swp B ⊤ (1 + JordanBlock₃ m k) ⊥ le_top fun b hb w hw => by
    obtain rfl : w = 0 := hw
    have : JordanBlock₃ m k * b.val = b.val * JordanBlock₃ m k := (Subalgebra.mem_centralizer_iff k).1 hb _ rfl
    rw [add_zero, mul_add, ← this, add_mul, mul_one, Units.mul_inv, Units.mul_inv_cancel_right,
      sub_self]
    exact zero_mem _
  rw [finrank_bot, add_zero, show finrank k (⊤ : Subalgebra k (Mat m k)) = m ^ 2 from
    (finrank_top k (Mat m k)).trans (by simp [Module.finrank_matrix, sq])] at this
  refine le_trans (mul_le_mul (le_of_eq ?_) (pow_le_pow_right₀ h.q1 hB)
    (pow_nonneg (zero_le_one.trans h.q1) _) (Nat.cast_nonneg _)) this
  congr 1
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨X, e⟩ := jordan h1 h2
    refine ⟨X, trivial, 0, rfl, ?_⟩
    rw [add_zero, ← conjMatrix_apply₂, map_add, map_one, ← e]; simp
  · rintro ⟨X, -, w, hw, rfl⟩
    obtain rfl : w = 0 := hw
    obtain ⟨h1, h2⟩ := (rg_JJ_holds (k := k)).reg hm
    rw [add_zero, ← conjMatrix_apply₂, map_add, map_one]
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left, ← map_pow]
    exact ⟨by simp [h1], fun e => h2 ((cj X).injective (by rw [e, map_zero]))⟩

theorem card_le_ncard_regular_mul {G ι : Type} [Group G] [Finite G] [Fintype ι] {l : ℕ} (hl : l.Prime) [CharP k l]
    (s : ι → G → k) (hs : ∀ i x y, s i (x * y) = s i x + s i y) {u : G} (hu : ∀ i, s i u ≠ 0) :
    Nat.card G ≤ {x | ∀ i, s i x ≠ 0}.ncard * (Fintype.card ι + 1) ^ (Fintype.card ι + 1) := by
  classical
  set n := Fintype.card ι with hn
  have s1 : ∀ i, s i 1 = 0 := fun i => by simpa using hs i 1 1
  rw [← Set.ncard_univ]
  rcases lt_or_ge n l with h | h
  · have sp : ∀ i (t : ℕ), s i (u ^ t) = t * s i u := fun i t => by
      induction t with
      | zero => simp [s1]
      | succ t ih => rw [pow_succ, hs, ih]; push_cast; ring
    have : ∀ x : G, ∃ t : Fin (n + 1), ∀ i, s i (x * u ^ t.val) ≠ 0 := fun x => by
      by_contra hh
      push Not at hh
      choose f hf using hh
      obtain ⟨a, b, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hn])
      have h1 := hf a
      have h2 := hf b
      rw [← e, hs, sp] at h2
      rw [hs, sp, ← h2, add_right_inj] at h1
      exact ne (Fin.ext (CharP.natCast_injOn_Iio k l (show a.val < l by omega)
        (show b.val < l by omega) (mul_right_cancel₀ (hu _) h1)))
    choose t ht using this
    refine (fib_le (t := Set.univ) (U := {x | ∀ i, s i x ≠ 0}) (Set.toFinite _) (Set.toFinite _) t
      (fun _ b => b * u ^ (t b).val) (fun _ _ => trivial) (fun _ _ b _ _ => ht b)
      fun a _ b _ c _ e1 e2 e => ?_).trans (Nat.mul_le_mul_left _ ?_)
    · rw [← e1, ← e2] at e; exact mul_right_cancel e
    · simpa using (Nat.le_self_pow (by omega) _ : n + 1 ≤ (n + 1) ^ (n + 1))
  · have := Fact.mk hl
    let _ : Algebra (ZMod l) k := ZMod.algebra k l
    have : ∀ i, ∃ f : Dual (ZMod l) k, f (s i u) ≠ 0 := fun i => by
      by_contra hh
      push Not at hh
      exact hu i ((Module.forall_dual_apply_eq_zero_iff _ _).1 hh)
    choose f hf using this
    refine (fib_le (t := Set.univ) (U := {x | ∀ i, s i x ≠ 0}) (Set.toFinite _) (Set.toFinite _)
      (fun x i => f i (s i x)) (fun a b => u * (a⁻¹ * b)) (fun _ _ => trivial)
      (fun a _ b _ e i h0 => hf i ?_)
      fun a _ b _ c _ _ _ e => by simpa using e).trans (Nat.mul_le_mul_left _ ?_)
    · have h1 := hs i a (a⁻¹ * b)
      rw [mul_inv_cancel_left] at h1
      have h2 : f i (s i a) = f i (s i b) := congrFun e i
      rw [h1, map_add, left_eq_add] at h2
      have := congrArg (f i) h0
      rwa [hs, map_add, h2, add_zero, map_zero] at this
    · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

end LarsenPinkRootElements.LongRootSubgroupExists
end
section

open scoped MatrixGroups Matrix
open Module LarsenPink

namespace LarsenPinkRootElements.LongRootSubgroupExists
variable {m : ℕ} {k : Type} [Field k]

def BorelUpperTriangularSubgroup (Γ : Subgroup (GL (Fin m) k)) : Subgroup (GL (Fin m) k) where
  carrier := {g | g ∈ Γ ∧ g.val ∈ NN m k 0}
  mul_mem' ha hb := ⟨Γ.mul_mem ha.1 hb.1, nn_mul ha.2 hb.2⟩
  one_mem' := ⟨Γ.one_mem, nn_one⟩
  inv_mem' ha := ⟨Γ.inv_mem ha.1, nn_inv ha.2⟩

def dd (Γ : Subgroup (GL (Fin m) k)) : BorelUpperTriangularSubgroup Γ →* (Fin m → k) where
  toFun g i := g.val.val i i
  map_one' := by ext i; simp
  map_mul' a b := by ext i; exact nn_diag a.2.2 b.2.2 i

theorem unip {y : Mat m k} (h : y ∈ NN m k 0) (h1 : ∀ i, y i i = 1) : y - 1 ∈ NN m k 1 :=
  nn_succ (sub_mem h nn_one) fun i j e => by
    obtain rfl : j = i := Fin.ext e
    simp [h1]

theorem unip' {y : Mat m k} (h : y - 1 ∈ NN m k 1) : y ∈ NN m k 0 ∧ ∀ i, y i i = 1 :=
  ⟨by simpa using add_mem (nn_mono (Nat.zero_le 1) h) nn_one, fun i => by
    simpa [sub_eq_zero] using h i i (by omega)⟩

theorem sub_one_mem_of_mem_ker {Γ : Subgroup (GL (Fin m) k)} (x : (dd Γ).ker) : x.val.val.val - 1 ∈ NN m k 1 :=
  unip x.val.2.2 fun i => congrFun x.2 i

theorem sup_add {x y : Mat m k} (hx : x - 1 ∈ NN m k 1) (hy : y - 1 ∈ NN m k 1) {i j : Fin m}
    (e : j.val = i.val + 1) : (x * y - 1) i j = (x - 1) i j + (y - 1) i j := by
  rw [show x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) by noncomm_ring, Matrix.add_apply,
    nn_mul hx hy i j (by omega), zero_add, Matrix.add_apply]

def MatrixCountingConstant (m : ℕ) : ℕ := (m * m + 1) ^ (m * m + 1)

theorem borel_card_lower_bound {l : ℕ} (hl : l.Prime) [CharP k l] {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ}
    (h : Big Γ q E) (hm : 0 < m) {u : GL (Fin m) k} (hu : u ∈ Γ) (ru : IsRegularStrictUpper (u.val - 1)) :
    q ^ (m - 1) * Nat.card (dd Γ).ker ≤ MatrixCountingConstant m * E * Nat.card (BorelUpperTriangularSubgroup Γ) := by
  have := h.fin
  have fΓ : (Γ : Set (GL (Fin m) k)).Finite := Set.toFinite _
  have fB : (BorelUpperTriangularSubgroup Γ : Set (GL (Fin m) k)).Finite := fΓ.subset fun _ a => a.1
  have : Finite (BorelUpperTriangularSubgroup Γ) := fB
  let ι := {p : Fin m × Fin m // p.2.val = p.1.val + 1}
  let s : ι → (dd Γ).ker → k := fun p x => (x.val.val.val - 1) p.1.1 p.1.2
  have r1 := card_le_ncard_regular_mul hl s (fun p x y => sup_add (sub_one_mem_of_mem_ker x) (sub_one_mem_of_mem_ker y) p.2)
    (u := ⟨⟨u, hu, (unip' ru.1).1⟩, funext (unip' ru.1).2⟩) fun p => ru.2 _ _ p.2
  have hι : Fintype.card ι ≤ m * m := by simpa using Fintype.card_subtype_le (α := Fin m × Fin m) _
  set P := {x | ∀ i, s i x ≠ 0}
  have r2 : Nat.card (dd Γ).ker ≤ P.ncard * MatrixCountingConstant m := r1.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have rg : ∀ x ∈ P, IsRegularStrictUpper (x.val.val.val - 1) := fun x hx =>
    ⟨sub_one_mem_of_mem_ker x, fun i j e => hx ⟨(i, j), e⟩⟩
  have r3 := fib_le (s := (Γ : Set (GL (Fin m) k)) ×ˢ P) (U := BorelUpperTriangularSubgroup Γ)
    (t := {g : GL (Fin m) k | g ∈ Γ ∧ g.val ∈ {y : Mat m k | (y - 1) ^ m = 0 ∧ (y - 1) ^ (m - 1) ≠ 0}})
    (fΓ.subset fun _ a => a.1) fB (fun a => a.1 * a.2.val.val * a.1⁻¹) (fun a b => a.1⁻¹ * b.1)
    (fun a ha => ⟨Γ.mul_mem (Γ.mul_mem ha.1 a.2.val.2.1) (Γ.inv_mem ha.1), by
      obtain ⟨h1, h2⟩ := (rg _ ha.2).reg hm
      have : (a.1 * a.2.val.val * a.1⁻¹).val - 1 = cj a.1 (a.2.val.val.val - 1) := by
        rw [map_sub, map_one]; rfl
      simp only [Set.mem_ofPred_eq, this, ← map_pow]
      exact ⟨by rw [h1, map_zero], fun e => h2 ((cj a.1).injective (by rw [e, map_zero]))⟩⟩)
    (fun a ha b hb e => And.intro (Γ.mul_mem (Γ.inv_mem ha.1) hb.1) <| (rg _ ha.2).flag (rg _ hb.2).1 (by
      have : (a.1⁻¹ * b.1) * b.2.val.val = a.2.val.val * (a.1⁻¹ * b.1) := by
        have e' : a.1 * a.2.val.val * a.1⁻¹ = b.1 * b.2.val.val * b.1⁻¹ := e
        rw [mul_assoc, show b.1 * b.2.val.val = a.1 * a.2.val.val * a.1⁻¹ * b.1 by rw [e']; group]
        group
      rw [mul_sub, sub_mul, ← Units.val_mul, this, Units.val_mul, mul_one, one_mul]))
    fun a _ b _ c _ e1 e2 e => by
      have e3 : b.1 = c.1 := mul_left_cancel e
      have e4 : b.1 * b.2.val.val * b.1⁻¹ = c.1 * c.2.val.val * c.1⁻¹ := e1.symm.trans e2
      rw [e3] at e4
      exact Prod.ext e3 (Subtype.ext (Subtype.ext (by simpa using e4)))
  rw [Set.ncard_prod] at r3
  have r4 := cnt_reg h hm
  have r5 : (Nat.card Γ : ℝ) * P.ncard ≤ Nat.card (BorelUpperTriangularSubgroup Γ) *
      cnt Γ {y | (y - 1) ^ m = 0 ∧ (y - 1) ^ (m - 1) ≠ 0} := by
    unfold cnt; exact_mod_cast r3
  have r6 : (Nat.card (dd Γ).ker : ℝ) ≤ P.ncard * MatrixCountingConstant m := by exact_mod_cast r2
  have q0 : 0 < q := zero_lt_one.trans_le h.q1
  rw [← h.card] at r5
  refine le_of_mul_le_mul_right ?_ (pow_pos q0 (m ^ 2))
  have e : q ^ (m - 1) * q ^ (m ^ 2) = q ^ (m ^ 2 - 1) * q ^ m := by
    have := pow_pos hm 2
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc _ = Nat.card (dd Γ).ker * (q ^ (m ^ 2 - 1) * q ^ m) := by rw [← e]; ring
    _ ≤ P.ncard * MatrixCountingConstant m * (q ^ (m ^ 2 - 1) * q ^ m) := by gcongr
    _ = MatrixCountingConstant m * (q ^ (m ^ 2 - 1) * P.ncard) * q ^ m := by ring
    _ ≤ MatrixCountingConstant m * (Nat.card (BorelUpperTriangularSubgroup Γ) * cnt Γ _) * q ^ m := by gcongr
    _ = MatrixCountingConstant m * Nat.card (BorelUpperTriangularSubgroup Γ) * (cnt Γ _ * q ^ m) := by ring
    _ ≤ MatrixCountingConstant m * Nat.card (BorelUpperTriangularSubgroup Γ) * (E * q ^ m ^ 2) := by gcongr
    _ = _ := by ring

theorem nn_pow {Y : Mat m k} (hY : Y ∈ NN m k 1) (n : ℕ) : Y ^ n ∈ NN m k n := by
  induction n with
  | zero => exact nn_one
  | succ n ih => rw [pow_succ]; exact nn_mul ih hY

theorem compl {l : ℕ} (hl : l.Prime) [CharP k l] (Γ : Subgroup (GL (Fin m) k)) [Finite (BorelUpperTriangularSubgroup Γ)]
    (hm : 0 < m) : ∃ H : Subgroup (BorelUpperTriangularSubgroup Γ), Subgroup.IsComplement' (dd Γ).ker H ∧
      ¬ l ∣ Nat.card H := by
  have := Fact.mk hl
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have p : IsPGroup l (dd Γ).ker := fun x => ⟨m, by
    refine Subtype.ext (Subtype.ext (Units.ext ?_))
    have := add_pow_char_pow_of_commute l m (Commute.one_right (x.val.val.val - 1))
    rw [pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le (nn_top (nn_pow (sub_one_mem_of_mem_ker x) m))] at this
    simpa using this⟩
  have nd : ¬ l ∣ (dd Γ).ker.index := fun hd => by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := BorelUpperTriangularSubgroup Γ ⧸ (dd Γ).ker) l hd
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 := pow_orderOf_eq_one (g : BorelUpperTriangularSubgroup Γ ⧸ (dd Γ).ker)
    rw [hx, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow] at h1
    have : g ∈ (dd Γ).ker := funext fun i => frobenius_inj k l (by
      simpa [frobenius_def] using congrFun h1 i)
    rw [(QuotientGroup.eq_one_iff g).2 this, orderOf_one] at hx
    exact hl.one_lt.ne hx
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 p
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime (N := (dd Γ).ker)
    (hn ▸ Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hl).2 nd))
  exact ⟨H, hH, by rwa [← hH.symm.index_eq_card]⟩

theorem torus [IsAlgClosed k] {l : ℕ} (hl : l.Prime) [CharP k l] {Γ : Subgroup (GL (Fin m) k)}
    {q E : ℝ} (h : Big Γ q E) (hm : 0 < m) {u : GL (Fin m) k} (hu : u ∈ Γ) (ru : IsRegularStrictUpper (u.val - 1)) :
    ∃ (H : Subgroup (BorelUpperTriangularSubgroup Γ)) (C : Submodule k (Mat m k)), q ^ (m - 1) ≤ MatrixCountingConstant m * E * Nat.card H ∧
      (∀ g ∈ H, g.val.val ∈ C) ∧ ∀ c ∈ C, (∀ i, c i i = 0) → c = 0 := by
  have := h.fin
  have : Finite (BorelUpperTriangularSubgroup Γ) := (Set.toFinite (Γ : Set (GL (Fin m) k))).subset fun _ a => a.1
  obtain ⟨H, hH, nd⟩ := compl hl Γ hm
  have inj : ∀ a ∈ H, ∀ b ∈ H, dd Γ a = dd Γ b → a = b := fun a ha b hb e => by
    have := Subgroup.disjoint_def.1 hH.disjoint (x := a⁻¹ * b) (by
      rw [MonoidHom.mem_ker, map_mul, ← e, ← map_mul, inv_mul_cancel, map_one])
      (H.mul_mem (H.inv_mem ha) hb)
    exact inv_mul_eq_one.1 this
  obtain ⟨g, hg⟩ := Uni.simul_diag (n := Nat.card H) (by rwa [Ne, CharP.cast_eq_zero_iff k l])
    {y : Mat m k | ∃ a ∈ H, a.val.val = y} (by
      rintro _ ⟨a, ha, rfl⟩
      have := pow_card_eq_one' (x := (⟨a, ha⟩ : H))
      exact congrArg (fun z : H => z.val.val.val) this) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg (fun z : BorelUpperTriangularSubgroup Γ => z.val.val) (inj _ (H.mul_mem ha hb) _ (H.mul_mem hb ha)
        (by rw [map_mul, map_mul, mul_comm])))
  refine ⟨H, LinearMap.range (Uni.dg g).toLinearMap ⊓ NN m k 0, ?_,
    fun a ha => ⟨(hg _ ⟨a, ha, rfl⟩).imp fun _ e => e.symm, a.2.2⟩, ?_⟩
  · have := borel_card_lower_bound hl h hm hu ru
    rw [← hH.card_mul_card, Nat.cast_mul] at this
    have p : (0 : ℝ) < Nat.card (dd Γ).ker := by exact_mod_cast Nat.card_pos
    exact le_of_mul_le_mul_right (by linarith) p
  · rintro _ ⟨⟨e, rfl⟩, h0⟩ h1
    have h2 := nn_top (nn_pow (nn_succ h0 fun i j e => by
      obtain rfl : j = i := Fin.ext e
      exact h1 _) m)
    change Uni.dg g e ^ m = 0 at h2
    rw [← map_pow, ← map_zero (Uni.dg g)] at h2
    rw [(pow_eq_zero_iff hm.ne').1 (Uni.dg_injective g h2), map_zero]

end LarsenPinkRootElements.LongRootSubgroupExists
end
section

open scoped MatrixGroups Matrix
open Module LarsenPink

namespace LarsenPinkRootElements.LongRootSubgroupExists
variable {m : ℕ} {k : Type} [Field k]

theorem fieldV (V : AddSubgroup k) [Finite V] {S : Set k} (hS : ∀ s ∈ S, ∀ v ∈ V, s * v ∈ V)
    {a₀ : k} (h0 : a₀ ≠ 0) (ha : a₀ ∈ V) (lt : Nat.card V < S.ncard * S.ncard) :
    ∃ F : Subfield k, Finite F ∧ S.ncard ≤ Nat.card F ∧ ∀ a, a * a₀ ∈ V ↔ a ∈ F := by
  let F : Subfield k :=
    { carrier := {c | ∀ v ∈ V, c * v ∈ V}
      mul_mem' := fun ha hb v hv => by rw [mul_assoc]; exact ha _ (hb v hv)
      one_mem' := fun v hv => by rwa [one_mul]
      add_mem' := fun ha hb v hv => by rw [add_mul]; exact V.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => by rw [zero_mul]; exact V.zero_mem
      neg_mem' := fun ha v hv => by rw [neg_mul]; exact V.neg_mem (ha v hv)
      inv_mem' := fun c hc v hv => by
        rcases eq_or_ne c 0 with rfl | c0
        · simp
        obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective (f := fun w : V => (⟨c * w, hc _ w.2⟩ : V))).1
          (fun a b e => Subtype.ext (mul_left_cancel₀ c0 (congrArg Subtype.val e))) ⟨v, hv⟩
        have : c * w = v := congrArg Subtype.val hw
        rw [← this, inv_mul_cancel_left₀ c0]; exact w.2 }
  have fin : Finite F := Finite.of_injective (fun c : F => (⟨c * a₀, c.2 _ ha⟩ : V))
    fun a b e => Subtype.ext (mul_right_cancel₀ h0 (congrArg Subtype.val e))
  have le : S.ncard ≤ Nat.card F := Set.ncard_le_ncard (s := S) (t := (F : Set k)) (fun s h => hS s h) (Set.toFinite _)
  refine ⟨F, fin, le, fun a => ⟨fun h => by_contra fun n => ?_, fun h => h _ ha⟩⟩
  have := Nat.card_le_card_of_injective (fun c : F × F =>
    (⟨c.1 * a₀ + c.2 * (a * a₀), V.add_mem (c.1.2 _ ha) (c.2.2 _ h)⟩ : V)) fun x y e => by
      have e1 : (x.1 * a₀ + x.2 * (a * a₀) : k) = y.1 * a₀ + y.2 * (a * a₀) := congrArg Subtype.val e
      have e2 : (x.1 - y.1 : k) = (y.2 - x.2) * a := mul_right_cancel₀ h0 (by linear_combination e1)
      by_cases h2 : (y.2 - x.2 : k) = 0
      · rw [h2, zero_mul] at e2
        exact Prod.ext (Subtype.ext (sub_eq_zero.1 e2)) (Subtype.ext (sub_eq_zero.1 h2).symm)
      · exact absurd (by
          rw [show a = (x.1 - y.1 : k) / (y.2 - x.2) by rw [e2]; field_simp]
          exact F.div_mem (F.sub_mem x.1.2 y.1.2) (F.sub_mem y.2.2 x.2.2)) n
  rw [Nat.card_prod] at this
  exact absurd (lt.trans_le (Nat.mul_le_mul le le)) this.not_gt

theorem step {Γ : Subgroup (GL (Fin m) k)} {j : ℕ} {y w : GL (Fin m) k} (hy : y ∈ Γ) (hw : w ∈ Γ)
    (hj : 1 ≤ j) (ny : y.val - 1 ∈ NN m k j) (nw : w.val - 1 ∈ NN m k 1) {z o t s : Fin m}
    (ho : o.val = z.val + 1) (ht : t.val = z.val + j) (hs : s.val = t.val + 1)
    (ne : (y.val - 1) z t * (w.val - 1) t s ≠ (w.val - 1) z o * (y.val - 1) o s) :
    ∃ c ∈ Γ, c.val - 1 ∈ NN m k (j + 1) ∧ (c.val - 1) z s ≠ 0 := by
  have b : (w * y).val ∈ NN m k 0 := nn_mul (unip' nw).1 (unip' (nn_mono hj ny)).1
  have b' := nn_inv b
  have e : (y * w * (w * y)⁻¹).val - 1 =
      ((y.val - 1) * (w.val - 1) - (w.val - 1) * (y.val - 1)) * (w * y)⁻¹.val := by
    rw [← Units.mul_inv (w * y), Units.val_mul (y * w), ← sub_mul, Units.mul_inv]
    congr 1; simp only [Units.val_mul]; noncomm_ring
  have n : (y.val - 1) * (w.val - 1) - (w.val - 1) * (y.val - 1) ∈ NN m k (j + 1) :=
    sub_mem (nn_mul ny nw) (add_comm 1 j ▸ nn_mul nw ny)
  refine ⟨_, Γ.mul_mem (Γ.mul_mem hy hw) (Γ.inv_mem (Γ.mul_mem hw hy)), ?_⟩
  rw [e]
  refine ⟨nn_mul (a := j + 1) n b', ?_⟩
  rw [nn_ent n b' (t := s) (by omega) rfl, Matrix.sub_apply, nn_ent ny nw ht hs,
    nn_ent nw ny ho (by omega)]
  exact mul_ne_zero (sub_ne_zero.2 ne) (diag_ne b' s)

theorem root {Γ : Subgroup (GL (Fin m) k)} {u : GL (Fin m) k} (hu : u ∈ Γ) (ru : IsRegularStrictUpper (u.val - 1))
    (sep : ∀ z o t s : Fin m, z.val = 0 → o.val = 1 → 1 ≤ t.val → s.val = t.val + 1 →
      ∃ h : BorelUpperTriangularSubgroup Γ, h.val.val z z * h.val.val s s ≠ h.val.val o o * h.val.val t t)
    (z : Fin m) (hz : z.val = 0) (j : ℕ) : ∀ s : Fin m, s.val = j + 1 →
      ∃ c ∈ Γ, c.val - 1 ∈ NN m k (j + 1) ∧ (c.val - 1) z s ≠ 0 := by
  induction j with
  | zero => exact fun s hs => ⟨u, hu, ru.1, ru.2 _ _ (by omega)⟩
  | succ j ih =>
    intro s hs
    let t : Fin m := ⟨j + 1, by omega⟩
    let o : Fin m := ⟨1, by omega⟩
    have ho : o.val = z.val + 1 := by simp [o, hz]
    have ht : t.val = z.val + (j + 1) := by simp [t, hz]
    have hs' : s.val = t.val + 1 := hs
    obtain ⟨y, hy, ny, y0⟩ := ih t rfl
    by_cases e1 : (y.val - 1) z t * (u.val - 1) t s = (u.val - 1) z o * (y.val - 1) o s
    swap
    · exact step hy hu (by omega) ny ru.1 ho ht hs' e1
    obtain ⟨h, hh⟩ := sep z o t s hz rfl (by omega) hs'
    obtain ⟨c1, c2⟩ := nn_conj h.2.2 ru.1
    have e : (h.val * u * h.val⁻¹).val - 1 = cj h.val (u.val - 1) := by rw [map_sub, map_one]; rfl
    refine step hy (Γ.mul_mem (Γ.mul_mem h.2.1 hu) (Γ.inv_mem h.2.1)) (by omega) ny (e ▸ c1)
      ho ht hs' fun e2 => hh ?_
    rw [e, c2 _ _ hs', c2 _ _ ho, mul_assoc, ← e1] at e2
    have n1 := diag_ne h.2.2 s
    have n2 := diag_ne h.2.2 o
    have n3 := ru.2 _ _ hs'
    field_simp at e2
    linear_combination -e2

theorem le_cnt {Γ : Subgroup (GL (Fin m) k)} [Finite Γ] {T : Set (BorelUpperTriangularSubgroup Γ)} {S : Set (Mat m k)}
    (h : ∀ g ∈ T, g.val.val ∈ S) : (T.ncard : ℝ) ≤ cnt Γ S := by
  unfold cnt
  exact Nat.cast_le.2 <| Set.ncard_le_ncard_of_injOn Subtype.val (fun g hg => ⟨g.2.1, h g hg⟩)
    Subtype.val_injective.injOn ((Set.toFinite (Γ : Set (GL (Fin m) k))).subset fun _ a => a.1)

theorem finrank_le_of_diag_injective {C : Submodule k (Mat m k)} (h : ∀ c ∈ C, (∀ i, c i i = 0) → c = 0) :
    finrank k C ≤ m ∧ (m ≤ finrank k C → ∀ d : Fin m → k, ∃ c ∈ C, ∀ i, c i i = d i) := by
  let f : C →ₗ[k] (Fin m → k) := (Matrix.diagLinearMap (Fin m) k k).comp C.subtype
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun c hc =>
    Subtype.ext (h _ c.2 fun i => congrFun hc i)
  have le : finrank k C ≤ m := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨le, fun ge d => ?_⟩
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa using le_antisymm le ge)).1 inj d
  exact ⟨c, c.2, fun i => congrFun hc i⟩

theorem small {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ} (h : Big Γ q E) {C : Submodule k (Mat m k)}
    (hC : finrank k C ≤ m) {n : ℕ} {f : Mat m k → k} (hf : Form.IsHomogeneousMatrixForm n f) (hn : n ≤ 4 * m ^ 2)
    (ne : ∃ c ∈ C, f c ≠ 0) {T : Set (BorelUpperTriangularSubgroup Γ)} (hT : ∀ g ∈ T, g.val.val ∈ C ∧ f g.val.val = 0) :
    T.ncard * q ^ 2 ≤ E * q ^ m := by
  have := h.fin
  obtain ⟨R, h1, h2⟩ := hf
  have := h.hyp C R n hn h1 (by simpa only [h2] using ne)
  have h3 := le_cnt (T := T) (S := {c | c ∈ C ∧ ev c R = 0}) fun g hg => ⟨(hT g hg).1, (h2 _).trans (hT g hg).2⟩
  have := h.q1
  have := h.E2
  calc _ ≤ cnt Γ _ * q ^ 2 := by gcongr
    _ ≤ E * q ^ finrank k C := by assumption
    _ ≤ _ := by gcongr

end LarsenPinkRootElements.LongRootSubgroupExists
end
section

open scoped MatrixGroups Matrix
open Module LarsenPink

namespace LarsenPinkRootElements.LongRootSubgroupExists
variable {m : ℕ} {k : Type} [Field k]

theorem nn_last {z s : Fin m} (hz : z.val = 0) (hs : s.val = m - 1) {Y : Mat m k}
    (h : Y ∈ NN m k (m - 1)) : Y = Y z s • Matrix.single z s 1 := by
  ext i j
  by_cases e : z = i ∧ s = j
  · obtain ⟨rfl, rfl⟩ := e; simp
  · rw [Matrix.smul_apply, Matrix.single_apply_of_ne (h := e), smul_zero]
    refine h i j (by_contra fun n => e ⟨Fin.ext ?_, Fin.ext ?_⟩) <;> omega

def RootSubgroup (Γ : Subgroup (GL (Fin m) k)) {e : Mat m k} (he : e * e = 0) : AddSubgroup k where
  carrier := {a | 1 + a • e ∈ mats Γ}
  zero_mem' := ⟨1, Γ.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨g, hg, e1⟩ ⟨h, hh, e2⟩
    refine ⟨g * h, Γ.mul_mem hg hh, ?_⟩
    rw [Units.val_mul, e1, e2]
    simp [mul_add, add_mul, he, add_smul, add_assoc]
  neg_mem' := by
    rintro a ⟨g, hg, e1⟩
    refine ⟨g⁻¹, Γ.inv_mem hg, Units.inv_eq_of_mul_eq_one_right ?_⟩
    rw [e1]
    simp [mul_add, add_mul, he]

theorem core [IsAlgClosed k] {l : ℕ} (hl : l.Prime) [CharP k l] {Γ : Subgroup (GL (Fin m) k)}
    {q E : ℝ} (h : Big Γ q E) (hm : 3 ≤ m) {u : GL (Fin m) k} (hu : u ∈ Γ) (ru : IsRegularStrictUpper (u.val - 1))
    {B : ℝ} (hB : MatrixCountingConstant m * E * E ≤ B) (B1 : 1 ≤ B) (lt : B * B * E < q) :
    ∃ ω F, RootSubgroupEqSubfield Γ ω F ∧ q ≤ B * Nat.card F := by
  have := h.fin
  have fΓ : (Γ : Set (GL (Fin m) k)).Finite := Set.toFinite _
  have : Finite (BorelUpperTriangularSubgroup Γ) := fΓ.subset fun _ a => a.1
  obtain ⟨H, C, h1, h2, h3⟩ := torus hl h (by omega) hu ru
  have q1 := h.q1
  have E2 := h.E2
  have q0 : 0 < q := by linarith
  have Bq : B < q := by nlinarith
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  replace h1 : q ^ n ≤ MatrixCountingConstant (n + 1) * E * (H : Set (BorelUpperTriangularSubgroup Γ)).ncard := h1
  have key : ∀ x y : ℝ, 0 ≤ y → (H : Set (BorelUpperTriangularSubgroup Γ)).ncard ≤ x * y → x * q ≤ E * q ^ n → q ≤ B * y := by
    intro x y y0 a b
    refine le_of_mul_le_mul_right ?_ (pow_pos q0 n)
    calc q * q ^ n ≤ q * (MatrixCountingConstant (n + 1) * E * (x * y)) := by gcongr; exact h1.trans (by gcongr)
      _ = MatrixCountingConstant (n + 1) * E * y * (x * q) := by ring
      _ ≤ MatrixCountingConstant (n + 1) * E * y * (E * q ^ n) := by gcongr
      _ = MatrixCountingConstant (n + 1) * E * E * y * q ^ n := by ring
      _ ≤ _ := by gcongr
  obtain ⟨c1, c2⟩ := finrank_le_of_diag_injective h3
  replace c2 := c2 (by
    by_contra hn
    have := key (cnt Γ C) 1 zero_le_one (by rw [mul_one]; exact le_cnt h2)
      ((h.sub C).trans (by gcongr; omega))
    linarith)
  have sm : ∀ {d : ℕ} {f : Mat (n + 1) k → k}, Form.IsHomogeneousMatrixForm d f → d ≤ 2 → (∃ c ∈ C, f c ≠ 0) →
      ({g ∈ (H : Set (BorelUpperTriangularSubgroup Γ)) | f g.val.val = 0}.ncard : ℝ) * q ≤ E * q ^ n := fun hf hd ne => by
    have := small h c1 hf (by nlinarith) ne (T := {g ∈ (H : Set (BorelUpperTriangularSubgroup Γ)) | _})
      fun g hg => ⟨h2 g hg.1, hg.2⟩
    refine le_of_mul_le_mul_right ?_ q0
    rwa [mul_assoc, mul_assoc, ← sq, ← pow_succ]
  let z : Fin (n + 1) := 0
  let s : Fin (n + 1) := Fin.last n
  have zs : z ≠ s := fun e => by have := congrArg Fin.val e; simp [z, s] at this; omega
  obtain ⟨y, hy, ny, y0⟩ := root hu ru (fun z o t s hz ho ht hs => by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc, hd⟩ := c2 fun i => if i = z ∨ i = s then 1 else 0
    have := sm (((Form.IsHomogeneousMatrixForm.entry z z).mul (Form.IsHomogeneousMatrixForm.entry s s)).sub
      ((Form.IsHomogeneousMatrixForm.entry o o).mul (Form.IsHomogeneousMatrixForm.entry t t))) le_rfl ⟨c, hc, by
        have : ¬ (o = z ∨ o = s) := by rintro (rfl | rfl) <;> omega
        simp [hd, this]⟩
    have := key _ 1 zero_le_one (by simp [hn]) this
    linarith) z rfl (n - 1) s (by simp [s]; omega)
  rw [show n - 1 + 1 = n + 1 - 1 by omega] at ny
  let e : Mat (n + 1) k := Matrix.single z s 1
  have he : e * e = 0 := Matrix.single_mul_single_of_ne _ _ _ _ zs.symm _
  have ne : e ∈ NN (n + 1) k (n + 1 - 1) := fun i j hh =>
    Matrix.single_apply_of_ne (h := by rintro ⟨rfl, rfl⟩; simp [z, s] at hh) ..
  let T := {g : GL (Fin (n + 1)) k | g ∈ Γ ∧ g.val ∈ (Submodule.span k {1, e} : Set (Mat (n + 1) k))}
  have fT : T.Finite := fΓ.subset fun _ a => a.1
  have sV : (RootSubgroup Γ he : Set k) ⊆ (fun g => g.val z s) '' T := by
    rintro a ⟨g, hg, e1⟩
    refine ⟨g, ⟨hg, ?_⟩, by simp [e1, e, Matrix.one_apply_ne zs]⟩
    rw [e1]
    exact add_mem (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _
      (Submodule.subset_span (by simp)))
  have : Finite (RootSubgroup Γ he) := (fT.image _).subset sV
  have cV : (Nat.card (RootSubgroup Γ he) : ℝ) ≤ E * q := by
    have a1 : (Nat.card (RootSubgroup Γ he) : ℝ) ≤ cnt Γ (Submodule.span k {1, e} : Submodule k _) :=
      Nat.cast_le.2 ((Set.ncard_le_ncard sV (fT.image _)).trans (Set.ncard_image_le fT))
    have a2 : finrank k (Submodule.span k ({1, e} : Set (Mat (n + 1) k))) ≤ 2 := by
      classical
      exact (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
    refine le_of_mul_le_mul_right ?_ q0
    calc _ ≤ cnt Γ _ * q := by gcongr
      _ ≤ E * q ^ _ := h.sub _
      _ ≤ E * q ^ 2 := by gcongr
      _ = _ := by ring
  let f : BorelUpperTriangularSubgroup Γ → k := fun g => g.val.val z z / g.val.val s s
  have fb := fib_le (s := (H : Set (BorelUpperTriangularSubgroup Γ))) (t := f '' H)
    (U := {g ∈ (H : Set (BorelUpperTriangularSubgroup Γ)) | g.val.val z z - g.val.val s s = 0})
    ((Set.toFinite _).image _) (Set.toFinite _) f (fun a b => a⁻¹ * b) (fun a ha => ⟨a, ha, rfl⟩)
    (fun a ha b hb e => ⟨H.mul_mem (H.inv_mem ha) hb, by
      have d : ∀ i, (a⁻¹ * b).val.val i i = b.val.val i i / a.val.val i i := fun i => by
        rw [eq_div_iff (diag_ne a.2.2 i), mul_comm, ← nn_diag a.2.2 (a⁻¹ * b).2.2]
        simp
      have n1 := diag_ne a.2.2 z
      have n2 := diag_ne a.2.2 s
      have n3 := diag_ne b.2.2 s
      simp only [f] at e
      rw [d, d]
      field_simp at e ⊢
      linear_combination -e⟩) fun a _ b _ c _ _ _ e => mul_left_cancel e
  obtain ⟨c, hc, hd⟩ := c2 fun i => if i = z then 1 else 0
  have qS := key _ (f '' H).ncard (Nat.cast_nonneg _) (by exact_mod_cast fb)
    (sm ((Form.IsHomogeneousMatrixForm.entry z z).sub (Form.IsHomogeneousMatrixForm.entry s s)) (by omega) ⟨c, hc, by simp [hd, zs.symm]⟩)
  obtain ⟨F, f1, f2, f3⟩ := fieldV (RootSubgroup Γ he) (S := f '' H) (by
      rintro _ ⟨g, -, rfl⟩ v ⟨w, hw, e1⟩
      refine ⟨g.val * w * g.val⁻¹, Γ.mul_mem (Γ.mul_mem g.2.1 hw) (Γ.inv_mem g.2.1), ?_⟩
      obtain ⟨a1, a2⟩ := nn_conj g.2.2 ne
      rw [← conjMatrix_unit, e1, map_add, map_one, map_smul, nn_last (z := z) (s := s) rfl rfl a1,
        a2 z s (by simp [z, s]), smul_smul]
      simp [e, f, mul_comm]) y0
    ⟨y, hy, by rw [← nn_last (z := z) (s := s) rfl rfl ny]; simp⟩ (by
      by_contra hn
      have a1 : ((f '' H).ncard * (f '' H).ncard : ℝ) ≤ E * q :=
        le_trans (by exact_mod_cast not_lt.1 hn) cV
      have : q * q ≤ B * B * E * q :=
        calc _ ≤ B * (f '' H).ncard * (B * (f '' H).ncard) := by gcongr
          _ = B * B * ((f '' H).ncard * (f '' H).ncard) := by ring
          _ ≤ B * B * (E * q) := by gcongr
          _ = _ := by ring
      nlinarith)
  refine ⟨(y.val - 1) z s • e, F, ⟨⟨fun e0 => y0 ?_, (y.val - 1) z s • Pi.single z 1, Pi.single s 1,
    by simp [zs.symm], ?_⟩, f1, fun a => by rw [smul_smul]; exact f3 a⟩,
    qS.trans (by gcongr)⟩
  · simpa [e] using congrFun (congrFun e0 z) s
  · rw [Matrix.smul_vecMulVec, ← Matrix.single_eq_single_vecMulVec_single]

end LarsenPinkRootElements.LongRootSubgroupExists

namespace LarsenPinkRootElements
open LongRootSubgroupExists

theorem longRootSubgroupExists_holds : LarsenPinkRootElements.LongRootSubgroupExists := by
  intro m hm
  refine ⟨2 * (MatrixCountingConstant m + 2) + 2, fun l k _ _ _ Γ q E hl h hc ⟨u, hu, r1, r2⟩ => ?_⟩
  obtain ⟨X, hX⟩ := jordan r1 r2
  have E2 := h.E2
  have hK : (MatrixCountingConstant m : ℝ) ≤ E ^ MatrixCountingConstant m :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two E2 _)
  have e1 : cj X⁻¹ u.val - 1 = JordanBlock₃ m k := by
    rw [← map_one (cj X⁻¹), ← map_sub, hX]; simp [conjMatrix_apply₂, mul_assoc]
  obtain ⟨ω, F, a, b⟩ := core hl (h.conj X⁻¹) hm (u := MulAut.conj X⁻¹ u) ⟨u, hu, rfl⟩
    (by change IsRegularStrictUpper (cj X⁻¹ u.val - 1); rw [e1]; exact rg_JJ_holds) (B := E ^ (MatrixCountingConstant m + 2))
    (by rw [pow_add, sq, ← mul_assoc]; gcongr) (one_le_pow₀ (by linarith)) (by
      refine lt_of_lt_of_le ?_ hc
      rw [← pow_add, ← pow_succ]
      exact pow_lt_pow_right₀ (by linarith) (by omega))
  have := a.conj X
  rw [Subgroup.map_map, show (MulAut.conj X).toMonoidHom.comp (MulAut.conj X⁻¹).toMonoidHom =
    MonoidHom.id _ by ext1; simp [mul_assoc], Subgroup.map_id] at this
  refine ⟨_, F, this, b.trans ?_⟩
  gcongr
  · linarith
  · omega

end LarsenPinkRootElements
end
section

namespace LarsenPinkRootElements
theorem groupMain_of' (hN : NormalSL) (hB : GeometryOverInfiniteFields → LarsenPinkInequality → Dims → BigEx) (hT : LongRootSubgroupExists) (hA : ContainsAllTransvections)
    (hS : GeneratedByTransvections → Simp) {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2) : ∃ J, LarsenPink.GroupMain m J :=
  groupMain_of (hB geoT (lpIneq geoT (esc geoT hN)) dims) uni hT r1 form hA transvectionGeneration_holds (hS transvectionGeneration_holds) hm h2
end LarsenPinkRootElements
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPinkRootElements

theorem groupMain {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2) : ∃ J, LarsenPink.GroupMain m J :=
  groupMain_of' normalSL bigEx longRootSubgroupExists_holds containsAllTransvections_holds simp hm h2

noncomputable def J (m : ℕ) : ℕ :=
  open Classical in if hm : m.Prime ∧ m ≠ 2 then (groupMain hm.1 hm.2).choose else 0

theorem prop92_loc {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2) (W : World m) (C : W.GaloisRepCompatibility)
    (he : World.Stable W.eta) (h1 : LarsenPink.TameRatio m W.cris W.eta) (hp : LarsenPink.PotCrystallineBecomesCrystalline W) :
    TensorProductLifting.ResidualImageStructure W (J m) := by
  rw [J, dif_pos ⟨hm, h2⟩]
  exact LarsenPink.prop92_of (groupMain hm h2).choose_spec (LarsenPink.galPart LarsenPink.tameStruct) hm h2 W C he h1 hp

theorem prop92 (hE : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.EmertonGeeBreuilKisinModules p) {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2)
    (W : World m) (C : W.GaloisRepCompatibility) (he : World.Stable W.eta) (e1 : W.cris = PadicHodge.cris m)
    (e2 : W.eta = PadicHodge.eta m) (e3 : W.pct = PadicHodge.pct m) : TensorProductLifting.ResidualImageStructure W (J m) :=
  prop92_loc hm h2 W C he (by rw [e1, e2]; exact LarsenPink.tameRatio hE m) (LarsenPink.potCrystallineOfPeriodRings_holds m W e1 e3)

end LarsenPinkRootElements
end
