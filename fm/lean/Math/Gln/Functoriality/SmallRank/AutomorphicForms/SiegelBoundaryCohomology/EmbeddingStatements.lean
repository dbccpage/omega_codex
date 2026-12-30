import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def upperBlockNilpotent {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 4) (Fin 4) A :=
  Matrix.of ![![0, 0, B 0 0, B 0 1], ![0, 0, B 1 0, B 1 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
theorem upperBlockNilpotent_mul_self {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : upperBlockNilpotent B * upperBlockNilpotent B = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperBlockNilpotent, Matrix.mul_apply, Fin.sum_univ_four]
def blockUnipotent {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : GL (Fin 4) A :=
  ⟨1 + upperBlockNilpotent B, 1 - upperBlockNilpotent B, by simp [mul_sub, add_mul, upperBlockNilpotent_mul_self], by simp [sub_mul, mul_add, upperBlockNilpotent_mul_self]⟩
def ResMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (l m : ℕ), l.Prime → DegOne l w →
  (∀ x : Fv w, Valued.v x ≤ 1 → ∃ n : ℤ, CongruentIntModPow w m x n) ∧ ∀ n : ℤ, CongruentIntModPow w m 0 n → (l : ℤ) ^ m ∣ n
def BocksteinDataExists : Prop := ∀ (n : ℕ) (S₀ Λ Pa : Type) [CommRing S₀] [CommRing Λ] [Algebra (GeometricSumRing S₀ n) Λ] [Group Pa]
  (L : Level (GeometricSumRing S₀ n) Pa) (lam : L.K →* Multiplicative (ZMod n)) (χ₀ : L.K →* S₀ˣ) (ell : Pa → ZMod n),
  3 ≤ n → Odd n → algebraMap (GeometricSumRing S₀ n) Λ (AdjoinRoot.root _) = 1 →
  (∀ x : Λ, ∃ s : S₀, algebraMap (GeometricSumRing S₀ n) Λ (AdjoinRoot.of _ s) = x) →
  (∀ k, (L.χ k : GeometricSumRing S₀ n) = AdjoinRoot.of _ (χ₀ k : S₀) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam k)).val) →
  (∀ g (k : L.K), ell (g * k) = ell g + Multiplicative.toAdd (lam k)) →
  ∃ Z : BocksteinRingData (Λ := Λ) L n, Z.ell = ell
def LatticeBasisLift : Prop := ∀ (Λ G V : Type) [CommRing Λ] [AddCommGroup G] [AddCommGroup V] [Module Λ V] (r N : ℕ)
  (κ : G →+ (Fin r → ZMod N)) (B₀ : Module.Basis (Fin r) Λ V), 1 < N → (N : Λ) = 0 → AddGroup.FG G →
  (∀ (n : ℕ) (g : G), 0 < n → n • g = 0 → g = 0) → Function.Surjective κ → (∀ g, κ g = 0 ↔ ∃ h, g = N • h) →
  ∃ (e : (Fin r → ℤ) ≃+ G) (B : Module.Basis (Fin r) Λ V),
    ∀ i, B i = ∑ j, ((κ (e (Pi.single i 1)) j).val : Λ) • B₀ j
def AdditiveStrongApproximation₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : Finset (Pl F)) (t : ∀ w : Pl F, Fv w) (n : ℕ),
  ∃ a : F, (∀ w ∈ X, Valued.v ((a : Fv w) - t w) ≤ WithZero.exp (-(n : ℤ))) ∧ ∀ w ∉ X, Valued.v (a : Fv w) ≤ 1
def FracFG : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : Pl F → ℤ), Set.Finite {v | N v ≠ 0} →
  ∃ s : Finset F, ∀ x : F, (∀ v, Valued.v (x : Fv v) ≤ WithZero.exp (N v)) → x ∈ AddSubgroup.closure (s : Set F)
def ParabolicLocalCoordinates : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (l m : ℕ) (J : Subgroup (TameTaylorWilesSystems.Gv w 4))
  (lam : J →* Multiplicative (ZMod (l ^ m))), l.Prime → 5 ≤ l → 0 < m → DegOne l w → FintzenShinPair w l m J lam →
  ∃ c : Fin 4 → TameTaylorWilesSystems.Gv w 4 → ZMod (l ^ m),
    (∀ k (hk : k ∈ J), lowerLeftBlock k.val = 0 → c 0 k = Multiplicative.toAdd (lam ⟨k, hk⟩)) ∧
    (∀ j k k', k ∈ J → k' ∈ J → lowerLeftBlock k.val = 0 → lowerLeftBlock k'.val = 0 → c j (k * k') = c j k + c j k') ∧
    (∀ t : Fin 4 → ZMod (l ^ m), ∃ B, blockUnipotent B ∈ J ∧ ∀ j, c j (blockUnipotent B) = t j) ∧
    (∀ B, blockUnipotent B ∈ J → ((∀ j, c j (blockUnipotent B) = 0) ↔ blockUnipotent (((l : Fv w) ^ m)⁻¹ • B) ∈ J)) ∧
    ∀ B, (∀ i j, Valued.v (B i j) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) → blockUnipotent B ∈ J ∧ ∀ j, c j (blockUnipotent B) = 0
def BlocksU : Prop := ∀ (Λ R : Type) [CommRing Λ] [Group R] (k b c : ℕ) (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ))
  (Js : Finset (Fin (k + 1))), IsUnit (6 : Λ) → b ≤ 3 → 0 ∉ Js → (∀ r, A r 0 = 1 ∧ D r 0 = 1) → c = 4 * Js.card + b →
  ∃ (B : Blocks Λ (Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ) R (c + 1)) (B' : Blocks Λ _ R c),
    (∀ r v i, B.ρ r v i = (A r i).val * v i * (D r i)⁻¹.val) ∧ B'.ρ = B.ρ ∧ B'.ξ = B.ξ ∧
    (∀ r, (B.ξ r : Λ) = ∏ i ∈ Js, ((A r i).val.det * (D r i)⁻¹.val.det) ^ 2) ∧
    ∀ v, B.φ v = -(v 0 0 0 0) * B'.φ (Fin.tail v)
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
variable {Λ V Pa Q : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group Pa] [Group Q]
def levelImageSetoid (K : Subgroup Pa) (πl : Pa →* Q) : Setoid Pa where
  r g h := ∃ k ∈ K, πl g = πl (h * k)
  iseqv := ⟨fun g => ⟨1, K.one_mem, by simp⟩,
    fun {g h} ⟨k, hk, e⟩ => ⟨k⁻¹, K.inv_mem hk, by
      rw [map_mul, e, map_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩,
    fun {g h j} ⟨k, hk, e⟩ ⟨k', hk', e'⟩ => ⟨k' * k, K.mul_mem hk' hk, by
      rw [e, map_mul, e', ← map_mul, mul_assoc]⟩⟩
theorem beta_ex (K : Subgroup Pa) (πl : Pa →* Q) (g : Pa) :
    ∃ k ∈ K, πl g = πl ((Quotient.mk (levelImageSetoid K πl) g).out * k) :=
  Setoid.symm' _ (Quotient.mk_out (s := levelImageSetoid K πl) g)
def beta (K : Subgroup Pa) (πl : Pa →* Q) (g : Pa) : K := ⟨(beta_ex K πl g).choose, (beta_ex K πl g).choose_spec.1⟩
theorem beta_spec (K : Subgroup Pa) (πl : Pa →* Q) (g : Pa) :
    πl g = πl ((Quotient.mk (levelImageSetoid K πl) g).out * beta K πl g) := (beta_ex K πl g).choose_spec.2
theorem beta_mul (K : Subgroup Pa) (πl : Pa →* Q) (g : Pa) (k : K) :
    πl (beta K πl (g * k)) = πl (beta K πl g * k) := by
  have e : Quotient.mk (levelImageSetoid K πl) (g * k) = Quotient.mk (levelImageSetoid K πl) g :=
    Quotient.sound ⟨k, k.2, rfl⟩
  have h1 := beta_spec K πl (g * k)
  have h2 := beta_spec K πl g
  rw [e, map_mul] at h1
  rw [map_mul, h2, map_mul] at h1
  rw [mul_assoc] at h1
  rw [map_mul]
  exact (mul_left_cancel h1).symm
theorem beta_away (K : Subgroup Pa) (πl : Pa →* Q) (g h : Pa) (hh : πl h = 1) :
    πl (beta K πl (g * h)) = πl (beta K πl g) := by
  have e : Quotient.mk (levelImageSetoid K πl) (g * h) = Quotient.mk (levelImageSetoid K πl) g :=
    Quotient.sound ⟨1, K.one_mem, by simp [hh]⟩
  have h1 := beta_spec K πl (g * h)
  have h2 := beta_spec K πl g
  rw [e, map_mul, hh, mul_one, h2, map_mul, map_mul] at h1
  exact (mul_left_cancel h1).symm
variable (K : Subgroup Pa) (πl : Pa →* Q) (ρK : K →* Module.End Λ V) (x : Pa → V)
def cocycleAtBetaInverse (g : Pa) : V := x (beta K πl g : Pa)⁻¹
theorem yfun_mul_right_eq_add (hx : ∀ k k' : K, x (k * k') = x k + ρK k (x k'))
    (hd : ∀ k k' : K, πl k = πl k' → x k = x k') (g : Pa) (k : K) :
    cocycleAtBetaInverse K πl x (g * k) = x (k⁻¹ : K) + ρK k⁻¹ (cocycleAtBetaInverse K πl x g) := by
  unfold cocycleAtBetaInverse
  have := hd ((beta K πl (g * k))⁻¹) ((beta K πl g * k)⁻¹) (by simp [beta_mul])
  simp only [InvMemClass.coe_inv, Subgroup.coe_mul] at this
  rw [this, mul_inv_rev]
  have := hx k⁻¹ (beta K πl g)⁻¹
  simpa using this
theorem act_yfun_mul_sub_yfun_mul (hx : ∀ k k' : K, x (k * k') = x k + ρK k (x k'))
    (hd : ∀ k k' : K, πl k = πl k' → x k = x k') (g g' : Pa) (k : K) :
    ρK k (cocycleAtBetaInverse K πl x (g * k) - cocycleAtBetaInverse K πl x (g' * k)) = cocycleAtBetaInverse K πl x g - cocycleAtBetaInverse K πl x g' := by
  rw [yfun_mul_right_eq_add K πl ρK x hx hd, yfun_mul_right_eq_add K πl ρK x hx hd, add_sub_add_left_eq_sub, map_sub,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl
theorem yfun_mul_of_proj_eq_one (hd : ∀ k k' : K, πl k = πl k' → x k = x k') (g h : Pa) (hh : πl h = 1) :
    cocycleAtBetaInverse K πl x (g * h) = cocycleAtBetaInverse K πl x g := by
  unfold cocycleAtBetaInverse
  have := hd ((beta K πl (g * h))⁻¹) ((beta K πl g)⁻¹) (by simp [beta_away K πl g h hh])
  simpa using this
theorem yfun_mul_sub_of_act_inv_eq_one (hx : ∀ k k' : K, x (k * k') = x k + ρK k (x k'))
    (hd : ∀ k k' : K, πl k = πl k' → x k = x k') (g : Pa) (k : K) (hk : ρK k⁻¹ = 1) :
    cocycleAtBetaInverse K πl x (g * k) - cocycleAtBetaInverse K πl x g = x (k⁻¹ : K) := by
  rw [yfun_mul_right_eq_add K πl ρK x hx hd, hk]
  simp
variable {n : ℕ} (lamK : K →* Multiplicative (ZMod n))
def ellOfBeta (g : Pa) : ZMod n := Multiplicative.toAdd (lamK (beta K πl g))
theorem ellOfBeta_mul (hl : ∀ k k' : K, πl k = πl k' → lamK k = lamK k') (g : Pa) (k : K) :
    ellOfBeta K πl lamK (g * k) = ellOfBeta K πl lamK g + Multiplicative.toAdd (lamK k) := by
  unfold ellOfBeta
  rw [hl _ (beta K πl g * k) (by simp [beta_mul]), map_mul, toAdd_mul]
theorem lv_yfun_sub_eq_ellOfBeta_sub (hn : (n : Λ) = 0) [NeZero n] (lv : V →ₗ[Λ] Λ)
    (hlv : ∀ k : K, lv (x k) = -((Multiplicative.toAdd (lamK k)).val : Λ))
    (g g' : Pa) : lv (cocycleAtBetaInverse K πl x g - cocycleAtBetaInverse K πl x g') = ((ellOfBeta K πl lamK g - ellOfBeta K πl lamK g').val : Λ) := by
  have hc : ∀ z : ZMod n, ((z.val : ℕ) : Λ) = ZMod.cast z := fun z => by
    rw [ZMod.cast_eq_val]
  have hring : ∀ a b : ZMod n, ((a - b).val : Λ) = (a.val : Λ) - (b.val : Λ) := by
    intro a b
    have h1 : ((a - b).val : ℤ) ≡ (a.val : ℤ) - b.val [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    obtain ⟨t, ht⟩ := (Int.ModEq.dvd h1.symm)
    have : ((a - b).val : ℤ) = (a.val : ℤ) - b.val + n * t := by omega
    have h2 := congrArg (fun z : ℤ => (z : Λ)) this
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul, hn, zero_mul, add_zero] at h2
    exact h2
  unfold cocycleAtBetaInverse ellOfBeta
  rw [map_sub, hring]
  have e1 := hlv (beta K πl g)⁻¹
  have e2 := hlv (beta K πl g')⁻¹
  simp only [InvMemClass.coe_inv, map_inv, toAdd_inv] at e1 e2
  rw [e1, e2]
  have hneg : ∀ a : ZMod n, (((-a).val : ℕ) : Λ) = -((a.val : ℕ) : Λ) := by
    intro a
    have := hring 0 a
    simpa using this
  rw [hneg, hneg]; ring
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
variable {A Λ : Type} [CommRing A] [CommRing Λ]
theorem upperLeftBlock_mul_eq (g h : Matrix (Fin 4) (Fin 4) A) : ulB (g * h) = ulB g * ulB h + upperRightBlock₂ g * lowerLeftBlock h := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ulB, upperRightBlock₂, lowerLeftBlock, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
theorem lowerRightBlock_mul_eq (g h : Matrix (Fin 4) (Fin 4) A) : lowerRightBlock₂ (g * h) = lowerLeftBlock g * upperRightBlock₂ h + lowerRightBlock₂ g * lowerRightBlock₂ h := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lowerRightBlock₂, upperRightBlock₂, lowerLeftBlock, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
theorem upperRightBlock_mul₃ (g h : Matrix (Fin 4) (Fin 4) A) : upperRightBlock₂ (g * h) = ulB g * upperRightBlock₂ h + upperRightBlock₂ g * lowerRightBlock₂ h := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ulB, upperRightBlock₂, lowerRightBlock₂, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
theorem lowerLeftBlock_mul_eq (g h : Matrix (Fin 4) (Fin 4) A) : lowerLeftBlock (g * h) = lowerLeftBlock g * ulB h + lowerRightBlock₂ g * lowerLeftBlock h := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ulB, lowerLeftBlock, lowerRightBlock₂, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
theorem upperLeftBlock_one_eq_one : ulB (1 : Matrix (Fin 4) (Fin 4) A) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ulB]
theorem lowerRightBlock_one_eq_one : lowerRightBlock₂ (1 : Matrix (Fin 4) (Fin 4) A) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerRightBlock₂]
theorem upperRightBlock_one₂ : upperRightBlock₂ (1 : Matrix (Fin 4) (Fin 4) A) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperRightBlock₂]
theorem lowerLeftBlock_one_eq_zero : lowerLeftBlock (1 : Matrix (Fin 4) (Fin 4) A) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerLeftBlock]
variable (O : Subring A) (φ : O →+* Λ)
def rM (M : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) Λ :=
  Matrix.of fun i j => if h : M i j ∈ O then φ ⟨M i j, h⟩ else 0
def EntriesInSubring₂ {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : Prop := ∀ i j, M i j ∈ O
variable {O}
theorem EntriesInSubring₂.mul {n : ℕ} {M N : Matrix (Fin n) (Fin n) A} (hM : EntriesInSubring₂ O M) (hN : EntriesInSubring₂ O N) : EntriesInSubring₂ O (M * N) :=
  fun i j => by rw [Matrix.mul_apply]; exact O.sum_mem fun k _ => O.mul_mem (hM i k) (hN k j)
theorem EntriesInSubring₂.add {n : ℕ} {M N : Matrix (Fin n) (Fin n) A} (hM : EntriesInSubring₂ O M) (hN : EntriesInSubring₂ O N) : EntriesInSubring₂ O (M + N) :=
  fun i j => O.add_mem (hM i j) (hN i j)
theorem reduceMatrix_apply {M : Matrix (Fin 2) (Fin 2) A} (hM : EntriesInSubring₂ O M) (i j) : rM O φ M i j = φ ⟨M i j, hM i j⟩ := by
  simp [rM, hM i j]
theorem reduceMatrix_add {M N : Matrix (Fin 2) (Fin 2) A} (hM : EntriesInSubring₂ O M) (hN : EntriesInSubring₂ O N) :
    rM O φ (M + N) = rM O φ M + rM O φ N := by
  ext i j
  rw [reduceMatrix_apply φ (hM.add hN)]
  show _ = rM O φ M i j + rM O φ N i j
  rw [reduceMatrix_apply φ hM, reduceMatrix_apply φ hN, ← map_add]
  exact congrArg φ (Subtype.ext rfl)
theorem reduceMatrix_mul {M N : Matrix (Fin 2) (Fin 2) A} (hM : EntriesInSubring₂ O M) (hN : EntriesInSubring₂ O N) :
    rM O φ (M * N) = rM O φ M * rM O φ N := by
  ext i j
  rw [reduceMatrix_apply φ (hM.mul hN)]
  show _ = ∑ k, rM O φ M i k * rM O φ N k j
  simp only [reduceMatrix_apply φ hM, reduceMatrix_apply φ hN, ← map_mul, ← map_sum]
  exact congrArg φ (Subtype.ext (by simp [Matrix.mul_apply]))
theorem entriesInSubring_one : EntriesInSubring₂ O (1 : Matrix (Fin 2) (Fin 2) A) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact O.one_mem
  · exact O.zero_mem
theorem reduceMatrix_one : rM O φ (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  rw [reduceMatrix_apply φ entriesInSubring_one]
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply]
    exact map_one φ
  · simp only [Matrix.one_apply, h, if_false]
    exact map_zero φ
variable (O)
def Qb : Subgroup (GL (Fin 4) A) where
  carrier := {g | lowerLeftBlock g.val = 0 ∧ lowerLeftBlock (g⁻¹).val = 0 ∧ EntriesInSubring₂ O g.val ∧ EntriesInSubring₂ O (g⁻¹).val}
  one_mem' := by
    refine ⟨lowerLeftBlock_one_eq_zero, ?_, ?_, ?_⟩
    · simpa using lowerLeftBlock_one_eq_zero
    · intro i j; rw [Units.val_one, Matrix.one_apply]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem
    · intro i j; simp only [inv_one, Units.val_one, Matrix.one_apply]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ha.2.2.1.mul hb.2.2.1, ?_⟩
    · rw [Units.val_mul, lowerLeftBlock_mul_eq, ha.1, hb.1]; simp
    · rw [_root_.mul_inv_rev, Units.val_mul, lowerLeftBlock_mul_eq, ha.2.1, hb.2.1]; simp
    · rw [_root_.mul_inv_rev, Units.val_mul]; exact hb.2.2.2.mul ha.2.2.2
  inv_mem' {a} ha := ⟨ha.2.1, by simpa using ha.1, ha.2.2.2, by simpa using ha.2.2.1⟩
variable {O}
section
variable {g h : GL (Fin 4) A}
theorem upperLeftBlock_mul_of_mem_parabolic (hh : h ∈ Qb O) : ulB (g * h).val = ulB g.val * ulB h.val := by
  rw [Units.val_mul, upperLeftBlock_mul_eq, hh.1]; simp
theorem lowerRightBlock_mul_of_mem_parabolic (hg : g ∈ Qb O) : lowerRightBlock₂ (g * h).val = lowerRightBlock₂ g.val * lowerRightBlock₂ h.val := by
  rw [Units.val_mul, lowerRightBlock_mul_eq, hg.1]; simp
theorem intU (hg : g ∈ Qb O) : EntriesInSubring₂ O (ulB g.val) := fun i j => hg.2.2.1 _ _
theorem entriesInSubring_lowerRightBlock (hg : g ∈ Qb O) : EntriesInSubring₂ O (lowerRightBlock₂ g.val) := fun i j => hg.2.2.1 _ _
theorem entriesInSubring_upperRightBlock (hg : g ∈ Qb O) : EntriesInSubring₂ O (upperRightBlock₂ g.val) := fun i j => hg.2.2.1 _ _
end
def aHom : Qb O →* GL (Fin 2) Λ where
  toFun g := ⟨rM O φ (ulB g.1.val), rM O φ (ulB (g.1⁻¹).val),
    by rw [← reduceMatrix_mul φ (intU g.2) (intU (Subgroup.inv_mem _ g.2)), ← upperLeftBlock_mul_of_mem_parabolic (Subgroup.inv_mem _ g.2)]; simp [upperLeftBlock_one_eq_one, reduceMatrix_one],
    by rw [← reduceMatrix_mul φ (intU (Subgroup.inv_mem _ g.2)) (intU g.2), ← upperLeftBlock_mul_of_mem_parabolic g.2]; simp [upperLeftBlock_one_eq_one, reduceMatrix_one]⟩
  map_one' := Units.ext (by simp [upperLeftBlock_one_eq_one, reduceMatrix_one])
  map_mul' g h := Units.ext (by
    show rM O φ (ulB (g.1 * h.1).val) = _
    rw [upperLeftBlock_mul_of_mem_parabolic h.2, reduceMatrix_mul φ (intU g.2) (intU h.2)]; rfl)
def dHom : Qb O →* GL (Fin 2) Λ where
  toFun g := ⟨rM O φ (lowerRightBlock₂ g.1.val), rM O φ (lowerRightBlock₂ (g.1⁻¹).val),
    by rw [← reduceMatrix_mul φ (entriesInSubring_lowerRightBlock g.2) (entriesInSubring_lowerRightBlock (Subgroup.inv_mem _ g.2)), ← lowerRightBlock_mul_of_mem_parabolic g.2]; simp [lowerRightBlock_one_eq_one, reduceMatrix_one],
    by rw [← reduceMatrix_mul φ (entriesInSubring_lowerRightBlock (Subgroup.inv_mem _ g.2)) (entriesInSubring_lowerRightBlock g.2), ← lowerRightBlock_mul_of_mem_parabolic (Subgroup.inv_mem _ g.2)]; simp [lowerRightBlock_one_eq_one, reduceMatrix_one]⟩
  map_one' := Units.ext (by simp [lowerRightBlock_one_eq_one, reduceMatrix_one])
  map_mul' g h := Units.ext (by
    show rM O φ (lowerRightBlock₂ (g.1 * h.1).val) = _
    rw [lowerRightBlock_mul_of_mem_parabolic g.2, reduceMatrix_mul φ (entriesInSubring_lowerRightBlock g.2) (entriesInSubring_lowerRightBlock h.2)]; rfl)
def xf (g : GL (Fin 4) A) : Matrix (Fin 2) (Fin 2) Λ := rM O φ (upperRightBlock₂ g.val * lowerRightBlock₂ (g⁻¹).val)
theorem parabolicCocycle_mul (g h : Qb O) : xf φ (g.1 * h.1) =
    xf φ g.1 + (aHom φ g).val * xf φ h.1 * ((dHom φ g)⁻¹).val := by
  have hg' := Subgroup.inv_mem _ g.2
  have hh' := Subgroup.inv_mem _ h.2
  have e1 : lowerRightBlock₂ ((g.1 * h.1)⁻¹).val = lowerRightBlock₂ (h.1⁻¹).val * lowerRightBlock₂ (g.1⁻¹).val := by
    rw [_root_.mul_inv_rev, lowerRightBlock_mul_of_mem_parabolic hh']
  have e2 : lowerRightBlock₂ h.1.val * lowerRightBlock₂ (h.1⁻¹).val = 1 := by rw [← lowerRightBlock_mul_of_mem_parabolic h.2]; simp [lowerRightBlock_one_eq_one]
  have e3 : upperRightBlock₂ (g.1 * h.1).val * lowerRightBlock₂ ((g.1 * h.1)⁻¹).val =
      upperRightBlock₂ g.1.val * lowerRightBlock₂ (g.1⁻¹).val + ulB g.1.val * (upperRightBlock₂ h.1.val * lowerRightBlock₂ (h.1⁻¹).val) * lowerRightBlock₂ (g.1⁻¹).val := by
    rw [e1, Units.val_mul, upperRightBlock_mul₃, Matrix.add_mul, add_comm]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (lowerRightBlock₂ h.1.val), e2, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]
  have i1 : EntriesInSubring₂ O (upperRightBlock₂ g.1.val * lowerRightBlock₂ (g.1⁻¹).val) := (entriesInSubring_upperRightBlock g.2).mul (entriesInSubring_lowerRightBlock hg')
  have i2 : EntriesInSubring₂ O (upperRightBlock₂ h.1.val * lowerRightBlock₂ (h.1⁻¹).val) := (entriesInSubring_upperRightBlock h.2).mul (entriesInSubring_lowerRightBlock hh')
  unfold xf
  rw [e3, reduceMatrix_add φ i1 (((intU g.2).mul i2).mul (entriesInSubring_lowerRightBlock hg')), reduceMatrix_mul φ ((intU g.2).mul i2) (entriesInSubring_lowerRightBlock hg'),
    reduceMatrix_mul φ (intU g.2) i2]
  rfl
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
section zc
variable {Λ : Type} [CommRing Λ] {N : ℕ}
theorem natCast_zmod_val_intCast_key [NeZero N] (hN : (N : Λ) = 0) (t : ℤ) : ((((t : ZMod N).val : ℕ)) : Λ) = (t : Λ) := by
  have h1 : (((t : ZMod N).val : ℕ) : ℤ) = t % N := ZMod.val_intCast t
  have h2 : t = t % N + N * (t / N) := (Int.emod_add_mul_ediv t N).symm
  have h3 : ((((t : ZMod N).val : ℕ) : ℤ) : Λ) = ((t % N : ℤ) : Λ) := by rw [h1]
  rw [Int.cast_natCast] at h3
  rw [h3]
  conv_rhs => rw [h2]
  simp [hN]
def zc [NeZero N] (hN : (N : Λ) = 0) : ZMod N →+* Λ where
  toFun z := ((z.val : ℕ) : Λ)
  map_one' := by
    have := natCast_zmod_val_intCast_key hN 1
    simpa using this
  map_zero' := by simp
  map_add' a b := by
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective b
    rw [← Int.cast_add, natCast_zmod_val_intCast_key hN, natCast_zmod_val_intCast_key hN, natCast_zmod_val_intCast_key hN]; simp
  map_mul' a b := by
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective b
    rw [← Int.cast_mul, natCast_zmod_val_intCast_key hN, natCast_zmod_val_intCast_key hN, natCast_zmod_val_intCast_key hN]; simp
theorem zc_apply_eq_natCast_val [NeZero N] (hN : (N : Λ) = 0) (z : ZMod N) : zc hN z = ((z.val : ℕ) : Λ) := rfl
theorem zc_intCast [NeZero N] (hN : (N : Λ) = 0) (t : ℤ) : zc hN (t : ZMod N) = (t : Λ) := natCast_zmod_val_intCast_key hN t
end zc
variable {F : Type} [Field F] [NumberField F]
def localIntegerSubring₂ (w : Pl F) : Subring (Fv w) := (w.adicCompletionIntegers F).toSubring
theorem mem_localIntegerSubring₂ {w : Pl F} {x : Fv w} : x ∈ localIntegerSubring₂ w ↔ Valued.v x ≤ 1 :=
  HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F w
theorem v_int (w : Pl F) (n : ℤ) : Valued.v (n : Fv w) ≤ 1 := mem_localIntegerSubring₂.1 (intCast_mem _ n)
variable {w : Pl F} {l m : ℕ}
theorem cong_add {x y : Fv w} {n n' : ℤ} (h : CongruentIntModPow w m x n) (h' : CongruentIntModPow w m y n') :
    CongruentIntModPow w m (x + y) (n + n') := by
  unfold CongruentIntModPow at *
  have : x + y - ((n + n' : ℤ) : Fv w) = (x - n) + (y - n') := by push_cast; ring
  rw [this]; exact Valuation.map_add_le _ h h'
theorem cong_mul {x y : Fv w} {n n' : ℤ} (hx : Valued.v x ≤ 1) (h : CongruentIntModPow w m x n) (h' : CongruentIntModPow w m y n') :
    CongruentIntModPow w m (x * y) (n * n') := by
  unfold CongruentIntModPow at *
  have : x * y - ((n * n' : ℤ) : Fv w) = x * (y - n') + (x - n) * n' := by push_cast; ring
  rw [this]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]; exact (mul_le_mul' hx h').trans (by simp)
  · rw [map_mul]; exact (mul_le_mul' h (v_int w n')).trans (by simp)
def ResidueIntegerCongruence (w : Pl F) (l m : ℕ) : Prop :=
  (∀ x : Fv w, Valued.v x ≤ 1 → ∃ n : ℤ, CongruentIntModPow w m x n) ∧ ∀ n : ℤ, CongruentIntModPow w m 0 n → (l : ℤ) ^ m ∣ n
theorem cong_uniq (hr : ResidueIntegerCongruence w l m) {x : Fv w} {n n' : ℤ} (h : CongruentIntModPow w m x n) (h' : CongruentIntModPow w m x n') :
    (n : ZMod (l ^ m)) = n' := by
  have h0 : CongruentIntModPow w m 0 (n' - n) := by
    unfold CongruentIntModPow at *
    have : (0 : Fv w) - ((n' - n : ℤ) : Fv w) = (x - n') - (x - n) := by push_cast; ring
    rw [this]; exact Valuation.map_sub_le _ h' h
  have := hr.2 _ h0
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa using this
def localIntegerReduction (hr : ResidueIntegerCongruence w l m) : localIntegerSubring₂ w →+* ZMod (l ^ m) where
  toFun x := ((hr.1 x.1 (mem_localIntegerSubring₂.1 x.2)).choose : ZMod (l ^ m))
  map_one' := by
    have h1 : CongruentIntModPow w m 1 1 := by simp [CongruentIntModPow]
    have := cong_uniq hr (hr.1 _ (mem_localIntegerSubring₂.1 (localIntegerSubring₂ w).one_mem)).choose_spec h1
    simpa using this
  map_zero' := by
    have h1 : CongruentIntModPow w m 0 0 := by simp [CongruentIntModPow]
    have := cong_uniq hr (hr.1 _ (mem_localIntegerSubring₂.1 (localIntegerSubring₂ w).zero_mem)).choose_spec h1
    simpa using this
  map_add' a b := by
    have ha := (hr.1 a.1 (mem_localIntegerSubring₂.1 a.2)).choose_spec
    have hb := (hr.1 b.1 (mem_localIntegerSubring₂.1 b.2)).choose_spec
    have := cong_uniq hr (hr.1 (a + b).1 (mem_localIntegerSubring₂.1 (a + b).2)).choose_spec (cong_add ha hb)
    simpa using this
  map_mul' a b := by
    have ha := (hr.1 a.1 (mem_localIntegerSubring₂.1 a.2)).choose_spec
    have hb := (hr.1 b.1 (mem_localIntegerSubring₂.1 b.2)).choose_spec
    have := cong_uniq hr (hr.1 (a * b).1 (mem_localIntegerSubring₂.1 (a * b).2)).choose_spec (cong_mul (mem_localIntegerSubring₂.1 a.2) ha hb)
    simpa using this
theorem localIntegerReduction_eq (hr : ResidueIntegerCongruence w l m) (x : localIntegerSubring₂ w) {n : ℤ} (h : CongruentIntModPow w m x.1 n) : localIntegerReduction hr x = n :=
  cong_uniq hr (hr.1 x.1 (mem_localIntegerSubring₂.1 x.2)).choose_spec h
theorem localIntegerReduction_eq_zero_iff (hr : ResidueIntegerCongruence w l m) (hl : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (x : localIntegerSubring₂ w) :
    localIntegerReduction hr x = 0 ↔ Valued.v x.1 ≤ WithZero.exp (-(m : ℤ)) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := hr.1 x.1 (mem_localIntegerSubring₂.1 x.2)
    have h1 := localIntegerReduction_eq hr x hn
    rw [h] at h1
    have h2 : ((l ^ m : ℕ) : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n _).1 h1.symm
    obtain ⟨t, rfl⟩ := h2
    have h3 : Valued.v (((l ^ m : ℕ) * t : ℤ) : Fv w) ≤ WithZero.exp (-(m : ℤ)) := by
      push_cast
      rw [map_mul, map_pow, hl]
      have : (WithZero.exp (-1 : ℤ)) ^ m = WithZero.exp (-(m : ℤ)) := by
        rw [← WithZero.exp_nsmul]; simp
      rw [this]
      have h4 := v_int w t
      exact (mul_le_mul' le_rfl h4).trans (by simp)
    have : x.1 = (x.1 - (((l ^ m : ℕ) * t : ℤ) : Fv w)) + (((l ^ m : ℕ) * t : ℤ) : Fv w) := by ring
    rw [this]
    exact Valuation.map_add_le _ hn h3
  · intro h
    have : CongruentIntModPow w m x.1 0 := by simpa [CongruentIntModPow] using h
    simpa using localIntegerReduction_eq hr x this
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
theorem upperRightBlock_blockUnipotent {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : upperRightBlock₂ (blockUnipotent B).val = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperRightBlock₂, blockUnipotent, upperBlockNilpotent]
theorem lowerRightBlock_blockUnipotent_inv {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : lowerRightBlock₂ ((blockUnipotent B)⁻¹).val = 1 := by
  show lowerRightBlock₂ (1 - upperBlockNilpotent B) = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerRightBlock₂, upperBlockNilpotent]
theorem upperLeftBlock_blockUnipotent {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : ulB (blockUnipotent B).val = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ulB, blockUnipotent, upperBlockNilpotent]
theorem lowerRightBlock_blockUnipotent {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : lowerRightBlock₂ (blockUnipotent B).val = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerRightBlock₂, blockUnipotent, upperBlockNilpotent]
theorem lowerLeftBlock_blockUnipotent {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : lowerLeftBlock (blockUnipotent B).val = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerLeftBlock, blockUnipotent, upperBlockNilpotent]
theorem blockUnipotent_add {A : Type} [CommRing A] (B B' : Matrix (Fin 2) (Fin 2) A) :
    blockUnipotent (B + B') = blockUnipotent B * blockUnipotent B' := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockUnipotent, upperBlockNilpotent, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring
variable {F : Type} [Field F] [NumberField F] {l m : ℕ} [NeZero (l ^ m)] {Λ : Type} [CommRing Λ]
  (hΛ : ((l ^ m : ℕ) : Λ) = 0) {k : ℕ} {wl : Fin (k + 1) → Pl F} (hr : ∀ i, ResidueIntegerCongruence (wl i) l m)
def phi (i : Fin (k + 1)) : localIntegerSubring₂ (wl i) →+* Λ := (zc hΛ).comp (localIntegerReduction (hr i))
variable {Pa R : Type} [Group Pa] [Group R] (K : Subgroup Pa) (pr : K →* R) (s : R →* Pa)
  (cm : ∀ i, Pa →* GL (Fin 4) (Fv (wl i))) (c : Fin 4 → TameTaylorWilesSystems.Gv (wl 0) 4 → ZMod (l ^ m))
  (hs : ∀ i, i ≠ 0 → ∀ r, cm i (s r) ∈ Qb (localIntegerSubring₂ (wl i)))
def hA (i : Fin (k + 1)) : R →* GL (Fin 2) Λ :=
  if h : i = 0 then 1 else (aHom (phi hΛ hr i)).comp (((cm i).comp s).codRestrict (Qb (localIntegerSubring₂ (wl i))) (hs i h))
def hD (i : Fin (k + 1)) : R →* GL (Fin 2) Λ :=
  if h : i = 0 then 1 else (dHom (phi hΛ hr i)).comp (((cm i).comp s).codRestrict (Qb (localIntegerSubring₂ (wl i))) (hs i h))
def upperLeftReductionTuple : R →* (Fin (k + 1) → GL (Fin 2) Λ) := Pi.monoidHom (hA hΛ hr s cm hs)
def lowerRightReductionTuple : R →* (Fin (k + 1) → GL (Fin 2) Λ) := Pi.monoidHom (hD hΛ hr s cm hs)
theorem upperLeftReductionTuple_zero (r : R) : upperLeftReductionTuple hΛ hr s cm hs r 0 = 1 := by
  show hA hΛ hr s cm hs 0 r = 1
  simp [hA]
theorem lowerRightReductionTuple_zero (r : R) : lowerRightReductionTuple hΛ hr s cm hs r 0 = 1 := by
  show hD hΛ hr s cm hs 0 r = 1
  simp [hD]
theorem upperLeftReductionTuple_val_of_ne {i} (h : i ≠ 0) (r : R) :
    (upperLeftReductionTuple hΛ hr s cm hs r i).val = rM _ (phi hΛ hr i) (ulB (cm i (s r)).val) := by
  show (hA hΛ hr s cm hs i r).val = _
  simp only [hA, dif_neg h]; rfl
theorem lowerRightReductionTuple_val_of_ne {i} (h : i ≠ 0) (r : R) :
    (lowerRightReductionTuple hΛ hr s cm hs r i).val = rM _ (phi hΛ hr i) (lowerRightBlock₂ (cm i (s r)).val) := by
  show (hD hΛ hr s cm hs i r).val = _
  simp only [hD, dif_neg h]; rfl
theorem lowerRightReductionTuple_inv_val_of_ne {i} (h : i ≠ 0) (r : R) :
    (((lowerRightReductionTuple hΛ hr s cm hs r i)⁻¹ : GL (Fin 2) Λ)).val = rM _ (phi hΛ hr i) (lowerRightBlock₂ ((cm i (s r))⁻¹).val) := by
  show (((hD hΛ hr s cm hs i r)⁻¹ : GL (Fin 2) Λ)).val = _
  simp only [hD, dif_neg h]; rfl
def x0 (g : TameTaylorWilesSystems.Gv (wl 0) 4) : Matrix (Fin 2) (Fin 2) Λ :=
  Matrix.of ![![zc hΛ (c 0 g), zc hΛ (c 1 g)], ![zc hΛ (c 2 g), zc hΛ (c 3 g)]]
def xU (g : Pa) : Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ := fun i =>
  if i = 0 then x0 hΛ c (cm 0 g) else xf (phi hΛ hr i) (cm i g)
theorem xU_congr {g g' : Pa} (h : ∀ i, cm i g = cm i g') : xU hΛ hr cm c g = xU hΛ hr cm c g' := by
  funext i; simp only [xU, h]
theorem tupleCocycle_mul (hq : ∀ i, i ≠ 0 → ∀ k : K, cm i k ∈ Qb (localIntegerSubring₂ (wl i)))
    (hsa : ∀ i, i ≠ 0 → ∀ k : K, ulB (cm i (s (pr k))).val = ulB (cm i k).val ∧
      lowerRightBlock₂ (cm i (s (pr k))).val = lowerRightBlock₂ (cm i k).val)
    (hc : ∀ j (a b : K), c j (cm 0 a * cm 0 b) = c j (cm 0 a) + c j (cm 0 b)) (a b : K) (i : Fin (k + 1)) :
    xU hΛ hr cm c (a * b) i = xU hΛ hr cm c a i +
      (upperLeftReductionTuple hΛ hr s cm hs (pr a) i).val * xU hΛ hr cm c b i * (((lowerRightReductionTuple hΛ hr s cm hs (pr a) i)⁻¹ : GL (Fin 2) Λ)).val := by
  by_cases h : i = 0
  · subst h
    simp only [xU, if_true, upperLeftReductionTuple_zero, lowerRightReductionTuple_zero, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, map_mul]
    ext p q
    fin_cases p <;> fin_cases q <;> simp [x0, hc]
  · have e1 := parabolicCocycle_mul (phi hΛ hr i) ⟨cm i a, hq i h a⟩ ⟨cm i b, hq i h b⟩
    simp only [xU, if_neg h, map_mul]
    have e2 : (upperLeftReductionTuple hΛ hr s cm hs (pr a) i).val = (aHom (phi hΛ hr i) ⟨cm i a, hq i h a⟩).val := by
      rw [upperLeftReductionTuple_val_of_ne hΛ hr s cm hs h, (hsa i h a).1]; rfl
    have e3 : (((lowerRightReductionTuple hΛ hr s cm hs (pr a) i)⁻¹ : GL (Fin 2) Λ)).val =
        (((dHom (phi hΛ hr i) ⟨cm i a, hq i h a⟩)⁻¹ : GL (Fin 2) Λ)).val := by
      rw [lowerRightReductionTuple_inv_val_of_ne hΛ hr s cm hs h]
      have := (hsa i h a⁻¹).2
      simp only [map_inv, InvMemClass.coe_inv] at this
      rw [this]; rfl
    rw [e2, e3]
    exact e1
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]
structure LocalCoordinateData (w : Pl F) (l m : ℕ) (U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv w)))
    (κ₀ : Matrix (Fin 2) (Fin 2) (Fv w) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))) : Prop where
  int : ∀ B ∈ U₀, ∀ i j, Valued.v (B i j) ≤ 1
  add : ∀ B ∈ U₀, ∀ B' ∈ U₀, κ₀ (B + B') = κ₀ B + κ₀ B'
  surj : ∀ t, ∃ B ∈ U₀, κ₀ B = t
  ker : ∀ B ∈ U₀, κ₀ B = 0 ↔ ((l : Fv w) ^ m)⁻¹ • B ∈ U₀
  small : ∀ B, (∀ i j, Valued.v (B i j) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) → B ∈ U₀ ∧ κ₀ B = 0
variable [IsCMField F]
def inverseCongruenceMatrix (M : GLa F 2) (c : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  (M⁻¹).val * c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * ((M⁻¹).val)ᴴ
def localTMatrix (w : Pl F) (M : GLa F 2) (c : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) (Fv w) :=
  (inverseCongruenceMatrix M c).map (AutomorphicRepresentationsGL.ev w)
theorem localTMatrix_add (w : Pl F) (M : GLa F 2) (c c' : Matrix (Fin 2) (Fin 2) F) :
    localTMatrix w M (c + c') = localTMatrix w M c + localTMatrix w M c' := by
  have : inverseCongruenceMatrix M (c + c') = inverseCongruenceMatrix M c + inverseCongruenceMatrix M c' := by
    unfold inverseCongruenceMatrix
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
  unfold localTMatrix
  rw [this, Matrix.map_add _ (map_add _)]
theorem localTMatrix_zero (w : Pl F) (M : GLa F 2) : localTMatrix w M 0 = 0 := by
  ext i j; simp [localTMatrix, inverseCongruenceMatrix]
theorem localTMatrix_neg (w : Pl F) (M : GLa F 2) (c : Matrix (Fin 2) (Fin 2) F) : localTMatrix w M (-c) = -localTMatrix w M c := by
  have h := localTMatrix_add w M c (-c)
  rw [add_neg_cancel, localTMatrix_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
def skewLatticeGroup {k : ℕ} (wl : Fin (k + 1) → Pl F) (M : GLa F 2) (U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv (wl 0)))) :
    AddSubgroup (Matrix (Fin 2) (Fin 2) F) where
  carrier := {c | cᴴ = -c ∧ (∀ w, ∀ i j, Valued.v (localTMatrix w M c i j) ≤ 1) ∧ localTMatrix (wl 0) M c ∈ U₀}
  add_mem' {a b} ha hb := by
    refine ⟨by rw [conjTranspose_add, ha.1, hb.1, neg_add], fun w i j => ?_, ?_⟩
    · rw [localTMatrix_add]; exact Valuation.map_add_le _ (ha.2.1 w i j) (hb.2.1 w i j)
    · rw [localTMatrix_add]; exact U₀.add_mem ha.2.2 hb.2.2
  zero_mem' := by
    refine ⟨by simp, fun w i j => ?_, ?_⟩
    · rw [localTMatrix_zero]; simp
    · rw [localTMatrix_zero]; exact U₀.zero_mem
  neg_mem' {a} ha := by
    refine ⟨by rw [conjTranspose_neg, ha.1], fun w i j => ?_, ?_⟩
    · rw [localTMatrix_neg]; simpa using ha.2.1 w i j
    · rw [localTMatrix_neg]; exact U₀.neg_mem ha.2.2
def coordinateReductionTuple {k l m : ℕ} (wl : Fin (k + 1) → Pl F) (ρ : ∀ i, localIntegerSubring₂ (wl i) →+* ZMod (l ^ m))
    (κ₀ : Matrix (Fin 2) (Fin 2) (Fv (wl 0)) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))) (M : GLa F 2)
    (c : Matrix (Fin 2) (Fin 2) F) : Fin (k + 1) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m)) := fun i =>
  if i = 0 then κ₀ (localTMatrix (wl 0) M c) else rM _ (ρ i) (localTMatrix (wl i) M c)
end SiegelIntegralityBlocks
def SkewLatticeProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l m k : ℕ) (wl : Fin (k + 1) → Pl F)
  (M : GLa F 2) (U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv (wl 0))))
  (κ₀ : Matrix (Fin 2) (Fin 2) (Fv (wl 0)) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m)))
  (ρ : ∀ i, SiegelIntegralityBlocks.localIntegerSubring₂ (wl i) →+* ZMod (l ^ m)), l.Prime → 5 ≤ l → 0 < m →
  (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w ∧ cP (E := F) w ≠ w) →
  (∀ i, (l : 𝓞 F) ∈ (wl i).asIdeal) → (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (E := F) (wl i)) →
  Function.Injective wl → (∀ i j, wl i ≠ cP (E := F) (wl j)) →
  (∀ i (x : SiegelIntegralityBlocks.localIntegerSubring₂ (wl i)), ρ i x = 0 ↔ Valued.v x.1 ≤ WithZero.exp (-(m : ℤ))) →
  SiegelIntegralityBlocks.LocalCoordinateData (wl 0) l m U₀ κ₀ →
  AddGroup.FG (SiegelIntegralityBlocks.skewLatticeGroup wl M U₀) ∧ (∀ t, ∃ c ∈ SiegelIntegralityBlocks.skewLatticeGroup wl M U₀, SiegelIntegralityBlocks.coordinateReductionTuple wl ρ κ₀ M c = t) ∧
  (∀ c ∈ SiegelIntegralityBlocks.skewLatticeGroup wl M U₀, ∀ c' ∈ SiegelIntegralityBlocks.skewLatticeGroup wl M U₀,
    SiegelIntegralityBlocks.coordinateReductionTuple wl ρ κ₀ M (c + c') = SiegelIntegralityBlocks.coordinateReductionTuple wl ρ κ₀ M c + SiegelIntegralityBlocks.coordinateReductionTuple wl ρ κ₀ M c') ∧
  ∀ c ∈ SiegelIntegralityBlocks.skewLatticeGroup wl M U₀, SiegelIntegralityBlocks.coordinateReductionTuple wl ρ κ₀ M c = 0 ↔ ∃ h ∈ SiegelIntegralityBlocks.skewLatticeGroup wl M U₀, c = (l ^ m : ℕ) • h
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace EmbeddingValuationBounds
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem v_nat_le (n : ℕ) : Valued.v (n : Fv w) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

theorem v_int_le (n : ℤ) : Valued.v (n : Fv w) ≤ 1 := by
  cases n with
  | ofNat k => simpa using v_nat_le (w := w) k
  | negSucc k =>
    rw [Int.cast_negSucc, Valuation.map_neg]
    exact_mod_cast v_nat_le (w := w) (k + 1)

theorem v_pow {l : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (a : ℕ) :
    Valued.v ((l : Fv w) ^ a) = WithZero.exp (-(a : ℤ)) := by
  rw [map_pow, hv, ← WithZero.exp_nsmul]
  simp

theorem v_mul_le {x y : Fv w} {p q r : ℤ} (hx : Valued.v x ≤ WithZero.exp p) (hy : Valued.v y ≤ WithZero.exp q)
    (hr : p + q ≤ r) : Valued.v (x * y) ≤ WithZero.exp r := by
  rw [map_mul]
  exact (mul_le_mul' hx hy).trans (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.2 hr)

theorem v_add_le {x y : Fv w} {p : ℤ} (hx : Valued.v x ≤ WithZero.exp p) (hy : Valued.v y ≤ WithZero.exp p) :
    Valued.v (x + y) ≤ WithZero.exp p := (Valuation.map_add _ _ _).trans (max_le hx hy)

theorem v_div_iff {l : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (x : Fv w) (a : ℕ) (b : ℤ) :
    Valued.v (x / (l : Fv w) ^ a) ≤ WithZero.exp b ↔ Valued.v x ≤ WithZero.exp (b - a) := by
  rw [map_div₀, v_pow hv, div_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), ← WithZero.exp_add]
  rw [sub_eq_add_neg]

def TT (w : Pl F) (s : ℤ) (B : Matrix (Fin 2) (Fin 2) (Fv w)) : Prop :=
  (∀ i j, Valued.v (B i j) ≤ WithZero.exp (-s)) ∧ Valued.v (B 1 0) ≤ WithZero.exp (-(s + 1))

theorem TT_add {s : ℤ} {B C : Matrix (Fin 2) (Fin 2) (Fv w)} (hB : TT w s B) (hC : TT w s C) : TT w s (B + C) :=
  ⟨fun i j => v_add_le (hB.1 i j) (hC.1 i j), v_add_le hB.2 hC.2⟩

theorem TT_mul {s t : ℤ} {B C : Matrix (Fin 2) (Fin 2) (Fv w)} (hB : TT w s B) (hC : TT w t C) :
    TT w (s + t) (B * C) := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_le (v_mul_le (hB.1 _ _) (hC.1 _ _) (by omega)) (v_mul_le (hB.1 _ _) (hC.1 _ _) (by omega))
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_le (v_mul_le hB.2 (hC.1 _ _) (by omega)) (v_mul_le (hB.1 _ _) hC.2 (by omega))

theorem blockFiltration_upperRightBlock {m : ℤ} {X : Matrix (Fin 4) (Fin 4) (Fv w)} (h : InP w (4 * m) X) : TT w m (upperRightBlock₂ X) := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact h 0 2 m (by simp [fsPos] <;> omega)
    · exact h 0 3 m (by simp [fsPos] <;> omega)
    · exact h 1 2 m (by simp [fsPos] <;> omega)
    · exact h 1 3 m (by simp [fsPos] <;> omega)
  · exact h 1 2 (m + 1) (by simp [fsPos] <;> omega)

theorem blockFiltration_upperLeftBlock {m : ℤ} {X : Matrix (Fin 4) (Fin 4) (Fv w)} (h : InP w (4 * m) X) : TT w m (ulB X) := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact h 0 0 m (by simp [fsPos] <;> omega)
    · exact h 0 1 m (by simp [fsPos] <;> omega)
    · exact h 1 0 m (by simp [fsPos] <;> omega)
    · exact h 1 1 m (by simp [fsPos] <;> omega)
  · exact h 1 0 (m + 1) (by simp [fsPos] <;> omega)

theorem TT_lr {m : ℤ} {X : Matrix (Fin 4) (Fin 4) (Fv w)} (h : InP w (4 * m) X) : TT w m (lowerRightBlock₂ X) := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact h 2 2 m (by simp [fsPos] <;> omega)
    · exact h 2 3 m (by simp [fsPos] <;> omega)
    · exact h 3 2 m (by simp [fsPos] <;> omega)
    · exact h 3 3 m (by simp [fsPos] <;> omega)
  · exact h 3 2 (m + 1) (by simp [fsPos] <;> omega)

theorem upperRightBlock_upperBlockNilpotent {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : upperRightBlock₂ (upperBlockNilpotent B) = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem upperRightBlock_add₂ {A : Type} [CommRing A] (X Y : Matrix (Fin 4) (Fin 4) A) : upperRightBlock₂ (X + Y) = upperRightBlock₂ X + upperRightBlock₂ Y := rfl

theorem upperRightBlock_one_eq_zero {A : Type} [CommRing A] : upperRightBlock₂ (1 : Matrix (Fin 4) (Fin 4) A) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRightBlock₂]

theorem upperRightBlock_mul_eq {A : Type} [CommRing A] (X Y : Matrix (Fin 4) (Fin 4) A) :
    upperRightBlock₂ (X * Y) = ulB X * upperRightBlock₂ Y + upperRightBlock₂ X * lowerRightBlock₂ Y := by
  ext i j
  simp only [upperRightBlock₂, ulB, lowerRightBlock₂, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fin.sum_univ_add (a := 2) (b := 2) _

theorem upperBlockNilpotent_mem_filtration_iff {m : ℤ} (B : Matrix (Fin 2) (Fin 2) (Fv w)) : InP w (4 * m) (upperBlockNilpotent B) ↔ TT w m B := by
  refine ⟨fun h => by simpa only [upperRightBlock_upperBlockNilpotent] using blockFiltration_upperRightBlock h, fun hB a b n hn => ?_⟩
  have h1 : ∀ i j, n ≤ m → Valued.v (B i j) ≤ WithZero.exp (-n) := fun i j h =>
    (hB.1 i j).trans (WithZero.exp_le_exp.2 (by omega))
  have h2 : n ≤ m + 1 → Valued.v (B 1 0) ≤ WithZero.exp (-n) := fun h =>
    hB.2.trans (WithZero.exp_le_exp.2 (by omega))
  generalize WithZero.exp (-n) = E at h1 h2 ⊢
  fin_cases a <;> fin_cases b <;> simp [upperBlockNilpotent, fsPos] at hn ⊢
  all_goals first
    | exact h2 (by omega)
    | exact h1 _ _ (by omega)

def fj (w : Pl F) (l m : ℕ) (B : Matrix (Fin 2) (Fin 2) (Fv w)) : Fin 4 → Fv w :=
  ![(B 0 0 + B 1 1) / (l : Fv w) ^ m, B 1 1 / (l : Fv w) ^ m, B 0 1 / (l : Fv w) ^ m, B 1 0 / (l : Fv w) ^ (m + 1)]

theorem fj_matrix_add (l m : ℕ) (B C : Matrix (Fin 2) (Fin 2) (Fv w)) (j : Fin 4) :
    fj w l m (B + C) j = fj w l m B j + fj w l m C j := by
  fin_cases j <;> simp [fj, add_div] <;> ring

theorem valued_fj_le_exp_neg {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {s : ℤ}
    {B : Matrix (Fin 2) (Fin 2) (Fv w)} (hB : TT w (m + s) B) (j : Fin 4) :
    Valued.v (fj w l m B j) ≤ WithZero.exp (-s) := by
  have e : ∀ x : Fv w, Valued.v x ≤ WithZero.exp (-(m + s : ℤ)) →
      Valued.v (x / (l : Fv w) ^ m) ≤ WithZero.exp (-s) := fun x hx => by
    rw [v_div_iff hv]
    exact hx.trans (WithZero.exp_le_exp.2 (by omega))
  fin_cases j
  · exact e _ (v_add_le (hB.1 _ _) (hB.1 _ _))
  · exact e _ (hB.1 _ _)
  · exact e _ (hB.1 _ _)
  · show Valued.v (B 1 0 / (l : Fv w) ^ (m + 1)) ≤ _
    rw [v_div_iff hv]
    exact hB.2.trans (WithZero.exp_le_exp.2 (by push_cast; omega))

theorem blockFiltration_of_coordinates_le {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ))
    {B : Matrix (Fin 2) (Fin 2) (Fv w)} (h : ∀ j, Valued.v (fj w l m B j) ≤ WithZero.exp (-(m : ℤ))) :
    TT w (2 * m) B := by
  have h0 : Valued.v (B 0 0 + B 1 1) ≤ WithZero.exp (-(2 * m : ℤ)) := by
    have := (v_div_iff hv _ _ _).1 (h 0)
    exact this.trans (WithZero.exp_le_exp.2 (by omega))
  have h1 : Valued.v (B 1 1) ≤ WithZero.exp (-(2 * m : ℤ)) := by
    have := (v_div_iff hv _ _ _).1 (h 1)
    exact this.trans (WithZero.exp_le_exp.2 (by omega))
  have h2 : Valued.v (B 0 1) ≤ WithZero.exp (-(2 * m : ℤ)) := by
    have := (v_div_iff hv _ _ _).1 (h 2)
    exact this.trans (WithZero.exp_le_exp.2 (by omega))
  have h3 : Valued.v (B 1 0) ≤ WithZero.exp (-(2 * m + 1 : ℤ)) := by
    have := (v_div_iff hv _ _ _).1 (h 3)
    exact this.trans (WithZero.exp_le_exp.2 (by push_cast; omega))
  have h4 : Valued.v (B 0 0) ≤ WithZero.exp (-(2 * m : ℤ)) := by
    have e : B 0 0 = (B 0 0 + B 1 1) - B 1 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le h0 h1)
  refine ⟨?_, h3⟩
  simp only [Fin.forall_fin_two]
  exact ⟨⟨h4, h2⟩, h3.trans (WithZero.exp_le_exp.2 (by omega)), h1⟩

def res (w : Pl F) (l m : ℕ) (x : Fv w) : ZMod (l ^ m) :=
  if h : ∃ n : ℤ, CongruentIntModPow w m x n then ((Classical.choose h : ℤ) : ZMod (l ^ m)) else 0

theorem cong_add {m : ℕ} {x y : Fv w} {a b : ℤ} (hx : CongruentIntModPow w m x a) (hy : CongruentIntModPow w m y b) :
    CongruentIntModPow w m (x + y) (a + b) := by
  have e : x + y - ((a + b : ℤ) : Fv w) = (x - a) + (y - b) := by push_cast; ring
  unfold CongruentIntModPow
  rw [e]
  exact v_add_le hx hy

theorem cong_sub {m : ℕ} {x : Fv w} {a b : ℤ} (ha : CongruentIntModPow w m x a) (hb : CongruentIntModPow w m x b) :
    CongruentIntModPow w m 0 (a - b) := by
  have e : (0 : Fv w) - ((a - b : ℤ) : Fv w) = (x - a) - (x - b) := by push_cast; ring
  unfold CongruentIntModPow
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le ha hb)

theorem res_eq {l m : ℕ} (hu : ∀ n : ℤ, CongruentIntModPow w m 0 n → (l : ℤ) ^ m ∣ n) {x : Fv w} {n : ℤ}
    (hx : CongruentIntModPow w m x n) : res w l m x = n := by
  have hex : ∃ n : ℤ, CongruentIntModPow w m x n := ⟨n, hx⟩
  have hc := Classical.choose_spec hex
  rw [res, dif_pos hex]
  have h := hu _ (cong_sub hc hx)
  have : ((Classical.choose hex - n : ℤ) : ZMod (l ^ m)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by push_cast; exact h)
  push_cast at this
  exact sub_eq_zero.1 this

theorem res_small {l m : ℕ} (hu : ∀ n : ℤ, CongruentIntModPow w m 0 n → (l : ℤ) ^ m ∣ n) {x : Fv w}
    (hx : Valued.v x ≤ WithZero.exp (-(m : ℤ))) : res w l m x = 0 := by
  have : CongruentIntModPow w m x 0 := by simpa [CongruentIntModPow] using hx
  simpa using res_eq hu this

theorem res_add {l m : ℕ} (hu : ∀ n : ℤ, CongruentIntModPow w m 0 n → (l : ℤ) ^ m ∣ n) {x y : Fv w}
    (hx : ∃ n : ℤ, CongruentIntModPow w m x n) (hy : ∃ n : ℤ, CongruentIntModPow w m y n) : res w l m (x + y) = res w l m x + res w l m y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  rw [res_eq hu ha, res_eq hu hb, res_eq hu (cong_add ha hb)]
  push_cast
  rfl

theorem small_of_res {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ))
    (hu : ∀ n : ℤ, CongruentIntModPow w m 0 n → (l : ℤ) ^ m ∣ n) {x : Fv w} (hx : ∃ n : ℤ, CongruentIntModPow w m x n)
    (h : res w l m x = 0) : Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨a, ha⟩ := hx
  rw [res_eq hu ha] at h
  obtain ⟨t, rfl⟩ : (l : ℤ) ^ m ∣ a := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    simpa using this
  have hn : Valued.v ((((l : ℤ) ^ m * t : ℤ)) : Fv w) ≤ WithZero.exp (-(m : ℤ)) := by
    have e : ((((l : ℤ) ^ m * t : ℤ)) : Fv w) = (l : Fv w) ^ m * (t : Fv w) := by push_cast; ring
    rw [e, map_mul, v_pow hv]
    exact mul_le_of_le_one_right' (v_int_le t)
  have e2 : x = (x - (((l : ℤ) ^ m * t : ℤ) : Fv w)) + (((l : ℤ) ^ m * t : ℤ) : Fv w) := by ring
  rw [e2]
  exact v_add_le ha hn

end EmbeddingValuationBounds
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace EmbeddingValuationBounds
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem upperRightBlock_sub_one {A : Type} [CommRing A] (a : Matrix (Fin 4) (Fin 4) A) : upperRightBlock₂ (a - 1) = upperRightBlock₂ a := by
  show upperRightBlock₂ a - upperRightBlock₂ 1 = upperRightBlock₂ a
  rw [upperRightBlock_one_eq_zero, sub_zero]

theorem upperRightBlock_mul_eq_add_add {A : Type} [CommRing A] (a b : Matrix (Fin 4) (Fin 4) A) :
    upperRightBlock₂ (a * b) = upperRightBlock₂ a + upperRightBlock₂ b + (ulB (a - 1) * upperRightBlock₂ b + upperRightBlock₂ a * lowerRightBlock₂ (b - 1)) := by
  have e : a * b = 1 + ((a - 1) + (b - 1) + (a - 1) * (b - 1)) := by noncomm_ring
  rw [e, upperRightBlock_add₂, upperRightBlock_one_eq_zero, zero_add, upperRightBlock_add₂, upperRightBlock_add₂, upperRightBlock_mul_eq]
  simp only [upperRightBlock_sub_one]

theorem upperRightBlock_blockUnipotent_val {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : upperRightBlock₂ (blockUnipotent B).val = B := by
  show upperRightBlock₂ (1 + upperBlockNilpotent B) = B
  rw [upperRightBlock_add₂, upperRightBlock_one_eq_zero, zero_add, upperRightBlock_upperBlockNilpotent]

theorem TT_anti {s t : ℤ} (h : s ≤ t) {B : Matrix (Fin 2) (Fin 2) (Fv w)} (hB : TT w t B) : TT w s B :=
  ⟨fun i j => (hB.1 i j).trans (WithZero.exp_le_exp.2 (by omega)), hB.2.trans (WithZero.exp_le_exp.2 (by omega))⟩

theorem TT_smul {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (B : Matrix (Fin 2) (Fin 2) (Fv w)) :
    TT w m (((l : Fv w) ^ m)⁻¹ • B) ↔ TT w (2 * m) B := by
  have e : ∀ i j, (((l : Fv w) ^ m)⁻¹ • B) i j = B i j / (l : Fv w) ^ m := fun i j => by
    simp [div_eq_inv_mul]
  have e1 : -(m : ℤ) - m = -(2 * m) := by ring
  have e2 : -((m : ℤ) + 1) - m = -(2 * m + 1) := by ring
  simp only [TT, e, v_div_iff hv, e1, e2]

theorem mem_unip {l m : ℕ} {J : Subgroup (TameTaylorWilesSystems.Gv w 4)} {lam : J →* Multiplicative (ZMod (l ^ m))}
    (hJ : FintzenShinPair w l m J lam) (B : Matrix (Fin 2) (Fin 2) (Fv w)) : blockUnipotent B ∈ J ↔ TT w m B := by
  rw [hJ.mem, ← upperBlockNilpotent_mem_filtration_iff]
  have e : (blockUnipotent B).val - 1 = upperBlockNilpotent B := by
    show 1 + upperBlockNilpotent B - 1 = upperBlockNilpotent B
    rw [add_sub_cancel_left]
  rw [e]

theorem exists_int_congr_coordinate {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ))
    (hex : ∀ x : Fv w, Valued.v x ≤ 1 → ∃ n : ℤ, CongruentIntModPow w m x n) {B : Matrix (Fin 2) (Fin 2) (Fv w)}
    (hB : TT w m B) (j : Fin 4) : ∃ n : ℤ, CongruentIntModPow w m (fj w l m B j) n := by
  refine hex _ ?_
  have h : TT w (m + (0 : ℤ)) B := by simpa using hB
  simpa using valued_fj_le_exp_neg hv h j

theorem residue_coordinate_eq_zero {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ))
    (hu : ∀ n : ℤ, CongruentIntModPow w m 0 n → (l : ℤ) ^ m ∣ n) {B : Matrix (Fin 2) (Fin 2) (Fv w)}
    (hB : TT w (2 * m) B) (j : Fin 4) : res w l m (fj w l m B j) = 0 := by
  have h : TT w (m + (m : ℤ)) B := by rwa [← two_mul]
  exact res_small hu (valued_fj_le_exp_neg hv h j)

theorem v_pow_mul_int {l : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (a : ℕ) (z : ℤ) :
    Valued.v ((l : Fv w) ^ a * (z : Fv w)) ≤ WithZero.exp (-(a : ℤ)) := by
  rw [map_mul, v_pow hv]
  exact mul_le_of_le_one_right' (v_int_le z)

theorem exists_matrix_coordinates_eq {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (n : Fin 4 → ℤ) :
    ∃ B, TT w m B ∧ ∀ j, fj w l m B j = (n j : Fv w) := by
  have hl0 : (l : Fv w) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  refine ⟨!![(l : Fv w) ^ m * ((n 0 - n 1 : ℤ) : Fv w), (l : Fv w) ^ m * (n 2 : Fv w);
    (l : Fv w) ^ (m + 1) * (n 3 : Fv w), (l : Fv w) ^ m * (n 1 : Fv w)], ⟨?_, ?_⟩, ?_⟩
  · simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact v_pow_mul_int hv m _
    · exact v_pow_mul_int hv m _
    · exact (v_pow_mul_int hv (m + 1) _).trans (WithZero.exp_le_exp.2 (by push_cast; omega))
    · exact v_pow_mul_int hv m _
  · exact (v_pow_mul_int hv (m + 1) _).trans (WithZero.exp_le_exp.2 (by push_cast; omega))
  · intro j
    fin_cases j
    · show ((l : Fv w) ^ m * ((n 0 - n 1 : ℤ) : Fv w) + (l : Fv w) ^ m * (n 1 : Fv w)) / (l : Fv w) ^ m = (n 0 : Fv w)
      push_cast
      field_simp
      ring
    · show (l : Fv w) ^ m * (n 1 : Fv w) / (l : Fv w) ^ m = (n 1 : Fv w)
      field_simp
    · show (l : Fv w) ^ m * (n 2 : Fv w) / (l : Fv w) ^ m = (n 2 : Fv w)
      field_simp
    · show (l : Fv w) ^ (m + 1) * (n 3 : Fv w) / (l : Fv w) ^ (m + 1) = (n 3 : Fv w)
      field_simp

end EmbeddingValuationBounds
open EmbeddingValuationBounds

theorem parabolicLocalCoordinates_of_residueMap (h : ResMap) : ParabolicLocalCoordinates := by
  intro F _ _ w l m J lam hl _ _ hd hJ
  have hv := hd.2.2
  obtain ⟨hex, hu⟩ := h F w l m hl hd
  have hT : ∀ k, k ∈ J → TT w m (upperRightBlock₂ k.val) ∧ TT w m (ulB (k.val - 1)) ∧ TT w m (lowerRightBlock₂ (k.val - 1)) := fun k hk => by
    have hp := (hJ.mem k).1 hk
    exact ⟨by simpa only [upperRightBlock_sub_one] using blockFiltration_upperRightBlock hp, blockFiltration_upperLeftBlock hp, TT_lr hp⟩
  refine ⟨fun j k => res w l m (fj w l m (upperRightBlock₂ k.val) j), ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hll
    obtain ⟨n, hn⟩ := exists_int_congr_coordinate hv hex (hT k hk).1 0
    have e21 : k.val 2 1 = 0 := congrFun (congrFun hll 0) 1
    have e30 : k.val 3 0 = 0 := congrFun (congrFun hll 1) 0
    have hc : CongruentIntModPow w m ((k.val 0 2 + k.val 2 1 + k.val 1 3 + k.val 3 0 / l) / (l : Fv w) ^ m) n := by
      rw [e21, e30, zero_div, add_zero, add_zero]
      exact hn
    show res w l m (fj w l m (upperRightBlock₂ k.val) 0) = _
    rw [res_eq hu hn, hJ.val ⟨k, hk⟩ n hc]
  · intro j k k' hk hk' _ _
    obtain ⟨h1, h2, -⟩ := hT k hk
    obtain ⟨h1', -, h3'⟩ := hT k' hk'
    have hE : TT w (2 * m) (ulB (k.val - 1) * upperRightBlock₂ k'.val + upperRightBlock₂ k.val * lowerRightBlock₂ (k'.val - 1)) := by
      have a := TT_mul h2 h1'
      have b := TT_mul h1 h3'
      rw [← two_mul] at a b
      exact TT_add a b
    show res w l m (fj w l m (upperRightBlock₂ (k.val * k'.val)) j) = _
    rw [upperRightBlock_mul_eq_add_add, fj_matrix_add, fj_matrix_add, res_add hu ?_ (exists_int_congr_coordinate hv hex (TT_anti (by omega) hE) j),
      residue_coordinate_eq_zero hv hu hE, add_zero, res_add hu (exists_int_congr_coordinate hv hex h1 j) (exists_int_congr_coordinate hv hex h1' j)]
    obtain ⟨a, ha⟩ := exists_int_congr_coordinate hv hex h1 j
    obtain ⟨b, hb⟩ := exists_int_congr_coordinate hv hex h1' j
    exact ⟨_, cong_add ha hb⟩
  · intro t
    choose n hn using fun j => ZMod.intCast_surjective (t j)
    obtain ⟨B, hB, hf⟩ := exists_matrix_coordinates_eq (w := w) (l := l) (m := m) hv n
    refine ⟨B, (mem_unip hJ B).2 hB, fun j => ?_⟩
    show res w l m (fj w l m (upperRightBlock₂ (blockUnipotent B).val) j) = _
    rw [upperRightBlock_blockUnipotent_val, hf, res_eq hu (n := n j) (by simp [CongruentIntModPow]), hn]
  · intro B hB
    have hT' := (mem_unip hJ B).1 hB
    rw [mem_unip hJ, TT_smul hv]
    constructor
    · intro h0
      refine blockFiltration_of_coordinates_le hv fun j => small_of_res hv hu (exists_int_congr_coordinate hv hex hT' j) ?_
      have := h0 j
      simpa only [upperRightBlock_blockUnipotent_val] using this
    · intro h2 j
      show res w l m (fj w l m (upperRightBlock₂ (blockUnipotent B).val) j) = 0
      rw [upperRightBlock_blockUnipotent_val]
      exact residue_coordinate_eq_zero hv hu h2 j
  · intro B hB
    have h2 : TT w (2 * m) B := ⟨fun i j => (hB i j).trans (WithZero.exp_le_exp.2 (by omega)), hB 1 0⟩
    refine ⟨(mem_unip hJ B).2 (TT_anti (by omega) h2), fun j => ?_⟩
    show res w l m (fj w l m (upperRightBlock₂ (blockUnipotent B).val) j) = 0
    rw [upperRightBlock_blockUnipotent_val]
    exact residue_coordinate_eq_zero hv hu h2 j

end ArithmeticGroupCohomology
end
end
