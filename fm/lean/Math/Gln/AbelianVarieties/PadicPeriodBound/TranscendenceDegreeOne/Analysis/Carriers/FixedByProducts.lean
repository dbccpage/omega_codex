import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
open MumfordTateTateForms.N (mx)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ι κ μ ν : ExponentialSizeIndexSets c.b} {e e' e'' : BoxSides c.b c.V} {s s' s'' : ℕ → ℕ} {h h' : c.IntegralMapPair}
theorem nil_bd (m : SignedMove) (B : Mx g ℤ) (μ : Fin (g + g) → ℤ) : ∃ C : ℕ, ∀ (J : ℕ) [NeZero J] (x y : LtJ g δ J), |m.nil B μ x y| ≤ C := by
  induction m with
  | nil => exact ⟨0, fun _ _ _ _ => by simp [nil_nil]⟩
  | cons a m b =>
    obtain ⟨C, b⟩ := b
    obtain ⟨C', d⟩ := (Set.finite_range fun p : LetterRow g δ × LetterRow g δ => (a.1 * (fill μ p.1 p.2 + fill (μ ᵥ* B.map (↑)) p.2 p.1)).natAbs).bddAbove
    refine ⟨C' + C, fun J _ x y => ?_⟩
    rw [nil_cons, Matrix.add_apply, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (b J x y))
    rw [Matrix.smul_apply, arr, smul_eq_mul]
    split_ifs
    · rw [← Int.natCast_natAbs]; exact_mod_cast d ⟨(x.1, y.1), rfl⟩
    · simp
theorem cl_mul {R : Type} [Ring R] {S : Set R} (z : ∀ a ∈ S, ∀ b ∈ S, a * b = 0) : ∀ a ∈ AddSubgroup.closure S, ∀ b ∈ AddSubgroup.closure S, a * b = 0 := fun a p _ q =>
  (AddSubgroup.closure_le (AddMonoidHom.mulLeft a).ker).2 (fun b r => (AddSubgroup.closure_le (AddMonoidHom.mulRight b).ker).2 (fun x w => z x w b r) p) q
theorem unit_family_congr (u : IntegralMapPairCondition h) (a : ∀ᶠ j in c.UU, ∀ t, h t j = h' t j) : IntegralMapPairCondition h' := (u.and a).mono fun _ a t => a.2 t ▸ a.1 t
theorem unitFamily_one : IntegralMapPairCondition (c := c) 1 := .of_forall fun j _ => ⟨isUnit_one, fun x y => by
  have : (1 : ℤ) ≤ l ^ (2 * c.ν j) := one_le_pow₀ (Nat.one_le_cast.2 c.std.1.pos)
  change |(1 : Matrix _ _ ℤ) x y| ≤ _
  rw [one_apply]; split_ifs <;> simp [this]⟩
variable {D : ℕ → ℕ} (u : Und v e D) {y : CarrierSpace v e} (f : Fam e y)
include f
theorem act_one (a : ∀ᶠ j in c.UU, ∀ t, h t j = 1) : u.act h (u.f y) = u.f y :=
  have n := unit_family_congr unitFamily_one (a.mono fun _ a t => (a t).symm)
  ((u.act_isometry_compatible h n).2.2.2 ⟨n, a.mono fun j a S _ t r i => by rw [a, Matrix.map_one _ Int.cast_zero Int.cast_one]; exact .one_left _⟩ y f).symm.trans
    (congrArg _ (transport_one₂ n a y))
theorem act_cut (n : IntegralMapPairCondition h) {p : ℕ → Prop} (a : ∀ᶠ j in c.UU, p j) : u.act h (u.f y) = u.act (fun t j => if p j then h t j else 1) (u.f y) := by
  have b : ∀ᶠ j in c.UU, ∀ t, (fun t j => if p j then 1 else h t j : c.IntegralMapPair) t j = 1 := a.mono fun _ a _ => if_pos a
  have d : (fun t j => if p j then 1 else h t j : c.IntegralMapPair) * (fun t j => if p j then h t j else 1) = h := by
    funext t j; by_cases z : p j <;> simp [z]
  have := (u.act_isometry_compatible _ (unit_family_congr unitFamily_one (b.mono fun _ a t => (a t).symm))).2.2.1 _ (u.f y) (unit_family_congr n (a.mono fun _ a _ => (if_pos a).symm)) (d.symm ▸ n)
  rwa [d, act_one u f b] at this
theorem act_congr (n : IntegralMapPairCondition h) (a : ∀ᶠ j in c.UU, ∀ t, h t j = h' t j) : u.act h (u.f y) = u.act h' (u.f y) := by
  rw [act_cut u f n a, act_cut u f (unit_family_congr n a) a]
  exact congrArg (u.act · _) (funext₂ fun t j => by split_ifs with z; exacts [z t, rfl])
omit f
variable {𝒩 : ∀ j, AddSubgroup (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ)} (z : ∀ᶠ j in c.UU, ∀ a ∈ 𝒩 j, ∀ b ∈ 𝒩 j, a * b = 0)
variable (𝒩) in
def Gd : AddSubgroup (∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) where
  carrier := {N | ∃ C : ℕ, ∀ᶠ j in c.UU, N j ∈ 𝒩 j ∧ ∀ x y, |N j x y| ≤ C * c.Q j ^ c.lam}
  zero_mem' := ⟨0, .of_forall fun _ => ⟨zero_mem _, fun _ _ => by simp⟩⟩
  add_mem' := fun ⟨C, a⟩ ⟨C', b⟩ => ⟨C + C', (a.and b).mono fun _ a => ⟨add_mem a.1.1 a.2.1, fun x y =>
    (abs_add_le _ _).trans ((add_le_add (a.1.2 x y) (a.2.2 x y)).trans_eq (by push_cast; ring))⟩⟩
  neg_mem' := fun ⟨C, a⟩ => ⟨C, a.mono fun _ a => ⟨neg_mem a.1, fun x y => (abs_neg _).trans_le (a.2 x y)⟩⟩
include z
theorem one_add_add_eq_mul {N N'} (a : N ∈ Gd 𝒩) (b : N' ∈ Gd 𝒩) : ∀ᶠ j in c.UU, 1 + (N + N') j = (1 + N j) * (1 + N' j) := by
  filter_upwards [z, a.choose_spec, b.choose_spec] with j z a b
  rw [add_mul, one_mul, mul_add, mul_one, z _ a.1 _ b.1, Pi.add_apply]; abel
theorem unit_family_of_mem_generated {N} (a : N ∈ Gd 𝒩) : IntegralMapPairCondition (c := c) fun _ j => 1 + N j := by
  obtain ⟨C, b⟩ := id a
  filter_upwards [one_add_add_eq_mul z a (neg_mem a), b, c.ν_eq, c.Q_top.eventually_ge_atTop (C + 1)] with j a b n q _
  refine ⟨.of_mul_eq_one _ (a.symm.trans (by simp)), fun x y => (abs_add_le _ _).trans ?_⟩
  have p : c.Q j ^ (c.lam + 1) ≤ l ^ (2 * c.ν j) := (Nat.pow_le_pow_right (by omega) (by have := c.lam_ge; omega)).trans n.1
  have r : 1 + C * c.Q j ^ c.lam ≤ l ^ (2 * c.ν j) := by rw [pow_succ] at p; nlinarith [Nat.one_le_pow c.lam (c.Q j) (by omega)]
  refine (add_le_add (?_ : _ ≤ (1 : ℤ)) (b.2 x y)).trans (by exact_mod_cast r)
  rw [one_apply]; split_ifs <;> simp
include f
theorem act_one_add_add_eq {N N'} (a : N ∈ Gd 𝒩) (b : N' ∈ Gd 𝒩) (p : u.act (fun _ j => 1 + N j) (u.f y) = u.f y) :
    u.act (fun _ j => 1 + (N + N') j) (u.f y) = u.act (fun _ j => 1 + N' j) (u.f y) :=
  have n := unit_family_of_mem_generated z (add_mem a b)
  have r : ∀ᶠ j in c.UU, ∀ t, _ = ((fun _ j => 1 + N j) * (fun _ j => 1 + N' j) : c.IntegralMapPair) t j := (one_add_add_eq_mul z a b).mono fun _ a _ => a
  (act_congr u f n r).trans (((u.act_isometry_compatible _ (unit_family_of_mem_generated z a)).2.2.1 _ _ (unit_family_of_mem_generated z b) (unit_family_congr n r)).trans (congrArg _ p))
def FixingMatrixSubgroup : AddSubgroup (∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) where
  carrier := {N | N ∈ Gd 𝒩 ∧ u.act (fun _ j => 1 + N j) (u.f y) = u.f y}
  zero_mem' := ⟨zero_mem _, act_one u f (.of_forall fun _ _ => add_zero _)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, (act_one_add_add_eq u f z a.1 b.1 a.2).trans b.2⟩
  neg_mem' a := ⟨neg_mem a.1, (act_one_add_add_eq u f z a.1 (neg_mem a.1) a.2).symm.trans (act_one u f (.of_forall fun _ _ => by simp))⟩
omit z
theorem fixed_by_product_of_moves {T : Type} [Fintype T] (m : T → SignedMove) (μ : T → ℕ → Fin (g + g) → ℤ) (a : ∀ t, (m t).IsAdmissibleMove δ ∧ IsFixedByMove₂ v e (m t) D y ∧
    (∀ i, Le' (c := c) 5 (|μ t · i|) (D ·)) ∧ ∀ t', ∀ x ∈ m t, ∀ x' ∈ m t', x.2.2 ≠ x'.2.1) (d : Le' (c := c) 0 (D ·) (c.Q · ^ c.lam)) :
    IntegralMapPairCondition (c := c) (fun _ j => 1 + ∑ t, (m t).nil Φ.E (μ t j)) ∧ u.act (fun _ j => 1 + ∑ t, (m t).nil Φ.E (μ t j)) (u.f y) = u.f y := by
  let 𝒩 := fun j => AddSubgroup.closure {N : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ | ∃ t x, N = (m t).nil Φ.E x}
  have z : ∀ᶠ j in c.UU, ∀ a ∈ 𝒩 j, ∀ b ∈ 𝒩 j, a * b = 0 := (eventually_all.2 fun t => mv_in (c := c) (a t).1).mono fun j i =>
    cl_mul (by rintro _ ⟨t, x, rfl⟩ _ ⟨t', x', rfl⟩; exact nil_mul (i t) (i t') ((a t').2.2.2 t))
  have G : ∀ t i (ε : ℤ), |ε| = 1 → (fun j => (m t).nil Φ.E (Φ.E⁻¹ *ᵥ Pi.single i ((ε * (Φ.E *ᵥ μ t j) i).toNat : ℤ))) ∈ FixingMatrixSubgroup u f z := fun t i ε n => by
    have p : Le' (c := c) 4 (fun j => (ε * (Φ.E *ᵥ μ t j) i).toNat) (D ·) := by
      filter_upwards [eventually_all.2 (a t).2.2.1, c.τ_top.eventually_ge_atTop (∑ x, (Φ.E i x).natAbs), c.τ_pos] with j p q o
      have r : ((ε * (Φ.E *ᵥ μ t j) i).toNat : ℤ) ≤ ∑ x, |Φ.E i x| * |μ t j x| :=
        (Int.toNat_eq_max _).trans_le ((max_le (le_abs_self _) (abs_nonneg _)).trans (by
          rw [abs_mul, n, one_mul]; simp only [← abs_mul]; exact Finset.abs_sum_le_sum_abs (fun x => Φ.E i x * μ t j x) _))
      have q : ∑ x, |(Φ.E i x : ℝ)| ≤ c.τ j := by simpa using (Nat.cast_le (α := ℝ)).2 q
      have r : ((ε * (Φ.E *ᵥ μ t j) i).toNat : ℝ) ≤ ∑ x, |(Φ.E i x : ℝ)| * |(μ t j x : ℝ)| := by exact_mod_cast r
      refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 o)
      rw [mul_assoc, ← pow_succ]
      refine (mul_le_mul_of_nonneg_right r (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)))
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by rw [mul_assoc, mul_comm]; exact mul_le_mul_of_nonneg_right (p x) (abs_nonneg _)
    obtain ⟨C, b⟩ := nil_bd (δ := δ) (m t) Φ.E (Φ.E⁻¹ *ᵥ Pi.single i 1)
    refine ⟨⟨C, ?_⟩, u.fix _ y _ i (a t).1 f (a t).2.1 p⟩
    filter_upwards [p, d, c.τ_pos] with j p d o
    refine ⟨AddSubgroup.subset_closure ⟨t, _, rfl⟩, fun x x' => ?_⟩
    have : ((ε * (Φ.E *ᵥ μ t j) i).toNat : ℝ) ≤ c.Q j ^ c.lam := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (Nat.one_le_cast.2 o))).trans (p.trans ((mul_one _).ge.trans (pow_zero (c.τ j : ℝ) ▸ d)))
    rw [← mul_one (Nat.cast _), ← smul_eq_mul _ (1 : ℤ), Pi.single_smul', mulVec_smul, nil_smul, Matrix.smul_apply, smul_eq_mul, abs_mul, mul_comm, Nat.abs_cast]
    exact mul_le_mul (b _ x x') (by exact_mod_cast this) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have H : (fun j => ∑ t, (m t).nil Φ.E (μ t j)) ∈ FixingMatrixSubgroup u f z := by
    convert sum_mem fun t (_ : t ∈ Finset.univ) => sum_mem fun i (_ : i ∈ Finset.univ) => sub_mem (G t i 1 abs_one) (G t i (-1) (by simp)) using 1
    funext j
    simp only [Finset.sum_apply, Pi.sub_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    let φ : (Fin (g + g) → ℤ) →+ Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ := .mk' (fun x => (m t).nil Φ.E (Φ.E⁻¹ *ᵥ x)) fun _ _ => by rw [mulVec_add, nil_add]
    change _ = ∑ i, (φ _ - φ _)
    simp only [← map_sub, ← map_sum, ← Pi.single_sub, one_mul, neg_mul, Int.toNat_sub_toNat_neg, Finset.univ_sum_single]
    change _ = (m t).nil Φ.E _
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 c.E_unit), one_mulVec]
  exact ⟨unit_family_of_mem_generated z H.1, H.2⟩

end TranscendenceDegreeOne.E.Ca
