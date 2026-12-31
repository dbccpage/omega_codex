import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Statements

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction.DualVector₂
open Matrix MvPowerSeries IsLocalRing ProPGrothendieck.PowerSeriesLayers
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
section
variable {A : Type} [CommRing A] {h k : ℕ} (a b c : Fin h ⊕ Fin h → A) (t : A)
theorem mu_add_right₃ : mu a (b + c) = mu a b + mu a c := by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_add_left₃ : mu (a + b) c = mu a c + mu b c := by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sr : mu a (t • b) = t * mu a b := by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sl : mu (t • a) b = t * mu a b := by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sub_right₂ : mu a (b - c) = mu a b - mu a c := by simp only [mu, Pi.sub_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sub_left₂ : mu (a - b) c = mu a c - mu b c := by simp only [mu, Pi.sub_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_antisymm₂ : mu a b = -mu b a := by simp only [mu, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_self₄ : mu a a = 0 := Finset.sum_eq_zero fun _ _ => by ring
theorem mu_zero_left₂ : mu 0 a = 0 := by simp [mu]
def du (i : Fin h ⊕ Fin h) : Fin h ⊕ Fin h → A := Sum.elim (fun j => Pi.single (.inr j) 1) (fun j => Pi.single (.inl j) (-1)) i
theorem mu_dualVector (i) : mu a (du i) = a i := by
  rcases i with j | j <;> simp [mu, du, Pi.single_apply]
end
section
variable {K : Type} [Field K] {R : ValuationSubring K} {m n : Type}
theorem exists_map_subtype_eq_of_integral {b : Matrix m n K} (h : IsIntegralMatrix₁₃ R b) : ∃ c : Matrix m n R, c.map R.subtype = b := ⟨of fun i j => ⟨b i j, h i j⟩, rfl⟩
theorem integral_map_subtype (c : Matrix m n R) : IsIntegralMatrix₁₃ R (c.map R.subtype) := fun i j => (c i j).2
theorem small_map_subtype_iff_map_residue_eq_zero (c : Matrix m n R) : MatrixEntryCondition R (c.map R.subtype) ↔ c.map (residue R) = 0 := by
  simp only [MatrixEntryCondition, ← Matrix.ext_iff, map_apply, Matrix.zero_apply, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl
theorem integral_of_small_sub_of_integral {a b : Matrix m n K} (h : MatrixEntryCondition R (a - b)) (k : IsIntegralMatrix₁₃ R b) : IsIntegralMatrix₁₃ R a := fun i j => by
  simpa using add_mem (R.mem_of_valuation_le_one _ (h i j).le) (k i j)
theorem charZero_of_fo {r : ℕ} {Ω : Matrix (Fin r) (Fin r) K} (f : IsUnimodularAlternatingForm R Ω) : CharZero (ResidueField R) ∧ CharZero K := by
  refine ⟨charZero_of_inj_zero fun n o => by_contra fun w => ?_, charZero_of_inj_zero fun n o => by_contra fun w => by simpa [o] using f.2.2.2.2 n w⟩
  rw [← map_natCast (residue R), residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at o
  exact o.ne (f.2.2.2.2 n w)
end
variable {p : ℕ} [Fact p.Prime] {h : ℕ}
theorem ge_inj : Function.Injective (ge p h) := IsFractionRing.injective _ _
theorem ge_ne {a : IR.SurfacePowerSeriesRing p h} (n : a ≠ 0) : ge p h a ≠ 0 := (map_ne_zero_iff _ ge_inj).2 n
theorem exists_valuationSubring_div_mem_iff_order_le : ∃ R : ValuationSubring (LayerCoefficientField p h), ∀ a b, b ≠ 0 → (ge p h a / ge p h b ∈ R ↔ b.order ≤ a.order) := by
  refine ⟨{ carrier := {x | ∃ a b, b ≠ 0 ∧ b.order ≤ a.order ∧ x = ge p h a / ge p h b}
            mul_mem' := ?_, one_mem' := ⟨1, 1, one_ne_zero, le_rfl, by simp⟩, add_mem' := ?_, zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩, neg_mem' := ?_, mem_or_inv_mem' := fun x => ?_ },
    fun a b n => ⟨fun ⟨c, d, m, l, e⟩ => ?_, fun l => ⟨a, b, n, l, rfl⟩⟩⟩
  · rintro _ _ ⟨a, b, n, l, rfl⟩ ⟨c, d, m, k, rfl⟩
    exact ⟨a * c, b * d, mul_ne_zero n m, by rw [order_mul, order_mul]; exact add_le_add l k, by simp [div_mul_div_comm]⟩
  · rintro _ _ ⟨a, b, n, l, rfl⟩ ⟨c, d, m, k, rfl⟩
    refine ⟨a * d + b * c, b * d, mul_ne_zero n m, le_trans (le_min ?_ ?_) min_order_le_add, by simp [div_add_div _ _ (ge_ne n) (ge_ne m)]⟩ <;> rw [order_mul, order_mul] <;> gcongr
  · rintro _ ⟨a, b, n, l, rfl⟩
    exact ⟨-a, b, n, by rwa [order_neg], by simp [neg_div]⟩
  · obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (IR.SurfacePowerSeriesRing p h) x
    rcases le_or_gt b.order a.order with l | l
    · exact .inl ⟨a, b, nonZeroDivisors.ne_zero n, l, rfl⟩
    · exact .inr ⟨b, a, by rintro rfl; simp at l, l.le, by simp⟩
  · rw [div_eq_div_iff (ge_ne n) (ge_ne m), ← map_mul, ← map_mul] at e
    have := congrArg order (ge_inj e)
    rw [order_mul, order_mul] at this
    rw [← ENat.add_le_add_iff_right (k := d.order) (by simpa [order_eq_top_iff] using m), this, add_comm]
    gcongr
theorem ord_X (i) : (X i : IR.SurfacePowerSeriesRing p h).order = 1 := by
  classical
  simp [X, order_monomial]
theorem X_ne_zero (i) : (X i : IR.SurfacePowerSeriesRing p h) ≠ 0 := fun z => by simpa [z] using ord_X (p := p) i
theorem mu_mem {K : Type} [Field K] (R : ValuationSubring K) {a b : Fin h ⊕ Fin h → K} (u : ∀ i, a i ∈ R) (v : ∀ i, b i ∈ R) : mu a b ∈ R :=
  sum_mem fun _ _ => sub_mem (mul_mem (u _) (v _)) (mul_mem (u _) (v _))
theorem dualVector_mem_valuationSubring {K : Type} [Field K] (R : ValuationSubring K) (i j : Fin h ⊕ Fin h) : du i j ∈ R := by
  rcases i with i | i <;> simp only [du, Sum.elim_inl, Sum.elim_inr, Pi.single_apply] <;> split_ifs <;> simp
theorem val_one {K : Type} [Field K] (R : ValuationSubring K) {a b : K} (u : a ∈ R) (v : b ∈ R) (e : a * b = 1) : R.valuation a = 1 :=
  (R.valuation_eq_one_iff ⟨a, u⟩).1 (IsUnit.of_mul_eq_one ⟨b, v⟩ (Subtype.ext e))
theorem exists_basis_of_mu_orthogonal_quotient {K : Type} [Field K] (R : ValuationSubring K) (o : Fin h) (ξ : Fin h ⊕ Fin h → K) (x1 : ξ (.inl o) = 1) (xR : ∀ j, ξ j ∈ R) : ∃ (s : Matrix _ (Fin (2 * h - 2)) K) (π Ω : Matrix _ _ K), IsIntegralMatrix₁₃ R s ∧ IsIntegralMatrix₁₃ R π ∧ IsIntegralMatrix₁₃ R Ω ∧
    Ωᵀ = -Ω ∧ R.valuation Ω.det = 1 ∧ π * s = 1 ∧ π *ᵥ ξ = 0 ∧ (∀ w, mu ξ w = 0 ↔ ∃ t : K, w = s *ᵥ (π *ᵥ w) + t • ξ) ∧ ∀ v w, v ⬝ᵥ Ω *ᵥ w = mu (s *ᵥ v) (s *ᵥ w) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (2 * h - 2) ≃ {j : Fin h ⊕ Fin h // j ∉ ({.inl o, .inr o} : Finset _)}) := Fintype.card_eq.1 (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair (by simp)]; simp [two_mul])
  have e1 : ∀ k, (e k).1 ≠ .inl o ∧ (e k).1 ≠ .inr o := fun k => by simpa using (e k).2
  have cs : ∀ j, j = .inl o ∨ j = .inr o ∨ ∃ k, (e k).1 = j := fun j => or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ⟨e.symm ⟨j, by simp [a, b]⟩, by simp⟩
  let E : (Fin (2 * h - 2) → K) →ₗ[K] Fin h ⊕ Fin h → K := LinearMap.pi fun j => if m : j ∉ ({.inl o, .inr o} : Finset _) then LinearMap.proj (e.symm ⟨j, m⟩) else 0
  have E1 : ∀ v k, E v (e k) = v k := fun v k => by simp only [E, LinearMap.pi_apply, dif_pos (e k).2]; simp
  have E2 : ∀ v, E v (.inl o) = 0 := fun v => by simp [E]
  have E3 : ∀ v, E v (.inr o) = 0 := fun v => by simp [E]
  let S : (Fin (2 * h - 2) → K) →ₗ[K] Fin h ⊕ Fin h → K :=
    ⟨⟨fun v => E v - mu ξ (E v) • du (.inl o), fun _ _ => by simp only [map_add, mu_add_right₃, add_smul]; abel⟩, fun _ _ => by simp only [map_smul, mu_sr, RingHom.id_apply, smul_sub, mul_smul]⟩
  have hS : ∀ v, S v = E v - mu ξ (E v) • du (.inl o) := fun _ => rfl
  have S1 : ∀ v k, S v (e k) = v k := fun v k => by simp [hS, E1, du, (e1 k).2]
  have S2 : ∀ v, S v (.inl o) = 0 := fun v => by simp [hS, E2, du]
  have S3 : ∀ v, mu ξ (S v) = 0 := fun v => by simp [hS, mu_sub_right₂, mu_sr, mu_dualVector, x1]
  have SR : ∀ v, (∀ k, v k ∈ R) → ∀ j, S v j ∈ R := fun v m j => by
    have : ∀ j, E v j ∈ R := fun j => by rcases cs j with rfl | rfl | ⟨k, rfl⟩ <;> simp [E1, E2, E3, m]
    exact sub_mem (this j) (mul_mem (mu_mem R xR this) (dualVector_mem_valuationSubring R _ _))
  let Q : (Fin h ⊕ Fin h → K) →ₗ[K] Fin (2 * h - 2) → K := LinearMap.pi fun k => LinearMap.proj (e k).1 - ξ (e k) • LinearMap.proj (.inl o)
  have hQ : ∀ w k, Q w k = w (e k) - ξ (e k) * w (.inl o) := fun _ _ => rfl
  have sg : ∀ {α : Type} [DecidableEq α] (a b : α), Pi.single (M := fun _ => K) a 1 b ∈ R := fun a b => by rw [Pi.single_apply]; split_ifs <;> simp
  let B : LinearMap.BilinForm (K) (Fin (2 * h - 2) → K) := LinearMap.mk₂ _ (fun v w => mu (S v) (S w)) (by simp [mu_add_left₃]) (by simp [mu_sl]) (by simp [mu_add_right₃]) (by simp [mu_sr])
  have hB : ∀ v w, v ⬝ᵥ B.toMatrix' *ᵥ w = mu (S v) (S w) := fun v w => by rw [← toBilin'_apply', toBilin'_toMatrix']; rfl
  have BR : IsIntegralMatrix₁₃ R B.toMatrix' := fun i j => mu_mem R (SR _ (sg i)) (SR _ (sg j))
  have dt : ∀ a : Matrix (Fin (2 * h - 2)) (Fin (2 * h - 2)) _, IsIntegralMatrix₁₃ R a → a.det ∈ R := fun a m => by
    obtain ⟨a, rfl⟩ := exists_map_subtype_eq_of_integral m
    exact (R.subtype.map_det a) ▸ a.det.2
  refine ⟨S.toMatrix', Q.toMatrix', B.toMatrix', fun j k => SR _ (sg k) j, fun k j => sub_mem (sg j _) (mul_mem (xR _) (sg j _)), BR, Matrix.ext fun i j => mu_antisymm₂ _ _,
    val_one R (dt _ BR) (dt (of fun k' k => du (e k).1 (e k').1) fun _ _ => dualVector_mem_valuationSubring R _ _) ?_, ?_, ?_, fun w => ?_, by simpa using hB⟩
  · rw [← det_mul, ← det_one (n := Fin (2 * h - 2))]
    refine congrArg _ (Matrix.ext fun i k => ?_)
    have : E (fun k' => du (e k).1 (e k').1) = du (e k).1 := funext fun j => by
      have d : ∀ a : Fin h ⊕ Fin h, a ≠ .inl o ∧ a ≠ .inr o → du (A := K) a (.inl o) = 0 ∧ du (A := K) a (.inr o) = 0 := fun a m => by
        rcases a with a | a
        · exact ⟨by simp [du], Pi.single_eq_of_ne (by simpa using m.1.symm) _⟩
        · exact ⟨Pi.single_eq_of_ne (by simpa using m.2.symm) _, by simp [du]⟩
      rcases cs j with rfl | rfl | ⟨k, rfl⟩
      · rw [E2, (d _ (e1 k)).1]
      · rw [E3, (d _ (e1 k)).2]
      · rw [E1]
    have b := hB (Pi.single i 1) fun k' => du (e k).1 (e k').1
    rw [hS (fun k' => du (e k).1 (e k').1), this, mu_sub_right₂, mu_sr, mu_dualVector, mu_dualVector, mu_dualVector, S1, S2, single_dotProduct, one_mul, mul_zero, sub_zero] at b
    exact b.trans (by rw [Pi.single_apply, one_apply]; exact if_congr eq_comm rfl rfl)
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun v => funext fun k => by simp [hQ, S1, S2])
  · rw [LinearMap.toMatrix'_mulVec]; exact funext fun k => by simp [hQ, x1]
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    refine ⟨fun z => ⟨w (.inl o), ?_⟩, fun ⟨t, z⟩ => by rw [z]; simp [mu_add_right₃, mu_sr, mu_self₄, S3]⟩
    rw [← sub_eq_zero]
    generalize hd : w - (S (Q w) + w (.inl o) • ξ) = d
    have a : d = d (.inr o) • du (.inl o) := funext fun j => by
      rcases cs j with rfl | rfl | ⟨k, rfl⟩
      · simp [← hd, du, S2, x1]
      · simp [du]
      · simp [← hd, du, S1, hQ, (e1 k).2, mul_comm]
    have b : mu ξ d = 0 := by simp [← hd, mu_sub_right₂, mu_add_right₃, mu_sr, mu_self₄, S3, z]
    rw [a, mu_sr, mu_dualVector, x1, mul_one] at b
    rw [a, b, zero_smul]
theorem dualVectorStatement_holds : FourthLayerStatement := by
  intro p _ h _ h2
  obtain ⟨R, val⟩ := exists_valuationSubring_div_mem_iff_order_le (p := p) (h := h)
  let o : Fin h := ⟨0, by omega⟩
  have x0 : ge p h (X (.inl o)) ≠ 0 := ge_ne (X_ne_zero _)
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = fun j => ge p h (X j) / ge p h (X (.inl o)) := ⟨_, rfl⟩
  have xe : ge p h ∘ X = ge p h (X (.inl o)) • ξ := hξ ▸ funext fun j => (mul_div_cancel₀ _ x0).symm
  obtain ⟨s, π, Ω, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := exists_basis_of_mu_orthogonal_quotient R o ξ (hξ ▸ div_self x0) fun j => hξ ▸ (val _ _ (X_ne_zero _)).2 (by rw [ord_X, ord_X])
  refine ⟨⟨R, s, π, Ω, val, ⟨a1, a2, by omega, a3, a4, a5, fun n n0 => ?_⟩, ⟨a6, by rw [xe, mulVec_smul, a7, smul_zero], fun w => ?_⟩, a9⟩⟩
  · have c : constantCoeff (n : IR.SurfacePowerSeriesRing p h) ≠ 0 := by simpa using n0
    have n1 : (n : IR.SurfacePowerSeriesRing p h) ≠ 0 := fun z => c (by simp [z])
    refine val_one R (natCast_mem R n) ((val 1 n n1).2 ((order_le (d := 0) c).trans (by simp))) ?_
    rw [← map_natCast (ge p h), map_one, mul_one_div_cancel (ge_ne n1)]
  · rw [xe, mu_sl, mul_eq_zero_iff_left x0, a8]
    exact ⟨fun ⟨t, e⟩ => ⟨t / ge p h (X (.inl o)), by rwa [smul_smul, div_mul_cancel₀ _ x0]⟩, fun ⟨t, e⟩ => ⟨_, by rwa [smul_smul] at e⟩⟩
end ProPGrothendieck.VirtuallySolubleAction.DualVector₂
