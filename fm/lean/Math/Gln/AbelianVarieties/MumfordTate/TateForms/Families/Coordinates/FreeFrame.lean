import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.TaylorMap

open Complex Matrix Filter NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem generator_pow_mem_regular (i : ℕ) : aa Φ i ∈ RegK Φ K := by
  have e : aa Φ i = (fun τ : Φ.T => Φ.a τ) ^ i := by funext τ; simp [aa]
  rw [e, RegK]; exact pow_mem (Subring.subset_closure (Set.mem_union_right _ (Set.mem_insert _ _))) _

theorem towerRing_le_baseChange (X : Tow Φ K N) : X.S ≤ TowerCoordinateSubring X := by
  intro f hf; rw [TowerCoordinateSubring]; exact Subring.subset_closure (Set.mem_union_left _ hf)

theorem frm_mem (h : Std Φ K l) {X : Tow Φ K N} (B : X.Frame t s) (m : ℕ) {δ : ℕ} (x : X.G × Fin δ) : frm B m x ∈ TowerCoordinateSubring X := by
  have hS : bd Φ ^ m * (B.b x.1).1 * aa Φ x.2 ∈ X.S :=
    X.S.mul_mem (X.S.mul_mem (X.S.pow_mem (X.le (pol_le (bd_mem h))) _) (B.b x.1).2) (X.le (generator_pow_mem_regular _))
  exact towerRing_le_baseChange X hS

theorem exists_nat_mul_isIntegral_of_mem_field (h : Std Φ K l) (a : K) : ∃ c : ℕ, c ≠ 0 ∧ IsIntegral ℤ ((c : ℂ) * a) := by
  haveI := h.fin
  have h1 : IsIntegral ℚ (a : ℂ) := (Algebra.IsIntegral.isIntegral a).map K.val
  have h2 : IsAlgebraic ℤ (a : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1.isAlgebraic
  obtain ⟨y, hy, hi⟩ := h2.exists_integral_multiple
  have hi' : IsIntegral ℤ ((y : ℂ) * a) := by rwa [zsmul_eq_mul] at hi
  refine ⟨y.natAbs, Int.natAbs_ne_zero.2 hy, ?_⟩
  rcases le_or_gt 0 y with hy0 | hy0
  · rwa [← Int.cast_natCast, Int.natAbs_of_nonneg hy0]
  · have e : ((y.natAbs : ℕ) : ℂ) = -(y : ℂ) := by
      rw [← Int.natAbs_neg, ← Int.cast_natCast, Int.natAbs_of_nonneg (neg_nonneg.2 hy0.le), Int.cast_neg]
    rw [e, neg_mul]; exact hi'.neg

theorem exists_nat_mul_coordinateEval_mem (h : Std Φ K l) (P : MvPolynomial (Fin n) K) : ∃ c : ℕ, c ≠ 0 ∧ (c : BaseFunction Φ) * yK Φ K P ∈ Pol Φ K := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc, hi⟩ := exists_nat_mul_isIntegral_of_mem_field h a
    refine ⟨c, hc, ?_⟩
    have e : (c : BaseFunction Φ) * yK Φ K (.C a) = fun _ => (c : ℂ) * a := by funext τ; simp [yK, cst]
    rw [e, Pol]
    exact Subring.subset_closure (Set.mem_union_left _ ⟨_, mem_localizedIntegers_one_iff.2 ⟨K.mul_mem (natCast_mem K c) a.2, hi⟩, rfl⟩)
  | add p q hp hq =>
    obtain ⟨c, hc, hm⟩ := hp
    obtain ⟨d, hd, hn⟩ := hq
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have e : ((c * d : ℕ) : BaseFunction Φ) * yK Φ K (p + q) = (d : BaseFunction Φ) * ((c : BaseFunction Φ) * yK Φ K p) + (c : BaseFunction Φ) * ((d : BaseFunction Φ) * yK Φ K q) := by
      rw [map_add]; push_cast; ring
    rw [e]
    exact (Pol Φ K).add_mem ((Pol Φ K).mul_mem (natCast_mem _ _) hm) ((Pol Φ K).mul_mem (natCast_mem _ _) hn)
  | mul_X p i hp =>
    obtain ⟨c, hc, hm⟩ := hp
    refine ⟨c, hc, ?_⟩
    have e : (c : BaseFunction Φ) * yK Φ K (p * .X i) = ((c : BaseFunction Φ) * yK Φ K p) * yy Φ i := by
      rw [map_mul, mul_assoc]; congr 2; simp [yK]
    rw [e]
    refine (Pol Φ K).mul_mem hm ?_
    rw [Pol]; exact Subring.subset_closure (Set.mem_union_right _ ⟨i, rfl⟩)

theorem exists_nat_mul_coordinateEval_mem_forall (h : Std Φ K l) {β : Type} [Fintype β] (p : β → MvPolynomial (Fin n) K) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ x, (c : BaseFunction Φ) * yK Φ K (p x) ∈ Pol Φ K := by
  classical
  choose c hc hm using fun x => exists_nat_mul_coordinateEval_mem h (p x)
  refine ⟨∏ x, c x, Finset.prod_ne_zero_iff.2 fun x _ => hc x, fun x => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ x), Nat.cast_mul, mul_comm ((c x : ℕ) : BaseFunction Φ), mul_assoc]
  exact (Pol Φ K).mul_mem (natCast_mem _ _) (hm x)

theorem polynomialSubring_le_range_coordinateEval : Pol Φ K ≤ (yK Φ K).range := by
  rw [Pol]; refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro f ⟨c, hc, rfl⟩
    exact ⟨.C ⟨c, (mem_localizedIntegers_one_iff.1 hc).1⟩, by funext τ; simp [yK, cst]⟩
  · rintro f ⟨i, rfl⟩
    exact ⟨.X i, by simp [yK]⟩

theorem galois_frame_linearIndependent_over_regular (h : Std Φ K l) {X : Tow Φ K N} (B : X.Frame t s) {φ : X.S →+* ℂ} (T : B.Tame X φ)
    (r : X.G → X.S) (hr : ∀ a, (r a).1 ∈ RegK Φ K) (h0 : ∑ a, r a * B.b a = 0) : r = 0 := by
  haveI : IsDomain X.S := isDomain_of_le_analyticSubring h.fam (fun f hf => X.an f hf)
  classical
  unfold Tow.Frame.Tame at T
  obtain ⟨-, M, hM, -⟩ := T
  let Nm : Matrix X.G X.G X.S := Matrix.of fun σ a => σ.1 (B.b a)
  have hN : Nm *ᵥ r = 0 := by
    funext σ
    have e := congrArg σ.1 h0
    simp only [map_sum, map_mul, map_zero] at e
    show ∑ a, σ.1 (B.b a) * r a = 0
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [((X.fixed (r a)).2 (hr a)) σ.1 σ.2, mul_comm]
  have hdet : Nm.det ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have e : (Matrix.of fun (σ : X.G) a => φ (σ.1 (B.b a))).det = φ Nm.det := by
      rw [RingHom.map_det]; rfl
    rw [e, hz, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hN

theorem free_frame_of_independent_of_span {k V S β : Type} [Field k] [CommRing S] [IsDomain S] [Fintype β] [DecidableEq β]
    (y : MvPolynomial V k →+* S) (fr : β → S) (hind : ∀ p : β → _, ∑ i, y (p i) * fr i = 0 → p = 0)
    (hh : S) (hh0 : hh ≠ 0) (hg : ∀ f, ∃ q ≠ 0, ∃ p : β → _, y q * (hh * f) = ∑ i, y (p i) * fr i) : Fre y fr := by
  refine ⟨hind, fun f => ?_⟩
  choose q hq p hp using fun i => hg (fr i)
  have hQ : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hq i
  let A : Matrix β β (MvPolynomial V k) := Matrix.of fun i i' => (∏ j ∈ Finset.univ.erase i, q j) * p i i'
  have hA : ∀ i, y (∏ j, q j) * (hh * fr i) = ∑ i', y (A i i') * fr i' := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i), map_mul, mul_comm (y (q i)), mul_assoc, hp i,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [A, Matrix.of_apply, map_mul]; ring
  have hdet : A.det ≠ 0 := by
    intro hz
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hz
    apply hv
    have key : hh * ∑ i, y ((∏ j, q j) * v i) * fr i = 0 := by
      calc hh * ∑ i, y ((∏ j, q j) * v i) * fr i = ∑ i, y (v i) * (y (∏ j, q j) * (hh * fr i)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_mul]; ring
        _ = ∑ i, y (v i) * ∑ i', y (A i i') * fr i' := Finset.sum_congr rfl fun i _ => by rw [hA i]
        _ = ∑ i', y ((v ᵥ* A) i') * fr i' := by
            simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ => ?_
            simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hAv]; simp
    have e := hind _ ((mul_eq_zero.1 key).resolve_left hh0)
    funext i
    exact (mul_eq_zero.1 (congrFun e i)).resolve_left hQ
  have hadj : ∀ j, y A.det * fr j = y (∏ i, q i) * hh * ∑ i, y (A.adjugate j i) * fr i := by
    intro j
    have e : ∀ i', (A.adjugate * A) j i' = if j = i' then A.det else 0 := by
      intro i'; rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    calc y A.det * fr j = ∑ i', y ((A.adjugate * A) j i') * fr i' := by
          rw [Finset.sum_eq_single j (fun i' _ hi' => by rw [e, if_neg (Ne.symm hi'), map_zero, zero_mul]) (by simp), e,
            if_pos rfl]
      _ = ∑ i, y (A.adjugate j i) * ∑ i', y (A i i') * fr i' := by
          simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [← hA i]; ring
  obtain ⟨q0, hq0, p0, hp0⟩ := hg f
  refine ⟨q0 * A.det, mul_ne_zero hq0 hdet, fun i' => (∏ i, q i) * ∑ i, p0 i * A.adjugate i i', ?_⟩
  apply mul_left_cancel₀ hh0
  calc hh * (y (q0 * A.det) * f) = y A.det * (y q0 * (hh * f)) := by rw [map_mul]; ring
    _ = ∑ i, y (p0 i) * (y A.det * fr i) := by
        rw [hp0, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, y (p0 i) * (y (∏ i, q i) * hh * ∑ i', y (A.adjugate i i') * fr i') :=
        Finset.sum_congr rfl fun i _ => by rw [hadj i]
    _ = hh * ∑ i', y ((∏ i, q i) * ∑ i, p0 i * A.adjugate i i') * fr i' := by
        simp only [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring

theorem baseChange_towerRing_free_frame (h : Std Φ K l) {X : Tow Φ K N} (B : X.Frame t s) (m : ℕ) {δ : ℕ} (b : Bas Φ K δ) {φ : X.S →+* ℂ} (T : B.Tame X φ) :
    Fre ((yK Φ K).codRestrict (TowerCoordinateSubring X) (coordinateEval_mem_baseChange_towerRing X)) fun x : X.G × Fin δ => ⟨_, frm_mem h B m x⟩ := by
  classical
  haveI := sk_dom h X
  have hind : ∀ p : X.G × Fin δ → MvPolynomial (Fin n) K,
      ∑ x, ((yK Φ K).codRestrict (TowerCoordinateSubring X) (coordinateEval_mem_baseChange_towerRing X)) (p x) * (⟨_, frm_mem h B m x⟩ : TowerCoordinateSubring X) = 0 → p = 0 := by
    intro p hp
    have h1 : ∑ x, yK Φ K (p x) * frm B m x = 0 := by
      have e := congrArg (TowerCoordinateSubring X).subtype hp
      rw [map_sum, map_zero] at e
      exact e
    obtain ⟨c, hc, hcm⟩ := exists_nat_mul_coordinateEval_mem_forall h p
    have hmem : ∀ a, ∑ i, ((c : BaseFunction Φ) * yK Φ K (p (a, i))) * (bd Φ ^ m * aa Φ i) ∈ RegK Φ K := fun a =>
      Subring.sum_mem _ fun i _ => (RegK Φ K).mul_mem (pol_le (hcm _))
        ((RegK Φ K).mul_mem ((RegK Φ K).pow_mem (pol_le (bd_mem h)) _) (generator_pow_mem_regular i))
    let r : X.G → X.S := fun a => ⟨_, X.le (hmem a)⟩
    have h2 : ∑ a, r a * B.b a = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, ZeroMemClass.coe_zero]
      calc ∑ a, (∑ i, ((c : BaseFunction Φ) * yK Φ K (p (a, i))) * (bd Φ ^ m * aa Φ i)) * (B.b a).1
          = (c : BaseFunction Φ) * ∑ x, yK Φ K (p x) * frm B m x := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [frm]; ring
        _ = 0 := by rw [h1, mul_zero]
    have h3 := galois_frame_linearIndependent_over_regular h B T r (fun a => hmem a) h2
    funext x
    obtain ⟨a, i⟩ := x
    have h4 : ∑ i, yK Φ K (p (a, i)) * aa Φ i = 0 := by
      have e : (c : BaseFunction Φ) * bd Φ ^ m * ∑ i, yK Φ K (p (a, i)) * aa Φ i = 0 := by
        have e0 := congrArg (fun r => (r a).1) h3
        simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at e0
        rw [← e0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      funext τ
      have e1 := congrFun e τ
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, Finset.sum_apply, Pi.zero_apply] at e1 ⊢
      have hne : (c : ℂ) * bd Φ τ ^ m ≠ 0 := mul_ne_zero (by exact_mod_cast hc) (pow_ne_zero _ (bd_ne h.fam τ))
      exact (mul_eq_zero.1 e1).resolve_left hne
    exact congrFun (b.1 (fun i => p (a, i)) h4) i
  let Gd : BaseFunction Φ → Prop := fun f => ∃ q ≠ 0, ∃ p : X.G × Fin δ → MvPolynomial (Fin n) K,
    yK Φ K q * f = ∑ x, yK Φ K (p x) * frm B m x
  have gd0 : Gd 0 := ⟨1, one_ne_zero, 0, by simp⟩
  have gdadd : ∀ f f', Gd f → Gd f' → Gd (f + f') := by
    rintro f f' ⟨q, hq, p, hp⟩ ⟨q', hq', p', hp'⟩
    refine ⟨q * q', mul_ne_zero hq hq', fun x => q' * p x + q * p' x, ?_⟩
    calc yK Φ K (q * q') * (f + f') = yK Φ K q' * (yK Φ K q * f) + yK Φ K q * (yK Φ K q' * f') := by rw [map_mul]; ring
      _ = _ := by
        rw [hp, hp', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [map_add, map_mul, map_mul]; ring
  obtain ⟨d0, hd0⟩ := polynomialSubring_le_range_coordinateEval (bd_mem h)
  have hd0ne : d0 ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := h.fam.dom.2.1.nonempty
    exact bd_ne h.fam ⟨z, hz⟩ (by rw [← hd0, map_zero]; rfl)
  have gdterm : ∀ (f : X.S) a, Gd ((B.co f a).1 * (B.b a).1) := by
    intro f a
    obtain ⟨u, P, hP⟩ := b.2 _ (B.mem f a)
    refine ⟨d0 ^ (u + m), pow_ne_zero _ hd0ne, fun x => if x.1 = a then P x.2 else 0, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun a' _ ha' => by simp [ha']) (by simp)]
    simp only [if_true, map_pow, hd0]
    calc bd Φ ^ (u + m) * ((B.co f a).1 * (B.b a).1) = bd Φ ^ m * (B.b a).1 * (bd Φ ^ u * (B.co f a).1) := by ring
      _ = _ := by rw [hP, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [frm]; ring
  have gdS : ∀ f : X.S, Gd (B.h.1 * f.1) := by
    intro f
    have e : B.h.1 * f.1 = ∑ a, (B.co f a).1 * (B.b a).1 := by
      have := congrArg Subtype.val (B.sum f)
      simpa only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul] using this
    rw [e]
    exact Finset.sum_induction _ Gd gdadd gd0 fun a _ => gdterm f a
  have gdSK : ∀ f : TowerCoordinateSubring X, Gd (B.h.1 * f.1) := by
    intro f
    obtain ⟨c, hc, hcf⟩ := sk_clear h X f.2
    obtain ⟨q, hq, p, hp⟩ := gdS ⟨_, hcf⟩
    refine ⟨q * (c : MvPolynomial (Fin n) K), mul_ne_zero hq (Nat.cast_ne_zero.2 hc), p, ?_⟩
    rw [← hp, map_mul, map_natCast]; ring
  have hh0 : (⟨B.h.1, towerRing_le_baseChange X B.h.2⟩ : TowerCoordinateSubring X) ≠ 0 := by
    intro e
    unfold Tow.Frame.Tame at T
    have hz : B.h = 0 := by
      apply Subtype.ext
      have e' := congrArg Subtype.val e
      simpa using e'
    have := (T.1 1).2
    rw [hz, map_zero, map_zero] at this
    exact this rfl
  refine free_frame_of_independent_of_span _ _ hind _ hh0 fun f => ?_
  obtain ⟨q, hq, p, hp⟩ := gdSK f
  refine ⟨q, hq, p, ?_⟩
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul]
  exact hp

end MumfordTateTateForms.LU
