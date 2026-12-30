import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Section
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaIntegrand.Support
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DeterminantOnCells
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitColumnExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertUnramifiedVector (norm_σ norm_e σe δv_ne two_δ_ne conjMatrix_apply conjMatrix_mul₄ σδ)

section bounds
variable {x : LocalCorrespondence.LF}

def HasNormLeResiduePow (E : ℕ) (a : x.K) : Prop := ‖a‖ ≤ (x.q : ℝ) ^ E

theorem q1 (x : LocalCorrespondence.LF) : (1 : ℝ) ≤ x.q := (ArtinGaloisProofs.IntegralExchange.q_one_lt x).le

theorem HasNormLeResiduePow.mono {E E' : ℕ} {a : x.K} (h : HasNormLeResiduePow E a) (he : E ≤ E') : HasNormLeResiduePow E' a :=
  le_trans h (pow_le_pow_right₀ (q1 x) he)

theorem HasNormLeResiduePow.zero (E : ℕ) : HasNormLeResiduePow E (0 : x.K) := by
  simp [HasNormLeResiduePow]

theorem HasNormLeResiduePow.one (E : ℕ) : HasNormLeResiduePow E (1 : x.K) := by
  simpa [HasNormLeResiduePow] using one_le_pow₀ (q1 x) (n := E)

theorem HasNormLeResiduePow.ite (E : ℕ) (P : Prop) [Decidable P] : HasNormLeResiduePow E (if P then 1 else 0 : x.K) := by
  split_ifs
  · exact HasNormLeResiduePow.one E
  · exact HasNormLeResiduePow.zero E

theorem HasNormLeResiduePow.add {E : ℕ} {a b : x.K} (ha : HasNormLeResiduePow E a) (hb : HasNormLeResiduePow E b) : HasNormLeResiduePow E (a + b) :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem HasNormLeResiduePow.neg {E : ℕ} {a : x.K} (ha : HasNormLeResiduePow E a) : HasNormLeResiduePow E (-a) := by
  simpa [HasNormLeResiduePow] using ha

theorem HasNormLeResiduePow.sub {E : ℕ} {a b : x.K} (ha : HasNormLeResiduePow E a) (hb : HasNormLeResiduePow E b) : HasNormLeResiduePow E (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem HasNormLeResiduePow.mul {E E' : ℕ} {a b : x.K} (ha : HasNormLeResiduePow E a) (hb : HasNormLeResiduePow E' b) : HasNormLeResiduePow (E + E') (a * b) := by
  unfold HasNormLeResiduePow
  rw [norm_mul, pow_add]
  exact mul_le_mul ha hb (norm_nonneg _) (by positivity)

theorem HasNormLeResiduePow.sum {ι : Type} (s : Finset ι) {E : ℕ} {f : ι → x.K} (h : ∀ i ∈ s, HasNormLeResiduePow E (f i)) : HasNormLeResiduePow E (∑ i ∈ s, f i) :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) h

theorem HasNormLeResiduePow.prod {ι : Type} (s : Finset ι) {E : ℕ} {f : ι → x.K} (h : ∀ i ∈ s, HasNormLeResiduePow E (f i)) :
    HasNormLeResiduePow (s.card * E) (∏ i ∈ s, f i) := by
  unfold HasNormLeResiduePow
  rw [norm_prod, mul_comm, pow_mul]
  exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) h).trans (Finset.prod_const _).le

theorem det_Le {ι : Type} [Fintype ι] [DecidableEq ι] {E : ℕ} {M : Matrix ι ι x.K} (h : ∀ i j, HasNormLeResiduePow E (M i j)) :
    HasNormLeResiduePow (Fintype.card ι * E) M.det := by
  rw [Matrix.det_apply]
  refine HasNormLeResiduePow.sum _ fun σ _ => ?_
  have := HasNormLeResiduePow.prod (Finset.univ : Finset ι) (f := fun i => M (σ i) i) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp only [hs, one_smul, Units.neg_smul]
  · exact this
  · exact this.neg

theorem adj_Le {ι : Type} [Fintype ι] [DecidableEq ι] {E : ℕ} {M : Matrix ι ι x.K} (h : ∀ i j, HasNormLeResiduePow E (M i j))
    (i j : ι) : HasNormLeResiduePow (Fintype.card ι * E) (adjugate M i j) := by
  rw [Matrix.adjugate_apply]
  refine det_Le fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; exact HasNormLeResiduePow.ite _ _
  · exact h a b

theorem exists_Le (a : x.K) : ∃ E, HasNormLeResiduePow E a :=
  (pow_unbounded_of_one_lt ‖a‖ (ArtinGaloisProofs.IntegralExchange.q_one_lt x)).imp fun _ h => h.le

theorem inv_bound {ι : Type} [Fintype ι] [DecidableEq ι] {E : ℕ} {U W : Matrix ι ι x.K} (hU : U.det = 1)
    (hUW : U * W = 1) (h : ∀ i j, HasNormLeResiduePow E (W i j)) (i j : ι) : HasNormLeResiduePow (Fintype.card ι * E) (U i j) := by
  have hd : W.det = 1 := by
    have := congrArg Matrix.det hUW
    rwa [det_mul, hU, one_mul, det_one] at this
  rw [← Matrix.inv_eq_left_inv hUW, Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  exact adj_Le h i j

end bounds

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}

theorem HasNormLeResiduePow.bar {E : ℕ} {a : Q.x.K} (h : HasNormLeResiduePow E a) : HasNormLeResiduePow E (Q.σ a) := by
  unfold HasNormLeResiduePow at h ⊢
  rwa [norm_σ]

theorem HasNormLeResiduePow.of_bar {E : ℕ} {a : Q.x.K} (h : HasNormLeResiduePow E (Q.σ a)) : HasNormLeResiduePow E a := by
  unfold HasNormLeResiduePow at h ⊢
  rwa [norm_σ] at h

abbrev tc (h : 2 * r < n) (c : Fin r) : Fin n := ⟨c.val, by omega⟩
abbrev bc (h : 2 * r < n) (c : Fin r) : Fin n := ⟨n - r + c.val, by omega⟩

theorem s_mul (h : 2 * r < n) (B : Matrix (Fin n) (Fin n) Q.x.K) (i j : Fin n) :
    (Q.sX n r (Q.eR n r) * B) i j =
      B i j + ∑ c : Fin r, if i = bc h c then 2 * Q.δv * B (tc h c) j else 0 := by
  have e : ∀ l : Fin n, Q.sX n r (Q.eR n r) i l = (if i = l then 1 else 0) +
      ∑ c : Fin r, if l = tc h c ∧ i = bc h c then 2 * Q.δv else 0 := by
    intro l
    simp only [QL.sX, QL.eR, Matrix.of_apply]
    by_cases hil : i = l
    · subst hil
      rw [if_pos rfl, if_pos rfl, Finset.sum_eq_zero, add_zero]
      intro c _
      rw [if_neg]
      rintro ⟨e1, e2⟩
      have := congrArg Fin.val (e1.symm.trans e2)
      simp only at this
      omega
    · rw [if_neg hil, if_neg hil, zero_add]
      by_cases hb : r ≤ i.val ∧ l.val < r
      · rw [dif_pos hb, Finset.sum_eq_single (⟨l.val, hb.2⟩ : Fin r)]
        · by_cases hh : i.val - r = n - 2 * r + l.val
          · rw [if_pos hh, map_one, mul_one, if_pos]
            exact ⟨rfl, Fin.ext (by simp only; omega)⟩
          · rw [if_neg hh, map_zero, mul_zero, if_neg]
            rintro ⟨-, e2⟩
            have := congrArg Fin.val e2
            simp only at this
            omega
        · intro c _ hc
          rw [if_neg]
          rintro ⟨e1, -⟩
          exact hc (Fin.ext (congrArg Fin.val e1).symm)
        · simp
      · rw [dif_neg hb, Finset.sum_eq_zero]
        intro c _
        rw [if_neg]
        rintro ⟨e1, e2⟩
        have h1 := congrArg Fin.val e1
        have h2 := congrArg Fin.val e2
        simp only at h1 h2
        omega
  rw [Matrix.mul_apply]
  simp only [e, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i), Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ite_and]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

structure Shape (U : Matrix (Fin n) (Fin n) Q.x.K) : Prop where
  tri : U.BlockTriangular id
  diag : ∀ i, U i i = 1
  col : ∀ i j : Fin n, j.val < r → U i j = (1 : Matrix (Fin n) (Fin n) Q.x.K) i j
  mid : ∀ i j : Fin n, r ≤ i.val → j.val < n - r →
    Q.σ (U i j) = 2 * (1 : Matrix (Fin n) (Fin n) Q.x.K) i j - U i j

theorem Shape.det {U : Matrix (Fin n) (Fin n) Q.x.K} (hU : Shape Q (r := r) U) : U.det = 1 := by
  rw [det_of_upperTriangular hU.tri]
  exact Finset.prod_eq_one fun i _ => hU.diag i

theorem geom (h : 2 * r < n) : ∃ κ d : ℕ, ∀ (U t : Matrix (Fin n) (Fin n) Q.x.K) (E : ℕ), Shape Q (r := r) U →
    (∀ i j, HasNormLeResiduePow E (t i j)) → U * t = Q.sX n r (Q.eR n r) * Q.entrywiseConjugate U → ∀ i j, HasNormLeResiduePow (κ * E + d) (U i j) := by
  obtain ⟨d₁, hd₁⟩ := exists_Le (2 * Q.δv)
  obtain ⟨d₂, hd₂⟩ := exists_Le (2 * Q.δv)⁻¹
  haveI : CharZero Q.x.K := charZero_of_injective_algebraMap (algebraMap k Q.x.K).injective
  obtain ⟨d₃, hd₃⟩ := exists_Le ((2 : Q.x.K)⁻¹)
  have h2 := two_δ_ne Q
  refine ⟨n * ((r + 1) + (r + 2)), n * (3 * (r * d₂ + d₂) + d₁ + d₃ + d₂), fun U t E hU ht e => ?_⟩
  set W := U⁻¹ with hW
  have hu : IsUnit U.det := by rw [hU.det]; exact isUnit_one
  haveI : Invertible U := Matrix.invertibleOfIsUnitDet U hu
  have hWt : W.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hU.tri
  have hUW : U * W = 1 := Matrix.mul_nonsing_inv _ hu
  have ht' : W * (Q.sX n r (Q.eR n r) * Q.entrywiseConjugate U) = t := by
    rw [← e, ← Matrix.mul_assoc, hW, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hsplit : ∀ i j, (W * Q.entrywiseConjugate U) i j + ∑ c : Fin r, W i (bc h c) * (2 * Q.δv * Q.σ (U (tc h c) j)) = t i j := by
    intro i j
    rw [← ht', Matrix.mul_apply, Matrix.mul_apply]
    simp only [s_mul Q h, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero, conjMatrix_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h3 : ∀ (i : Fin n) (c : Fin r), r ≤ i.val → HasNormLeResiduePow (E + d₂) (W i (bc h c)) := by
    intro i c hi
    have e1 := hsplit i (tc h c)
    have e2 : (W * Q.entrywiseConjugate U) i (tc h c) = W i (tc h c) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (tc h c)]
      · rw [conjMatrix_apply, hU.diag, map_one, mul_one]
      · intro l _ hl
        rw [conjMatrix_apply, hU.col l _ c.isLt, Matrix.one_apply_ne hl, map_zero, mul_zero]
      · simp
    have e3 : ∑ c' : Fin r, W i (bc h c') * (2 * Q.δv * Q.σ (U (tc h c') (tc h c))) = W i (bc h c) * (2 * Q.δv) := by
      rw [Finset.sum_eq_single c]
      · rw [hU.diag, map_one, mul_one]
      · intro l _ hl
        rw [hU.col _ _ c.isLt, Matrix.one_apply_ne, map_zero, mul_zero, mul_zero]
        exact fun e => hl (Fin.ext (by have := congrArg Fin.val e; simpa using this))
      · simp
    rw [e2, e3, hWt (show tc h c < i from Fin.lt_def.2 (by simp only; omega)), zero_add] at e1
    rw [show W i (bc h c) = t i (tc h c) * (2 * Q.δv)⁻¹ by rw [← e1, mul_inv_cancel_right₀ h2]]
    exact (ht _ _).mul hd₂
  have hbot : ∀ (c : Fin r) (j : Fin n), HasNormLeResiduePow (r * (E + d₂)) (U (bc h c) j) := by
    intro c j
    by_cases hj : n - r + c.val ≤ j.val
    swap
    · rw [hU.tri (show j < bc h c from Fin.lt_def.2 (by simp only; omega))]
      exact HasNormLeResiduePow.zero _
    let M : Matrix (Fin r) (Fin r) Q.x.K := U.submatrix (bc h) (bc h)
    let M' : Matrix (Fin r) (Fin r) Q.x.K := W.submatrix (bc h) (bc h)
    have hinj : Function.Injective (bc h) := fun a b e => Fin.ext (by
      have := congrArg Fin.val e; simp only at this; omega)
    have hMd : M.det = 1 := by
      have ht : M.BlockTriangular id := fun a b hab => hU.tri (show bc h b < bc h a from Fin.lt_def.2 (by
        have : b.val < a.val := hab
        simp only; omega))
      rw [det_of_upperTriangular ht]
      exact Finset.prod_eq_one fun i _ => hU.diag _
    have hMM : M * M' = 1 := by
      refine Matrix.ext fun a b => ?_
      have := congrFun (congrFun hUW (bc h a)) (bc h b)
      rw [Matrix.mul_apply] at this
      rw [Matrix.one_apply, ← show (if bc h a = bc h b then (1 : Q.x.K) else 0) = if a = b then 1 else 0 from
        if_congr hinj.eq_iff rfl rfl, ← Matrix.one_apply, ← this, Matrix.mul_apply]
      refine Fintype.sum_of_injective (bc h) hinj _ _ (fun l hl => ?_) fun l => rfl
      have hl' : l.val < n - r := by
        by_contra hc
        exact hl ⟨⟨l.val - (n - r), by omega⟩, Fin.ext (by simp only; omega)⟩
      rw [hU.tri (show l < bc h a from Fin.lt_def.2 (by simp only; omega)), zero_mul]
    have := inv_bound (E := E + d₂) hMd hMM (fun a b => h3 _ _ (by simp only; omega)) c
      ⟨j.val - (n - r), by omega⟩
    rw [Fintype.card_fin] at this
    exact (show j = bc h ⟨j.val - (n - r), by omega⟩ from Fin.ext (by simp only; omega)) ▸ this
  have htop : ∀ (c : Fin r) (j : Fin n), HasNormLeResiduePow (r * (E + d₂) + E + d₂) (U (tc h c) j) := by
    intro c j
    have e1 := congrFun (congrFun e (bc h c)) j
    rw [s_mul Q h, Finset.sum_eq_single c, if_pos rfl, conjMatrix_apply, conjMatrix_apply] at e1
    · refine HasNormLeResiduePow.of_bar Q ?_
      rw [show Q.σ (U (tc h c) j) = ((U * t) (bc h c) j - Q.σ (U (bc h c) j)) * (2 * Q.δv)⁻¹ by
        rw [e1, add_sub_cancel_left, mul_comm (2 * Q.δv), mul_inv_cancel_right₀ h2]]
      refine (HasNormLeResiduePow.mul (HasNormLeResiduePow.sub ?_ (HasNormLeResiduePow.mono (HasNormLeResiduePow.bar Q (hbot c j)) (Nat.le_add_right _ E))) hd₂)
      rw [Matrix.mul_apply]
      exact HasNormLeResiduePow.sum _ fun l _ => (hbot c l).mul (ht l j)
    · intro b _ hb
      rw [if_neg]
      exact fun e => hb (Fin.ext (by have := congrArg Fin.val e; simp only at this; omega))
    · simp
  have hlow : ∀ i j : Fin n, r ≤ i.val → HasNormLeResiduePow (E + d₂ + (d₁ + (r * (E + d₂) + E + d₂)) + d₃) (W i j) := by
    intro i j hi
    rcases lt_or_ge j.val r with hj | hj
    · rw [hWt (show j < i from Fin.lt_def.2 (by omega))]
      exact HasNormLeResiduePow.zero _
    rcases lt_or_ge j.val (n - r) with hj' | hj'
    swap
    · exact (show j = bc h ⟨j.val - (n - r), by omega⟩ from Fin.ext (by simp only; omega)) ▸
        (h3 i ⟨j.val - (n - r), by omega⟩ hi).mono (by omega)
    have e1 : (W * Q.entrywiseConjugate U) i j = 2 * W i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j := by
      have e2 : ∀ l, W i l * Q.entrywiseConjugate U l j = 2 * (W i l * (1 : Matrix (Fin n) (Fin n) Q.x.K) l j) - W i l * U l j := by
        intro l
        rcases lt_or_ge l.val r with hl | hl
        · rw [hWt (show l < i from Fin.lt_def.2 (by omega))]; ring
        · rw [conjMatrix_apply, hU.mid l j hl hj']; ring
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun l _ => e2 l, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_one, hW, Matrix.nonsing_inv_mul _ hu]
    have e3 := hsplit i j
    rw [e1] at e3
    rw [show W i j = (t i j + (1 : Matrix (Fin n) (Fin n) Q.x.K) i j -
        ∑ c : Fin r, W i (bc h c) * (2 * Q.δv * Q.σ (U (tc h c) j))) * 2⁻¹ by
      generalize (∑ c : Fin r, W i (bc h c) * (2 * Q.δv * Q.σ (U (tc h c) j))) = S at e3 ⊢
      field_simp
      linear_combination e3]
    refine HasNormLeResiduePow.mul (HasNormLeResiduePow.sub (HasNormLeResiduePow.add ((ht i j).mono (by omega)) ?_) (HasNormLeResiduePow.sum _ fun c _ => (h3 i c hi).mul
      (hd₁.mul (HasNormLeResiduePow.bar Q (htop c j))))) hd₃
    rw [Matrix.one_apply]
    exact HasNormLeResiduePow.ite _ _
  have hall : ∀ i j, HasNormLeResiduePow (r * (E + d₂) + E + d₂ + (E + d₂ + (d₁ + (r * (E + d₂) + E + d₂)) + d₃)) (W i j) := by
    intro i j
    rcases lt_or_ge i.val r with hi | hi
    swap
    · exact (hlow i j hi).mono (by omega)
    have e1 := congrFun (congrFun hUW i) j
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hU.diag, one_mul] at e1
    rw [eq_sub_of_add_eq e1]
    refine HasNormLeResiduePow.sub ?_ (HasNormLeResiduePow.sum _ fun l hl => ?_)
    · rw [Matrix.one_apply]; exact HasNormLeResiduePow.ite _ _
    rcases lt_or_ge l.val r with hl' | hl'
    · rw [hU.col i l hl', Matrix.one_apply_ne (Ne.symm (Finset.ne_of_mem_erase hl)), zero_mul]
      exact HasNormLeResiduePow.zero _
    · exact (htop ⟨i.val, hi⟩ l).mul (hlow l j hl')
  intro i j
  have := inv_bound hU.det hUW hall i j
  rw [Fintype.card_fin] at this
  refine this.mono ?_
  rw [mul_assoc, ← Nat.mul_add]
  exact Nat.mul_le_mul_left n (by nlinarith)

end ArtinGaloisProofs.OrbitColumnExchange
