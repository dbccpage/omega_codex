import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.LatticeHeightDescent
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module Matrix
open scoped InnerProductSpace

variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼]

lemma gram_change {r : ℕ} (u w : Fin r → 𝔼) (T : Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ j, w j = ∑ i, T i j • u i) :
    (gram ℝ w).det = T.det ^ 2 * (gram ℝ u).det := by
  have : gram ℝ w = Tᵀ * gram ℝ u * T := by
    ext j k
    simp only [gram_apply, h, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [this, det_mul, det_mul, det_transpose]; ring

lemma gram_cons {r : ℕ} (v : Fin r → 𝔼) (x z : 𝔼) (h1 : x - z ∈ Submodule.span ℝ (range v))
    (h2 : ∀ i, ⟪z, v i⟫_ℝ = 0) :
    (gram ℝ (Fin.cons x v : Fin (r + 1) → 𝔼)).det = ‖z‖ ^ 2 * (gram ℝ v).det := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h1
  let T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun i j => Fin.cons (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) 1 c i)
      (fun j' => Fin.cons (α := fun _ => ℝ) 0 (fun i' => if i' = j' then 1 else 0) i) j
  have hT : T.det = 1 := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    have : T.submatrix Fin.succ (Fin.succAbove 0) = 1 := by
      ext i j; simp [T, Matrix.one_apply]
    rw [this]; simp [T]
  have h3 := gram_change (Fin.cons z v : Fin (r + 1) → 𝔼) (Fin.cons x v) T (by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [T, Fin.sum_univ_succ, hc]
    · simp [T, Fin.sum_univ_succ])
  rw [h3, hT, det_succ_row_zero, Fin.sum_univ_succ]
  have : (gram ℝ (Fin.cons z v : Fin (r + 1) → 𝔼)).submatrix Fin.succ (Fin.succAbove 0) =
      gram ℝ v := by
    ext i j; simp [gram_apply]
  rw [this]; simp [gram_apply, h2]

lemma exists_perp {r : ℕ} (v : Fin r → 𝔼) (x : 𝔼) :
    ∃ z, x - z ∈ Submodule.span ℝ (range v) ∧ ∀ y ∈ Submodule.span ℝ (range v), ⟪z, y⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range v)
  obtain ⟨y, hy, z, hz, rfl⟩ := (Submodule.span ℝ (range v)).exists_add_mem_mem_orthogonal x
  refine ⟨z, by simpa using hy, fun y hy => ?_⟩
  rw [real_inner_comm]; exact hz y hy

lemma gram_pos {r : ℕ} {v : Fin r → 𝔼} (h : LinearIndependent ℝ v) : 0 < (gram ℝ v).det :=
  (posDef_gram_of_linearIndependent h).det_pos

lemma gram_step {r s : ℕ} (u : Fin r → 𝔼) (v : Fin s → 𝔼) (x : 𝔼)
    (hle : Submodule.span ℝ (range u) ≤ Submodule.span ℝ (range v))
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hx : LinearIndependent ℝ (Fin.cons x v : Fin (s + 1) → 𝔼)) :
    Real.log (gram ℝ (Fin.cons x v : Fin (s + 1) → 𝔼)).det + Real.log (gram ℝ u).det ≤
      Real.log (gram ℝ (Fin.cons x u : Fin (r + 1) → 𝔼)).det + Real.log (gram ℝ v).det := by
  obtain ⟨z, h1, h2⟩ := exists_perp u x
  obtain ⟨w, h3, h4⟩ := exists_perp v x
  have e1 := gram_cons u x z h1 fun i => h2 _ (Submodule.subset_span ⟨i, rfl⟩)
  have e2 := gram_cons v x w h3 fun i => h4 _ (Submodule.subset_span ⟨i, rfl⟩)
  have p1 := gram_pos hu
  have p2 := gram_pos hv
  have p3 := gram_pos hx
  have hw : 0 < ‖w‖ ^ 2 := by
    rw [e2] at p3; exact (mul_pos_iff_of_pos_right p2).mp p3
  have hzw : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hm : z - w ∈ Submodule.span ℝ (range v) := by
      have := sub_mem h3 (hle h1)
      convert this using 1; abel
    have h5 := h4 _ hm
    have h6 : z = w + (z - w) := by abel
    have h7 := norm_add_sq_real w (z - w)
    rw [← h6, h5] at h7
    nlinarith [sq_nonneg ‖z - w‖]
  rw [e1, e2, Real.log_mul hw.ne' p2.ne', Real.log_mul (hw.trans_le hzw).ne' p1.ne']
  have := Real.log_le_log hw hzw
  linarith

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module Matrix

variable {V : Type} [AddCommGroup V]
variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] {ι : V →+ 𝔼}

noncomputable def gd (ι : V →+ 𝔼) {r : ℕ} (b : Fin r → V) : ℝ :=
  -(1 / 2) * Real.log (gram ℝ (fun i => ι (b i))).det

lemma gramDegree_eq_add_log_relIndex (hι : IsMetric ι) {r : ℕ} {a b : Fin r → V} (ha : LinearIndependent ℤ a)
    (hb : LinearIndependent ℤ b)
    (hle : Submodule.span ℤ (range a) ≤ Submodule.span ℤ (range b)) :
    ri (Submodule.span ℤ (range a)) (Submodule.span ℤ (range b)) ≠ 0 ∧
    gd ι b = gd ι a + Real.log (ri (Submodule.span ℤ (range a)) (Submodule.span ℤ (range b))) := by
  set A := Submodule.span ℤ (range a)
  set B := Submodule.span ℤ (range b)
  let bB : Basis (Fin r) ℤ B := Basis.span hb
  let bA : Basis (Fin r) ℤ (A.comap B.subtype) :=
    (Basis.span ha).map (Submodule.comapSubtypeEquivOfLe hle).symm
  have : Module.Free ℤ B := Module.Free.of_basis bB
  have : Module.Finite ℤ B := Module.Finite.of_basis bB
  have h1 := Submodule.natAbs_det_basis_change bB (A.comap B.subtype) bA
  have h2 : Nat.card (B ⧸ A.comap B.subtype) = ri A B := rfl
  rw [h2, Basis.det_apply] at h1
  set T := bB.toMatrix ((↑) ∘ bA) with hT
  have h3 : ∀ j, ι (a j) = ∑ i, (T.map (Int.cast : ℤ → ℝ)) i j • ι (b i) := by
    intro j
    have h4 := congrArg (fun y : B => ι (y : V)) (bB.sum_toMatrix_smul_self ((↑) ∘ bA) j)
    simp only [Submodule.coe_sum, map_sum, Submodule.coe_smul_of_tower, map_zsmul] at h4
    have h5 : (((Subtype.val ∘ bA) j : B) : V) = a j := by
      simp [bA, Submodule.comapSubtypeEquivOfLe]
    rw [h5] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 : ((bB i : B) : V) = b i := by simp only [bB]; rw [Basis.span_apply]
    rw [h6]
    simp [T, Int.cast_smul_eq_zsmul]
  have h4 := gram_change _ _ _ h3
  have h5 : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) := by
    exact (RingHom.map_det (Int.castRingHom ℝ) T).symm
  have pa := gram_pos (hι r a ha)
  have pb := gram_pos (hι r b hb)
  have h6 : (T.det : ℝ) ^ 2 = (ri A B : ℝ) ^ 2 := by
    rw [← h1, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [h5, h6] at h4
  have h7 : (ri A B : ℝ) ≠ 0 := by
    intro h; rw [h] at h4; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at h4; exact pa.ne' h4
  refine ⟨by exact_mod_cast h7, ?_⟩
  unfold gd
  rw [h4, Real.log_mul (pow_ne_zero _ h7) pb.ne', Real.log_pow]
  push_cast; ring

lemma deg_span (hι : IsMetric ι) {r : ℕ} {b : Fin r → V} (hb : LinearIndependent ℤ b) :
    deg ι (Submodule.span ℤ (range b)) = gd ι b := by
  have h : ∃ c : (Σ r : ℕ, Fin r → V), LinearIndependent ℤ c.2 ∧
      (Submodule.span ℤ (range c.2) : Set V) = (Submodule.span ℤ (range b) : Submodule ℤ V) :=
    ⟨⟨r, b⟩, hb, rfl⟩
  unfold deg
  rw [dif_pos h]
  have h1 := h.choose_spec
  generalize h.choose = c at h1
  obtain ⟨s, c⟩ := c
  obtain ⟨h1, h2⟩ := h1
  have h3 : Submodule.span ℤ (range c) = Submodule.span ℤ (range b) := SetLike.coe_injective h2
  have h4 : s = r := by
    have e1 := finrank_span_eq_card h1
    have e2 := finrank_span_eq_card hb
    simp only [Fintype.card_fin] at e1 e2
    rw [← e1, ← e2, h3]
  subst h4
  have h5 := (gramDegree_eq_add_log_relIndex hι h1 hb h3.le).2
  rw [relIndex_eq_one_iff_le.mpr h3.ge] at h5
  simp only [Nat.cast_one, Real.log_one, add_zero] at h5
  exact h5.symm

variable [Module.IsTorsionFree ℤ V]

lemma exists_int_basis_of_fg {M : Submodule ℤ V} (hM : M.FG) :
    ∃ b : Fin (finrank ℤ M) → V, LinearIndependent ℤ b ∧ Submodule.span ℤ (range b) = M := by
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hM
  let b := Module.finBasis ℤ M
  refine ⟨fun i => b i, b.linearIndependent.map' M.subtype (Submodule.ker_subtype M), ?_⟩
  have := congrArg (Submodule.map M.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← range_comp] at this
  exact this

lemma deg_eq_deg_add_log_relIndex (hι : IsMetric ι) (A B : Submodule ℤ V) (hB : B.FG) (h : A ≤ B)
    (hr : finrank ℤ A = finrank ℤ B) : ri A B ≠ 0 ∧ deg ι B = deg ι A + Real.log (ri A B) := by
  obtain ⟨b, hb, eb⟩ := exists_int_basis_of_fg hB
  have := exists_int_basis_of_fg (hB.of_le h)
  rw [hr] at this
  obtain ⟨a, ha, ea⟩ := this
  have h1 := gramDegree_eq_add_log_relIndex hι ha hb (by rw [ea, eb]; exact h)
  rw [← deg_span hι ha, ← deg_span hι hb, ea, eb] at h1
  exact h1

omit [Module.IsTorsionFree ℤ V] in
lemma span_cons {r : ℕ} (x : V) (b : Fin r → V) :
    Submodule.span ℤ (range (Fin.cons x b : Fin (r + 1) → V)) =
      Submodule.span ℤ (range b) ⊔ Submodule.span ℤ {x} := by
  rw [Fin.range_cons, Submodule.span_insert, sup_comm]

lemma deg_sup_span_singleton_add_deg_le (hι : IsMetric ι) {D B : Submodule ℤ V} (hB : B.FG) (h : D ≤ B) (x : V)
    (hx : ∀ c : ℤ, c • x ∈ B → c = 0) :
    deg ι (D ⊔ Submodule.span ℤ {x}) + deg ι B ≤ deg ι (B ⊔ Submodule.span ℤ {x}) + deg ι D ∧
      finrank ℤ ↥(D ⊔ Submodule.span ℤ {x}) = finrank ℤ D + 1 := by
  obtain ⟨b, hb, eb⟩ := exists_int_basis_of_fg hB
  obtain ⟨a, ha, ea⟩ := exists_int_basis_of_fg (hB.of_le h)
  have hxb := LinearIndependent.finCons' x b hb fun c y hy hc => hx c (by
    rw [eb] at hy; rw [eq_neg_of_add_eq_zero_left hc]; exact neg_mem hy)
  have hxa := LinearIndependent.finCons' x a ha fun c y hy hc => hx c (by
    rw [ea] at hy; rw [eq_neg_of_add_eq_zero_left hc]; exact neg_mem (h hy))
  have e1 := deg_span hι hxa
  have e2 := deg_span hι hxb
  have e3 := deg_span hι ha
  have e4 := deg_span hι hb
  have e5 := finrank_span_eq_card hxa
  rw [span_cons, ea] at e1 e5
  rw [span_cons, eb] at e2
  rw [ea] at e3
  rw [eb] at e4
  refine ⟨?_, by simpa using e5⟩
  have c1 : ∀ {r : ℕ} (v : Fin r → V), (fun i => ι ((Fin.cons x v : Fin (r + 1) → V) i)) =
      Fin.cons (ι x) (fun i => ι (v i)) := by
    intro r v; ext i; refine Fin.cases rfl (fun _ => rfl) i
  have key := gram_step (fun i => ι (a i)) (fun i => ι (b i)) (ι x) (by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : a i ∈ Submodule.span ℤ (range b) := by
      rw [eb]; exact h (ea ▸ Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp this
    simp only [← hc, map_sum, map_zsmul, SetLike.mem_coe]
    exact Submodule.sum_mem _ fun j _ => zsmul_mem (Submodule.subset_span (mem_range_self j)) _)
    (hι _ _ ha) (hι _ _ hb) (by rw [← c1]; exact hι _ _ hxb)
  rw [e1, e2, e3, e4]
  unfold gd
  rw [c1, c1]
  linarith

lemma deg_add_deg_le_deg_inf_add_deg_sup (hι : IsMetric ι) (A : Submodule ℤ V) (hA : A.FG) (k : ℕ) :
    ∀ B : Submodule ℤ V, B.FG → finrank ℤ ↥(A ⊓ B) + k = finrank ℤ A →
      deg ι A + deg ι B ≤ deg ι (A ⊓ B) + deg ι (A ⊔ B) := by
  have fA : Module.Finite ℤ A := Module.Finite.iff_fg.mpr hA
  induction k with
  | zero =>
    intro B hB h
    have fB : Module.Finite ℤ B := Module.Finite.iff_fg.mpr hB
    have fAB : Module.Finite ℤ ↥(A ⊔ B) := Module.Finite.iff_fg.mpr (hA.sup hB)
    have fI : Module.Finite ℤ ↥(A ⊓ B) := Module.Finite.iff_fg.mpr (hA.of_le inf_le_left)
    have h1 := Submodule.rank_sup_add_rank_inf_eq A B
    simp only [← finrank_eq_rank] at h1
    have h2 : finrank ℤ ↥(A ⊔ B) + finrank ℤ ↥(A ⊓ B) = finrank ℤ A + finrank ℤ B := by
      exact_mod_cast h1
    have h3 := (deg_eq_deg_add_log_relIndex hι (A ⊓ B) A hA inf_le_left h).2
    have h4 := (deg_eq_deg_add_log_relIndex hι B (A ⊔ B) (hA.sup hB) le_sup_right (by omega)).2
    rw [sup_comm, relIndex_sup_eq_relIndex_inf, inf_comm, sup_comm] at h4
    linarith
  | succ k ih =>
    intro B hB h
    have fI : Module.Finite ℤ ↥(A ⊓ B) := Module.Finite.iff_fg.mpr (hA.of_le inf_le_left)
    have hlt : Module.rank ℤ ((A ⊓ B).comap A.subtype) < Module.rank ℤ A := by
      rw [(Submodule.comapSubtypeEquivOfLe (inf_le_left : A ⊓ B ≤ A)).rank_eq,
        ← finrank_eq_rank, ← finrank_eq_rank]
      exact_mod_cast (by omega)
    obtain ⟨x, hx⟩ := Submodule.exists_smul_notMem_of_rank_lt hlt
    have hx' : ∀ c : ℤ, c • (x : V) ∈ B → c = 0 := by
      intro c hc
      by_contra h0
      exact hx c h0 ⟨(c • x).2, hc⟩
    obtain ⟨h1, h2⟩ := deg_sup_span_singleton_add_deg_le hι hB (inf_le_right : A ⊓ B ≤ B) x hx'
    have hxA : Submodule.span ℤ {(x : V)} ≤ A := (Submodule.span_singleton_le_iff_mem _ _).mpr x.2
    have e1 : A ⊓ (B ⊔ Submodule.span ℤ {(x : V)}) = A ⊓ B ⊔ Submodule.span ℤ {(x : V)} :=
      (inf_sup_assoc_of_le B hxA).symm
    have e2 : A ⊔ (B ⊔ Submodule.span ℤ {(x : V)}) = A ⊔ B := by
      rw [sup_comm B, ← sup_assoc, sup_eq_left.mpr hxA]
    have h3 := ih _ (hB.sup (Submodule.fg_span_singleton (x : V))) (by rw [e1, h2]; omega)
    rw [e1, e2] at h3
    linarith

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

variable {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
  {V : Type} [AddCommGroup V] [Module O V]
  {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] {ι : V →+ 𝔼}

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] in
lemma deg_restrict (M : Submodule O V) : deg ι M = deg ι (M.restrictScalars ℤ) := rfl

omit [IsDedekindDomain O] [Module.Free ℤ O] in
lemma fg_restrict {M : Submodule O V} (hM : M.FG) : (M.restrictScalars ℤ).FG := by
  have : Module.Finite O M := Module.Finite.iff_fg.mpr hM
  have h : Module.Finite ℤ M := Module.Finite.trans O M
  exact Module.Finite.iff_fg.mp h

lemma int_torsionFree (O : Type) [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (V : Type) [AddCommGroup V] [Module K V] : Module.IsTorsionFree ℤ V := by
  have : CharZero O := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ O)
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  refine Module.IsTorsionFree.of_smul_eq_zero fun c x h => ?_
  rw [← Int.cast_smul_eq_zsmul K, smul_eq_zero] at h
  exact h.imp (fun h => by exact_mod_cast h) id

lemma finrank_int_restrictScalars_eq_of_le {A B : Submodule O V} (hB : B.FG) (h : A ≤ B) (hr : finrank O A = finrank O B) :
    finrank ℤ (A.restrictScalars ℤ) = finrank ℤ (B.restrictScalars ℤ) := by
  have fB : Module.Finite O B := Module.Finite.iff_fg.mpr hB
  have fA : Module.Finite O A := Module.Finite.iff_fg.mpr (hB.of_le h)
  have h' : A.restrictScalars ℤ ≤ B.restrictScalars ℤ := h
  have zB : Module.Finite ℤ (B.restrictScalars ℤ) := Module.Finite.iff_fg.mpr (fg_restrict hB)
  have zA : Module.Finite ℤ (A.restrictScalars ℤ) :=
    Module.Finite.iff_fg.mpr (fg_restrict (hB.of_le h))
  refine le_antisymm (Submodule.finrank_mono h') (not_lt.mp fun hlt => ?_)
  have hlt' : Module.rank ℤ ((A.restrictScalars ℤ).comap (B.restrictScalars ℤ).subtype) <
      Module.rank ℤ (B.restrictScalars ℤ) := by
    rw [(Submodule.comapSubtypeEquivOfLe h').rank_eq, ← finrank_eq_rank, ← finrank_eq_rank]
    exact_mod_cast hlt
  obtain ⟨x, hx⟩ := Submodule.exists_smul_notMem_of_rank_lt hlt'
  have h2 := Submodule.finrank_quotient_add_finrank (A.comap B.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h2
  have h3 : Module.rank O (B ⧸ A.comap B.subtype) = 0 := by
    rw [← finrank_eq_rank]; exact_mod_cast (by omega)
  obtain ⟨a, ha, hax⟩ := rank_eq_zero_iff.mp h3 (Submodule.Quotient.mk ⟨x.1, x.2⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hax
  have hax' : a • (x : V) ∈ A := hax
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem (Ideal.span {a}))
  have hn : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact ha
  apply hx (Ideal.absNorm (Ideal.span {a}) : ℤ) (by exact_mod_cast hn)
  change ((Ideal.absNorm (Ideal.span {a}) : ℕ) : ℤ) • (x : V) ∈ A
  rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul O, ← hc, mul_smul]
  exact A.smul_mem c hax'

theorem deg_idx (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Module K V]
    (hι : IsMetric ι) (A B : Submodule O V) (hB : B.FG) (h : A ≤ B)
    (hr : finrank O A = finrank O B) :
    ri A B ≠ 0 ∧ deg ι B = deg ι A + Real.log (ri A B) := by
  have := int_torsionFree O K V
  exact deg_eq_deg_add_log_relIndex hι (A.restrictScalars ℤ) (B.restrictScalars ℤ) (fg_restrict hB) h
    (finrank_int_restrictScalars_eq_of_le hB h hr)

theorem deg_sub (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Module K V]
    (hι : IsMetric ι) (A B : Submodule O V) (hA : A.FG) (hB : B.FG) :
    deg ι A + deg ι B ≤ deg ι (A ⊓ B) + deg ι (A ⊔ B) := by
  have := int_torsionFree O K V
  have zA : Module.Finite ℤ (A.restrictScalars ℤ) := Module.Finite.iff_fg.mpr (fg_restrict hA)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Submodule.finrank_mono
    (inf_le_left : A.restrictScalars ℤ ⊓ B.restrictScalars ℤ ≤ A.restrictScalars ℤ))
  have h := deg_add_deg_le_deg_inf_add_deg_sup hι _ (fg_restrict hA) k _ (fg_restrict hB) hk.symm
  rw [← Submodule.restrictScalars_inf, ← Submodule.restrictScalars_sup] at h
  exact h

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem deg_bot (hι : IsMetric ι) : deg ι (⊥ : Submodule O V) = 0 := by
  have h := deg_span hι (b := (Fin.elim0 : Fin 0 → V)) linearIndependent_empty_type
  rw [range_eq_empty, Submodule.span_empty] at h
  rw [deg_restrict, Submodule.restrictScalars_bot, h]
  simp [gd]

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
