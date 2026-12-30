import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

def HasIntegralEntries₃ (M : Matrix (Fin n) (Fin n) x.K) : Prop := ∀ a b, Valued.v (M a b) ≤ 1

theorem HasIntegralEntries₃.one : HasIntegralEntries₃ (x := x) (1 : Matrix (Fin n) (Fin n) x.K) := fun a b => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem HasIntegralEntries₃.mul {M N : Matrix (Fin n) (Fin n) x.K} (hM : HasIntegralEntries₃ M) (hN : HasIntegralEntries₃ N) : HasIntegralEntries₃ (M * N) := fun a b => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun c _ => ?_
  rw [map_mul]; exact mul_le_one' (hM a c) (hN c b)

theorem HasIntegralEntries₃.add {M N : Matrix (Fin n) (Fin n) x.K} (hM : HasIntegralEntries₃ M) (hN : HasIntegralEntries₃ N) : HasIntegralEntries₃ (M + N) := fun a b =>
  Valuation.map_add_le _ (hM a b) (hN a b)

theorem HasIntegralEntries₃.neg {M : Matrix (Fin n) (Fin n) x.K} (hM : HasIntegralEntries₃ M) : HasIntegralEntries₃ (-M) := fun a b => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact hM a b

theorem mem_integralGL_iff_hasIntegralEntries {g : GL (Fin n) x.K} : g ∈ RamanujanSelberg.KO x.v n ↔ HasIntegralEntries₃ g.val ∧ HasIntegralEntries₃ (g⁻¹).val := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun a b => (u.val a b).2, fun a b => ?_⟩
    rw [← map_inv]
    exact ((u⁻¹).val a b).2
  · rintro ⟨h1, h2⟩
    let O := x.v.adicCompletionIntegers x.F
    let M : Matrix (Fin n) (Fin n) O := Matrix.of fun a b => ⟨g.val a b, h1 a b⟩
    let N : Matrix (Fin n) (Fin n) O := Matrix.of fun a b => ⟨(g⁻¹).val a b, h2 a b⟩
    have hinj : Function.Injective (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O →+* _) := fun A B h => by
      exact Matrix.ext fun a b => Subtype.ext (congrFun (congrFun h a) b)
    have hM : O.subtype.mapMatrix M = g.val := rfl
    have hN : O.subtype.mapMatrix N = (g⁻¹).val := rfl
    have e1 : M * N = 1 := hinj (by rw [map_mul, map_one, hM, hN, Units.mul_inv])
    have e2 : N * M = 1 := hinj (by rw [map_mul, map_one, hM, hN, Units.inv_mul])
    exact ⟨⟨M, N, e1, e2⟩, Units.ext rfl⟩

def FirstBlockProjection (i : ℕ) : Matrix (Fin n) (Fin n) x.K := Matrix.diagonal fun a => if a.val < i then 1 else 0
def SecondBlockProjection (i : ℕ) : Matrix (Fin n) (Fin n) x.K := Matrix.diagonal fun a => if a.val < i then 0 else 1

theorem firstBlockProjection_mul_apply (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    (FirstBlockProjection i * M : Matrix (Fin n) (Fin n) x.K) a b = if a.val < i then M a b else 0 := by
  rw [FirstBlockProjection, Matrix.diagonal_mul]; split_ifs <;> simp
theorem secondBlockProjection_mul_apply (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    (SecondBlockProjection i * M : Matrix (Fin n) (Fin n) x.K) a b = if a.val < i then 0 else M a b := by
  rw [SecondBlockProjection, Matrix.diagonal_mul]; split_ifs <;> simp
theorem mul_firstBlockProjection_apply (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    (M * FirstBlockProjection i : Matrix (Fin n) (Fin n) x.K) a b = if b.val < i then M a b else 0 := by
  rw [FirstBlockProjection, Matrix.mul_diagonal]; split_ifs <;> simp
theorem mul_secondBlockProjection_apply (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    (M * SecondBlockProjection i : Matrix (Fin n) (Fin n) x.K) a b = if b.val < i then 0 else M a b := by
  rw [SecondBlockProjection, Matrix.mul_diagonal]; split_ifs <;> simp

theorem lev_iff {i : ℕ} {g : GL (Fin n) x.K} : IsLev i g ↔ Commute (FirstBlockProjection i) g.val := by
  constructor
  · intro h; refine Matrix.ext fun a b => ?_
    rw [firstBlockProjection_mul_apply, mul_firstBlockProjection_apply]
    split_ifs with ha hb hb <;> first | rfl | exact h a b (by tauto) | exact (h a b (by tauto)).symm
  · intro h a b hab
    have := congrFun (congrFun h a) b
    rw [firstBlockProjection_mul_apply, mul_firstBlockProjection_apply] at this
    by_cases ha : a.val < i
    · simpa [ha, hab.1 ha] using this
    · have hb : b.val < i := by by_contra hb; exact ha (hab.2 hb)
      simpa [ha, hb, eq_comm] using this

def TwoBlockLeviSubgroup (i : ℕ) : Subgroup (GL (Fin n) x.K) where
  carrier := {g | IsLev i g}
  one_mem' := lev_iff.2 (Commute.one_right _)
  mul_mem' := fun ha hb => lev_iff.2 ((lev_iff.1 ha).mul_right (lev_iff.1 hb))
  inv_mem' := fun ha => lev_iff.2 (lev_iff.1 ha).units_inv_right

theorem mem_integralLevi_iff {i : ℕ} {g : GL (Fin n) x.K} : g ∈ IntegralLeviSubgroup i ↔ IsLev i g ∧ g ∈ RamanujanSelberg.KO x.v n := by
  constructor
  · intro h
    exact (Subgroup.closure_le (TwoBlockLeviSubgroup i ⊓ RamanujanSelberg.KO x.v n)).2 (fun _ hy => hy) h
  · exact fun h => Subgroup.subset_closure h

theorem uni_val {i : ℕ} (u : RamanujanSelberg.Blk n i → x.K) : (RamanujanSelberg.uni u).val = 1 + RamanujanSelberg.blk u := rfl

theorem uni_add {i : ℕ} (u w : RamanujanSelberg.Blk n i → x.K) : RamanujanSelberg.uni (u + w) = RamanujanSelberg.uni u * RamanujanSelberg.uni w := by
  apply Units.ext
  simp only [Units.val_mul, uni_val, add_mul, mul_add, one_mul, mul_one, RamanujanSelberg.blk_mul, add_zero]
  have : RamanujanSelberg.blk (u + w) = RamanujanSelberg.blk u + RamanujanSelberg.blk w := by
    refine Matrix.ext fun a b => ?_; simp only [RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  rw [this]; abel

theorem uni_zero {i : ℕ} : RamanujanSelberg.uni (0 : RamanujanSelberg.Blk n i → x.K) = 1 := by
  apply Units.ext; refine Matrix.ext fun a b => ?_; simp [uni_val, RamanujanSelberg.blk]

theorem uni_neg {i : ℕ} (u : RamanujanSelberg.Blk n i → x.K) : RamanujanSelberg.uni (-u) = (RamanujanSelberg.uni u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← uni_add, neg_add_cancel, uni_zero])

theorem uni_apply {i : ℕ} (u : RamanujanSelberg.Blk n i → x.K) (p : RamanujanSelberg.Blk n i) : (RamanujanSelberg.uni u).val p.1.1 p.1.2 = u p := by
  have h : p.1.1 ≠ p.1.2 := fun h => by have := p.2.1; have := p.2.2; rw [h] at *; omega
  simp [uni_val, RamanujanSelberg.blk, p.2.1, p.2.2, h]

def cj {i : ℕ} (g : GL (Fin n) x.K) (u : RamanujanSelberg.Blk n i → x.K) (p : RamanujanSelberg.Blk n i) : x.K :=
  (g.val * RamanujanSelberg.blk u * (g⁻¹).val) p.1.1 p.1.2

theorem conj_uni {i : ℕ} {g : GL (Fin n) x.K} (hg : IsLev i g) (u : RamanujanSelberg.Blk n i → x.K) :
    g * RamanujanSelberg.uni u * g⁻¹ = RamanujanSelberg.uni (cj g u) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, uni_val, uni_val, mul_add, add_mul, mul_one, Units.mul_inv]
  congr 1
  set X := g.val * RamanujanSelberg.blk u * (g⁻¹).val with hX
  have c1 := lev_iff.1 hg
  have c2 := c1.units_inv_right
  have h1 : FirstBlockProjection i * X = X := by
    have h0 : FirstBlockProjection i * RamanujanSelberg.blk u = RamanujanSelberg.blk u := by
      refine Matrix.ext fun a b => ?_; rw [firstBlockProjection_mul_apply]; by_cases ha : a.val < i <;> simp [RamanujanSelberg.blk, ha]
    rw [hX, ← mul_assoc, ← mul_assoc, c1.eq, mul_assoc g.val, h0]
  have h2 : X * FirstBlockProjection i = 0 := by
    have h0 : RamanujanSelberg.blk u * FirstBlockProjection i = 0 := by
      refine Matrix.ext fun a b => ?_; rw [mul_firstBlockProjection_apply]; by_cases hb : b.val < i <;> simp [RamanujanSelberg.blk, hb]
    rw [hX, mul_assoc, ← c2.eq, ← mul_assoc, mul_assoc g.val, h0, mul_zero, zero_mul]
  refine Matrix.ext fun a b => ?_
  have e1 := congrFun (congrFun h1 a) b
  have e2 := congrFun (congrFun h2 a) b
  rw [firstBlockProjection_mul_apply] at e1; rw [mul_firstBlockProjection_apply] at e2
  simp only [RamanujanSelberg.blk, Matrix.of_apply, cj]
  split_ifs with h
  · rfl
  · by_cases ha : a.val < i
    · have hb : b.val < i := by by_contra hb; exact h ⟨ha, not_lt.1 hb⟩
      simpa [hb] using e2
    · simpa [ha, eq_comm] using e1

theorem jacquetKernel_le_comap_levi {i : ℕ} (σ : LocalCorrespondence.Irr x n) {g : GL (Fin n) x.K} (hg : IsLev i g) :
    JacquetKernel σ i ≤ (JacquetKernel σ i).comap (σ.π g) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, a, rfl⟩
  refine Submodule.subset_span ⟨cj g u, σ.π g a, ?_⟩
  rw [map_sub, ← conj_uni hg, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

def NOs (i : ℕ) : Subgroup (GL (Fin n) x.K) where
  carrier := {g | ∃ u : RamanujanSelberg.Blk n i → x.K, (∀ p, Valued.v (u p) ≤ 1) ∧ g = RamanujanSelberg.uni u}
  one_mem' := ⟨0, fun p => by simp, uni_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨u + w, fun p => Valuation.map_add_le _ (hu p) (hw p), (uni_add u w).symm⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨-u, fun p => by rw [Pi.neg_apply, Valuation.map_neg]; exact hu p, (uni_neg u).symm⟩

theorem mem_integralUnipotent_iff_exists {i : ℕ} {g : GL (Fin n) x.K} :
    g ∈ NO i ↔ ∃ u : RamanujanSelberg.Blk n i → x.K, (∀ p, Valued.v (u p) ≤ 1) ∧ g = RamanujanSelberg.uni u :=
  ⟨fun h => (Subgroup.closure_le (NOs i)).2 (fun _ hy => hy) h, fun h => Subgroup.subset_closure h⟩

theorem blk_int {i : ℕ} {u : RamanujanSelberg.Blk n i → x.K} (hu : ∀ p, Valued.v (u p) ≤ 1) : HasIntegralEntries₃ (RamanujanSelberg.blk u) := fun a b => by
  simp only [RamanujanSelberg.blk, Matrix.of_apply]; split_ifs with h
  · exact hu _
  · simp

theorem blockUnipotent_mem_integralGL {i : ℕ} {u : RamanujanSelberg.Blk n i → x.K} (hu : ∀ p, Valued.v (u p) ≤ 1) : RamanujanSelberg.uni u ∈ RamanujanSelberg.KO x.v n := by
  refine mem_integralGL_iff_hasIntegralEntries.2 ⟨HasIntegralEntries₃.one.add (blk_int hu), ?_⟩
  rw [← uni_neg]
  exact HasIntegralEntries₃.one.add (blk_int fun p => by rw [Pi.neg_apply, Valuation.map_neg]; exact hu p)

theorem integralUnipotent_conj_mem {i : ℕ} {g h : GL (Fin n) x.K} (hg : g ∈ IntegralLeviSubgroup i) (hh : h ∈ NO i) : g * h * g⁻¹ ∈ NO i := by
  obtain ⟨hl, hk⟩ := mem_integralLevi_iff.1 hg
  obtain ⟨u, hu, rfl⟩ := mem_integralUnipotent_iff_exists.1 hh
  rw [conj_uni hl]
  exact mem_integralUnipotent_iff_exists.2 ⟨cj g u, fun p => ((mem_integralGL_iff_hasIntegralEntries.1 hk).1.mul (blk_int hu)).mul (mem_integralGL_iff_hasIntegralEntries.1 hk).2 _ _, rfl⟩

theorem secondBlockDet_mul {i : ℕ} (g h : GL (Fin n) x.K)
    (H : ∀ a c b : Fin n, i ≤ a.val → c.val < i → i ≤ b.val → g.val a c * h.val c b = 0) :
    secondBlockDet i (g * h) = secondBlockDet i g * secondBlockDet i h := by
  simp only [secondBlockDet]
  rw [← Matrix.det_mul]; congr 1
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.submatrix_apply, Units.val_mul, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun c : Fin n => i ≤ c.val) (by simp) fun c => g.val a.1 c * h.val c b.1]
  refine (Finset.sum_filter_of_ne fun c _ hc => ?_).symm
  by_contra hci
  exact hc (H _ _ _ a.2 (not_le.1 hci) b.2)
