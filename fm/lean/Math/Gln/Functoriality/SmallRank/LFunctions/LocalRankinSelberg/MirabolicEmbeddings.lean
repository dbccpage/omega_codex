import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics
section alg
variable {A : Type} [CommRing A] {j k n : ℕ}
def LeadingInclusionMatrix (A : Type) [CommRing A] (n k : ℕ) : Matrix (Fin n) (Fin k) A := of fun a i => if (a : ℕ) = i then 1 else 0
theorem leadingInclusionMatrix_mulVec (u : Fin k → A) (a : Fin n) : (LeadingInclusionMatrix A n k *ᵥ u) a = if h : a.val < k then u ⟨a, h⟩ else 0 := by
  simp only [mulVec, dotProduct, LeadingInclusionMatrix, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩] <;> simp +contextual [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.2; omega)
theorem leadingInclusionMatrix_mul_apply {m : Type} (X : Matrix (Fin k) m A) (a : Fin n) (b) :
    (LeadingInclusionMatrix A n k * X) a b = if h : a.val < k then X ⟨a, h⟩ b else 0 := leadingInclusionMatrix_mulVec (fun i => X i b) a
theorem mul_leadingInclusionMatrix_transpose_apply {m : Type} (X : Matrix m (Fin k) A) (a) (b : Fin n) :
    (X * (LeadingInclusionMatrix A n k)ᵀ) a b = if h : b.val < k then X a ⟨b, h⟩ else 0 := by
  rw [← transpose_apply (X * _), transpose_mul, transpose_transpose, leadingInclusionMatrix_mul_apply]; rfl
theorem mul_leadingInclusionMatrix_apply {m : Type} (h : k ≤ n) (X : Matrix m (Fin n) A) (a) (b : Fin k) :
    (X * LeadingInclusionMatrix A n k) a b = X a (b.castLE h) := by
  rw [mul_apply, Finset.sum_eq_single (b.castLE h)] <;> simp +contextual [LeadingInclusionMatrix, Fin.ext_iff]
theorem leadingInclusionMatrix_transpose_mul_apply {m : Type} (h : k ≤ n) (X : Matrix (Fin n) m A) (a) (b) :
    ((LeadingInclusionMatrix A n k)ᵀ * X) a b = X (a.castLE h) b := by
  rw [← transpose_apply (_ * X), transpose_mul, transpose_transpose, mul_leadingInclusionMatrix_apply h]; rfl
theorem PtP (h : k ≤ n) : (LeadingInclusionMatrix A n k)ᵀ * LeadingInclusionMatrix A n k = 1 := Matrix.ext fun a b => by
  rw [mul_leadingInclusionMatrix_apply h]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff, eq_comm]
theorem PP (h : j ≤ k) : LeadingInclusionMatrix A n k * LeadingInclusionMatrix A k j = LeadingInclusionMatrix A n j := Matrix.ext fun a b => by
  rw [mul_leadingInclusionMatrix_apply h]; simp [LeadingInclusionMatrix]
def upperLeftEmbedMatrix (n : ℕ) (g : Matrix (Fin k) (Fin k) A) : Matrix (Fin n) (Fin n) A := 1 + LeadingInclusionMatrix A n k * (g - 1) * (LeadingInclusionMatrix A n k)ᵀ
theorem upperLeftEmbedMatrix_apply (g : Matrix (Fin k) (Fin k) A) (a b : Fin n) : upperLeftEmbedMatrix n g a b =
    if h : a.val < k ∧ b.val < k then g ⟨a, h.1⟩ ⟨b, h.2⟩ else (1 : Matrix _ _ A) a b := by
  rw [upperLeftEmbedMatrix, Matrix.add_apply, mul_leadingInclusionMatrix_transpose_apply]
  by_cases hb : b.val < k
  · rw [dif_pos hb, leadingInclusionMatrix_mul_apply]
    by_cases ha : a.val < k <;> simp [ha, hb, one_apply, Fin.ext_iff]
  · simp [hb]
theorem upperLeftEmbedMatrix_mul_leadingInclusion (h : k ≤ n) (g : Matrix (Fin k) (Fin k) A) : upperLeftEmbedMatrix n g * LeadingInclusionMatrix A n k = LeadingInclusionMatrix A n k * g := by
  rw [upperLeftEmbedMatrix, Matrix.add_mul, Matrix.mul_assoc, PtP h]; simp [Matrix.mul_sub]
def emb (h : k ≤ n) : GL (Fin k) A →* GL (Fin n) A := Units.map
  { toFun := upperLeftEmbedMatrix n
    map_one' := by simp [upperLeftEmbedMatrix]
    map_mul' := fun g g' => by
      conv_rhs => rw [upperLeftEmbedMatrix.eq_1 n g', Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, upperLeftEmbedMatrix_mul_leadingInclusion h]
      simp only [upperLeftEmbedMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel }
theorem emb_val (h : k ≤ n) (g : GL (Fin k) A) : (emb h g).val = upperLeftEmbedMatrix n g.val := rfl
theorem emb_det (h : k ≤ n) (g : GL (Fin k) A) : (emb h g).val.det = g.val.det := by
  rw [emb_val, upperLeftEmbedMatrix, det_one_add_mul_comm, ← Matrix.mul_assoc, PtP h]; simp
theorem emb_emb (h : k ≤ n) (h' : j ≤ k) (g : GL (Fin j) A) : emb h (emb h' g) = emb (h'.trans h) g :=
  Units.ext (by
    simp only [emb_val, upperLeftEmbedMatrix, add_sub_cancel_left]
    rw [← PP (n := n) h', transpose_mul]; simp only [Matrix.mul_assoc])
theorem emb_self (h : n ≤ n) (g : GL (Fin n) A) : emb h g = g := Units.ext (Matrix.ext fun a b => by
  simp [emb_val, upperLeftEmbedMatrix_apply])
theorem emb_uni (h : k ≤ n) {g : GL (Fin k) A} (hg : UniT g) : UniT (emb h g) := fun a b l => by
  rw [emb_val, upperLeftEmbedMatrix_apply]; split_ifs with e
  · rw [hg _ _ (by exact l)]; simp [one_apply, Fin.ext_iff]
  · rfl
theorem superdiagonalSum_eq_sum (g : Matrix (Fin n) (Fin n) A) :
    supA g = ∑ a : Fin n, if h : a.val + 1 < n then g a ⟨a + 1, h⟩ else 0 := by
  unfold supA
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a + 1, h⟩ (fun b _ e => if_neg fun c => e (Fin.ext (by
      have := Fin.covBy_iff.1 c; rw [Nat.covBy_iff_add_one_eq] at this; simp [this])))
      (by simp), if_pos (Fin.covBy_iff.2 (Nat.covBy_iff_add_one_eq.2 rfl))]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun c => by
      have := Fin.covBy_iff.1 c; rw [Nat.covBy_iff_add_one_eq] at this; have := b.2; omega
theorem emb_sup (h : k ≤ n) (g : GL (Fin k) A) : supA (emb h g).val = supA g.val := by
  rw [superdiagonalSum_eq_sum, superdiagonalSum_eq_sum]
  refine (Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (by simp) (fun a _ e => ?_)
    fun a _ => ?_).symm
  · have : ¬ a.val < k := fun c => e ⟨⟨a, c⟩, by simp, rfl⟩
    split_ifs
    · rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by tauto), one_apply_ne (by simp [Fin.ext_iff])]
    · rfl
  · by_cases c : a.val + 1 < k
    · rw [dif_pos c, dif_pos (by simp; omega), emb_val, upperLeftEmbedMatrix_apply, dif_pos (by simp; omega)]; rfl
    · rw [dif_neg c]; split_ifs
      · rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp; omega), one_apply_ne (by simp [Fin.ext_iff])]
      · rfl
def xM (h : k < n) (u : Fin k → A) : Matrix (Fin n) (Fin n) A := 1 + vecMulVec (LeadingInclusionMatrix A n k *ᵥ u) (Pi.single ⟨k, h⟩ 1)
theorem xM_apply_eq_dite (h : k < n) (u : Fin k → A) (a b) : xM h u a b =
    if e : a.val < k ∧ b.val = k then u ⟨a, e.1⟩ else (1 : Matrix _ _ A) a b := by
  rw [xM, Matrix.add_apply, vecMulVec_apply, leadingInclusionMatrix_mulVec]
  by_cases ha : a.val < k <;> by_cases hb : b.val = k <;> simp [ha, hb, one_apply, Fin.ext_iff, Pi.single_apply]
  omega
theorem columnUnipotentMatrix_mul_apply (h : k < n) (u : Fin k → A) {m : Type} (X : Matrix (Fin n) m A) (a b) :
    (xM h u * X) a b = X a b + (LeadingInclusionMatrix A n k *ᵥ u) a * X ⟨k, h⟩ b := by
  rw [xM, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply, single_one_vecMul]; rfl
theorem xM_map_add (h : k < n) (u w : Fin k → A) : xM h (u + w) = xM h u * xM h w := Matrix.ext fun a b => by
  rw [columnUnipotentMatrix_mul_apply, xM_apply_eq_dite h w ⟨k, h⟩, dif_neg (by simp), xM, xM, mulVec_add]
  simp [vecMulVec_apply, Pi.single_apply, one_apply, eq_comm]
  split_ifs <;> ring
theorem xM_map_zero (h : k < n) : xM h (0 : Fin k → A) = 1 := by simp [xM]
def xk (h : k < n) (u : Fin k → A) : GL (Fin n) A :=
  ⟨xM h u, xM h (-u), by rw [← xM_map_add]; simp [xM_map_zero], by rw [← xM_map_add]; simp [xM_map_zero]⟩
theorem xk_val_eq_xM (h : k < n) (u : Fin k → A) : (xk h u).val = xM h u := rfl
theorem columnUnipotent_add (h : k < n) (u w : Fin k → A) : xk h (u + w) = xk h u * xk h w := Units.ext (xM_map_add h u w)
theorem xk_map_zero (h : k < n) : xk h (0 : Fin k → A) = 1 := Units.ext (xM_map_zero h)
theorem columnUnipotent_inv (h : k < n) (u : Fin k → A) : (xk h u)⁻¹ = xk h (-u) := Units.ext rfl
theorem uniT_xk (h : k < n) (u : Fin k → A) : UniT (xk h u) := fun a b l => by
  rw [xk_val_eq_xM, xM_apply_eq_dite, dif_neg (by have : b.val ≤ a.val := l; omega)]
theorem supA_xk_eq_dotProduct (h : k < n) (u : Fin k → A) : supA (xk h u).val = u ⬝ᵥ eA k A := by
  rw [superdiagonalSum_eq_sum, dotProduct]
  refine (Finset.sum_of_injOn (Fin.castLE h.le) (Fin.castLE_injective _).injOn (by simp) (fun a _ e => ?_)
    fun a _ => ?_).symm
  · have : ¬ a.val < k := fun c => e ⟨⟨a, c⟩, by simp, rfl⟩
    split_ifs
    · rw [xk_val_eq_xM, xM_apply_eq_dite, dif_neg (by tauto), one_apply_ne (by simp [Fin.ext_iff])]
    · rfl
  · have := a.2
    rw [dif_pos (by simp; omega), xk_val_eq_xM, xM_apply_eq_dite]
    by_cases c : a.val + 1 = k
    · rw [dif_pos (by simp; omega)]; simp [eA, c]
    · rw [dif_neg (by simp; omega), one_apply_ne (by simp [Fin.ext_iff])]; simp [eA, c]
theorem embed_mul_columnUnipotent (h : k < n) (g : GL (Fin k) A) (u) : emb h.le g * xk h u = xk h (g.val *ᵥ u) * emb h.le g :=
  Units.ext (by
    have : Pi.single ⟨k, h⟩ 1 ᵥ* upperLeftEmbedMatrix n g.val = Pi.single ⟨k, h⟩ 1 := funext fun b => by
      rw [single_one_vecMul, row_apply, upperLeftEmbedMatrix_apply, dif_neg (by simp)]; simp [one_apply, Pi.single_apply, eq_comm]
    simp only [Units.val_mul, emb_val, xk_val_eq_xM, xM, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_mulVec, upperLeftEmbedMatrix_mul_leadingInclusion h.le, this, Matrix.mul_one, Matrix.one_mul])
theorem emb_xk' (h : k + 1 ≤ n) (u : Fin k → A) : emb h (xk (Nat.lt_succ_self k) u) = xk h u :=
  Units.ext (Matrix.ext fun a b => by
    simp only [emb_val, upperLeftEmbedMatrix_apply, xk_val_eq_xM, xM_apply_eq_dite]
    split_ifs <;> first | rfl | omega | simp [one_apply, Fin.ext_iff])
def IsUnipotentTrivialColumns (k : ℕ) (w : GL (Fin n) A) : Prop := UniT w ∧ ∀ a b, b.val < k → w.val a b = (1 : Matrix _ _ A) a b
theorem Yk_iff_uniT_and_mul_Pm (h : k ≤ n) {w : GL (Fin n) A} : IsUnipotentTrivialColumns k w ↔ UniT w ∧ w.val * LeadingInclusionMatrix A n k = LeadingInclusionMatrix A n k :=
  and_congr_right fun _ => ⟨fun e => Matrix.ext fun a b => by
    rw [mul_leadingInclusionMatrix_apply h, e _ _ (by simp)]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff], fun e a b l => by
    have := congrFun (congrFun e a) ⟨b, l⟩
    rw [mul_leadingInclusionMatrix_apply h] at this; simpa [LeadingInclusionMatrix, one_apply, Fin.ext_iff] using this⟩
theorem Yk_one_of_uniT {w : GL (Fin n) A} (h : UniT w) : IsUnipotentTrivialColumns 1 w := ⟨h, fun a b l => h a b (by show b.val ≤ a.val; omega)⟩
theorem eq_one_of_Yk_of_le {w : GL (Fin n) A} (h : IsUnipotentTrivialColumns k w) (l : n ≤ k) : w = 1 :=
  Units.ext (Matrix.ext fun a b => h.2 a b (b.2.trans_le l))
theorem Yk_conj_emb (h : k ≤ n) {w : GL (Fin n) A} (hw : IsUnipotentTrivialColumns k w) {g : GL (Fin k) A}
    (hu : UniT (emb h g * w * (emb h g)⁻¹)) : IsUnipotentTrivialColumns k (emb h g * w * (emb h g)⁻¹) := (Yk_iff_uniT_and_mul_Pm h).2 ⟨hu, by
  rw [← map_inv, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc, emb_val h g⁻¹, upperLeftEmbedMatrix_mul_leadingInclusion h,
    ← Matrix.mul_assoc w.val, ((Yk_iff_uniT_and_mul_Pm h).1 hw).2, ← Matrix.mul_assoc, emb_val, upperLeftEmbedMatrix_mul_leadingInclusion h, Matrix.mul_assoc]
  simp⟩
theorem exists_xk_mul_Yk_succ (h : k < n) {w : GL (Fin n) A} (hw : IsUnipotentTrivialColumns k w) : ∃ u w', IsUnipotentTrivialColumns (k + 1) w' ∧ w = xk h u * w' ∧
    ∀ i, u i = w.val (i.castLE h.le) ⟨k, h⟩ := by
  let u : Fin k → A := fun i => w.val (i.castLE h.le) ⟨k, h⟩
  refine ⟨u, xk h (-u) * w, ⟨(uniT_xk _ _).mul hw.1, fun a b l => ?_⟩, by rw [← columnUnipotent_inv]; simp, fun _ => rfl⟩
  rw [Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, leadingInclusionMatrix_mulVec]
  rcases Nat.lt_succ_iff_lt_or_eq.1 l with e | e
  · rw [hw.2 _ _ e, hw.2 _ _ e, one_apply_ne (i := (⟨k, h⟩ : Fin n)) (by simp [Fin.ext_iff]; omega)]; simp
  · obtain rfl : b = ⟨k, h⟩ := Fin.ext e
    rw [hw.1 _ _ le_rfl]; split_ifs with c
    · rw [one_apply_ne (i := a) (by simp [Fin.ext_iff]; omega)]; simp [u]
    · rw [hw.1 _ _ (not_lt.1 c)]; simp
theorem lastBasisVector_vecMul₂ {m : Type} (X : Matrix (Fin (k + 1)) m A) (b) : (eA (k + 1) A ᵥ* X) b = X (Fin.last k) b := by
  rw [show eA (k + 1) A = Pi.single (Fin.last k) 1 from funext fun i => by
    simp [eA, Pi.single_apply, Fin.ext_iff], single_one_vecMul]; rfl
theorem eA_vecMul_emb (g : GL (Fin k) A) : eA (k + 1) A ᵥ* (emb (Nat.le_succ k) g).val = eA (k + 1) A := funext fun b => by
  rw [lastBasisVector_vecMul₂, emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp)]; simp [eA, one_apply, Fin.ext_iff, eq_comm]
theorem eA_vecMul_xk (u : Fin k → A) : eA (k + 1) A ᵥ* (xk (Nat.lt_succ_self k) u).val = eA (k + 1) A := funext fun b => by
  rw [lastBasisVector_vecMul₂, xk_val_eq_xM, xM_apply_eq_dite, dif_neg (by simp)]; simp [eA, one_apply, Fin.ext_iff, eq_comm]
theorem mirabolic_decomposition₂ {p : GL (Fin (k + 1)) A} (hp : eA (k + 1) A ᵥ* p.val = eA (k + 1) A) :
    ∃ g u, p = xk (Nat.lt_succ_self k) u * emb (Nat.le_succ k) g := by
  have hp' : eA (k + 1) A ᵥ* (p⁻¹).val = eA (k + 1) A := by
    conv_lhs => rw [← hp, vecMul_vecMul]
    simp
  have r : ∀ {q : GL (Fin (k + 1)) A}, eA (k + 1) A ᵥ* q.val = eA (k + 1) A → ∀ b, q.val (Fin.last k) b =
      if b = Fin.last k then 1 else 0 := fun {q} e b => by
    rw [← lastBasisVector_vecMul₂ q.val, e]; simp [eA, Fin.ext_iff]
  have m : ∀ {p q : GL (Fin (k + 1)) A}, eA (k + 1) A ᵥ* q.val = eA (k + 1) A → p * q = 1 →
      p.val.submatrix Fin.castSucc Fin.castSucc * q.val.submatrix Fin.castSucc Fin.castSucc = 1 :=
    fun {p q} e i => Matrix.ext fun a b => by
      have : (p.val * q.val) a.castSucc b.castSucc = (1 : Matrix _ _ A) a.castSucc b.castSucc := by
        rw [← Units.val_mul, i]; rfl
      rw [mul_apply, Fin.sum_univ_castSucc, r e] at this
      simpa [mul_apply, one_apply] using this
  refine ⟨⟨_, _, m hp' (mul_inv_cancel p), m hp (inv_mul_cancel p)⟩, fun i => p.val i.castSucc (Fin.last k),
    Units.ext (Matrix.ext fun a b => ?_)⟩
  rw [Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, leadingInclusionMatrix_mulVec]
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [r hp, one_apply, Fin.ext_iff, eq_comm] <;> omega
end alg
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
abbrev GG (n : ℕ) (v : Pl F) := GL (Fin n) (Fv F v)
def IsWhittakerFunctionalGL (π : Representation ℂ (GG n v) V) (ψ : AddChar (Fv F v) Circle) (l : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u, UniT u → ∀ y, l (π u y) = (ψ (supA u.val) : ℂ) * l y
theorem exhausted_unipotent : Jac.IsExhaustedByCompactSubgroups (WhittakerFunctionals.UpperUnipotentGroup n v) := by
  obtain ⟨wt, hw⟩ := exists_strictAnti (Fin n)
  have := (Jac.glD v (Fin n)).exh (μ := wt) trivial
  rwa [show (Jac.glD v (Fin n)).U wt = WhittakerFunctionals.UpperUnipotentGroup n v from Subgroup.ext fun u =>
    mem_unipotentRadicalGL.trans (isUnitriangular_iff_radical hw).symm] at this
theorem cont_inv (hc : Continuous ψ) : Continuous (ψ⁻¹ : AddChar (Fv F v) Circle) :=
  (hc.comp continuous_neg).congr fun _ => (AddChar.inv_apply _ _).symm
theorem inv_mul_val (x) : ((ψ⁻¹ x : Circle) : ℂ) * ψ x = 1 := by
  rw [AddChar.inv_apply', Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _)]
theorem exists_isWhittakerFunctionalGL_extension (hc : Continuous ψ) {π : Representation ℂ (GG n v) V} {σ : Representation ℂ (GG n v) W}
    (hs : Smooth π) (hσ : Smooth σ) (T : V →ₗ[ℂ] W) (hT : Function.Injective T)
    (e : ∀ g x, T (π g x) = σ g (T x)) {l} (hl : IsWhittakerFunctionalGL π ψ l) : ∃ Λ, IsWhittakerFunctionalGL σ ψ Λ ∧ ∀ x, Λ (T x) = l x := by
  classical
  let κ : GG n v → ℂ := fun g => ψ⁻¹ (supA g.val)
  have hκ : Chr (WhittakerFunctionals.UpperUnipotentGroup n v) κ := chr_GL (cont_inv hc)
  let S : Set W := {w | ∃ u ∈ WhittakerFunctionals.UpperUnipotentGroup n v, ∃ η, w = κ u • σ u η - η}
  obtain ⟨Λ, hΛ⟩ : l ∈ LinearMap.range ((Submodule.span ℂ S).mkQ ∘ₗ T).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x h
    obtain ⟨s, hs1, hs2⟩ := Submodule.mem_span_finite_of_mem_span ((Submodule.Quotient.mk_eq_zero _).1 h)
    choose! u hu η hη using hs1
    obtain ⟨J, a, b, c⟩ := exhausted_unipotent (s.image u) (by
      rintro _ h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h; exact hu hw)
    have A : AD π J κ := ⟨hs, b, hκ.mono a⟩
    have A' : AD σ J κ := ⟨hσ, b, hκ.mono a⟩
    have z : av A' (T x) = 0 := (Submodule.span_le (p := LinearMap.ker (av A'))).2 (fun w hw => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hη hw, map_sub,
        average_smul_action A' (c (Finset.mem_image_of_mem u hw)), sub_self]) hs2
    have z' : T (av A x) = av A' (T x) := dual_ext fun ℓ => by
      rw [show ℓ (T (av A x)) = _ from linear_av_eq_integral A x (ℓ ∘ₗ T), linear_av_eq_integral]; simp [e]
    rw [← map_average_eq_of_forall A l (y := x) (z := l x) fun j hj => by
      rw [map_smul, hl j (a hj), smul_eq_mul, ← mul_assoc, inv_mul_val, one_mul],
      hT (z'.trans (z.trans (map_zero T).symm)), map_zero]
  refine ⟨Λ ∘ₗ (Submodule.span ℂ S).mkQ, fun u hu η => ?_, fun x => LinearMap.congr_fun hΛ x⟩
  have : (Submodule.span ℂ S).mkQ (κ u • σ u η - η) = 0 := (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨u, hu, η, rfl⟩)
  have := congrArg Λ this
  rw [map_sub, map_sub, map_smul, map_smul, map_zero, sub_eq_zero, smul_eq_mul] at this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← this, ← mul_assoc, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul]
theorem whittaker_functional_unique (hc : Continuous ψ) (h1 : ψ ≠ 1) {π : Representation ℂ (GG n v) V} (hs : Smooth π) (hi : Irred π)
    {l l'} (hl : IsWhittakerFunctionalGL π ψ l) (hl' : IsWhittakerFunctionalGL π ψ l') (h0 : l ≠ 0) : ∃ c : ℂ, l' = c • l := by
  obtain ⟨𝔤, -, z, T, inj, hT, e, -⟩ := exists_emb π hs hi
  obtain ⟨Λ, hΛ⟩ := WhittakerFunctionals.inJac hc h1 (genericWithUniqueness_of_casselmanCriterion (inIrrAdm v) (casselmanCriterionGL_holds (v := v)) 𝔤 hc h1)
  have : ∀ l, IsWhittakerFunctionalGL π ψ l → ∃ c : ℂ, l = c • (Λ z ∘ₗ T) := fun l hl => by
    obtain ⟨L, a, b⟩ := exists_isWhittakerFunctionalGL_extension hc hs (Pi_admis 𝔤 z).1 (T.codRestrict _ hT)
      (fun x y h => inj (congrArg Subtype.val h)) (fun g x => Subtype.ext (e g x)) hl
    obtain ⟨r, hr⟩ := (𝔤.InducedFamilySpace z).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    have h : ∀ y (hy : y ∈ 𝔤.InducedFamilySpace z), r y = ⟨y, hy⟩ := fun y hy => LinearMap.congr_fun hr ⟨y, hy⟩
    obtain ⟨c, hc⟩ := (hΛ.1 z).2.2 (L ∘ₗ r) fun u hu ξ hξ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h _ hξ, h _ (𝔤.isRightInvariantSpace_inducedFamilySpace z u ξ hξ)]; exact a u hu ⟨ξ, hξ⟩
    refine ⟨c, LinearMap.ext fun x => ?_⟩
    rw [← b]; refine Eq.trans ?_ (hc _ (hT x)); rw [LinearMap.comp_apply, h _ (hT x)]; rfl
  obtain ⟨c, rfl⟩ := this l hl
  obtain ⟨c', rfl⟩ := this l' hl'
  have : c ≠ 0 := by rintro rfl; simp at h0
  exact ⟨c' / c, by rw [smul_smul, div_mul_cancel₀ _ this]⟩
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {d k : ℕ}
  {V V' E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
def bl (ξ : Fin d → Fv F v) (l : ℤ) : SchwartzBruhatSpace d v := cmp (Homeomorph.subRight ξ) (ind d v l)
theorem ballIndicator_apply (ξ x : Fin d → Fv F v) (l : ℤ) : (bl ξ l).1 x = if ‖x - ξ‖ ≤ qv v ^ l then 1 else 0 := rfl
theorem norm_sub_le_of_bl_ne_zero {ξ x : Fin d → Fv F v} {l : ℤ} (h : (bl ξ l).1 x ≠ 0) : ‖x - ξ‖ ≤ qv v ^ l := by
  by_contra c; exact h (if_neg c)
theorem bl_add_eq_of_norm_le (ξ : Fin d → Fv F v) {l l' : ℤ} (h : l ≤ l') (x t) (ht : ‖t‖ ≤ qv v ^ l) :
    (bl ξ l').1 (x + t) = (bl ξ l').1 x := by
  have ht := ht.trans (residueCard_zpow_mono h)
  have : ‖x + t - ξ‖ ≤ qv v ^ l' ↔ ‖x - ξ‖ ≤ qv v ^ l' :=
    ⟨fun a => by simpa [add_sub_right_comm] using vadd_le a (norm_neg t ▸ ht : ‖-t‖ ≤ _),
      fun a => by simpa [add_sub_right_comm] using vadd_le a ht⟩
  simp only [ballIndicator_apply, this]
def SchwartzBruhatIntegral : SchwartzBruhatSpace d v →ₗ[ℂ] ℂ where
  toFun := J
  map_add' a b := integral_add (integrable_schwartzBruhat a) (integrable_schwartzBruhat b)
  map_smul' := J_smul
theorem schwartzBruhatIntegral_ballIndicator (ξ : Fin d → Fv F v) (l : ℤ) : SchwartzBruhatIntegral (bl ξ l) = (qv v ^ (d * l) : ℝ) :=
  (integral_sub_right_eq_self (ind d v l).1 ξ).trans (J_ind l)
theorem dec (φ : SchwartzBruhatSpace d v) {l : ℤ} (h : ∀ x t, ‖t‖ ≤ qv v ^ l → φ.1 (x + t) = φ.1 x) :
    φ ∈ Submodule.span ℂ {b | ∃ ξ, φ.1 ξ ≠ 0 ∧ b = bl ξ l} := by
  classical
  obtain ⟨s, -, hs⟩ := φ.2.2.isCompact.elim_nhds_subcover (fun ξ => Metric.closedBall ξ (qv v ^ l))
    fun ξ _ => Metric.closedBall_mem_nhds ξ (residueCard_zpow_pos l)
  replace hs : ∀ x, φ.1 x ≠ 0 → ∃ ξ ∈ s, ‖x - ξ‖ ≤ qv v ^ l := fun x hx => by
    simpa [dist_eq_norm] using hs (subset_tsupport _ hx)
  induction s using Finset.induction_on generalizing φ with
  | empty => rw [show φ = 0 from Subtype.ext (funext fun x => by_contra fun c => by simpa using hs x c)]; simp
  | insert ξ s _ ih =>
    have e : ∀ x, (φ - φ.1 ξ • bl ξ l).1 x = if ‖x - ξ‖ ≤ qv v ^ l then 0 else φ.1 x := fun x => by
      show φ.1 x - φ.1 ξ * (bl ξ l).1 x = _
      rw [ballIndicator_apply]; split_ifs with c
      · rw [← h ξ _ c]; simp
      · simp
    have := ih (φ - φ.1 ξ • bl ξ l) (fun x t ht => show φ.1 _ - φ.1 ξ * (bl ξ l).1 _ = φ.1 _ - φ.1 ξ * (bl ξ l).1 _ by
      rw [h x t ht, bl_add_eq_of_norm_le ξ le_rfl x t ht]) fun x hx => by
      rw [e] at hx; split_ifs at hx with c
      · simp at hx
      · obtain ⟨η, a, b⟩ := hs x hx
        exact ⟨η, (Finset.mem_insert.1 a).resolve_left (by rintro rfl; exact c b), b⟩
    refine (Submodule.sub_mem_iff_left _ (y := φ.1 ξ • bl ξ l) ?_).1 (Submodule.span_mono ?_ this)
    swap
    · rintro _ ⟨x, a, rfl⟩; refine ⟨x, fun c => a ?_, rfl⟩; rw [e, c]; simp
    · by_cases c : φ.1 ξ = 0
      · simp [c]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ξ, c, rfl⟩)
theorem norm_vecMul_K {κ : GG d v} (h : κ ∈ IntegralGLSubgroup v (Fin d)) (x) : ‖x ᵥ* κ.val‖ = ‖x‖ :=
  le_antisymm (norm_vecMul_le (mem_integralGLSubgroup.1 h).1 x) (by
    simpa [-coe_units_inv] using norm_vecMul_le (mem_integralGLSubgroup.1 h).2 (x ᵥ* κ.val))
theorem dotProduct_eA_eq_last (x : Fin (k + 1) → Fv F v) : x ⬝ᵥ eA (k + 1) _ = x (Fin.last k) := by
  rw [show eA (k + 1) (Fv F v) = Pi.single (Fin.last k) 1 from funext fun i => by
    simp [eA, Pi.single_apply, Fin.ext_iff], dotProduct_single_one]
theorem lastBasisVector_last : eA (k + 1) (Fv F v) (Fin.last k) = 1 := by simp [eA]
theorem det_one_add_vecMulVec_eq (a b : Fin d → Fv F v) : (1 + vecMulVec a b).det = 1 + b ⬝ᵥ a := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
theorem tr0 {ξ : Fin (k + 1) → Fv F v} (h : ξ (Fin.last k) ≠ 0) : ∃ g : GG (k + 1) v,
    g.val = 1 + vecMulVec (eA _ _) (ξ - eA _ _) ∧ eA _ _ ᵥ* g.val = ξ := by
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (by rw [det_one_add_vecMulVec_eq, dotProduct_eA_eq_last]; simpa [lastBasisVector_last] using h), rfl, ?_⟩
  show eA _ _ ᵥ* (1 + _) = _
  rw [vecMul_add, vecMul_vecMulVec, dotProduct_eA_eq_last, lastBasisVector_last]; simp
theorem qn (j : ℕ) : qv v ^ (-(j : ℤ)) = (qv v)⁻¹ ^ j := by simp
theorem trK {ξ : Fin (k + 1) → Fv F v} {j : ℕ} (hj : 0 < j) (h : ‖ξ - eA _ _‖ ≤ qv v ^ (-(j : ℤ))) :
    ∃ κ ∈ PrincipalCongruenceSubgroupGL v (Fin (k + 1)) j, eA _ _ ᵥ* κ.val = ξ := by
  obtain ⟨g, a, b⟩ := tr0 (ξ := ξ) fun c => by
    have := (norm_le_pi_norm _ (Fin.last k)).trans h
    rw [Pi.sub_apply, c, lastBasisVector_last, zero_sub, norm_neg, norm_one] at this
    exact absurd this (not_le.2 (zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by omega)))
  refine ⟨g, (mem_principalCongruenceSubgroupGL_pos hj).2 fun x y => ?_, b⟩
  rw [a, add_sub_cancel_left, vecMulVec_apply, norm_mul, ← qn]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((norm_le_pi_norm _ y).trans h)
  unfold eA; split_ifs <;> [exact norm_one.le; exact norm_zero.le.trans zero_le_one]
theorem trG {ξ : Fin (k + 1) → Fv F v} (h : ξ ≠ 0) : ∃ g : GG (k + 1) v, eA _ _ ᵥ* g.val = ξ := by
  by_cases c : ξ (Fin.last k) = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have ne : i ≠ Fin.last k := by rintro rfl; exact hi c
    let a : GG (k + 1) v := GeneralLinearGroup.mkOfDetNeZero (1 + vecMulVec (Pi.single i 1) (eA _ _)) (by
      rw [det_one_add_vecMulVec_eq, dotProduct_comm, dotProduct_eA_eq_last]; simp [ne.symm])
    obtain ⟨g, -, b⟩ := tr0 (ξ := ξ ᵥ* a.val) (by
      show (ξ ᵥ* (1 + _)) _ ≠ 0
      rw [vecMul_add, vecMul_vecMulVec]; simpa [c, lastBasisVector_last] using hi)
    exact ⟨g * a⁻¹, by rw [Units.val_mul, ← vecMul_vecMul, b]; simp [-coe_units_inv]⟩
  · exact (tr0 c).imp fun _ h => h.2
theorem qC (m : ℤ) : ((qv v ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (residueCard_zpow_pos (v := v) m).ne'
theorem loc {j : ℕ} (hj : 0 < j) (L : SchwartzBruhatSpace (k + 1) v →ₗ[ℂ] E) (h : ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, ∀ φ, L (opM κ φ) = L φ)
    (φ : SchwartzBruhatSpace (k + 1) v) (hφ : ∀ x, φ.1 x ≠ 0 → ‖x - eA _ _‖ ≤ qv v ^ (-(j : ℤ))) :
    L φ = SchwartzBruhatIntegral φ • (SchwartzBruhatIntegral (bl (eA (k + 1) (Fv F v)) (-j)))⁻¹ • L (bl (eA _ _) (-j)) := by
  obtain ⟨l0, h0⟩ := schwartzBruhat_periodic φ
  let l := min l0 (-j)
  have key : ∀ φ : SchwartzBruhatSpace (k + 1) v, (∀ x t, ‖t‖ ≤ qv v ^ l → φ.1 (x + t) = φ.1 x) →
      (∀ x, φ.1 x ≠ 0 → ‖x - eA _ _‖ ≤ qv v ^ (-(j : ℤ))) →
      L φ = SchwartzBruhatIntegral φ • (SchwartzBruhatIntegral (bl (eA (k + 1) (Fv F v)) l))⁻¹ • L (bl (eA _ _) l) := fun φ a b =>
    LinearMap.eqOn_span (f := L) (g := SchwartzBruhatIntegral.smulRight _) (by
      rintro _ ⟨ξ, c, rfl⟩
      obtain ⟨κ, k1, k2⟩ := trK hj (b ξ c)
      have : opM κ (bl ξ l) = bl (eA _ _) l := Subtype.ext (funext fun x => by
        rw [leviOperator_apply, ballIndicator_apply, ballIndicator_apply, ← k2, ← sub_vecMul, norm_vecMul_K (principalCongruenceSubgroupGL_le₄ _ k1)])
      rw [LinearMap.smulRight_apply, ← this, h κ k1, this, schwartzBruhatIntegral_ballIndicator, schwartzBruhatIntegral_ballIndicator, smul_inv_smul₀ (qC _)]) (dec φ a)
  rw [key φ (fun x t ht => h0 x t (ht.trans (residueCard_zpow_mono (min_le_left _ _)))) hφ,
    key (bl (eA _ _) (-j)) (bl_add_eq_of_norm_le _ (min_le_right _ _)) fun x => norm_sub_le_of_bl_ne_zero, schwartzBruhatIntegral_ballIndicator _ (-j), inv_smul_smul₀ (qC _)]
def Unr (τ : (Fv F v)ˣ →* Module.End ℂ E) : Prop := ∀ t : (Fv F v)ˣ, ‖t.val‖ = 1 → τ t = 1
theorem Unr.det {τ : (Fv F v)ˣ →* Module.End ℂ E} (h : Unr τ) {g : GG d v} (e : ‖g.val.det‖ = 1) :
    τ (GeneralLinearGroup.det g) = 1 := h _ (by rw [GeneralLinearGroup.val_det_apply, e])
variable (π : Representation ℂ (GG d v) V) (π' : Representation ℂ (GG d v) V') in
def IsCommonLevel (j : ℕ) (y : V) (y' : V') : Prop := 0 < j ∧ ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, π κ y = y ∧ π' κ y' = y'
theorem eventually_isCommonLevel {π : Representation ℂ (GG d v) V} {π' : Representation ℂ (GG d v) V'} (hs : Smooth π) (hs' : Smooth π')
    (y y') : ∀ᶠ j in atTop, IsCommonLevel π π' j y y' := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (inter_mem (Jac.smooth_iff.1 hs y) (Jac.smooth_iff.1 hs' y'))
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with j a b using ⟨b, fun κ h => hm κ (principalCongruenceSubgroupGL_anti a h)⟩
variable {π : Representation ℂ (GG (k + 1) v) V} {π' : Representation ℂ (GG (k + 1) v) V'}
  {τ : (Fv F v)ˣ →* Module.End ℂ E} {D : V →ₗ[ℂ] V' →ₗ[ℂ] SchwartzBruhatSpace (k + 1) v →ₗ[ℂ] E} {fl : V →ₗ[ℂ] V' →ₗ[ℂ] E}
variable (π π' τ D) in
structure TrilinearFormData : Prop where
  s : Smooth π
  s' : Smooth π'
  u : Unr τ
  e : ∀ g y y' φ, D (π g y) (π' g y') (opM g φ) = τ (GeneralLinearGroup.det g) (D y y' φ)
variable (π π' D fl) in
def IsLocallyDiagonalForm : Prop := ∀ j y y', IsCommonLevel π π' j y y' → ∀ φ : SchwartzBruhatSpace (k + 1) v,
  (∀ x, φ.1 x ≠ 0 → ‖x - eA _ _‖ ≤ qv v ^ (-(j : ℤ))) → D y y' φ = SchwartzBruhatIntegral φ • fl y y'
theorem TrilinearFormData.ex (H : TrilinearFormData π π' τ D) : ∃ fl, IsLocallyDiagonalForm π π' D fl := by
  let c : ℕ → V → V' → E := fun j y y' => (SchwartzBruhatIntegral (bl (eA (k + 1) (Fv F v)) (-j)))⁻¹ • D y y' (bl (eA _ _) (-j))
  have a : ∀ j y y', IsCommonLevel π π' j y y' → ∀ φ : SchwartzBruhatSpace (k + 1) v,
      (∀ x, φ.1 x ≠ 0 → ‖x - eA _ _‖ ≤ qv v ^ (-(j : ℤ))) → D y y' φ = SchwartzBruhatIntegral φ • c j y y' := fun j y y' s =>
    loc s.1 _ fun κ hκ φ => by
      have := H.e κ y y' φ
      rwa [(s.2 κ hκ).1, (s.2 κ hκ).2, H.u.det (norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ hκ))] at this
  have b : ∀ j y y', IsCommonLevel π π' j y y' → ∀ᶠ i in atTop, c j y y' = c i y y' := fun j y y' s => by
    refine (eventually_ge_atTop j).mono fun i hi => ?_
    conv_rhs => simp only [c]
    have hi' : qv v ^ (-(i : ℤ)) ≤ qv v ^ (-(j : ℤ)) := residueCard_zpow_mono (by omega)
    rw [a j y y' s (bl (eA (k + 1) (Fv F v)) (-i)) fun x hx => le_trans (norm_sub_le_of_bl_ne_zero hx) hi', schwartzBruhatIntegral_ballIndicator _ (-i), inv_smul_smul₀ (qC _)]
  choose j0 h0 using fun y y' => (eventually_isCommonLevel H.s H.s' y y').exists
  have b0 := fun y y' => b _ y y' (h0 y y')
  refine ⟨LinearMap.mk₂ ℂ (fun y y' => c (j0 y y') y y') (fun x y z => ?_) (fun r x y => ?_) (fun x y z => ?_)
    (fun r x y => ?_), fun j y y' s φ hφ => ?_⟩
  · obtain ⟨i, p, q, r⟩ := ((b0 (x + y) z).and ((b0 x z).and (b0 y z))).exists
    rw [p, q, r]; simp [c]
  · obtain ⟨i, p, q⟩ := ((b0 (r • x) y).and (b0 x y)).exists
    rw [p, q]; simp [c, smul_comm r]
  · obtain ⟨i, p, q, r⟩ := ((b0 x (y + z)).and ((b0 x y).and (b0 x z))).exists
    rw [p, q, r]; simp [c]
  · obtain ⟨i, p, q⟩ := ((b0 x (r • y)).and (b0 x y)).exists
    rw [p, q]; simp [c, smul_comm r]
  · obtain ⟨i, p, q⟩ := ((b0 y y').and (b j y y' s)).exists
    rw [a j y y' s φ hφ, q, ← p]; rfl
theorem IsLocallyDiagonalForm.ev (H : TrilinearFormData π π' τ D) (h : IsLocallyDiagonalForm π π' D fl) (y y') : ∀ᶠ j : ℕ in atTop,
    fl y y' = (SchwartzBruhatIntegral (bl (eA (k + 1) (Fv F v)) (-j)))⁻¹ • D y y' (bl (eA _ _) (-j)) :=
  (eventually_isCommonLevel H.s H.s' y y').mono fun j s => by rw [h j y y' s _ fun x => norm_sub_le_of_bl_ne_zero, schwartzBruhatIntegral_ballIndicator, inv_smul_smul₀ (qC _)]
theorem shrink (g : GG d v) (i : ℤ) : ∀ᶠ j : ℕ in atTop, ∀ x : Fin d → Fv F v,
    ‖x ᵥ* g.val‖ ≤ qv v ^ (-(j : ℤ)) → ‖x‖ ≤ qv v ^ i := by
  obtain ⟨C, -, h⟩ := GelfandKazhdan.exists_norm_vecMul_le (g⁻¹).val
  obtain ⟨c, hc⟩ := exists_le_residueCard_zpow (v := v) C
  filter_upwards [eventually_ge_atTop (c - i).toNat] with j hj x hx
  have := h (x ᵥ* g.val)
  rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one] at this
  refine this.trans ((mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hx (residueCard_zpow_pos _).le).trans ?_))
  rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact residueCard_zpow_mono (by omega)
theorem IsLocallyDiagonalForm.eqv (H : TrilinearFormData π π' τ D) (h : IsLocallyDiagonalForm π π' D fl) {g : GG (k + 1) v} (hg : eA _ _ ᵥ* g.val = eA _ _) (y y') :
    fl (π g y) (π' g y') = ((‖g.val.det‖ : ℝ) : ℂ) • τ (GeneralLinearGroup.det g) (fl y y') := by
  obtain ⟨i, s⟩ := (eventually_isCommonLevel H.s H.s' (π g y) (π' g y')).exists
  obtain ⟨j, p, q⟩ := ((h.ev H y y').and (shrink g (-i))).exists
  have := h i _ _ s (opM g (bl (eA _ _) (-j))) fun x hx => q _ (by rw [sub_vecMul, hg]; exact norm_sub_le_of_bl_ne_zero hx)
  have n : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 g.det_ne_zero).ne'
  rw [p, map_smul, ← H.e, this, show SchwartzBruhatIntegral (opM g _) = _ from J_M g _, smul_smul, smul_smul,
    show WeilRepresentationPresentation.J (bl _ _) = _ from schwartzBruhatIntegral_ballIndicator _ _, schwartzBruhatIntegral_ballIndicator, Complex.ofReal_inv]
  have := qC (v := v) (((k + 1 : ℕ) : ℤ) * -(j : ℤ))
  rw [show ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a * b⁻¹ * (a⁻¹ * b) = 1 from fun a b _ _ => by field_simp] <;> simp_all
theorem IsLocallyDiagonalForm.zero (H : TrilinearFormData π π' τ D) (h : IsLocallyDiagonalForm π π' D fl) (S : Module.End ℂ E) (hS : ∀ t, Commute S (τ t))
    (h0 : ∀ y y', S (fl y y') = 0) (y y') (φ : SchwartzBruhatSpace (k + 1) v) (hφ : φ.1 0 = 0) : S (D y y' φ) = 0 := by
  have hc : IsCompact (Function.support φ.1) :=
    φ.2.2.isCompact.of_isClosed_subset (φ.2.1.isClopen_fiber 0).compl.1 (subset_tsupport _)
  obtain ⟨l0, p⟩ : ∃ l0 : ℤ, ∀ l ≤ l0, ∀ η ∈ Function.support φ.1, S (D y y' (bl η l)) = 0 := by
    refine hc.induction_on ⟨0, by simp⟩ (fun s t a ⟨l, b⟩ => ⟨l, fun i hi η e => b i hi η (a e)⟩)
      (fun s t ⟨l, a⟩ ⟨l', b⟩ => ⟨min l l', fun i hi η e =>
        e.elim (a i (hi.trans (min_le_left _ _)) η) (b i (hi.trans (min_le_right _ _)) η)⟩) fun ξ hξ => ?_
    obtain ⟨g, hg⟩ := trG (ξ := ξ) fun e => (Function.mem_support.1 hξ) (by rw [e]; exact hφ)
    obtain ⟨i, s⟩ := (eventually_isCommonLevel H.s H.s' (π g y) (π' g y')).exists
    obtain ⟨j, q⟩ := (shrink g (-i)).exists
    refine ⟨Metric.closedBall ξ (qv v ^ (-(j : ℤ))), mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (residueCard_zpow_pos _)),
      -j, fun l hl η e => ?_⟩
    have := h i _ _ s (opM g (bl η l)) fun x hx => q _ (by
      rw [sub_vecMul, hg, ← sub_add_sub_cancel (x ᵥ* g.val) η ξ]
      exact vadd_le (le_trans (norm_sub_le_of_bl_ne_zero (ξ := η) (x := x ᵥ* g.val) (l := l) hx) (residueCard_zpow_mono hl)) (by simpa [dist_eq_norm] using e))
    have := congrArg (fun z => τ (GeneralLinearGroup.det g)⁻¹ (S z)) this
    simp only [H.e, map_smul, h0, smul_zero, map_zero] at this
    rwa [← Module.End.mul_apply S, (hS _).eq, ← Module.End.mul_apply, ← mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, one_mul] at this
  obtain ⟨l, q⟩ := schwartzBruhat_periodic φ
  exact LinearMap.eqOn_span (f := S ∘ₗ D y y') (g := 0) (by rintro _ ⟨ξ, c, rfl⟩; exact p _ (min_le_left l0 l) ξ c)
    (dec φ fun x t ht => q x t (ht.trans (residueCard_zpow_mono (min_le_right _ _))))
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {d n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {π : Representation ℂ (GG n v) V} {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X]
theorem ex_int' {φ : X → V} (hφ : IsLocallyConstant φ) (hc : HasCompactSupport φ) (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] : ∃ z, ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ z = ∫ x, ℓ (φ x) ∂ν :=
  let ⟨z, h⟩ := ex_int hφ ν hc.isCompact
  ⟨z, fun ℓ => (h ℓ).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero])⟩
structure AdditiveUnipotentFamily (π : Representation ℂ (GG n v) V) (x : (Fin d → Fv F v) → GG n v) : Prop where
  s : Smooth π
  c : Continuous x
  a : ∀ u w, x (u + w) = x u * x w
variable {x : (Fin d → Fv F v) → GG n v} (H : AdditiveUnipotentFamily π x)
include H
theorem AdditiveUnipotentFamily.x0 : x 0 = 1 := (mul_eq_left (a := x 0)).1 (by rw [← H.a, add_zero])
theorem AdditiveUnipotentFamily.lc (y : V) : IsLocallyConstant fun u => π (x u) y := (orb_lc H.s y).comp_continuous H.c
theorem AdditiveUnipotentFamily.int (f : SchwartzBruhatSpace d v) (y : V) (ℓ : V →ₗ[ℂ] ℂ) : Integrable (fun u => f.1 u * ℓ (π (x u) y)) (integralVectorHaar d v) :=
  (f.2.1.mul ((H.lc y).comp ℓ)).continuous.integrable_of_hasCompactSupport f.2.2.mul_right
theorem AdditiveUnipotentFamily.ex (y : V) (f : SchwartzBruhatSpace d v) : ∃ z, ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ z = ∫ u, f.1 u * ℓ (π (x u) y) ∂integralVectorHaar d v := by
  simpa using ex_int' (φ := fun u => f.1 u • π (x u) y) ((f.2.1.prodMk (H.lc y)).comp fun p => p.1 • p.2)
    (f.2.2.mono fun u hu c => hu (by simp [c])) (integralVectorHaar d v)
def AdditiveUnipotentFamily.p0 (y : V) (f : SchwartzBruhatSpace d v) : V := (H.ex y f).choose
theorem AdditiveUnipotentFamily.p0_app (y f) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.p0 y f) = ∫ u, f.1 u * ℓ (π (x u) y) ∂integralVectorHaar d v :=
  (H.ex y f).choose_spec ℓ
def AdditiveUnipotentFamily.pf : V →ₗ[ℂ] SchwartzBruhatSpace d v →ₗ[ℂ] V := LinearMap.mk₂ ℂ H.p0
  (fun y y' f => dual_ext fun ℓ => by
    simp only [map_add, H.p0_app, mul_add]; exact integral_add (H.int _ _ _) (H.int _ _ _))
  (fun r y f => dual_ext fun ℓ => by
    simp only [map_smul, H.p0_app, smul_eq_mul, ← integral_const_mul, mul_left_comm])
  (fun y f f' => dual_ext fun ℓ => by
    simp only [map_add, H.p0_app, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (H.int _ _ _) (H.int _ _ _))
  (fun r y f => dual_ext fun ℓ => by
    simp only [map_smul, H.p0_app, smul_eq_mul, ← integral_const_mul, Submodule.coe_smul,
      Pi.smul_apply, mul_assoc])
theorem AdditiveUnipotentFamily.map_integratedAction_eq_integral (y f) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.pf y f) = ∫ u, f.1 u * ℓ (π (x u) y) ∂integralVectorHaar d v :=
  (H.ex y f).choose_spec ℓ
omit H in
def InverseFourierOperator (h : Cond ψ c) : SchwartzBruhatEnd d v := (h.W_unit.unit⁻¹).val
omit H in
theorem fourier_inverseFourierOperator (h : Cond ψ c) (φ : SchwartzBruhatSpace d v) : h.W (InverseFourierOperator h φ) = φ := LinearMap.congr_fun h.W_unit.mul_val_inv φ
omit H in
theorem inverseFourierOperator_eq_of_fourier_eq (h : Cond ψ c) {φ f : SchwartzBruhatSpace d v} (e : h.W f = φ) : InverseFourierOperator h φ = f :=
  e ▸ LinearMap.congr_fun h.W_unit.val_inv_mul f
variable (h : Cond ψ c)
def AdditiveUnipotentFamily.act : V →ₗ[ℂ] SchwartzBruhatSpace d v →ₗ[ℂ] V := H.pf.compl₂ (InverseFourierOperator h)
theorem AdditiveUnipotentFamily.act_app (y φ) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.act h y φ) = ∫ u, (InverseFourierOperator h φ).1 u * ℓ (π (x u) y) ∂integralVectorHaar d v :=
  H.map_integratedAction_eq_integral _ _ ℓ
theorem AdditiveUnipotentFamily.functional_act_eq_apply_mul (y φ) (ℓ : V →ₗ[ℂ] ℂ) (ξ) (e : ∀ u, (InverseFourierOperator h φ).1 u ≠ 0 → ℓ (π (x u) y) = ψ (u ⬝ᵥ ξ) * ℓ y) :
    ℓ (H.act h y φ) = φ.1 ξ * ℓ y := by
  conv_rhs => rw [← fourier_inverseFourierOperator h φ, h.W_apply, ← integral_mul_const]
  rw [H.act_app]; congr 1; funext u
  by_cases c : (InverseFourierOperator h φ).1 u = 0
  · simp [c]
  · rw [e u c, mul_assoc]
theorem AdditiveUnipotentFamily.act_ext (L L' : V →ₗ[ℂ] E) {y y'} (e : ∀ u, L (π (x u) y) = L' (π (x u) y')) (φ) :
    L (H.act h y φ) = L' (H.act h y' φ) := dual_ext fun ℓ => by
  rw [show ℓ (L _) = _ from H.act_app h y φ (ℓ ∘ₗ L), show ℓ (L' _) = _ from H.act_app h y' φ (ℓ ∘ₗ L')]
  simp [e]
theorem AdditiveUnipotentFamily.act_conj {g} {a : GG d v} (e : ∀ u, g * x u = x (a.val *ᵥ u) * g) (y φ) :
    π g (H.act h y φ) = H.act h (π g y) (opM a φ) := dual_ext fun ℓ => by
  have n : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 a.det_ne_zero).ne'
  have dt : ‖(invTranspose a).val.det‖⁻¹ = ‖a.val.det‖ := by
    show ‖((a⁻¹).valᵀ).det‖⁻¹ = _
    rw [det_transpose]; simp
  have : InverseFourierOperator h (opM a φ) = ((‖a.val.det‖ : ℝ) : ℂ)⁻¹ • opM (invTranspose a) (InverseFourierOperator h φ) := inverseFourierOperator_eq_of_fourier_eq h (by
    rw [map_smul, ← Module.End.mul_apply, h.weylOperator_mul_leviOperator, dt, LinearMap.smul_apply, inv_smul_smul₀ n, Module.End.mul_apply,
      fourier_inverseFourierOperator]; rfl)
  have i := vec_integral_vecMul (integralVectorHaar d v) (invTranspose a) fun w => (InverseFourierOperator h φ).1 w * ℓ (π (x (a.val *ᵥ w)) (π g y))
  have e2 : ∀ u, a.val *ᵥ (u ᵥ* (invTranspose a).val) = u := fun u => by
    show a.val *ᵥ (u ᵥ* (a⁻¹).valᵀ) = u
    rw [vecMul_transpose, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  simp only [e2, dt] at i
  rw [show ℓ (π g _) = _ from H.act_app h y φ (ℓ ∘ₗ π g), H.act_app, this]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, leviOperator_apply]
  rw [i, inv_mul_cancel_left₀ n]
  simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, e]
theorem AdditiveUnipotentFamily.act_tr (u0 y φ) : H.act h (π (x u0) y) φ = H.act h y (h.mul (· ⬝ᵥ u0) (by fun_prop) φ) :=
  dual_ext fun ℓ => by
  have : InverseFourierOperator h (h.mul (· ⬝ᵥ u0) (by fun_prop) φ) = cmp (Homeomorph.subRight u0) (InverseFourierOperator h φ) := inverseFourierOperator_eq_of_fourier_eq h
    (Subtype.ext (funext fun ξ => by
      conv_rhs => rw [← fourier_inverseFourierOperator h φ]
      rw [h.W_apply, ← integral_add_right_eq_self _ u0]
      show ∫ u, (InverseFourierOperator h φ).1 (u + u0 - u0) * _ ∂_ = (ψ (ξ ⬝ᵥ u0) : ℂ) * (h.W _).1 ξ
      rw [h.W_apply, ← integral_const_mul]
      simp only [add_sub_cancel_right, add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, dotProduct_comm u0]
      congr 1; funext u; ring))
  rw [H.act_app, H.act_app, this]
  conv_rhs => rw [← integral_add_right_eq_self _ u0]
  congr 1; funext u
  show _ = (InverseFourierOperator h φ).1 (u + u0 - u0) * _
  rw [add_sub_cancel_right, H.a, map_mul]; rfl
theorem AdditiveUnipotentFamily.act_comm (u0 y φ) : π (x u0) (H.act h y φ) = H.act h (π (x u0) y) φ := by
  simpa using H.act_conj h (g := x u0) (a := 1) (fun u => by simp [← H.a, add_comm]) y φ
theorem AdditiveUnipotentFamily.act_ind (y) : ∀ᶠ N : ℕ in atTop, H.act h y (ind d v N) = y := by
  obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 ((H.lc y).eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
  filter_upwards [eventually_ge_atTop (c - k).toNat] with N hN
  refine dual_ext fun ℓ => (H.functional_act_eq_apply_mul h y _ ℓ 0 fun u hu => ?_).trans (by
    rw [show (ind d v N).1 0 = 1 from if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le), one_mul])
  rw [inverseFourierOperator_eq_of_fourier_eq h (f := ((qv v ^ (d * (c - N)) : ℝ) : ℂ)⁻¹ • ind d v (c - N)) (by
    rw [map_smul, h.W_ind, inv_smul_smul₀ (qC _), sub_sub_cancel])] at hu
  have : ‖u‖ ≤ qv v ^ (c - N) := by by_contra c; exact hu (by simp [ind, c])
  rw [e (by rw [dist_zero_right]; exact (this.trans ((residueCard_zpow_mono (by omega)).trans hk)).trans_lt (half_lt_self hε)), H.x0]
  simp
theorem AdditiveUnipotentFamily.kill (L : V →ₗ[ℂ] E) (e : ∀ y φ, φ.1 0 = 0 → L (H.act h y φ) = 0) (u y) : L (π (x u) y) = L y := by
  obtain ⟨N, a, b⟩ := ((H.act_ind h y).and (H.act_ind h (π (x u) y))).exists
  rw [← b, H.act_tr, ← sub_eq_zero]
  conv_lhs => rw [← a]
  rw [a, ← map_sub]
  nth_rewrite 2 [← a]
  rw [← map_sub]
  exact e _ _ (by simp [Cond.mul])
omit H h in
theorem XD_xk_of_smooth {k : ℕ} (hk : k < n) (hs : Smooth π) : AdditiveUnipotentFamily π (xk hk) :=
  have c : Continuous fun u : Fin k → Fv F v => xM hk u := continuous_matrix fun a b => by
    simp only [xM_apply_eq_dite]; split_ifs <;> fun_prop
  ⟨hs, Units.continuous_iff.2 ⟨c, c.comp continuous_neg⟩, columnUnipotent_add hk⟩
omit H h in
theorem emb_cont {k : ℕ} (hk : k ≤ n) : Continuous (emb hk : GG k v → GG n v) :=
  have c : Continuous fun g : Matrix (Fin k) (Fin k) (Fv F v) => upperLeftEmbedMatrix n g := by unfold upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB Jac
section alg
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem map_aeval_of_intertwining (f : V →ₗ[ℂ] W) {a : Module.End ℂ V} {b : Module.End ℂ W} (h : ∀ x, f (a x) = b (f x))
    (p : ℂ[X]) (x) : f (aeval a p x) = aeval b p (f x) := by
  have : ∀ (k : ℕ) x, f ((a ^ k) x) = (b ^ k) (f x) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, ih, h]; rfl
  induction p using Polynomial.induction_on' with
  | add p q a b => simp [a, b]
  | monomial k c => simp [aeval_monomial, this]
theorem cen_poly {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : Representation ℂ G V}
    (ha : Admis π) (hf : IsFinitelyGeneratedRep π) {z : G} (hz : ∀ g, z * g = g * z) : ∃ Q : ℂ[X], Q.Monic ∧ aeval (π z) Q = 0 := by
  obtain ⟨S, hS⟩ := hf
  let J : Subgroup G :=
    { carrier := {g | ∀ x ∈ S, π g x = x}
      one_mem' := by simp
      mul_mem' := fun a b x h => by rw [pi_mul, b x h, a x h]
      inv_mem' := fun {g} a x h => by conv_lhs => rw [← a x h, pi_inv] }
  have : FiniteDimensional ℂ (fx π J) := fd_adm ha (by
    simpa [J, Set.ofPred_forall] using isOpen_biInter_finset (s := S) fun x _ => ha.1 x)
  have st : ∀ x ∈ fx π J, π z x ∈ fx π J := fun x h g hg => by rw [← pi_mul, ← hz, pi_mul, h g hg]
  obtain ⟨Q, a, b⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) ((π z).restrict st)
  refine ⟨Q, a, LinearMap.ker_eq_top.1 (eq_top_iff.2 (hS ▸ gen_le' fun g x hx => ?_))⟩
  have := map_aeval_of_intertwining (fx π J).subtype (a := (π z).restrict st) (b := π z) (fun _ => rfl) Q ⟨x, fun g hg => hg x hx⟩
  rw [aeval_def, b] at this
  rw [LinearMap.mem_ker, ← map_aeval_of_intertwining (π g) (a := π z) (fun x => by rw [← pi_mul, ← hz, pi_mul]),
    show aeval (π z) Q x = 0 from this.symm, map_zero]
theorem pair_poly {Q Q' : ℂ[X]} (h : Q.Monic) (h' : Q'.Monic) : ∃ R : ℂ[X], R.Monic ∧
    ∀ (V V' E : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
      (B : V →ₗ[ℂ] V' →ₗ[ℂ] E) (z : Module.End ℂ V) (z' : Module.End ℂ V') (S : Module.End ℂ E), (∀ y y', B (aeval z Q y) y' = 0) →
      (∀ y y', B y (aeval z' Q' y') = 0) → (∀ y y', B (z y) (z' y') = S (B y y')) → ∀ y y', aeval S R (B y y') = 0 := by
  have := h.finite_adjoinRoot
  have := h'.finite_adjoinRoot
  obtain ⟨R, a, b⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) (AdjoinRoot.root Q ⊗ₜ[ℂ] AdjoinRoot.root Q')
  refine ⟨R, a, fun V V' E _ _ _ _ _ _ B z z' S k k' e y y' => ?_⟩
  let φ : AdjoinRoot Q →ₗ[ℂ] V := LinearMap.applyₗ y ∘ₗ (aeval z).toLinearMap ∘ₗ AdjoinRoot.modByMonicHom h
  let φ' : AdjoinRoot Q' →ₗ[ℂ] V' := LinearMap.applyₗ y' ∘ₗ (aeval z').toLinearMap ∘ₗ AdjoinRoot.modByMonicHom h'
  have m : ∀ p p', B (φ (AdjoinRoot.mk Q p)) (φ' (AdjoinRoot.mk Q' p')) = B (aeval z p y) (aeval z' p' y') :=
    fun p p' => by
      conv_rhs => rw [← modByMonic_add_div p Q, ← modByMonic_add_div p' Q']
      simp [φ, φ', k, k']
  let β := TensorProduct.lift (B.compl₁₂ φ φ')
  have := map_aeval_of_intertwining β (a := Algebra.lmul ℂ _ (AdjoinRoot.root Q ⊗ₜ[ℂ] AdjoinRoot.root Q')) (b := S) (fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t a b => simp only [map_add, a, b]
    | tmul s t =>
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
      obtain ⟨p', rfl⟩ := AdjoinRoot.mk_surjective t
      have := m (X * p) (X * p')
      simp only [map_mul, AdjoinRoot.mk_X, aeval_X, Module.End.mul_apply, e, ← m] at this
      simpa [β] using this) R 1
  rw [aeval_algHom_apply, aeval_def, b] at this
  have m1 := m 1 1
  simp only [map_one, Module.End.one_apply] at m1
  simpa [β, Algebra.TensorProduct.one_def, m1] using this.symm
theorem fd_gauge [FiniteDimensional ℂ V] {I : Type} [Finite I] (T : I → Module.End ℂ V) (l : V →ₗ[ℂ] ℂ) :
    ∃ (p : V → ℝ) (A : ℝ), 1 ≤ A ∧ (∀ i x, p (T i x) ≤ A * p x) ∧ ∀ x, ‖l x‖ ≤ p x := by
  let e := (Module.finBasis ℂ V).equivFun
  let T' := fun i => LinearMap.toContinuousLinearMap (e.conj (T i))
  let l' := LinearMap.toContinuousLinearMap (l ∘ₗ e.symm.toLinearMap)
  obtain ⟨A, hA⟩ := (Set.finite_range fun i => ‖T' i‖).bddAbove
  refine ⟨fun x => ‖l'‖ * ‖e x‖, max 1 A, le_max_left _ _, fun i x => ?_, fun x => by simpa [l'] using l'.le_opNorm (e x)⟩
  have := (T' i).le_opNorm (e x)
  simp only [T', LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at this
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right
    ((hA ⟨i, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _))) (norm_nonneg _)
end alg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
theorem glDatum_torus_eq₂ (μ : Fin n → ℤ) : (glD v (Fin n)).t μ = tμ n v μ := ((glD v _).φ_t trivial).trans (Units.ext rfl)
theorem exists_monic_annihilating_jacquet (hs : Smooth π) (hi : Irred π) (μ : Fin n → ℤ) : ∃ Q : ℂ[X], Q.Monic ∧
    ∀ y, aeval (π (tμ n v μ)) Q y ∈ cv π (unipotentRadicalGL μ (Fv F v)) := by
  let D := glD v (Fin n)
  obtain ⟨Q, a, b⟩ := cen_poly (D.jac_adm (admissible_of_smooth_irreducible_GL v π hs hi) (μ := μ) trivial) (D.jac_fg trivial hs (irr_fg hi))
    (z := ⟨D.t μ, D.t_L trivial μ⟩) fun g => Subtype.ext (D.t_comm trivial g.2)
  refine ⟨Q, a, fun y => (Submodule.Quotient.mk_eq_zero (cv π (D.U μ))).1 ?_⟩
  have := map_aeval_of_intertwining (cv π (D.U μ)).mkQ (a := π (D.t μ)) (b := D.jac π μ ⟨D.t μ, D.t_L trivial μ⟩) (fun _ => rfl) Q y
  rwa [b, glDatum_torus_eq₂] at this
theorem whittaker_torus_add_eq_Uop (h : Cond ψ c) (hs : Smooth π) (hΛ : IsWhittakerFunctionalGL π ψ Λ) {m : ℕ} (hm : 0 < m) (hc : -c ≤ m) {μ ν : Fin n → ℤ}
    (hμ : Antitone μ) (hν : Antitone ν) (x : fx π ((glD v _).J m)) :
    Λ (π (tμ n v (μ + ν)) x) = Λ (π (tμ n v μ) ((glD v _).Uop hs m ν x)) := by
  have := coinvariantsKer_le₂ (S := LinearMap.ker (Λ ∘ₗ π (tμ n v μ))) (fun u hu ξ => ?_)
    ((glD v _).Uop_sub hs hm (ν := ν) trivial trivial le_rfl x)
  · rw [LinearMap.mem_ker, map_sub, sub_eq_zero, glDatum_torus_eq₂] at this
    rw [tμ_add, pi_mul]; exact this.symm
  have u1 : UniT u := fun a b l => mem_unipotentRadicalGL.1 hu.1 a b (hν l)
  have u2 : Cong v m u.val := hu.2.1
  rw [LinearMap.mem_ker, map_sub, LinearMap.comp_apply, ← pi_mul, ← inv_mul_cancel_right (tμ n v μ * u) (tμ n v μ),
    pi_mul, hΛ (tμ n v μ * u * (tμ n v μ)⁻¹) (u1.conj_diagonalGL _), h.1, sub_eq_zero]
  · simp
  rw [superdiagonalSum_eq_sum]
  refine norm_sum_le_of_le_local _ _ (residueCard_zpow_pos _).le fun a _ => ?_
  split_ifs with e
  · have := u2 a ⟨a + 1, e⟩
    rw [Matrix.sub_apply, one_apply_ne (by simp [Fin.ext_iff]), sub_zero, ← qn] at this
    have l := hμ (show a ≤ ⟨a + 1, e⟩ from Nat.le_succ _)
    rw [norm_tμ_conj]
    refine (mul_le_mul_of_nonneg_left this (residueCard_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact residueCard_zpow_mono (by omega)
  · exact norm_zero.le.trans (residueCard_zpow_pos _).le
def Gauge (W : GG n v → ℂ) : Prop := ∃ (c : ℕ) (C A : ℝ), 1 ≤ A ∧ ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n),
  (W (tμ n v μ * k) ≠ 0 → ∀ i j : Fin n, j.val = i + 1 → μ j - c ≤ μ i) ∧
  ‖W (tμ n v μ * k)‖ ≤ C * A ^ ∑ i, (μ i).natAbs
theorem whittaker_torus_support_bound (h : Cond ψ c) (hΛ : IsWhittakerFunctionalGL π ψ Λ) {m : ℕ} (hm : 0 < m) {x} (hx : x ∈ fx π (PrincipalCongruenceSubgroupGL v _ m)) {μ}
    (e : Λ (π (tμ n v μ) x) ≠ 0) (i j : Fin n) (l : j.val = i + 1) : μ j - (c + m) ≤ μ i := by
  by_contra! b
  obtain ⟨a, a1, a2⟩ := h.2
  have ij : i < j := by show i.val < j.val; omega
  have := hΛ _ (GelfandKazhdan.unitriangular_transvection ij a) (π (tμ n v μ) x)
  rw [← pi_mul, Sph.tv_mul_torus_eq_torus_mul_tv, pi_mul, hx _ ((mem_principalCongruenceSubgroupGL_pos hm).2 fun s t => ?_), GelfandKazhdan.supA_tv_eq_ite_mul, if_pos l, one_mul] at this
  · exact a2 (Circle.coe_eq_one.1 ((mul_eq_right₀ e).1 this.symm))
  rw [Matrix.sub_apply, WhittakerFunctionals.transvectionGL_val_apply, add_sub_cancel_left, ← qn]
  split_ifs
  · rw [norm_mul, norm_unif_zpow]
    refine (mul_le_mul_of_nonneg_left a1 (residueCard_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact residueCard_zpow_mono (by omega)
  · exact norm_zero.le.trans (residueCard_zpow_pos _).le
theorem gauge (h : Cond ψ c) (ha : Admis π) (hΛ : IsWhittakerFunctionalGL π ψ Λ) (y : V) : Gauge fun g => Λ (π g y) := by
  let D := glD v (Fin n)
  obtain ⟨m0, h0, hy⟩ := D.exists_mem_fixedVectors_congruence ha.1 y
  let c' := (c + m0).toNat
  let κ : Fin n → ℤ := fun i => c' * i
  have fin := (orb_fin ha.1 integralGLSubgroup_compact y).image (π (tμ n v κ))
  obtain ⟨m, hm, hc, hf⟩ : ∃ m : ℕ, 0 < m ∧ -c ≤ m ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), π (tμ n v κ) (π k y) ∈ fx π (D.J m) := by
    obtain ⟨m, a, b⟩ := D.exists_J ((eventually_all_finite fin).2 fun x _ => smooth_iff.1 ha.1 x)
    exact ⟨m + (-c).toNat, by omega, by omega, fun k hk => D.fixedVectors_congruence_mono (Nat.le_add_right _ _)
      fun j hj => b j hj _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩⟩
  have := (D.adm_iff.1 ha).2 m hm
  obtain ⟨p, A, A1, pT, pl⟩ := fd_gauge (fun i : Fin n → SignType => D.Uop ha.1 m fun a => i a)
    (Λ ∘ₗ (fx π (D.J m)).subtype)
  have key : ∀ (N : ℕ) μ, Antitone μ → (∀ a, (μ a).natAbs ≤ N) → ∀ x : fx π (D.J m),
      ‖Λ (π (tμ n v μ) x)‖ ≤ A ^ N * p x := fun N => by
    induction N with
    | zero => intro μ _ b x; rw [show μ = 0 from funext fun a => by simpa using b a]; simpa using pl x
    | succ N ih =>
      intro μ a b x
      have s : ∀ t : ℤ, ((SignType.sign t : SignType) : ℤ) = if 0 < t then 1 else if t < 0 then -1 else 0 := fun t => by
        rw [sign_apply]; split_ifs <;> rfl
      rw [← sub_add_cancel μ fun a => SignType.sign (μ a), whittaker_torus_add_eq_Uop h ha.1 hΛ hm hc
        (fun i j l => by have := a l; simp only [Pi.sub_apply, s]; split_ifs <;> omega)
        (fun i j l => by have := a l; simp only [s]; split_ifs <;> omega), pow_succ, mul_assoc]
      exact (ih _ (fun i j l => by have := a l; simp only [Pi.sub_apply, s]; split_ifs <;> omega)
        (fun i => by have := b i; simp only [Pi.sub_apply, s]; split_ifs <;> omega) _).trans
        (mul_le_mul_of_nonneg_left (pT _ x) (by positivity))
  obtain ⟨C, hC⟩ := ((fin.preimage (f := (fx π (D.J m)).subtype) Subtype.val_injective.injOn).image p).bddAbove
  have sp : ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), Λ (π (tμ n v μ * k) y) ≠ 0 → ∀ i j : Fin n, j.val = i + 1 → μ j - c' ≤ μ i :=
    fun μ k hk e i j l => by
      have := whittaker_torus_support_bound h hΛ h0 (D.compact_apply_mem_fixed hk hy) (by rwa [pi_mul] at e) i j l
      omega
  refine ⟨c', |C| * A ^ (c' * n), A, A1, fun μ k hk => ⟨sp μ k hk, ?_⟩⟩
  by_cases z : Λ (π (tμ n v μ * k) y) = 0
  · simp only [z, norm_zero]; positivity
  have an : Antitone (μ - κ) := by
    rcases n with _ | n
    · exact fun a => a.elim0
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    have := sp μ k hk z i.castSucc i.succ (by simp)
    simp only [Pi.sub_apply, κ, Fin.val_succ, Fin.val_castSucc]; push_cast; linarith
  have := key (c' * n + ∑ i, (μ i).natAbs) _ an (fun a => by
    have h1 := Finset.single_le_sum (f := fun i => (μ i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h2 : c' * a ≤ c' * n := Nat.mul_le_mul_left _ a.2.le
    simp only [Pi.sub_apply, κ, ← Nat.cast_mul] at *; omega) ⟨_, hf k hk⟩
  rw [← pi_mul, ← tμ_add, sub_add_cancel, ← pi_mul] at this
  refine this.trans ?_
  rw [pow_add, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hC ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩).trans (le_abs_self C)) (by positivity)
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (ρ : Representation ℂ (GG n v) V) (ρ' : Representation ℂ (GG m v) V')
variable (ψ)
section
variable {E : Type} [AddCommGroup E] [Module ℂ E]
structure MirabolicDescentStep (hn : k < n) (hm : k ≤ m) (τ : (Fv F v)ˣ →* Module.End ℂ E) (B : V →ₗ[ℂ] V' →ₗ[ℂ] E) : Prop where
  u : Unr τ
  g : ∀ (g : GG k v) y y', B (ρ (emb hn.le g) y) (ρ' (emb hm g) y') = τ (GeneralLinearGroup.det g) (B y y')
  w : ∀ w, IsUnipotentTrivialColumns (k + 1) w → ∀ y y', B (ρ w y) y' = (ψ (supA w.val) : ℂ) • B y y'
  w' : ∀ w, IsUnipotentTrivialColumns (k + 1) w → ∀ y y', B y (ρ' w y') = (ψ⁻¹ (supA w.val) : ℂ) • B y y'
  x : ∀ (hm' : k < m) u y y', B (ρ (xk hn u) y) (ρ' (xk hm' u) y') = B y y'
def sc (τ : (Fv F v)ˣ →* Module.End ℂ E) : (Fv F v)ˣ →* Module.End ℂ E where
  toFun t := ((‖t.val‖ : ℝ) : ℂ) • τ t
  map_one' := by simp
  map_mul' a b := by rw [smul_mul_smul_comm, map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul]
end
def Gd (f : GG k v → ℂ) : Prop := f 1 = 1 ∧ ∀ g, f g = 0 ∨ f g = 1 ∧ ‖g.val.det‖ = 1
variable (Λ : V →ₗ[ℂ] ℂ) (Λ' : V' →ₗ[ℂ] ℂ) (y1' : V')
def Res (hn : k < n) (hm : k ≤ m) : Prop := ∃ (y0 : V) (Q : ℂ[X]), Q ≠ 0 ∧
  Gd (fun g : GG k v => Λ (ρ (emb hn.le g) y0) * Λ' (ρ' (emb hm g) y1')) ∧
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (B : V →ₗ[ℂ] V' →ₗ[ℂ] E), MirabolicDescentStep ψ ρ ρ' hn hm τ B → B y0 y1' = 0 →
    ∀ y y', aeval (τ (unif v)) Q (B y y') = 0
variable {ρ ρ' ψ Λ Λ' y1'} {E : Type} [AddCommGroup E] [Module ℂ E] {τ : (Fv F v)ˣ →* Module.End ℂ E}
theorem mirabolicDescentStep_of_equivariant (hn : k + 1 ≤ n) (hm : k + 1 ≤ m) {D} {fl : V →ₗ[ℂ] V' →ₗ[ℂ] E}
    (H : TrilinearFormData (ρ.comp (emb hn)) (ρ'.comp (emb hm)) τ D) (h : IsLocallyDiagonalForm (ρ.comp (emb hn)) (ρ'.comp (emb hm)) D fl)
    (w : ∀ w, IsUnipotentTrivialColumns (k + 1) w → ∀ y y', fl (ρ w y) y' = (ψ (supA w.val) : ℂ) • fl y y')
    (w' : ∀ w, IsUnipotentTrivialColumns (k + 1) w → ∀ y y', fl y (ρ' w y') = (ψ⁻¹ (supA w.val) : ℂ) • fl y y') :
    MirabolicDescentStep ψ ρ ρ' hn (Nat.le_of_succ_le hm) (sc τ) fl := by
  refine ⟨fun t e => by simp [sc, e, H.u t e], fun g y y' => ?_, w, w', fun hm' u y y' => ?_⟩
  · have := h.eqv H (eA_vecMul_emb g) y y'
    simp only [MonoidHom.comp_apply, emb_emb] at this
    rw [this, emb_det, show GeneralLinearGroup.det (emb _ g) = GeneralLinearGroup.det g from
      Units.ext (emb_det _ g)]; rfl
  · have := h.eqv H (eA_vecMul_xk u) y y'
    simp only [MonoidHom.comp_apply, emb_xk'] at this
    rw [this, H.u.det (by rw [(uniT_xk _ u).det, norm_one]), (uniT_xk _ u).det]; simp
theorem isUnitDetIndicator_succ (hn : k + 1 ≤ n) (hm : k + 1 ≤ m) (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') {y0 j}
    (s : IsCommonLevel (ρ.comp (emb hn)) (ρ'.comp (emb hm)) j y0 y1')
    (G : Gd (fun g : GG k v => Λ (ρ (emb (Nat.le_of_succ_le hn) g) y0) * Λ' (ρ' (emb (Nat.le_of_succ_le hm) g) y1'))) :
    Gd (fun g : GG (k + 1) v => (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) * Λ (ρ (emb hn g) y0) * Λ' (ρ' (emb hm g) y1')) := by
  refine ⟨?_, fun g => ?_⟩
  · have := G.1
    simp only [map_one, Units.val_one, vecMul_one, ballIndicator_apply, sub_self] at this ⊢
    rw [if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le), one_mul, this]
  beta_reduce
  by_cases b : ‖eA _ _ ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(j : ℤ))
  swap; · left; rw [ballIndicator_apply, if_neg b, zero_mul, zero_mul]
  obtain ⟨κ, k1, k2⟩ := trK s.1 b
  obtain ⟨g', u, e⟩ := mirabolic_decomposition₂ (p := g * κ⁻¹) (by
    rw [Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp)
  rw [mul_inv_eq_iff_eq_mul] at e
  have s1 : ρ (emb hn κ) y0 = y0 := (s.2 κ k1).1
  have s2 : ρ' (emb hm κ) y1' = y1' := (s.2 κ k1).2
  have : ‖g.val.det‖ = ‖g'.val.det‖ := by
    rw [e, Units.val_mul, Units.val_mul, det_mul, det_mul, (uniT_xk _ u).det, emb_det, norm_mul,
      norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ k1), one_mul, mul_one]
  rw [ballIndicator_apply, if_pos b, one_mul, this, e]
  simp only [map_mul, Module.End.mul_apply, s1, s2, emb_emb, emb_xk']
  rw [hΛ _ (uniT_xk _ _), hΛ' _ (uniT_xk _ _), supA_xk_eq_dotProduct, supA_xk_eq_dotProduct, mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul]
  exact G.2 g'
theorem comm_aeval (Q : ℂ[X]) (t) : Commute (aeval (sc τ (unif v)) Q) (τ t) :=
  LinearMap.ext fun x => (map_aeval_of_intertwining (τ t) (fun x => by
    simp only [sc, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply,
      ← map_mul, mul_comm]) Q x).symm
def nxt (v : Pl F) (k : ℕ) (R Q : ℂ[X]) : ℂ[X] := R.comp (X ^ (k + 1)) * Q.comp (C (((qv v)⁻¹ : ℝ) : ℂ) * X)
theorem nextPolynomial_ne_zero {R Q : ℂ[X]} (h : R.Monic) (h' : Q ≠ 0) : nxt v k R Q ≠ 0 := by
  have q : (((qv v)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 (residueCard_pos₃ v)).ne'
  refine mul_ne_zero (h.comp (monic_X_pow _) (by simp)).ne_zero fun e => ?_
  rcases comp_eq_zero_iff.1 e with e | e
  · exact h' e
  · have := congrArg (coeff · 1) e.2
    simp only [coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ] at this; exact q this
theorem aeval_nxt_apply (R Q : ℂ[X]) (z : E) : aeval (τ (unif v)) (nxt v k R Q) z =
    aeval (τ (GeneralLinearGroup.det (tμ (k + 1) v fun _ => 1))) R (aeval (sc τ (unif v)) Q z) := by
  rw [nxt, map_mul, aeval_comp, aeval_comp, show GeneralLinearGroup.det (tμ (k + 1) v fun _ => 1) = unif v ^ (k + 1)
    from Units.ext (by rw [GeneralLinearGroup.val_det_apply, tμ_det]; simp [← zpow_natCast])]
  simp [sc, norm_unif, Algebra.smul_def]
theorem embed_torus_one_eq_fundamentalCoweight (h : k ≤ n) : emb h (tμ k v fun _ => 1) = tμ n v (om n k) := Units.ext (Matrix.ext fun a b => by
  rw [emb_val, upperLeftEmbedMatrix_apply]
  simp only [tμ, diagonalGL_val, diagonal_apply, one_apply, om, Fin.ext_iff]
  split_ifs <;> first | rfl | omega)
theorem rad_dec (h : k < n) {w : GG n v} (hw : w ∈ unipotentRadicalGL (om n k) (Fv F v)) :
    ∃ u w', IsUnipotentTrivialColumns (k + 1) w' ∧ supA w'.val = 0 ∧ w = xk h u * w' := by
  have r := mem_unipotentRadicalGL.1 hw
  have y : IsUnipotentTrivialColumns k w := ⟨fun a b l => r a b (by have : b.val ≤ a.val := l; simp only [om]; split_ifs <;> omega),
    fun a b l => r a b (by simp only [om]; split_ifs <;> omega)⟩
  obtain ⟨u, w', a, b, e⟩ := exists_xk_mul_Yk_succ h y
  refine ⟨u, w', a, ?_, b⟩
  have := superdiagonalSum_mul (uniT_xk h u) a.1
  rw [← b, show supA w.val = supA (xk h u).val from ?_] at this
  · exact left_eq_add.1 this
  rw [superdiagonalSum_eq_sum, superdiagonalSum_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with l
  · rw [xk_val_eq_xM, xM_apply_eq_dite]; split_ifs with p
    · rw [e]; exact congrArg _ (Fin.ext p.2)
    · exact r _ _ (by simp only [om] at *; split_ifs <;> omega)
  · rfl
theorem rad_top {w : GG n v} (hw : w ∈ unipotentRadicalGL (om n n) (Fv F v)) : w = 1 :=
  Units.ext (Matrix.ext fun a b => mem_unipotentRadicalGL.1 hw a b (by simp [om]))
theorem eventually_mul_ballIndicator_eq_smul (h : Cond ψ c) (ξ u : Fin k → Fv F v) : ∀ᶠ j : ℕ in atTop,
    h.mul (· ⬝ᵥ u) (by fun_prop) (bl ξ (-j)) = (ψ (ξ ⬝ᵥ u) : ℂ) • bl ξ (-j) := by
  obtain ⟨l, hl⟩ := exists_le_residueCard_zpow (v := v) ‖u‖
  filter_upwards [eventually_ge_atTop (l - c).toNat] with j hj
  refine Subtype.ext (funext fun x => ?_)
  show (ψ (x ⬝ᵥ u) : ℂ) * (bl ξ (-j)).1 x = ψ (ξ ⬝ᵥ u) * (bl ξ (-j)).1 x
  by_cases e : (bl ξ (-j)).1 x = 0
  · rw [e, mul_zero, mul_zero]
  · have := h.dot_triv (norm_sub_le_of_bl_ne_zero e) (hl.trans (residueCard_zpow_mono (by omega)))
    rw [← sub_add_cancel x ξ, add_dotProduct, AddChar.map_add_eq_mul, this, one_mul]
theorem res_zero (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ) (hi : Irred ρ) (hs' : Smooth ρ') (hi' : Irred ρ')
    (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') {y1} (e : Λ y1 = 1) (e' : Λ' y1' = 1) (hn : 0 < n) :
    Res ψ ρ ρ' Λ Λ' y1' hn (Nat.zero_le m) := by
  refine ⟨y1, 1, one_ne_zero, ⟨by simp [e, e'], fun g => .inr ⟨by
    rw [show g = 1 from Units.ext (Subsingleton.elim _ _)]; simp [e, e'], by simp⟩⟩, fun E _ _ τ B S z y y' => ?_⟩
  rw [map_one, Module.End.one_apply]
  refine GelfandKazhdan.dual_ext fun ℓ => ?_
  obtain ⟨a, ha⟩ := whittaker_functional_unique hc h1 hs hi hΛ (l' := ℓ ∘ₗ B.flip y') (fun u hu x => by simp [S.w u (Yk_one_of_uniT hu)])
    (by rintro rfl; simp at e)
  obtain ⟨b, hb⟩ := whittaker_functional_unique (cont_inv hc) (inv_ne_one.2 h1) hs' hi' hΛ' (l' := ℓ ∘ₗ B y1)
    (fun u hu x => by simp only [LinearMap.comp_apply, S.w' u (Yk_one_of_uniT hu), map_smul, smul_eq_mul])
    (by rintro rfl; simp at e')
  have p := LinearMap.congr_fun ha y
  have q := LinearMap.congr_fun ha y1
  have r := LinearMap.congr_fun hb y'
  have s := LinearMap.congr_fun hb y1'
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, e, e', z, map_zero, smul_eq_mul,
    mul_one] at p q r s
  rw [p, ← q, r, ← s]; simp
theorem MirabolicDescentStep.desc (h : Cond ψ c) (hs : Smooth ρ) (hs' : Smooth ρ') {hn : k + 1 < n} {hm : k + 1 ≤ m} {B}
    (S : MirabolicDescentStep ψ ρ ρ' hn hm τ B) : ∃ D fl, (∀ y y' φ, D y y' φ = B ((XD_xk_of_smooth hn hs).act h y φ) y') ∧
      IsLocallyDiagonalForm (ρ.comp (emb hn.le)) (ρ'.comp (emb hm)) D fl ∧ TrilinearFormData (ρ.comp (emb hn.le)) (ρ'.comp (emb hm)) τ D ∧
      MirabolicDescentStep ψ ρ ρ' hn.le (Nat.le_of_succ_le hm) (sc τ) fl := by
  let X := XD_xk_of_smooth hn hs
  let D : V →ₗ[ℂ] V' →ₗ[ℂ] SchwartzBruhatSpace (k + 1) v →ₗ[ℂ] E := LinearMap.lflip.toLinearMap ∘ₗ (X.act h).compr₂ B
  have hD : ∀ y y' φ, D y y' φ = B (X.act h y φ) y' := fun _ _ _ => rfl
  have H : TrilinearFormData (ρ.comp (emb hn.le)) (ρ'.comp (emb hm)) τ D := ⟨smooth_comp hs _ (emb_cont _),
    smooth_comp hs' _ (emb_cont _), S.u, fun g y y' φ => by
      rw [hD, hD, ← S.g, X.act_conj h (embed_mul_columnUnipotent hn g)]; rfl⟩
  obtain ⟨fl, I⟩ := H.ex
  have a1 : ∀ u y y', fl (ρ (xk hn u) y) y' = (ψ (u ⬝ᵥ eA _ _) : ℂ) • fl y y' := fun u y y' => by
    obtain ⟨j, p, q, r⟩ := ((I.ev H (ρ (xk hn u) y) y').and ((I.ev H y y').and (eventually_mul_ballIndicator_eq_smul h (eA _ _) u))).exists
    rw [p, q, hD, hD, X.act_tr, r, map_smul, map_smul, LinearMap.smul_apply, smul_comm, dotProduct_comm]
  refine ⟨D, fl, hD, I, H, mirabolicDescentStep_of_equivariant hn.le hm H I (fun w hw y y' => ?_) fun w hw y y' => ?_⟩
  · obtain ⟨u, w', a, rfl, -⟩ := exists_xk_mul_Yk_succ hn hw
    rw [pi_mul, a1, superdiagonalSum_mul (uniT_xk _ _) a.1, supA_xk_eq_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]
    congr 1
    obtain ⟨j, p, q⟩ := ((I.ev H (ρ w' y) y').and (I.ev H y y')).exists
    rw [p, q, hD, hD, smul_comm]
    congr 1
    refine X.act_ext h (B.flip y') ((ψ (supA w'.val) : ℂ) • B.flip y') (fun u => ?_) _
    have U : UniT (xk hn u * w' * (xk hn u)⁻¹) := ((uniT_xk _ _).mul a.1).mul (uniT_xk _ _).inv
    have := S.w _ (by simpa only [emb_xk'] using Yk_conj_emb hn a (g := xk (Nat.lt_succ_self _) u) (by rwa [emb_xk']))
      (ρ (xk hn u) y) y'
    rw [superdiagonalSum_mul ((uniT_xk _ _).mul a.1) (uniT_xk _ _).inv, superdiagonalSum_mul (uniT_xk _ _) a.1, superdiagonalSum_inv (uniT_xk _ _),
      add_neg_cancel_comm, ← pi_mul, inv_mul_cancel_right, pi_mul] at this
    exact this
  · rcases hm.lt_or_eq with l | l
    swap; · rw [eq_one_of_Yk_of_le hw l.ge]; simp
    obtain ⟨u, w', a, rfl, -⟩ := exists_xk_mul_Yk_succ l hw
    rw [pi_mul, superdiagonalSum_mul (uniT_xk _ _) a.1, supA_xk_eq_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]
    obtain ⟨j, p, q, r⟩ := ((I.ev H y (ρ' (xk l u) (ρ' w' y'))).and ((I.ev H (ρ (xk hn (-u)) y) y').and
      (I.ev H y y'))).exists
    rw [smul_comm, AddChar.inv_apply _ (u ⬝ᵥ _), ← neg_dotProduct, ← a1, p, q, hD, hD, smul_comm, ← X.act_comm,
      ← S.w' w' a, ← S.x l u (ρ (xk hn (-u)) _), ← columnUnipotent_inv, pi_inv']
theorem res_succ (h : Cond ψ c) (hs : Smooth ρ) (hi : Irred ρ) (hs' : Smooth ρ') (hi' : Irred ρ')
    (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') (hn : k + 1 < n) (hm : k + 1 ≤ m)
    (R : Res ψ ρ ρ' Λ Λ' y1' hn.le (Nat.le_of_succ_le hm)) : Res ψ ρ ρ' Λ Λ' y1' hn hm := by
  obtain ⟨y0, Q, Q0, G, K⟩ := R
  obtain ⟨j, s⟩ := (eventually_isCommonLevel (smooth_comp hs _ (emb_cont hn.le)) (smooth_comp hs' _ (emb_cont hm)) y0 y1').exists
  obtain ⟨P, P1, hP⟩ := exists_monic_annihilating_jacquet hs hi (om n (k + 1))
  obtain ⟨P', P1', hP'⟩ := exists_monic_annihilating_jacquet hs' hi' (om m (k + 1))
  obtain ⟨R, R1, hR⟩ := pair_poly P1 P1'
  let X := XD_xk_of_smooth hn hs
  refine ⟨X.act h y0 (bl (eA _ _) (-j)), nxt v k R Q, nextPolynomial_ne_zero R1 Q0, ?_, fun E _ _ τ B S z y y' => ?_⟩
  · convert isUnitDetIndicator_succ hn.le hm hΛ hΛ' s G using 3 with g
    refine X.functional_act_eq_apply_mul h y0 _ (Λ ∘ₗ ρ (emb hn.le g)) _ fun u _ => ?_
    rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, hΛ _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
      dotProduct_mulVec, dotProduct_comm]; rfl
  obtain ⟨D, fl, hD, I, H, S'⟩ := S.desc h hs hs'
  have z' : fl y0 y1' = 0 := by
    have := I j _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
    rw [hD, z, schwartzBruhatIntegral_ballIndicator] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (qC _)
  let T := aeval (sc τ (unif v)) Q
  let B1 := B.compr₂ T
  have k1 : ∀ u y y', B1 (ρ (xk hn u) y) y' = B1 y y' := fun u y y' => X.kill h (B1.flip y')
    (fun y φ e => (congrArg T (hD y y' φ)).symm.trans (I.zero H T (comm_aeval Q) (K E _ fl S' z') y y' φ e)) u y
  rw [aeval_nxt_apply]
  refine hR V V' E B1 (ρ (tμ n v (om n (k + 1)))) (ρ' (tμ m v (om m (k + 1)))) _ (fun y y' => ?_) (fun y y' => ?_)
    (fun y y' => ?_) y y'
  · refine coinvariantsKer_le₂ (S := LinearMap.ker (B1.flip y')) (fun w hw ξ => ?_) (hP y)
    obtain ⟨u, w', a, b, rfl⟩ := rad_dec hn hw
    rw [LinearMap.mem_ker, map_sub, LinearMap.flip_apply, pi_mul, k1]
    simp [B1, S.w w' a, b]
  · refine coinvariantsKer_le₂ (S := LinearMap.ker (B1 y)) (fun w hw ξ => ?_) (hP' y')
    rcases hm.lt_or_eq with l | rfl
    swap; · simp [rad_top hw]
    obtain ⟨u, w', a, b, rfl⟩ := rad_dec l hw
    rw [LinearMap.mem_ker, map_sub, pi_mul, ← k1 u]
    simp [B1, S.w' w' a, b, S.x l]
  · rw [← embed_torus_one_eq_fundamentalCoweight hn.le, ← embed_torus_one_eq_fundamentalCoweight hm, LinearMap.compr₂_apply, S.g, ← Module.End.mul_apply, (comm_aeval Q _).eq]; rfl
theorem res_all (h : Cond ψ c) (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ) (hi : Irred ρ) (hs' : Smooth ρ')
    (hi' : Irred ρ') (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') {y1} (e : Λ y1 = 1) (e' : Λ' y1' = 1) (k : ℕ) :
    ∀ (hn : k < n) (hm : k ≤ m), Res ψ ρ ρ' Λ Λ' y1' hn hm := by
  induction k with
  | zero => exact fun hn _ => res_zero hc h1 hs hi hs' hi' hΛ hΛ' e e' hn
  | succ k ih => exact fun hn hm => res_succ h hs hi hs' hi' hΛ hΛ' hn hm (ih _ _)
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ} {y1' : V'}
theorem res_top {ρ : Representation ℂ (GG (k + 1) v) V} {ρ' : Representation ℂ (GG (k + 1) v) V'}
    (hs : Smooth ρ) (hi : Irred ρ) (hs' : Smooth ρ') (hi' : Irred ρ') (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ')
    (R : Res ψ ρ ρ' Λ Λ' y1' (Nat.lt_succ_self k) (Nat.le_succ k)) : ∃ (y0 : V) (φ0 : SchwartzBruhatSpace (k + 1) v) (Q : ℂ[X]), Q ≠ 0 ∧
      Gd (fun g => Λ (ρ g y0) * Λ' (ρ' g y1') * φ0.1 (eA _ _ ᵥ* g.val)) ∧
      ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (D : V →ₗ[ℂ] V' →ₗ[ℂ] SchwartzBruhatSpace (k + 1) v →ₗ[ℂ] E), TrilinearFormData ρ ρ' τ D →
        D y0 y1' φ0 = 0 → ∀ y y' φ, aeval (τ (unif v)) Q (D y y' φ) = 0 := by
  obtain ⟨y0, Q, Q0, G, K⟩ := R
  have e : ρ.comp (emb le_rfl) = ρ := MonoidHom.ext fun g => by simp [emb_self]
  have e' : ρ'.comp (emb le_rfl) = ρ' := MonoidHom.ext fun g => by simp [emb_self]
  obtain ⟨j, s⟩ := (eventually_isCommonLevel hs hs' y0 y1').exists
  obtain ⟨P, P1, hP⟩ := cen_poly (admissible_of_smooth_irreducible_GL v ρ hs hi) (irr_fg hi) (z := tμ _ v fun _ => 1) fun g => (tμ_const_comm 1 g).symm
  obtain ⟨P', P1', hP'⟩ := cen_poly (admissible_of_smooth_irreducible_GL v ρ' hs' hi') (irr_fg hi') (z := tμ _ v fun _ => 1) fun g => (tμ_const_comm 1 g).symm
  obtain ⟨R, R1, hR⟩ := pair_poly P1 P1'
  refine ⟨y0, bl (eA _ _) (-j), nxt v k R Q, nextPolynomial_ne_zero R1 Q0, ?_, fun E _ _ τ D H z y y' φ => ?_⟩
  · have := isUnitDetIndicator_succ le_rfl le_rfl hΛ hΛ' (j := j) (by rwa [e, e']) G
    simp only [emb_self] at this
    exact (congrArg Gd (funext fun g => mul_rotate _ _ _)).mp this
  obtain ⟨fl, I⟩ := H.ex
  have S := mirabolicDescentStep_of_equivariant (ψ := ψ) le_rfl le_rfl (τ := τ) (D := D) (fl := fl) (by rwa [e, e']) (by rwa [e, e'])
    (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl]) (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl])
  have z' : fl y0 y1' = 0 := by
    have := I j _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
    rw [z, schwartzBruhatIntegral_ballIndicator] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (qC _)
  let T := aeval (sc τ (unif v)) Q
  have i0 : (ind (k + 1) v 0).1 0 = 1 := if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le)
  have k1 : ∀ y y' φ, T (D y y' φ) = φ.1 0 • T (D y y' (ind _ v 0)) := fun y y' φ => by
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact I.zero H T (comm_aeval Q) (K E _ fl S z') y y' _ (by show φ.1 0 - φ.1 0 * (ind (k + 1) v 0).1 0 = 0; rw [i0, mul_one, sub_self])
  rw [aeval_nxt_apply, k1, map_smul]
  let B1 : V →ₗ[ℂ] V' →ₗ[ℂ] E := D.compr₂ (T ∘ₗ LinearMap.applyₗ (ind (k + 1) v 0))
  refine smul_eq_zero_of_right _ (hR V V' E B1 (ρ (tμ _ v fun _ => 1)) (ρ' (tμ _ v fun _ => 1)) _
    (fun y y' => by rw [hP, LinearMap.zero_apply, map_zero, LinearMap.zero_apply])
    (fun y y' => by rw [hP', LinearMap.zero_apply, map_zero]) (fun y y' => ?_) y y')
  have := k1 (ρ (tμ _ v fun _ => 1) y) (ρ' (tμ _ v fun _ => 1) y') (opM (tμ _ v fun _ => 1) (ind _ v 0))
  rw [H.e, leviOperator_apply, zero_vecMul, i0, one_smul, ← Module.End.mul_apply, (comm_aeval Q _).eq] at this
  exact this.symm
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
