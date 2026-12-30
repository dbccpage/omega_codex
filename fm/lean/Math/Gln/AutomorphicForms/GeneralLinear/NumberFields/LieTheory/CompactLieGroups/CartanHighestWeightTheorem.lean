import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.TopWeight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.McMullen

open Matrix Function Complex Kronecker
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Lie (IsLie Exp)
open Subgroup (center)

noncomputable section
namespace GeneralLinearForms.Unique.CartanP
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G : Cpt} {d e n r : ℕ}

open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Flow in
theorem exists_quot {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, star (ρ g) = ρ g⁻¹) {x : ι → ℂ} (h : x ≠ 0) :
    ∃ (n : ℕ) (σ : Rep G n) (L : Matrix (Fin n) ι ℂ), IrrOn Set.univ σ ∧ L *ᵥ x ≠ 0 ∧ ∀ g, L * ρ g = (σ g).1 * L := by
  classical
  let τ : URep (prod G) := ⟨ι, ρ.comp (snd G).toMonoidHom, c.comp (snd G).continuous, fun z => (u (snd G z)).symm, fun _ => ρ.map_one⟩
  obtain ⟨κ, _, σ, V, i, s⟩ := τ.decompose
  have one : ∑ k, V k * (V k)ᴴ = 1 := by simpa using (s 1).symm
  obtain ⟨k, hk⟩ : ∃ k, (V k)ᴴ *ᵥ x ≠ 0 := by
    by_contra! z
    apply h
    have : (∑ k, V k * (V k)ᴴ) *ᵥ x = 0 := by simp [sum_mulVec, ← mulVec_mulVec, z]
    rwa [one, one_mulVec] at this
  let E := Fintype.equivFin (σ k).ι
  refine ⟨_, CharP.dn (σ k), (V k)ᴴ.submatrix E.symm id, CharP.dn_irr (i k).1, fun z => hk (funext fun a => ?_), fun g => ?_⟩
  · have := congrFun z (E a)
    simpa [mulVec, dotProduct] using this
  · have q : (V k)ᴴ * ρ g = (σ k).hom (inr G g) * (V k)ᴴ := by
      have : ρ g = _ := s (inr G g)
      rw [this, Matrix.mul_sum, Finset.sum_eq_single k (fun l _ n => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, CharP.orth V (fun k => (i k).2) one n.symm]; simp) (by simp),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, (i k).2, Matrix.one_mul]
    rw [show (CharP.dn (σ k) g).1 = ((σ k).hom (inr G g)).submatrix E.symm E.symm from rfl, submatrix_mul_equiv, ← q]; rfl

def tv (v : Fin d → ℂ) (w : Fin e → ℂ) (p : Fin d × Fin e) : ℂ := v p.1 * w p.2
theorem kronecker_mulVec_tensorVec₂ (A : Mat d) (B : Mat e) (v w) : (A ⊗ₖ B) *ᵥ tv v w = tv (A *ᵥ v) (B *ᵥ w) := by
  ext p; simp only [mulVec, dotProduct, tv, Fintype.sum_prod_type, Finset.sum_mul_sum, kroneckerMap_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem tensorVec_ne_zero {v : Fin d → ℂ} {w : Fin e → ℂ} (a : v ≠ 0) (b : w ≠ 0) : tv v w ≠ 0 := fun z => by
  obtain ⟨i, a⟩ := ne_iff.1 a
  obtain ⟨k, b⟩ := ne_iff.1 b
  exact mul_ne_zero a b (congrFun z (i, k))
def pl (A : Mat d) (B : Mat e) := A ⊗ₖ (1 : Mat e) + (1 : Mat d) ⊗ₖ B
theorem pl_mulVec_tv (A : Mat d) (B : Mat e) (v w) : pl A B *ᵥ tv v w = tv (A *ᵥ v) w + tv v (B *ᵥ w) := by
  simp [pl, add_mulVec, kronecker_mulVec_tensorVec₂]

variable [IsLie G]
open scoped Matrix.Norms.L2Operator in
theorem der (ρ : Rep G d) (X : CompactLieAlgebra G) (i k) : HasDerivAt (fun t : ℝ => (ρ (Exp (t • X))).1 i k) (I * HermitianGenerator ρ X i k) 0 := by
  have := GaussianFoundations.Lie.hasDerivAt_diff (continuous_mats ρ) X
  rw [← I_smul_hermitianGenerator] at this
  exact (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i k)).hasFDerivAt.comp_hasDerivAt 0 this

theorem mul_pl_Hm_eq_Hm_mul {ρ : Rep G d} {π : Rep G e} {σ : Rep G n} {L : Matrix (Fin n) (Fin d × Fin e) ℂ} (h : ∀ g, L * ((ρ g).1 ⊗ₖ (π g).1) = (σ g).1 * L) (X) :
    L * pl (HermitianGenerator ρ X) (HermitianGenerator π X) = HermitianGenerator σ X * L := by
  ext a q
  have A := HasDerivAt.fun_sum (u := Finset.univ) fun p _ => ((der ρ X p.1 q.1).fun_mul (der π X p.2 q.2)).const_mul (L a p)
  have B := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (der σ X a b).mul_const (L b q)
  have := A.unique (B.congr_of_eventuallyEq (.of_forall fun t => congrFun (congrFun (h (Exp (t • X))) a) q))
  apply mul_left_cancel₀ I_ne_zero
  simp only [mul_apply, Finset.mul_sum]
  convert this using 2
  · simp [pl, GaussianFoundations.Lie.Exp_zero]; ring
  · ring

variable {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H : RealCoordinateSpace₂ r} (P : Pin j H)
theorem tens {ρ : Rep G d} {π : Rep G e} {χ ψ} (a : HasCen ρ χ) (b : HasCen π ψ) {μ : RealWeightSpace r} {x} (x0 : x ≠ 0)
    (t : ∀ Z, pl (HermitianGenerator ρ (j Z)) (HermitianGenerator π (j Z)) *ᵥ x = (μ Z : ℂ) • x) (k : ∀ i, pl (P.e ρ i) (P.e π i) *ᵥ x = 0) :
    ∃ (n : ℕ) (σ : Rep G n) (v : Fin n → ℂ), HasCen σ (χ * ψ) ∧ High (HermitianGenerator σ ∘ j) (P.e σ) μ v := by
  obtain ⟨n, σ, L, i, v0, h⟩ := exists_quot (G := G) ⟨⟨fun g => (ρ g).1 ⊗ₖ (π g).1, by simp⟩, fun _ _ => by simp [mul_kronecker_mul]⟩
    (continuous_matrix fun p q => (((continuous_mats ρ).matrix_elem _ _).mul ((continuous_mats π).matrix_elem _ _))) (fun g => by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, val_inv, star_eq_conjTranspose, conjTranspose_kronecker]) x0
  refine ⟨n, σ, L *ᵥ x, ⟨i, fun z => ?_⟩, v0, McMullenTheorem₂.mem_weightSpace_iff_mulVec.2 fun Z => ?_, fun i => ?_⟩
  · obtain ⟨c, hc⟩ := i.2 (σ z).1 fun g _ => by
      show _ = _
      rw [← val_mul, ← val_mul, Subgroup.mem_center_iff.1 z.2]
    have := congrArg (· *ᵥ x) (h z)
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, a.2, b.2, hc, smul_kronecker, kronecker_smul, one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_mulVec, smul_smul] at this
    rw [hc, ← smul_left_injective ℂ v0 this]; simp [mul_comm]
  · rw [mulVec_mulVec, Function.comp, ← mul_pl_Hm_eq_Hm_mul h, ← mulVec_mulVec, t, mulVec_smul]
  · have : P.e σ i * L = L * pl (P.e ρ i) (P.e π i) := by
      rw [Pin.e, Matrix.sub_mul, Matrix.smul_mul, ← mul_pl_Hm_eq_Hm_mul h, ← mul_pl_Hm_eq_Hm_mul h, ← Matrix.mul_smul, ← Matrix.mul_sub]
      congr 1; ext; simp [pl, Pin.e]; ring
    rw [mulVec_mulVec, this, ← mulVec_mulVec, k, mulVec_zero]

theorem le_of_iso {B : Matrix (Fin e) (Fin d) ℂ} (h : Bᴴ * B = 1) : d ≤ e := by
  have := (rank_mul_le_right Bᴴ B).trans (rank_le_height B)
  simpa [h] using this

theorem uniq (h17 : St_words) (h21 : St_top) [ConnectedSpace G] (ρ : Rep G d) (π : Rep G e) {μ v w} (a : IrrOn Set.univ ρ) (b : IrrOn Set.univ π)
    (hv : High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v) (hw : High (HermitianGenerator π ∘ j) (P.e π) μ w) : tr ρ = tr π := by
  obtain ⟨L, -, t⟩ := h21 G r j H P d ρ
  obtain ⟨L', -, t'⟩ := h21 G r j H P e π
  obtain ⟨B, u, bT, be⟩ := (h17 _ _ _ _ _ _ _ μ v L hv).2.2.2 _ _ _ w L' hw ((t μ v hv).2 (McMullenTheorem₂.irr_top a)).1
  obtain ⟨B', u', -⟩ := (h17 _ _ _ _ _ _ _ μ w L' hw).2.2.2 _ _ _ v L hv ((t' μ w hw).2 (McMullenTheorem₂.irr_top b)).1
  obtain rfl := (le_of_iso u).antisymm (le_of_iso u')
  let s := Set.range j ∪ Set.range P.X ∪ Set.range P.Y
  let S : Subgroup G := (McMullenTheorem₂.Phi ((fun W => (W, W)) '' s)).comap ((MonoidHom.id G).prod (.id G))
  have c : IsClosed (S : Set G) := (McMullenTheorem₂.closed_Phi _).preimage (continuous_id.prodMk continuous_id)
  have o := McMullenTheorem₂.onto (K := G.sub S c) S.subtype continuous_subtype_val P.span fun W m t => ⟨⟨_, McMullenTheorem₂.Exp_Phi (Set.mem_image_of_mem (fun W => (W, W)) m) t⟩, rfl⟩
  funext g
  obtain ⟨⟨g, m⟩, rfl⟩ := o g
  have q : B * (ρ g).1 = (π g).1 * B := m d ρ π B (by
    rintro _ ⟨W, (⟨Z, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩, rfl⟩
    · exact bT Z
    · simp only [McMullenTheorem₂.X_eq, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, be]
    · simp only [McMullenTheorem₂.Y_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, be])
  show (ρ g).1.trace = (π g).1.trace
  rw [← one_mul (ρ g).1, ← u, mul_assoc, q, trace_mul_comm, mul_assoc, mul_eq_one_comm.1 u, mul_one]

end CartanP
open CartanP McMullenTheorem₂
theorem s_cartan (h17 : St_words) (h21 : St_top) : St_cartan := by
  intro K _ r j H P _ Tp
  refine ⟨?_, ?_, ?_, fun d e ρ π μ v w => uniq P h17 h21 ρ π⟩
  · have z : ∀ X, HermitianGenerator (1 : Rep K 1) X = 0 := fun X => by
      ext i k
      have := (der (1 : Rep K 1) X i k).unique (hasDerivAt_const _ _)
      simpa using this
    refine ⟨1, 1, 1, ⟨⟨one_pos, fun M _ => ⟨M 0 0, ?_⟩⟩, fun z => by simp⟩, one_ne_zero, mem_weightSpace_iff_mulVec.2 fun Z => by simp [z], fun i => by simp [Pin.e, z]⟩
    ext i k; simp [Subsingleton.elim i 0, Subsingleton.elim k 0]
  · rintro μ χ ν ψ ⟨d, ρ, v, a, hv⟩ ⟨e, π, w, b, hw⟩
    refine tens P a b (tensorVec_ne_zero hv.1 hw.1) (fun Z => ?_) fun i => ?_
    · have := mem_weightSpace_iff_mulVec.1 hv.2.1 Z
      have := mem_weightSpace_iff_mulVec.1 hw.2.1 Z
      ext p; simp_all [pl_mulVec_tv, tv]; ring
    · ext p; simp [pl_mulVec_tv, tv, hv.2.2, hw.2.2]
  · rintro μ χ i ⟨d, ρ, v, a, hv⟩
    have L := (h21 K r j H P d ρ).1
    have ef (k) := WordsP.e_cons L hv.2.1 k i []
    have wt := mem_weightSpace_iff_mulVec.1 (WordsP.word_wt L hv.2.1 [i])
    have wv := mem_weightSpace_iff_mulVec.1 hv.2.1
    simp only [WordsP.word_cons, WordsP.word_nil, hv.2.2, mulVec_zero, zero_add, List.map_nil, List.sum_nil, sub_zero, List.map_cons, List.sum_cons,
      add_zero, Function.comp] at ef wt wv
    refine ⟨?_, fun p => tens P a a (x := tv ((P.e ρ i)ᴴ *ᵥ v) v - tv v ((P.e ρ i)ᴴ *ᵥ v)) (fun z => ?_) (fun Z => ?_) fun k => ?_⟩
    · open scoped ComplexOrder in
      have n := dotProduct_star_self_nonneg ((P.e ρ i)ᴴ *ᵥ v)
      open scoped ComplexOrder in
      have m := (dotProduct_star_self_pos_iff).2 hv.1
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, ef, ite_eq_left rfl, dotProduct_smul, smul_eq_mul] at n
      exact (mul_nonneg_iff_of_pos_right (Complex.lt_def.1 m).1).1 (by simpa using (Complex.le_def.1 n).1)
    · have := congrArg ((P.e ρ i ⊗ₖ (1 : Mat d)) *ᵥ ·) z
      simp only [mulVec_sub, kronecker_mulVec_tensorVec₂, ef, hv.2.2, ite_true, one_mulVec, mulVec_zero] at this
      refine tensorVec_ne_zero (smul_ne_zero (ofReal_ne_zero.2 p.ne') hv.1) hv.1 (.trans ?_ this)
      ext; simp [tv]
    · simp only [mulVec_sub, pl_mulVec_tv, wt, wv]
      ext; simp [tv]; ring
    · simp only [mulVec_sub, pl_mulVec_tv, ef, hv.2.2]
      ext; simp only [tv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

end GeneralLinearForms.Unique
