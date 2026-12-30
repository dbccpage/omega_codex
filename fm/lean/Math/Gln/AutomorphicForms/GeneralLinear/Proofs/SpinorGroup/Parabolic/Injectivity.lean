import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Parabolic.Elements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem conj_f (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) (w : Fin n → R) : ∃ (u : Fin n → R) (t : R),
    ((pp a)⁻¹).val * lc (fM R) w * (pp a).val = lc (eM R) u + lc (fM R) (w ᵥ* a.2.2.val) + t • pM R n := by
  obtain ⟨x, z, h⟩ := a
  set s : R := w ⬝ᵥ sh x with hs
  set v : Fin n → R := w ᵥ* sk x - (w ⬝ᵥ sh x) • sh x with hv
  refine ⟨(h⁻¹).val *ᵥ v, s, ?_⟩
  have e1 : lc (fM R) w * nM x = nM x * (lc (fM R) w + s • pM R n + lc (eM R) v) := (hn.cj x w).2
  have e2 : lc (fM R) w * (lv h).val = (lv h).val * lc (fM R) (w ᵥ* h.val) := (hm.cj h w).2.1
  have e3 : (lv h).val * pM R n = pM R n * (lv h).val := (hm.cj h w).2.2
  have e4 : (lv h).val * lc (eM R) ((h⁻¹).val *ᵥ v) = lc (eM R) v * (lv h).val := by
    rw [(hm.cj h _).1, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have key : lc (fM R) w * (pp (x, z, h)).val =
      (pp (x, z, h)).val * (lc (eM R) ((h⁻¹).val *ᵥ v) + lc (fM R) (w ᵥ* h.val) + s • pM R n) := by
    show lc (fM R) w * ((nn x).val * (blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val * (lv h).val) =
      (nn x).val * (blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val * (lv h).val * _
    rw [(hn.val x).1, spinorParabolic_scalar_val hm]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one]
    congr 1
    rw [← mul_assoc, e1, mul_assoc, mul_assoc]
    congr 1
    rw [add_mul, add_mul, mul_add, mul_add, e2, e4, smul_mul_assoc, mul_smul_comm, e3]
    abel
  rw [mul_assoc, key, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem conj_ent (hr : Rel R n) (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) (i j : Fin n) :
    (((pp a)⁻¹).val * fM R i * (pp a).val) (oo n) (ix n {j}) = a.2.2.val i j := by
  obtain ⟨u, t, e⟩ := conj_f hm hn a (Pi.single i 1)
  rw [lc_single] at e
  rw [((hr.co _ _ _ _ e).2 j).1, single_one_vecMul]
  rfl

theorem comm_ff (hr : Rel R n) (i a b : Fin n) : Commute (fM R i) (fM R a * fM R b) := by
  have h1 : fM R i * fM R a = -(fM R a * fM R i) := eq_neg_of_add_eq_zero_left (hr.ff i a).1
  have h2 : fM R i * fM R b = -(fM R b * fM R i) := eq_neg_of_add_eq_zero_left (hr.ff i b).1
  show fM R i * (fM R a * fM R b) = fM R a * fM R b * fM R i
  rw [← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg, mul_assoc]

theorem comm_fp (hr : Rel R n) (i a : Fin n) : Commute (fM R i) (fM R a * pM R n) := by
  have h1 : fM R i * fM R a = -(fM R a * fM R i) := eq_neg_of_add_eq_zero_left (hr.ff i a).1
  have h2 : pM R n * fM R i = -(fM R i * pM R n) := (hr.pm.2 i).2
  show fM R i * (fM R a * pM R n) = fM R a * pM R n * fM R i
  rw [← mul_assoc, h1, neg_mul, mul_assoc, mul_assoc, h2, mul_neg]

theorem commute_fM_oppositeUnipotent (hr : Rel R n) (hn : UnipotentElementProperties R n d) (x : RadicalRoot d n → R) (i : Fin n) : Commute (fM R i) (nb x).val := by
  rw [(hn.nb x).1]
  apply Commute.mul_right
  · apply Commute.sub_right (Commute.one_right _)
    have : lc (fM R) (sh x) * pM R n = ∑ k, sh x k • (fM R k * pM R n) := by
      simp [lc, Finset.sum_mul]
    rw [this]
    exact Commute.sum_right _ _ _ fun k _ => (comm_fp hr i k).smul_right _
  · apply Commute.list_prod_right
    intro y hy
    obtain ⟨α, _, rfl⟩ := List.mem_map.1 hy
    exact (Commute.one_right _).add_right ((comm_ff hr i _ _).smul_right _)

theorem pp_inv_mul_nb_entries (ha : St_act) (hr : Rel R n) (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) (x : RadicalRoot d n → R) (y : SpinorGL R n)
    (hy : y = (pp a)⁻¹ * nb x) : y.val (oo n) (oo n) = (a.2.1⁻¹).val ∧
    ∀ i j, (y.val * fM R i * (y⁻¹).val) (oo n) (ix n {j}) = a.2.2.val i j := by
  subst hy
  constructor
  · rw [parabolicElement_inv₃ ha hm hn, Units.val_mul, congrFun (pp_mul_oo_row_eq_smul hm hn _ _) (oo n)]
    show (a.2.1⁻¹).val * (nb x).val (oo n) (oo n) = _
    rw [(hn.nb x).2.1, mul_one]
  · intro i j
    rw [← conj_ent hr hm hn a i j, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    have c : (nb x).val * fM R i = fM R i * (nb x).val := (commute_fM_oppositeUnipotent hr hn x i).eq.symm
    refine congrFun (congrFun (congrArg (fun M : SpinorMatrix R n => (M : Fin (2 ^ n) → Fin (2 ^ n) → R)) ?_) (oo n)) (ix n {j})
    calc ((pp a)⁻¹).val * (nb x).val * fM R i * (((nb x)⁻¹).val * (pp a).val)
        = ((pp a)⁻¹).val * ((nb x).val * fM R i) * ((nb x)⁻¹).val * (pp a).val := by simp only [mul_assoc]
      _ = ((pp a)⁻¹).val * fM R i * ((nb x).val * ((nb x)⁻¹).val) * (pp a).val := by rw [c]; simp only [mul_assoc]
      _ = _ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem nn_inj (hn : UnipotentElementProperties R n d) (x x' : RadicalRoot d n → R) (h : nn x = nn x') : x = x' := by
  ext α
  rw [← (hn.nb x).2.2 α, ← (hn.nb x').2.2 α]
  unfold nb
  rw [h]

theorem parabolicElement_injective (hr : Rel R n) (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) : Function.Injective (pp : ParabolicCoordinates d n R → _) := by
  intro a b hab
  have hz : a.2.1 = b.2.1 := by
    apply Units.ext
    have h1 := pp_oo_row_eq_mul_single hm hn a (oo n)
    have h2 := pp_oo_row_eq_mul_single hm hn b (oo n)
    rw [Pi.single_eq_same, mul_one] at h1 h2
    rw [← h1, ← h2, hab]
  have hh : a.2.2 = b.2.2 := by
    apply Units.ext
    ext i j
    rw [← conj_ent hr hm hn a i j, ← conj_ent hr hm hn b i j, hab]
  have hx : a.1 = b.1 := by
    apply nn_inj hn
    have : nn a.1 * blockScalarDiagonal (2 ^ n) a.2.1 * lv a.2.2 = nn b.1 * blockScalarDiagonal (2 ^ n) b.2.1 * lv b.2.2 := hab
    rw [hz, hh] at this
    exact mul_right_cancel (mul_right_cancel this)
  exact Prod.ext hx (Prod.ext hz hh)

end GeneralLinearForms.Proofs₂.SpinorParabolic
