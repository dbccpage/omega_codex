import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

theorem emb_uni {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (ι : A →ₙ+* B) (y : GL (Fin n) A) (h : Uni y) :
    Uni (emb ι y) := by
  intro a b hab
  have e : (emb ι y).val a b = (1 : Matrix (Fin n) (Fin n) B) a b + ι (y.val a b - (1 : Matrix (Fin n) (Fin n) A) a b) := rfl
  rw [e, h a b hab, Matrix.one_apply, Matrix.one_apply]; simp

theorem inv_diagonal_eq_diagonal_inv {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) : (dg t)⁻¹ = dg t⁻¹ := Units.ext rfl

theorem conj_diagonal_mem_zeroPattern {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) (t : Fin n → Rˣ) (y : GL (Fin n) R) (hy : IsUnipotentTrivialColumns₂ 0 y) :
    IsUnipotentTrivialColumns₂ 0 (dg t * y * (dg t)⁻¹) := by
  have := hm.dg.2.2.2 0 t⁻¹ y hy
  rwa [← inv_diagonal_eq_diagonal_inv, inv_inv] at this

theorem last_eq_apply_pred {α : Type} [AddCommMonoid α] {n : ℕ} (hn : 0 < n) (x : Fin n → α) : lastEntry x = x ⟨n - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [if_pos]; show n - 1 + 1 = n; omega
  · intro b _ hb
    rw [if_neg]; intro e; apply hb; apply Fin.ext; show b.val = n - 1; omega
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lastRow_eq_val_pred {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (g : GL (Fin n) R) : lastRow₄ g = g.val ⟨n - 1, by omega⟩ :=
  last_eq_apply_pred hn _

theorem lastRow_diagonal_mul {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (d : Fin n → Rˣ) (g : GL (Fin n) R) (i : Fin n) :
    lastRow₄ (dg d * g) i = (d ⟨n - 1, by omega⟩).val * lastRow₄ g i := by
  rw [lastRow_eq_val_pred hn, lastRow_eq_val_pred hn]
  show ((diagonal fun i => (d i).val) * g.val) _ i = _
  rw [diagonal_mul]

theorem lastRow_unipotent_mul₉ {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (hm : MatApi R n) (y g : GL (Fin n) R) (hy : Uni y) :
    lastRow₄ (y * g) = lastRow₄ g := by
  have h1 : lastRow₄ y = lastRow₄ 1 := ((hm.z0 y).2.2.2.2.2.1 hn).1 fun a b _ hab => hy a b hab
  rw [hm.lrow, h1, ← hm.lrow, one_mul]

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem logNorm_one₃ (hl : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := hl.mul 1 1
  rw [mul_one] at this; linarith

theorem logNormDet_eq_zero_of_zeroPattern (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (y : G k n) (hy : IsUnipotentTrivialColumns₂ 0 y) : lnd y = 0 := by
  have h1 : Uni y := (hm.z0 y).2.1.2 hy
  unfold lnd
  rw [(hm.z0 y).2.2.2.2.2.2 h1, logNorm_one₃ hl]

theorem norm_unif (hb : AdeleComponentProperties k) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by
  have := ((hb.nrm v ϖ.val).2.1 1).1 h
  rw [this, _root_.zpow_neg, zpow_one]

theorem logNormDet_local_embedding (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hl : IdeleLogNormProperties k) (v : Pl k) (hq : 0 < q v) (ϖ : (v.adicCompletion k)ˣ)
    (h : Unif v ϖ) (l : Fin n → ℤ) :
    lnd (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k n) = -((∑ j, l j : ℤ) : ℝ) * Real.log (q v) := by
  set d : GL (Fin n) (v.adicCompletion k) := dg fun j => ϖ ^ l j with hd
  have key : ∀ (R' : Type) [CommRing R'] (f : Ad k →+* R') (g : G k n),
      f (GeneralLinearGroup.det g).val = (GeneralLinearGroup.map f g).val.det := by
    intro R' _ f g
    rw [GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl
  unfold lnd
  rw [hl.fin _ {v}, Finset.sum_singleton]
  · rw [key _ (pv v)]
    have e : GeneralLinearGroup.map (pv v) (finitePlaceEmbedding v d : G k n) = d := (hc.jF v d).2.1
    rw [e, hd]
    have e2 : (dg fun j => ϖ ^ l j : GL (Fin n) (v.adicCompletion k)).val = diagonal fun j => ((ϖ ^ l j : (v.adicCompletion k)ˣ) : v.adicCompletion k) := rfl
    rw [e2, det_diagonal, norm_prod]
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif hb v ϖ h]
    rw [Real.log_prod (fun j _ => zpow_ne_zero _ (inv_ne_zero hq.ne'))]
    simp only [Real.log_zpow, Real.log_inv]
    push_cast
    rw [← Finset.sum_mul]; ring
  · rw [key _ pinf]
    have e : GeneralLinearGroup.map pinf (finitePlaceEmbedding v d : G k n) = 1 := (hc.jF v d).1
    rw [e]; simp
  · intro w hw
    rw [key _ (pv w)]
    have e : GeneralLinearGroup.map (pv w) (finitePlaceEmbedding v d : G k n) = 1 := (hc.jF v d).2.2 w (by simpa using hw)
    rw [e]; simp

theorem rule {v : Pl k} (hmv : MatApi (v.adicCompletion k) n) (hm : MatApi (Ad k) n) (hc : AdelicGLComponentProperties k n)
    (H' : G k n → ℂ) (hH : IsInvariantUnipotentTrivialColumns 0 H') (d : Fin n → (v.adicCompletion k)ˣ) (c : ℂ)
    (h : ∀ g, gv v g ∈ KO v n → H' (finitePlaceEmbedding v (dg d) * g) = c * H' g) (g : G k n) (hg : NK v g) :
    H' (finitePlaceEmbedding v (dg d) * g) = c * H' g := by
  obtain ⟨y, hy, hk⟩ := hg
  have z1 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v y : G k n) := (hm.z0 _).2.1.1 (emb_uni _ y hy)
  have z2 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v (dg d * y⁻¹ * (dg d)⁻¹) : G k n) :=
    (hm.z0 _).2.1.1 (emb_uni _ _ ((hmv.z0 _).2.1.2 (conj_diagonal_mem_zeroPattern hmv d _ ((hmv.zs 0).2.2 y ((hmv.z0 y).2.1.1 hy)))))
  have e1 : gv v (finitePlaceEmbedding v y * g) ∈ KO v n := by rw [map_mul, (hc.jF v y).2.1]; exact hk
  have e2 : finitePlaceEmbedding v (dg d) * g = finitePlaceEmbedding v (dg d * y⁻¹ * (dg d)⁻¹) * (finitePlaceEmbedding v (dg d) * (finitePlaceEmbedding v y * g)) := by
    simp only [map_mul, map_inv]; group
  rw [e2, hH _ _ z2, h _ e1, hH _ _ z1]

theorem cut_clopen (hb : AdeleComponentProperties k) (M : (Ad k)ˣ) : IsClopen {x : Fin n → Ad k | cut M x} := by
  have : {x : Fin n → Ad k | cut M x} = ⋂ i, (fun x : Fin n → Ad k => (M⁻¹).val * (x i - lastRow₄ 1 i)) ⁻¹' {x | IsIntegralAdele₂ x} := by
    ext x; simp [cut]
  rw [this]
  exact isClopen_iInter_of_finite fun i => hb.opn.preimage (continuous_const.mul ((continuous_apply i).sub continuous_const))

theorem continuous_lastRow_adelic : Continuous (lastRow₄ : G k n → Fin n → Ad k) := by
  unfold lastRow₄ lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · have h : Continuous fun g : G k n => g.val := Units.continuous_val
    exact continuous_pi fun b => h.matrix_elem a b
  · exact continuous_const

theorem sum_le (hb : AdeleComponentProperties k) (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  refine Finset.sum_induction f (fun x => ‖x‖ ≤ C) ?_ (by simpa using hC) h
  intro a b ha hb'
  exact (((hb.nrm v a).2.2 b).2).trans (max_le ha hb')
end

end GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
