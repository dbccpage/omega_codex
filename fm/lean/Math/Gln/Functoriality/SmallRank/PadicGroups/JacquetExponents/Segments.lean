import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.TemperedBound
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents TemperedCasselmanBound₂
namespace UnitaryJacquetExponent
theorem fac {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) (W : Submodule ℂ V) {y} (hy : y ∉ W) (s : Multiset ℂ)
    (h : aeval A (s.map fun c => X - C c).prod y ∈ W) : ∃ c ∈ s, ∃ y, y ∉ W ∧ A y - c • y ∈ W := by
  induction s using Multiset.induction_on with
  | empty => exact (hy (by simpa using h)).elim
  | cons c s ih =>
    by_cases e : aeval A (s.map fun c => X - C c).prod y ∈ W
    · obtain ⟨c, a, b⟩ := ih e; exact ⟨c, by simp [a], b⟩
    · exact ⟨c, by simp, _, e, by simpa using h⟩
variable {K : Type} [Field K] [NumberField K] {n i : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)}
theorem vec (g : ρ.Good) {μ z} (hz : z ≠ 0) (e : HasInvariantEigenfunctional ρ.π (SymplecticTransfer.unipotentRadicalGL μ (Fv K v)) (tG v μ) z) :
    ∃ y, y ∉ cv ρ.π (SymplecticTransfer.unipotentRadicalGL μ (Fv K v)) ∧ ρ.π (tG v μ) y - z • y ∈ cv ρ.π (SymplecticTransfer.unipotentRadicalGL μ (Fv K v)) := by
  let D := glD v (Fin n)
  have h : μ ∈ D.Λ := trivial
  have hs := g.1
  obtain ⟨m, hm, e⟩ := HasInvariantEigenfunctional.eig D g.1 g.2 h (gl_t (v := v) μ ▸ e)
  obtain ⟨y, hy⟩ := e.exists_hasEigenvector
  refine ⟨y.1, fun h1 => ?_, show _ ∈ cv ρ.π ((glD v (Fin n)).U μ) by simpa [hy.apply_eq_smul, D, gl_t] using cong D hs hm h X y⟩
  obtain ⟨J, a, b, c⟩ := (D.exh h).cv h1
  obtain ⟨k, hk⟩ := D.shrink b a hm
  have := ej_eq_zero_of_mem_cv hs (D.J_cpt m) (action_mem_coinvariantsKer_of_conj (hk _ (nsmul_mem h k) (D.gap_nsmul μ k)) c)
  rw [← D.Uop_val, D.Uop_pow hs hm h, hy.pow_apply] at this
  exact hy.2 (Subtype.ext (by simpa [hz] using this))
theorem eig (g : ρ.Good) (h : HasUnitaryJacquetExponents ρ) (i0 : 0 < i) (hi : i < n) {z} (hz : z ≠ 0)
    (e : HasInvariantEigenfunctional ρ.π (SymplecticTransfer.unipotentRadicalGL (mu n i 1) (Fv K v)) (tG v (mu n i 1)) z) : ‖z‖ * √(q v) ^ (i * (n - i)) = 1 := by
  obtain ⟨ϖ, hϖ, h⟩ := h
  obtain ⟨y, hy, he⟩ := vec g hz e
  obtain ⟨N, N0, hN⟩ := pow_fix g.1 (blockScalarDiagonal_uniformizerRatio_mem_integralGL (i := i) hϖ) y
  set W := cv ρ.π (SymplecticTransfer.unipotentRadicalGL (mu n i 1) (Fv K v)) with hW
  have st : ∀ w ∈ W, ρ.π (tG v (mu n i 1)) w ∈ W := fun w => action_mem_coinvariantsKer_of_conj fun a => par_norm (tG_mem_levGL (ν := mu n i 1)).1
  have p : ∀ m : ℕ, ρ.π (tG v (mu n i 1) ^ m) y - z ^ m • y ∈ W := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (st _ ih) (W.smul_mem (z ^ m) he) using 1
      rw [pow_succ', map_mul]; simp [smul_sub, smul_smul, pow_succ]
  have t : tG v (mu n i 1) ^ N = tG v (mu n i N) := Units.ext (by
    simp only [Units.val_pow_eq_pow_val, uniformizerTorus_val, Matrix.diagonal_pow]
    congr; ext a; simp only [mu, Pi.pow_apply]; split_ifs <;> simp)
  have p1 := p N
  rw [t, ← hN, ← Module.End.mul_apply, ← map_mul, ← blockScalarDiagonal_pow_eq_mul, hN] at p1
  obtain ⟨c, a, w, b, d⟩ := fac (ρ.π (blockScalarDiagonal i ϖ)) W hy (X ^ N - C (z ^ N)).roots (by
    rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_X_pow_sub_C _ N0.ne'), map_sub, aeval_C, aeval_X_pow, ← map_pow]
    exact p1)
  have := congrArg norm (show c ^ N = z ^ N by simpa [sub_eq_zero] using (mem_roots'.1 a).2)
  rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) N0.ne'] at this
  rw [hW, ← jacquetModuleKernel_eq_coinvariantKernel one_pos] at b d
  exact this ▸ h i i0 hi w c b d
theorem zero {β : SymplecticTransfer.Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} (g : ρ.Good) (h : HasUnitaryJacquetExponents ρ) (E : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β σ 0) ρ)
    {e : Fin β.r → ℝ} (c : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (c0 : HasCentralExponent ρ 0) (j : Fin β.r) : e j = 0 := by
  have k : ∀ j : ℕ, ∑ a, (if (β.blk a).val < j then e (β.blk a) else 0) = 0 := fun j => by
    obtain ⟨i, le, hi⟩ : ∃ i ≤ n, ∀ a : Fin n, (β.blk a).val < j ↔ a.val < i :=
      ⟨_, by simpa using Finset.card_le_univ (α := Fin n) _, fun a => (Fin.lt_card_filter_univ_iff_apply_of_imp
        (fun a => (β.blk a).val < j) fun a b l m => lt_of_le_of_lt (β.mono l) m).symm⟩
    simp only [hi]
    rcases i.eq_zero_or_pos with rfl | i0
    · simp
    rcases le.eq_or_lt with rfl | lt
    · simpa using (CE_sum_of_emb g E c).uniq g c0
    have rf : ∀ a b, mu n i 1 a < mu n i 1 b → AutomorphicRepresentationsGL.Red.mu β a < AutomorphicRepresentationsGL.Red.mu β b := fun a b => by
      have := hi a; have := hi b; simp only [mu, AutomorphicRepresentationsGL.Red.mu]; split_ifs <;> omega
    have hx : ∀ a b, β.blk a = β.blk b → mu n i 1 a = mu n i 1 b := fun a b e => by simp only [mu, ← hi, e]
    obtain ⟨Q, q0, hq⟩ := (AutomorphicRepresentationsGL.Lc.emb_fr g).1 E
    obtain ⟨z, a, d⟩ := exists_QE_norm_eq_of_radGL_le (κ := mu n i 1) (x := mu n i 1) q0 hq c hx
      fun u hu => SymplecticTransfer.mem_unipotentRadicalGL.2 fun a b e => SymplecticTransfer.mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e)
    have q0 := SymplecticTransfer.residueCard_pos₃ v
    have := eig g h i0 lt (norm_pos_iff.1 (d ▸ Real.rpow_pos_of_pos q0 _)) a
    rw [d, modulusExponent_eq_of_refines rf (fun _ _ => id), s_mu le, show q v = SymplecticTransfer.qv v from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul q0.le, ← Real.rpow_add q0, ← Real.rpow_zero (SymplecticTransfer.qv v), Real.rpow_right_inj q0 (SymplecticTransfer.one_lt_residueCard₇ v).ne'] at this
    generalize i * (n - i) = j at this
    simp [mu] at this
    linarith
  have k1 := sub_eq_zero.2 ((k (j + 1)).trans (k j).symm)
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (g := fun a => if β.blk a = j then e j else 0) fun a _ => by
    by_cases s : β.blk a = j
    · simp [s]
    · have := Fin.val_ne_of_ne s
      split_ifs <;> first | omega | simp] at k1
  obtain ⟨a, ha⟩ := β.surj j
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_zero, Finset.card_eq_zero] at k1
  exact k1.resolve_left (Finset.ne_empty_of_mem (a := a) (by simp [ha]))
open LocalHarmonicAnalysis.LinkedSegments LocalHarmonicAnalysis.GeometricLemma in
theorem sup {x : WeilDeligneTheory.Pt} {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (h : HasUnitaryJacquetExponents ρ) (u : AutomorphicTensorProduct.Ex (cl ρ) 0) :
    ∀ c ∈ supp (cl ρ), AutomorphicTensorProduct.Ex c 0 := fun c hc => by
  have p : 0 < dm (cl ρ) := by rw [dm_class_eq_card g]; simpa
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨M, cu, el⟩ := cs p
  rw [el.sq.supp_eq_of_subquotient_supercuspidal cu] at hc
  obtain ⟨β, σ, d⟩ := exists_dat el.dim.2 (n := n) (by rw [← el.dim.1, dm_class_eq_card g]; simp)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (d.2 ▸ (show c ∈ M from hc))
  exact zero g h (el.any g d) (e := fun i => nx (cl (σ i))) (fun i => have := AutomorphicRepresentationsGL.Lc.ne_B β i; CE_card_mul_nx_cl (d.1 i))
    (by simpa [u.nx p] using CE_card_mul_nx_cl g) j ▸ AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (cu _ hc)
end UnitaryJacquetExponent
end RamanujanSelberg
end
end
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents TemperedCasselmanBound₂
namespace SegmentExponentVanishing
variable {K : Type} [Field K] [NumberField K] {n i : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)}
theorem eig (g : ρ.Good) (h : CasselmanExponentBound₂ ρ) (i0 : 0 < i) (hi : i < n) {z} (hz : z ≠ 0)
    (e : HasInvariantEigenfunctional ρ.π (SymplecticTransfer.unipotentRadicalGL (mu n i 1) (Fv K v)) (tG v (mu n i 1)) z) : ‖z‖ * √(q v) ^ (i * (n - i)) ≤ 1 := by
  obtain ⟨y, hy, he⟩ := UnitaryJacquetExponent.vec g hz e
  have t : (blockScalarDiagonal i (SymplecticTransfer.unif v) : GLv (Fin n) v) = tG v (mu n i 1) := Units.ext (by
    simp only [uniformizerTorus_val, blockScalarDiagonal]
    congr; ext a; simp only [mu]; split_ifs <;> simp)
  have := jacquetModuleKernel_eq_coinvariantKernel (ρ := ρ) (i := i) one_pos
  exact h i i0 hi _ UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif y z (this ▸ hy) (by rw [t, this]; exact he)
theorem zero {β : SymplecticTransfer.Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} (g : ρ.Good) (h : CasselmanExponentBound₂ ρ) (E : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β σ 0) ρ)
    {e : Fin β.r → ℝ} (m : Monotone e) (c : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (c0 : HasCentralExponent ρ 0) (j : Fin β.r) : e j = 0 := by
  have tot : ∑ a, e (β.blk a) = 0 := (CE_sum_of_emb g E c).uniq g c0
  have k : ∀ j : ℕ, 0 ≤ ∑ a, (if (β.blk a).val < j then e (β.blk a) else 0) := fun j => by
    obtain ⟨i, le, hi⟩ : ∃ i ≤ n, ∀ a : Fin n, (β.blk a).val < j ↔ a.val < i :=
      ⟨_, by simpa using Finset.card_le_univ (α := Fin n) _, fun a => (Fin.lt_card_filter_univ_iff_apply_of_imp
        (fun a => (β.blk a).val < j) fun a b l m => lt_of_le_of_lt (β.mono l) m).symm⟩
    simp only [hi]
    rcases i.eq_zero_or_pos with rfl | i0
    · simp
    rcases le.eq_or_lt with rfl | lt
    · simp [tot]
    have rf : ∀ a b, mu n i 1 a < mu n i 1 b → AutomorphicRepresentationsGL.Red.mu β a < AutomorphicRepresentationsGL.Red.mu β b := fun a b => by
      have := hi a; have := hi b; simp only [mu, AutomorphicRepresentationsGL.Red.mu]; split_ifs <;> omega
    have hx : ∀ a b, β.blk a = β.blk b → mu n i 1 a = mu n i 1 b := fun a b e => by simp only [mu, ← hi, e]
    obtain ⟨Q, q0, hq⟩ := (AutomorphicRepresentationsGL.Lc.emb_fr g).1 E
    obtain ⟨z, a, d⟩ := exists_QE_norm_eq_of_radGL_le (κ := mu n i 1) (x := mu n i 1) q0 hq c hx
      fun u hu => SymplecticTransfer.mem_unipotentRadicalGL.2 fun a b e => SymplecticTransfer.mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e)
    have q0 := SymplecticTransfer.residueCard_pos₃ v
    have := eig g h i0 lt (norm_pos_iff.1 (d ▸ Real.rpow_pos_of_pos q0 _)) a
    rw [d, modulusExponent_eq_of_refines rf (fun _ _ => id), s_mu le, show q v = SymplecticTransfer.qv v from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul q0.le, ← Real.rpow_add q0, ← Real.rpow_zero (SymplecticTransfer.qv v), Real.rpow_le_rpow_left_iff (SymplecticTransfer.one_lt_residueCard₇ v)] at this
    generalize i * (n - i) = j at this
    simp [mu] at this
    linarith
  let z : Fin β.r := ⟨0, j.pos⟩
  have k1 := k 1
  rw [Finset.sum_congr rfl (g := fun a => if β.blk a = z then e z else 0) fun a _ => by
    by_cases s : β.blk a = z
    · simp [s, z]
    · have : (β.blk a).val ≠ 0 := Fin.val_ne_of_ne s
      rw [if_neg s, if_neg (by omega)]] at k1
  obtain ⟨a, ha⟩ := β.surj z
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at k1
  have p : 0 ≤ e z := nonneg_of_mul_nonneg_right k1 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp [ha]⟩))
  obtain ⟨b, rfl⟩ := β.surj j
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => p.trans (m (Nat.zero_le _))).1 tot b (Finset.mem_univ _)
open LocalHarmonicAnalysis.LinkedSegments LocalHarmonicAnalysis.GeometricLemma in
theorem segment_exponent_zero_of_casselmanBound {x : WeilDeligneTheory.Pt} {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (h : CasselmanExponentBound₂ ρ) (u : AutomorphicTensorProduct.Ex (cl ρ) 0) {M}
    (s : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (cl ρ) M) : ∀ c ∈ M, AutomorphicTensorProduct.Ex c.1 0 := fun c hc => by
  have p : 0 < dm (cl ρ) := by rw [dm_class_eq_card g]; simpa
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨l, rfl, so⟩ := AutomorphicTensorProduct.sorted M
  have el := s.el.1
  obtain ⟨β, σ, d⟩ := exists_dat el.dim.2 (n := n) (by rw [← el.dim.1, dm_class_eq_card g]; simp)
  obtain ⟨a, rfl, ha⟩ := d.fn
  have e : ∀ i, nx (cl (σ i)) = nx (a i).1 := fun i => by rw [ha, AutomorphicTensorProduct.nx_qs_eq_nx_fst (s.cu _ (List.mem_ofFn.2 ⟨i, rfl⟩))]
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (show c ∈ _ from hc)
  have := zero g h (el.any g d) (e := fun i => nx (cl (σ i))) (fun i j l => by
      simp only [e]; exact l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => List.pairwise_ofFn.1 so l)
    (fun i => have := AutomorphicRepresentationsGL.Lc.ne_B β i; CE_card_mul_nx_cl (d.1 i)) (by simpa [u.nx p] using CE_card_mul_nx_cl g) j
  exact ((e j).symm.trans this) ▸ AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (s.cu _ hc)
end SegmentExponentVanishing
end RamanujanSelberg
end
end
