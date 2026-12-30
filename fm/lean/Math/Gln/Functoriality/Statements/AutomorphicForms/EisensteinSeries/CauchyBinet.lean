import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.BottomBlockCauchyBinet
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG aT eA LogIdeleNorm ideleToAdele AdelicMaximalCompact₂ lgK)
section alg
variable {A : Type} [CommRing A]
theorem det_expand {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] [DecidableEq N] (U : Matrix S N A) (d : N → A)
    (V : Matrix N S A) :
    (U * diagonal d * V).det = ∑ f : S → N, (∏ a, d (f a)) * ((∏ a, V (f a) a) * (U.submatrix id f).det) := by
  simp only [det_apply', mul_apply (M := U * diagonal d), mul_diagonal, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring
theorem minor_expand {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] [DecidableEq N] (U V : Matrix N N A) (d : N → A)
    (e : S → N) : ((U * diagonal d * V).submatrix e e).det =
      ∑ f : S → N, (∏ a, d (f a)) * ((∏ a, V (f a) (e a)) * (U.submatrix e f).det) :=
  det_expand (U.submatrix e id) d (V.submatrix id e)
theorem sum_inj {S N : Type} [Fintype S] [Fintype N] (e f : S → N) (he : Function.Injective e) (hf : Function.Injective f)
    (t : N → ℝ) (θ : ℝ) (h1 : ∀ a, t (e a) ≤ θ) (h2 : ∀ b ∉ Set.range e, θ ≤ t b) : ∑ a, t (e a) ≤ ∑ a, t (f a) := by
  have a1 : ∑ a, (t (e a) - θ) = ∑ b, min (t b - θ) 0 :=
    Fintype.sum_of_injective e he _ _ (fun b hb => min_eq_right (sub_nonneg.2 (h2 b hb))) fun a =>
      (min_eq_left (sub_nonpos.2 (h1 a))).symm
  have a2 : ∑ b, min (t b - θ) 0 ≤ ∑ b ∈ Finset.univ.image f, min (t b - θ) 0 := by
    rw [← Finset.sum_add_sum_compl (Finset.univ.image f)]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun _ _ => min_le_right _ _)
  rw [Finset.sum_image fun a _ b _ h => hf h] at a2
  have a3 : ∑ a, min (t (f a) - θ) 0 ≤ ∑ a, (t (f a) - θ) := Finset.sum_le_sum fun _ _ => min_le_left _ _
  rw [Finset.sum_sub_distrib] at a1 a3
  linarith
variable {r : ℕ} (m : Fin r → ℕ)
abbrev Rows (i : Fin r) := Σ j : {j : Fin r // i < j}, Fin (m j)
def blockRowEmbedding (i : Fin r) (s : Rows m i) : Fin (∑ i, m i) := finSigmaFinEquiv ⟨s.1, s.2⟩
variable {m}
theorem block_blockRowEmbedding (i : Fin r) (s : Rows m i) : (finSigmaFinEquiv.symm (blockRowEmbedding m i s)).1 = s.1.1 := by
  rw [blockRowEmbedding, Equiv.symm_apply_apply]
theorem blockRowEmbedding_injective (i : Fin r) : Function.Injective (blockRowEmbedding m i) := by
  rintro ⟨⟨j, hj⟩, a⟩ ⟨⟨j', hj'⟩, a'⟩ h
  have := finSigmaFinEquiv.injective h
  cases this
  rfl
theorem not_range {i : Fin r} {b} (h : b ∉ Set.range (blockRowEmbedding m i)) : (finSigmaFinEquiv.symm b).1 ≤ i := by
  by_contra c
  exact h ⟨⟨⟨_, not_le.1 c⟩, (finSigmaFinEquiv.symm b).2⟩, finSigmaFinEquiv.apply_symm_apply b⟩
theorem rows_mul {T : Type} (i : Fin r) {p : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A}
    (hp : p.BlockTriangular fun a => (finSigmaFinEquiv.symm a).1) (M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A)
    (f : T → Fin (∑ i, m i)) :
    (p * M).submatrix (blockRowEmbedding m i) f = p.submatrix (blockRowEmbedding m i) (blockRowEmbedding m i) * M.submatrix (blockRowEmbedding m i) f := by
  refine Matrix.ext fun a c => ?_
  rw [submatrix_apply, mul_apply, mul_apply]
  refine (Fintype.sum_of_injective _ (blockRowEmbedding_injective i) _ _ (fun b hb => ?_) (fun _ => rfl)).symm
  rw [hp (((not_range hb).trans_lt a.1.2).trans_eq (block_blockRowEmbedding i a).symm), zero_mul]
theorem bot_det (i : Fin r) {p : GL (Fin (∑ i, m i)) A} {y : ∀ i, GL (Fin (m i)) A} (h : HasLeviBlocks p y) :
    (p.val.submatrix (blockRowEmbedding m i) (blockRowEmbedding m i)).det = ∏ j : {j : Fin r // i < j}, (y j).val.det := by
  have bt : (p.val.submatrix (blockRowEmbedding m i) (blockRowEmbedding m i)).BlockTriangular fun s => s.1 := fun a b (hab : b.1 < a.1) =>
    h.1 ((block_blockRowEmbedding i b).trans_lt ((show b.1.1 < a.1.1 from hab).trans_eq (block_blockRowEmbedding i a).symm))
  rw [bt.det_fintype]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype (β := fun j : {j : Fin r // i < j} => Fin (m j)) j).symm]
  congr 1
  exact Matrix.ext fun a b => h.2 j a b
end alg
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem bot_tail (i : Fin r) {p : G K (∑ i, m i)} {y : ∀ i, G K (m i)} (h : HasLeviBlocks (jG p) fun i => jG (y i)) :
    IsUnit ((jG p).val.submatrix (blockRowEmbedding m i) (blockRowEmbedding m i)).det ∧
      LogIdeleNorm ((jG p).val.submatrix (blockRowEmbedding m i) (blockRowEmbedding m i)).det = tail (fun j => LogAbsDet (y j)) i := by
  have e : ((jG p).val.submatrix (blockRowEmbedding m i) (blockRowEmbedding m i)).det = ideleToAdele (∏ j : {j : Fin r // i < j}, adelicDet (y j)) := by
    rw [bot_det i h, map_prod]
    exact Finset.prod_congr rfl fun j _ => LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA _
  rw [e]
  refine ⟨(Group.isUnit _).map _, ?_⟩
  rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, UnitaryWhittaker.B1.log_ideleNorm_prod, tail]
  exact (Finset.sum_subtype (p := fun j => i < j) _ (by simp) fun j => LogAbsDet (y j)).symm
end IsobaricSumTheory.BottomBlockCauchyBinet
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.BottomBlockCauchyBinet
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG aT eA LogIdeleNorm ideleToAdele AdelicMaximalCompact₂ lgK)
variable {K : Type} [Field K] [NumberField K]
theorem adelicExp_sum {S : Type} (s : Finset S) (t : S → ℝ) : (eA (∑ a ∈ s, t a) : AdeleRingProduct K) = ∏ a ∈ s, eA (t a) := by
  induction s using Finset.induction_on with
  | empty => simp [LocalHarmonicAnalysis.FlathNumberField.e_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, LocalHarmonicAnalysis.FlathNumberField.e_add, ih]
theorem logNorm_adelicExp (τ : ℝ) : LogIdeleNorm (eA τ : AdeleRingProduct K) = dK K * τ := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, ideleNorm_archimedeanScalar, Real.log_exp]
theorem minor_torus {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] [DecidableEq N] (e : S → N)
    (he : Function.Injective e) {Q : Set (Matrix N N (AdeleRingProduct K))} (hQ : IsCompact Q) : ∃ B : ℝ, ∀ U ∈ Q, ∀ V ∈ Q,
      ∀ (t : N → ℝ) (θ : ℝ), (∀ a, t (e a) ≤ θ) → (∀ b ∉ Set.range e, θ ≤ t b) →
      IsUnit ((U * diagonal (fun b => eA (-t b)) * V).submatrix e e).det →
      LogIdeleNorm ((U * diagonal (fun b => eA (-t b)) * V).submatrix e e).det ≤ B - dK K * ∑ a, t (e a) := by
  let Φ : ((S → N) → ℝ) × Matrix N N (AdeleRingProduct K) × Matrix N N (AdeleRingProduct K) → AdeleRingProduct K := fun x =>
    ∑ f : S → N, ((algebraMap ℝ (ArchimedeanCompletionProduct K) (x.1 f), 1) : AdeleRingProduct K) * ((∏ a, x.2.2 (f a) (e a)) * (x.2.1.submatrix e f).det)
  have cΦ : Continuous Φ := by
    refine continuous_finsetSum _ fun f _ => Continuous.mul ?_ (Continuous.mul ?_ ?_)
    · exact ((continuous_algebraMap ℝ (ArchimedeanCompletionProduct K)).comp ((continuous_apply f).comp continuous_fst)).prodMk continuous_const
    · exact continuous_finsetProd _ fun a _ => continuous_snd.snd.matrix_elem _ _
    · exact (continuous_snd.fst.matrix_submatrix _ _).matrix_det
  obtain ⟨B, hB⟩ := (lgK (K := K)).2.2 _ (((isCompact_Icc (a := 0) (b := 1)).prod (hQ.prod hQ)).image cΦ)
  refine ⟨B, fun U hU V hV t θ h1 h2 hu => ?_⟩
  set x := ((U * diagonal (fun b => eA (-t b)) * V).submatrix e e).det with hx
  have ue := LocalHarmonicAnalysis.FlathNumberField.e_unit (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (∑ a, t (e a))
  have key : eA (∑ a, t (e a)) * x =
      Φ (fun f => if Function.Injective f then Real.exp (∑ a, t (e a) - ∑ a, t (f a)) else 0, U, V) := by
    rw [hx, minor_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f
    · simp only [if_pos hf]
      rw [← mul_assoc, ← adelicExp_sum, ← LocalHarmonicAnalysis.FlathNumberField.e_add, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rfl
    · obtain ⟨a, b, hab, ne⟩ := Function.not_injective_iff.1 hf
      have z : (U.submatrix e f).det = 0 := det_zero_of_column_eq ne fun k => by simp [hab]
      simp only [z, Φ, mul_zero]
  have := hB _ ⟨_, ⟨⟨fun f => ?_, fun f => ?_⟩, hU, hV⟩, key.symm⟩ (ue.mul hu)
  · rw [(lgK (K := K)).1 _ _ ue hu, logNorm_adelicExp] at this
    linarith
  · dsimp only [Pi.zero_apply]
    split_ifs
    · positivity
    · rfl
  · dsimp only [Pi.one_apply]
    split_ifs with hf
    · exact Real.exp_le_one_iff.2 (sub_nonpos.2 (sum_inj e f he hf t θ h1 h2))
    · exact zero_le_one
end IsobaricSumTheory.BottomBlockCauchyBinet
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG aT eA LogIdeleNorm ideleToAdele AdelicMaximalCompact₂ lgK)
open BottomBlockCauchyBinet
theorem tl2_main : BottomBlockCauchyBinet := by
  intro hB hL K _ _ r m hm Hf hH g
  obtain ⟨-, -, -, -, -, hinv, -, -, iwa, -, -, -, -, hρ⟩ := hL hB K r m hm
  have cK : IsCompact (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) := (hB K (∑ i, m i)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have cv : Continuous fun k : G K (∑ i, m i) => (jG k).val := LocalHarmonicAnalysis.FlathNumberField.continuous_vG
  have hQ := (cK.image (cv.comp (continuous_mul_const g⁻¹))).union (cK.image (cv.comp continuous_inv))
  choose B hB' using fun i => minor_torus (blockRowEmbedding m i) (blockRowEmbedding_injective i) hQ
  obtain ⟨C, hC⟩ := (Set.finite_range B).bddAbove
  refine ⟨C, fun γ i τ hτ => ?_⟩
  set z : G K _ := blockSplitTorusElement m (fun j => τ * rho m j) with hz
  obtain ⟨p, y, k, hk, hp, e1⟩ := iwa (rationalToAdelicGL₄ K _ γ * z * g)
  obtain ⟨p', y', k', hk', hp', e2⟩ := iwa (rationalToAdelicGL₄ K _ γ)
  rw [e1, e2, hH.2 p y k hk hp, hH.2 p' y' k' hk' hp']
  have l1 := (hinv p y hp).2.2.2
  obtain ⟨u1, t1⟩ := bot_tail i l1
  obtain ⟨u2, t2⟩ := bot_tail i (hinv p' y' hp').2.2.2
  have e3 : p' = p * (k * g⁻¹ * z⁻¹ * k'⁻¹) := by
    rw [e2] at e1
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e1]
    group
  set t : Fin (∑ i, m i) → ℝ := fun a => τ * rho m (finSigmaFinEquiv.symm a).1 with ht
  have e4 : (jG (k * g⁻¹ * z⁻¹ * k'⁻¹)).val = (jG (k * g⁻¹)).val * diagonal (fun b => eA (-t b)) * (jG k'⁻¹).val := by
    rw [map_mul, map_mul _ _ z⁻¹, Units.val_mul, Units.val_mul, map_inv _ z, hz, blockSplitTorusElement, splitTorusElement, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
    rfl
  have mono : ∀ a b, a ≤ b → τ * rho m b ≤ τ * rho m a := fun a b h =>
    mul_le_mul_of_nonneg_left (h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => by linarith [hρ a b h]) hτ
  rw [e3, map_mul, Units.val_mul, rows_mul i l1.1, det_mul, e4] at u2 t2
  have u3 := isUnit_of_mul_isUnit_right u2
  rw [(lgK (K := K)).1 _ _ u1 u3, t1] at t2
  have b1 := hB' i _ (.inl ⟨k, hk, rfl⟩) _ (.inr ⟨k', hk', rfl⟩) t (τ * rho m i)
    (fun a => by rw [ht]; dsimp only; rw [block_blockRowEmbedding]; exact mono _ _ a.1.2.le) (fun b hb => mono _ _ (not_range hb)) u3
  have s1 : dK K * ∑ a, t (blockRowEmbedding m i a) = tail (fun j => dK K * m j * (τ * rho m j)) i := by
    rw [tail, Finset.sum_subtype (p := fun j => i < j) _ (by simp), Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ht, block_blockRowEmbedding, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have b2 : B i ≤ C := hC ⟨i, rfl⟩
  simp only [Function.comp] at b1
  linarith
end IsobaricSumTheory
end
end
