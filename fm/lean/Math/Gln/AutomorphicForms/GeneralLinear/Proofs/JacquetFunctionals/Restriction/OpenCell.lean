import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.LieDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenCellRestriction
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.Proofs₂.BigCellCoordinateEquivariance GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation GeneralLinearForms.Proofs₂.HolomorphicSectionFamilies GeneralLinearForms.Proofs₂.RestrictionLieDerivative GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma up_cc (k : GL (Fin n) 𝕜) (a b : Fin n) : (up (Nat.le_succ n) k).val a.castSucc b.castSucc = k.val a b := by
  rw [up_val, Matrix.add_apply, inc_r, inc_l]
  simp [Matrix.one_apply, Fin.castSucc_inj]
lemma upperBlock_apply_last_last (k : GL (Fin n) 𝕜) : (up (Nat.le_succ n) k).val (Fin.last n) (Fin.last n) = 1 := by
  rw [up_val, Matrix.add_apply, inc_r0]; simp
lemma up_lc (k : GL (Fin n) 𝕜) (b : Fin n) : (up (Nat.le_succ n) k).val (Fin.last n) b.castSucc = 0 := by
  rw [up_val, Matrix.add_apply, inc_r, inc_l0]
  have : Fin.last n ≠ b.castSucc := (Fin.castSucc_lt_last b).ne'
  simp [this]
lemma up_cl (k : GL (Fin n) 𝕜) (a : Fin n) : (up (Nat.le_succ n) k).val a.castSucc (Fin.last n) = 0 := by
  rw [up_val, Matrix.add_apply, inc_r0]
  have : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
  simp [this]

lemma up_uni (y : GL (Fin n) 𝕜) (hy : Uni y) : Uni (up (Nat.le_succ n) y) := by
  intro i j hji
  refine Fin.lastCases (motive := fun i => j ≤ i → (up (Nat.le_succ n) y).val i j = if i = j then 1 else 0) ?_ (fun i' => ?_) i hji
  · intro _
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [upperBlock_apply_last_last, if_pos rfl]
    · rw [up_lc, if_neg (Fin.castSucc_lt_last j').ne']
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro h; exact absurd h (not_le.mpr (Fin.castSucc_lt_last i'))
    · intro h
      rw [up_cc, hy _ _ (Fin.castSucc_le_castSucc_iff.mp h)]
      simp [Fin.castSucc_inj]

lemma blockEmbedding_diagonal_eq_diagonal_snoc (t : Fin n → 𝕜ˣ) : up (Nat.le_succ n) (dg t) = dg (Fin.snoc (α := fun _ => 𝕜ˣ) t 1) := by
  apply Units.ext
  ext i j
  have hd : ∀ {k : ℕ} (u : Fin k → 𝕜ˣ) (a b : Fin k), (dg u).val a b = if a = b then (u a).val else 0 := fun u a b => by
    show (diagonal fun i => (u i).val) a b = _
    rw [Matrix.diagonal_apply]
  rw [hd]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [upperBlock_apply_last_last]; simp
    · rw [up_lc, if_neg (Fin.castSucc_lt_last j').ne']
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [up_cl, if_neg (Fin.castSucc_lt_last i').ne]
    · rw [up_cc, hd]
      simp [Fin.castSucc_inj]

lemma det_diagonal_units₂ {k : ℕ} (t : Fin k → 𝕜ˣ) : (dg t).val.det = ∏ i, (t i).val := by
  show (diagonal fun i => (t i).val).det = _
  rw [Matrix.det_diagonal]

lemma mp_prod (s : ℂ) {ι : Type} (S : Finset ι) (t : ι → 𝕜ˣ) : mp (∏ i ∈ S, (t i).val) s = ∏ i ∈ S, mp (t i).val s := by
  obtain ⟨-, -, hm, -, h1, -⟩ := GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness.main 𝕜 0 s
  induction S using Finset.induction_on with
  | empty => simpa using h1
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hm _ _ (t a).ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (t i).ne_zero), ih]

theorem cont_up : Continuous fun h : GL (Fin n) 𝕜 => up (Nat.le_succ n) h := by
  have hc : ∀ φ : GL (Fin n) 𝕜 → GL (Fin n) 𝕜, Continuous φ → Continuous fun h => (up (Nat.le_succ n) (φ h)).val := by
    intro φ hφ
    simp only [up_val]
    exact continuous_const.add ((continuous_const.matrix_mul ((Units.continuous_val.comp hφ).sub continuous_const)).matrix_mul continuous_const)
  refine Units.continuous_iff.mpr ⟨hc id continuous_id, ?_⟩
  have : (fun h : GL (Fin n) 𝕜 => ((up (Nat.le_succ n) h)⁻¹).val) = fun h => (up (Nat.le_succ n) h⁻¹).val := by
    funext h; rw [map_inv]
  rw [this]
  exact hc _ continuous_inv

theorem Hw_res_of_HS (x : Fin n → 𝕜) (w : DerivativeWord n) : ∀ G : ℂ → GL (Fin (n + 1)) 𝕜 → ℂ, HS G → IsHolomorphicForWord w fun s => JacquetFunctionals.res (G s) x := by
  induction w using List.reverseRecOn with
  | nil =>
    intro G hG
    obtain ⟨Φ, H⟩ := rep_one (Sm_md₂ (𝕜 := 𝕜) (n := n) (-1 / 2))
    refine ⟨fun h => ((hG.1 []).1 _).mul_const _, ?_⟩
    exact ((hG.1 []).2.comp (continuous_fst.prodMk (((cont_up.comp continuous_snd).mul continuous_const).mul continuous_const))).mul (H.cont.comp continuous_snd)
  | append_singleton w q ih =>
    intro G hG
    set X : Matrix (Fin n) (Fin n) 𝕜 := single q.1 q.2.1 (if q.2.2 then RCLike.I else 1) with hX
    have e : ∀ s, wordDerivative (w ++ [q]) (JacquetFunctionals.res (G s) x) = li X (md' (𝕜 := 𝕜) (-1 / 2)) 1 • wordDerivative w (JacquetFunctionals.res (G s) x) + wordDerivative w (JacquetFunctionals.res (li (ConjugatedBlockEmbedding (sg (n + 1) * ur x) X) (G s)) x) := fun s => by
      rw [wordDeriv_concat₂]
      show wordDerivative w (li X (JacquetFunctionals.res (G s) x)) = _
      rw [lieDeriv_restriction (hG.2 s), wordDeriv_smul_add₂ (smooth_restriction (hG.2 s) x) (smooth_restriction (Sm_li_of_Sm (hG.2 s) _) x)]
    have i1 := ih G hG
    have i2 := ih _ (holomorphicSection_lieDeriv hG (ConjugatedBlockEmbedding (sg (n + 1) * ur x) X))
    refine ⟨fun h => ?_, ?_⟩
    · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ((i1.1 h).const_mul _).add (i2.1 h)
    · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact (continuous_const.mul i1.2).add i2.2

theorem main : St_k1 → LieDerivativeRules → JacquetFunctionals.St_hs → ExponentListShiftRules → St_res := by
  intro _ _ _ _ 𝕜 _ n L x
  refine ⟨fun f hf => ⟨smooth_restriction hf.1 x, fun y t h hy => ?_⟩, fun F hF => ⟨fun w => Hw_res_of_HS x w F hF, fun s => smooth_restriction (hF.2 s) x⟩⟩
  obtain ⟨-, -, hm, hch1, hmp1, -⟩ := GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness.main 𝕜 (L.getD n 0) ((((n + 1 : ℕ) : ℂ) - 1) / 2 - (n : ℂ))
  have hadd : ∀ (s s' : ℂ) (v : 𝕜), mp v (s + s') = mp v s * mp v s' := fun s s' v => (GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness.main 𝕜 0 s).2.2.2.2.2 s' v
  have hm2 := (GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness.main 𝕜 0 (-1 / 2)).2.2.1
  unfold JacquetFunctionals.res
  have e1 : up (Nat.le_succ n) (y * dg t * h) * sg (n + 1) * ur x = up (Nat.le_succ n) y * dg (Fin.snoc (α := fun _ => 𝕜ˣ) t 1) * (up (Nat.le_succ n) h * sg (n + 1) * ur x) := by
    rw [map_mul, map_mul, blockEmbedding_diagonal_eq_diagonal_snoc]; simp only [mul_assoc]
  have hd : (y * dg t * h).val.det = (∏ i : Fin n, (t i).val) * h.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_uni y hy, det_diagonal_units₂, one_mul]
  rw [e1, hf.2 _ _ _ (up_uni y hy), hd, hm2 _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => (t i).ne_zero) (gl_det_val_ne_zero h), mp_prod, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc, Units.val_one]
  rw [hch1, hmp1]
  have P : (∏ i : Fin n, ArchimedeanWhittaker.ch (L.getD i 0) (t i) * mp (t i).val ((((n + 1 : ℕ) : ℂ) - 1) / 2 - (i.val : ℂ))) * ∏ i : Fin n, mp (t i).val (-1 / 2) =
      ∏ i : Fin n, ArchimedeanWhittaker.ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_assoc, ← hadd]
    congr 2
    push_cast; ring
  rw [← P]; ring

end GeneralLinearForms.Proofs₂.OpenCellRestriction
