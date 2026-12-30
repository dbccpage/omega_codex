import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.HadamardCramerBounds

namespace AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem det_mem_level_of_entries_mem (n : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) S.Ainf)
    (hM : ∀ a c, M a c ∈ S.A n ⊤) : M.det ∈ S.A n ⊤ := by
  rw [Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact Subring.prod_mem _ fun i _ => hM _ _
  · rw [h, Units.neg_smul, one_smul]; exact neg_mem (Subring.prod_mem _ fun i _ => hM _ _)

theorem cramer_mem (n : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) S.Ainf)
    (hM : ∀ a c, M a c ∈ S.A n ⊤) (w : Fin m → S.Ainf) (hw : ∀ a, w a ∈ S.A n ⊤) (j : Fin m) :
    Matrix.cramer M w j ∈ S.A n ⊤ := by
  rw [Matrix.cramer_apply]
  refine det_mem_level_of_entries_mem S n _ fun a c => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact hw a
  · exact hM a c

theorem mem_span_of_bordered_minors_eq_zero (hW : W4Norm S) (n : ℕ) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {k q : ℕ}
    (b : Fin k → Fin q → S.Ainf) (R : Fin k → Fin q) (w : Fin q → S.Ainf)
    (hb : ∀ j a, b j a ∈ S.A n ⊤) (hw : ∀ a, w a ∈ S.A n ⊤)
    (hΔ : (Matrix.of fun (a j : Fin k) => b j (R a)).det ≠ 0)
    (hdep : ∀ a : Fin q, (Matrix.of fun (r c : Fin (k + 1)) =>
        (Fin.snoc (α := fun _ => Fin q → S.Ainf) b w c) (Fin.snoc (α := fun _ => Fin q) R a r)).det = 0) :
    (Matrix.of fun (a j : Fin k) => b j (R a)).det • w =
      ∑ j, Matrix.cramer (Matrix.of fun (a j : Fin k) => b j (R a)) (fun a => w (R a)) j • b j := by
  set M : Matrix (Fin k) (Fin k) S.Ainf := Matrix.of fun (a j : Fin k) => b j (R a) with hM
  set g := Matrix.cramer M (fun a => w (R a)) with hg
  have apply_eq_root_pow_mul := (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hW ⊤ isClosed_univ le_top n hT
  have hMm : ∀ a j, M a j ∈ S.A n ⊤ := fun a j => hb j (R a)
  have hgm : ∀ j, g j ∈ S.A n ⊤ := fun j => cramer_mem S n M hMm _ (fun a => hw (R a)) j
  have hcr : M.mulVec g = M.det • (fun a => w (R a)) := Matrix.mulVec_cramer M _
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  set u : S.Ainf := M.det * w a - ∑ j, g j * b j a with hu
  suffices h0 : u = 0 by rw [hu, sub_eq_zero] at h0; exact h0
  set Bd : Matrix (Fin (k + 1)) (Fin (k + 1)) S.Ainf := Matrix.of fun (r c : Fin (k + 1)) =>
    (Fin.snoc (α := fun _ => Fin q → S.Ainf) b w c) (Fin.snoc (α := fun _ => Fin q) R a r) with hBd
  have hd : Bd.det = 0 := hdep a
  set co : Fin (k + 1) → S.Ainf := Fin.snoc (α := fun _ => S.Ainf) (fun j => - g j) M.det with hco
  have h1 := Matrix.det_updateCol_sum Bd (Fin.last k) co
  rw [hd, smul_zero] at h1
  have hcol : (fun r => ∑ i, co i • Bd r i) =
      Fin.snoc (α := fun _ => S.Ainf) (fun _ => 0) u := by
    funext r
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun a' => ?_) r
    · simp only [hco, hBd, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul, hu]
      rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [hco, hBd, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
      have h := congrFun hcr a'
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [← h, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
  rw [hcol, Matrix.det_succ_column _ (Fin.last k), Fin.sum_univ_castSucc] at h1
  simp only [Matrix.updateCol_self, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add] at h1
  have hsub : (Bd.updateCol (Fin.last k) (Fin.snoc (α := fun _ => S.Ainf) (fun _ => 0) u)).submatrix
      (Fin.last k).succAbove (Fin.last k).succAbove = M := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne,
      hBd, Matrix.of_apply, Fin.snoc_castSucc, hM]
  rw [hsub] at h1
  have h2 : u * M.det = 0 := by
    have hpow : ((-1 : S.Ainf) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]; simp
    rw [hpow, one_mul] at h1
    exact h1
  have hum : u ∈ S.A n ⊤ := by
    rw [hu]
    exact sub_mem (Subring.mul_mem _ (det_mem_level_of_entries_mem S n M hMm) (hw a))
      (Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hgm j) (hb j a))
  have h3 : S.snorm u * S.snorm M.det = 0 := by
    rw [← apply_eq_root_pow_mul.1 _ hum _ (det_mem_level_of_entries_mem S n M hMm), h2, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S]
  have h4 : S.snorm M.det ≠ 0 := fun h => hΔ (apply_eq_root_pow_mul.2.2 _ (det_mem_level_of_entries_mem S n M hMm) h)
  exact apply_eq_root_pow_mul.2.2 _ hum ((mul_eq_zero.1 h3).resolve_right h4)

end

end AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂
