import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.DeepCongruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

structure Dat [IsTotallyReal k] (S : Finset (Pl k)) (u u' : Pl k) (a : Sys k) (sh shT ω : G k (m + 1) → ℂ) (a₁ b₁ : G k m → ℂ) (x₀ : G k m)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) : Prop where
  spl : Spl S u u' a sh shT ω
  hK : ∀ κ g, (∀ v ∉ S, gv v κ ∈ KO v (m + 1)) → sh (g * κ) = sh g
  fam : Fam S 1 (ArchimedeanConverse.WhittakerProduct₂ w sh)
  smA : ∀ g : G k (m + 1), ∑' γ : RationalUnipotentCosets k m, ⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))), ‖ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * g * o) * a₁ (rat γ.out * x₀)‖ₑ ≠ ⊤
  smB : ∀ g : G k (m + 1), Summable fun γ : RationalUnipotentCosets k m => ArchimedeanConverse.WhittakerProduct₂ w sh (wl (m + 1) * transposeInverse₃ (uh (rat γ.out)) * g) * b₁ (rat γ.out * transposeInverse₃ x₀)

variable [IsTotallyReal k] {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} {a₁ b₁ : G k m → ℂ} {x₀ : G k m}
  {w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ}

theorem Dat.sA (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (O : OmApi k (m + 1)) (g : G k (m + 1)) :
    Summable fun γ : RationalUnipotentCosets k m => ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * g) * a₁ (rat γ.out * x₀) := by
  refine summable_of_tsum_iSup_ne_top (fun (γ : RationalUnipotentCosets k m) g => ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * g) * a₁ (rat γ.out * x₀)) (BoundedEntriesSet₂ 2) (mem_of_mem_nhds O.nhd) g ?_
  simpa only [mul_assoc] using D.smA g

theorem uw_eq_sum_translates (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (O : OmApi k (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (m₀ : G k m →₀ ℂ) (g : G k (m + 1)) :
    uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) g = m₀.sum fun y c => c * uw (fun h => a₁ (h * x₀)) (ArchimedeanConverse.WhittakerProduct₂ w sh) (tt C u u' g (x₀ * y)) := by
  simp only [uw_eq_tsum]
  rw [← swap m₀ (fun (γ : RationalUnipotentCosets k m) y => ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * tt C u u' g (x₀ * y)) * a₁ (rat γ.out * x₀)) fun y => D.sA O _]
  exact tsum_congr fun γ => termA D.spl w a₁ m₀ x₀ g _ (fun y => tt_spec C u u' g (x₀ * y)) _

theorem ub_eq_sum_translates (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (hwl : InverseTransposeLongWeylRules) (C : AdelicGLComponentProperties k (m + 1)) (m₀ : G k m →₀ ℂ) (g : G k (m + 1)) :
    ub (bT b₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) g = m₀.sum fun y c => c * ub (fun h => b₁ (h * transposeInverse₃ x₀)) (ArchimedeanConverse.WhittakerProduct₂ w sh) (tt C u u' g (x₀ * y)) := by
  simp only [ub_eq_tsum]
  rw [← swap m₀ (fun (γ : RationalUnipotentCosets k m) y => ArchimedeanConverse.WhittakerProduct₂ w sh (wl (m + 1) * transposeInverse₃ (uh (rat γ.out)) * tt C u u' g (x₀ * y)) * b₁ (rat γ.out * transposeInverse₃ x₀))
    fun y => D.smB _]
  exact tsum_congr fun γ => termB hwl D.spl w b₁ m₀ x₀ g _ (fun y => tt_spec C u u' g (x₀ * y)) _

theorem uw_rat_mul_invariant (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (O : OmApi k (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (m₀ : G k m →₀ ℂ) {T : Finset (Pl k)} {M M₁ : (Ad k)ˣ}
    (hinv : ∀ (W : G k (m + 1) → ℂ) p, Fam S 1 W → IsUnipotentFromRow m p → Cong S M₁ (rat p) →
      sumOverUnipotentCosets (rs (fun g => W (g * rat p)) fun h => a₁ (h * x₀)) 1 = sumOverUnipotentCosets (rs W fun h => a₁ (h * x₀)) 1)
    (hd : Deep T u u' m₀ x₀ M) (hST : S ⊆ T) (hM : ∀ v ∈ S, ‖pv v M.val‖ ≤ ‖pv v M₁.val‖)
    (p : GL (Fin (m + 1)) k) (hq : IsUnipotentFromRow m p) (hc : Cong T M (rat p)) (g : G k (m + 1)) :
    uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) (rat p * g) = uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) g := by
  rw [uw_eq_sum_translates D O C, uw_eq_sum_translates D O C]
  refine Finsupp.sum_congr fun y hy => ?_
  congr 1
  have e1 : uw (fun h => a₁ (h * x₀)) (ArchimedeanConverse.WhittakerProduct₂ w sh) (tt C u u' (rat p * g) (x₀ * y)) =
      uw (fun h => a₁ (h * x₀)) (ArchimedeanConverse.WhittakerProduct₂ w sh) (rat p * tt C u u' g (x₀ * y)) := by
    simp only [uw_eq_tsum]
    refine tsum_congr fun γ => ?_
    rw [transl D.hK w (tt_spec C u u' g (x₀ * y)) (tt_spec C u u' (rat p * g) (x₀ * y)) (hd _ hc y hy u (Or.inl rfl))
      (hd _ hc y hy u' (Or.inr rfl))]
  rw [e1]
  have := hinv (fun x => ArchimedeanConverse.WhittakerProduct₂ w sh (x * tt C u u' g (x₀ * y))) p (fam_tr D.fam _) hq (cong_mono hST hM hc)
  simp only [mul_assoc] at this
  exact this

theorem invariant_under_rational_row (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (hb : St_base) (hwl : InverseTransposeLongWeylRules) (hblk : St_blk) (m₀ : G k m →₀ ℂ) {T : Finset (Pl k)} {M M₂ : (Ad k)ˣ}
    (hinv : ∀ (W : G k (m + 1) → ℂ) p, Fam S (-1) W → IsUnipotentFromRow m p → Cong S M₂ (rat p) →
      sumOverUnipotentCosets (rs (fun g => W (g * rat p)) fun h => b₁ (h * transposeInverse₃ x₀)) 1 = sumOverUnipotentCosets (rs W fun h => b₁ (h * transposeInverse₃ x₀)) 1)
    (hd : Deep T u u' m₀ x₀ M) (hST : S ⊆ T) (hM : ∀ v ∈ S, ‖pv v M.val‖ ≤ ‖pv v M₂.val‖) (hI : IsIntegralAdele₂ M.val)
    (r : Fin m → k) (hr : IsZeroModOn T M r) (g : G k (m + 1)) :
    ub (bT b₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) (rat (row r) * g) = ub (bT b₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) g := by
  have C := hb.cmp k (m + 1)
  have hc : Cong T M (rat (row r : GL (Fin (m + 1)) k)) := cong_row (hb.bas k) C hblk hI hr
  rw [ub_eq_sum_translates D hwl C, ub_eq_sum_translates D hwl C]
  refine Finsupp.sum_congr fun y hy => ?_
  congr 1
  have e1 : ub (fun h => b₁ (h * transposeInverse₃ x₀)) (ArchimedeanConverse.WhittakerProduct₂ w sh) (tt C u u' (rat (row r) * g) (x₀ * y)) =
      ub (fun h => b₁ (h * transposeInverse₃ x₀)) (ArchimedeanConverse.WhittakerProduct₂ w sh) (rat (row r) * tt C u u' g (x₀ * y)) := by
    simp only [ub_eq_tsum]
    refine tsum_congr fun γ => ?_
    rw [transl D.hK w (tt_spec C u u' g (x₀ * y)) (tt_spec C u u' (rat (row r) * g) (x₀ * y)) (hd _ hc y hy u (Or.inl rfl))
      (hd _ hc y hy u' (Or.inr rfl))]
  rw [e1]
  have hr' : IsZeroModOn T M (-r) := fun v hv a => by rw [Pi.neg_apply, norm_cv_neg]; exact hr v hv a
  have := hinv (du fun x => ArchimedeanConverse.WhittakerProduct₂ w sh (x * tt C u u' g (x₀ * y))) (RankinSelbergDefinitions.col m (-r))
    ((GeneralLinearForms.Proofs₂.UnipotentFamily.main hb hwl k S 1).1 _ _ (fam_tr D.fam _)) (hblk k m 1 r (-r)).2.2.2.2.1
    (cong_mono hST hM (cong_col (hb.bas k) C hI hr'))
  unfold ub
  rw [← this]
  congr 2
  funext x
  have e2 : transposeInverse₃ (rat (RankinSelbergDefinitions.col m (-r) : GL (Fin (m + 1)) k)) = rat (row r) := ((hwl k (m + 1)).2.2.2.2.2 (Ad k) (algebraMap k (Ad k))).2 _ |>.symm
  simp only [du]
  rw [((hwl (Ad k) (m + 1)).1 _ _).1, e2]
  simp only [mul_assoc]

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
