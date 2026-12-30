import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.Part01
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section gen
variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem diag_gen {r : ℕ} (d : Fin N → x.K) : ScalesMinorBoundLeft r (diagonal d) (∏ i, max 1 ‖d i‖) := by
  intro P β' hβ' hP I J
  by_cases hI : Function.Injective I
  · have e : (diagonal d * P).submatrix I J = Matrix.of fun i j => d (I i) * (P.submatrix I J) i j := by
      ext i j; simp [diagonal_mul]
    rw [e, Matrix.det_mul_column, norm_mul, norm_prod]
    have h1 : ∏ i, ‖d (I i)‖ ≤ ∏ i, max 1 ‖d i‖ := by
      calc ∏ i, ‖d (I i)‖ ≤ ∏ i, max 1 ‖d (I i)‖ :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => le_max_right _ _
        _ = ∏ a ∈ Finset.univ.map ⟨I, hI⟩, max 1 ‖d a‖ := (Finset.prod_map Finset.univ ⟨I, hI⟩ (fun a => max 1 ‖d a‖)).symm
        _ ≤ ∏ i, max 1 ‖d i‖ := by
          rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map ⟨I, hI⟩))]
          have h1 : (1 : ℝ) ≤ ∏ a ∈ Finset.univ \ Finset.univ.map ⟨I, hI⟩, max 1 ‖d a‖ := by
            have := Finset.prod_le_prod₀ (s := Finset.univ \ Finset.univ.map ⟨I, hI⟩) (f := fun _ => (1 : ℝ))
              (g := fun a => max 1 ‖d a‖) (fun _ _ => zero_le_one) (fun a _ => le_max_left _ _)
            simpa using this
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity) h1
    exact mul_le_mul h1 (hP I J) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
  · obtain ⟨i, i', h, hne⟩ : ∃ i i', I i = I i' ∧ i ≠ i' := by
      by_contra hc; push_neg at hc; exact hI fun a b e => hc a b e
    rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [h]), norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) hβ'

theorem one_le_prod_max (d : Fin N → x.K) : (1 : ℝ) ≤ ∏ i, max 1 ‖d i‖ := by
  have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (g := fun i => max 1 ‖d i‖)
    (fun _ _ => zero_le_one) (fun i _ => le_max_left _ _)
  simpa using this

theorem minorBound_one_matrix (r : ℕ) : MinorsBoundedBy r (1 : Matrix (Fin N) (Fin N) x.K) 1 :=
  minorBound_one_of_integral fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp

def ct (t : GL (Fin N) x.K) : ℝ := (∏ i, max 1 ‖t.val i i‖) * ∏ i, max 1 ‖(t.val i i)⁻¹‖

theorem one_le_conjugationConstant (t : GL (Fin N) x.K) : 1 ≤ ct t :=
  one_le_mul_of_one_le_of_one_le (one_le_prod_max _) (one_le_prod_max _)

theorem conjugationConstant_one : ct (1 : GL (Fin N) x.K) = 1 := by
  simp [ct, Matrix.one_apply]

theorem cong_lvl {t : GL (Fin N) x.K} (ht : t.val.IsDiag) (b : ℕ) (hb : t = 1 ∨ ⌈rt t⌉₊ ≤ b)
    (g : Matrix (Fin N) (Fin N) x.K) (hg : IsPrincipalCongruent g b) :
    IsPrincipalCongruent ((t⁻¹ : GL (Fin N) x.K).val * g * t.val) 0 := by
  have hq2 : (2 : ℝ) ≤ (x.q : ℝ) := by
    have h0 : x.q ≠ 0 := fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
    have : 2 ≤ x.q := by omega
    exact_mod_cast this
  rcases hb with rfl | hb
  · have e : ((1 : GL (Fin N) x.K)⁻¹).val * g * (1 : GL (Fin N) x.K).val = g := by simp
    rw [e]
    have hδ : (x.q : ℝ) ^ (-(b : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by omega)
    exact ⟨hg.1, hg.2.1, fun i j => by simp only [Nat.cast_zero, neg_zero, zpow_zero]; exact (hg.2.2 i j).trans hδ⟩
  · have hpos : (0 : ℝ) ≤ rt t * (x.q : ℝ) ^ (-(b : ℤ)) := by
      have := one_le_diagonalRatio t; positivity
    refine congruent_zero_of_norm_sub_one_le hpos ?_ fun i j => ?_
    · rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_one (by positivity)]
      have h1 : rt t ≤ (⌈rt t⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈rt t⌉₊ : ℝ) ≤ b := by exact_mod_cast hb
      have h3 : (b : ℝ) < (x.q : ℝ) ^ b := by
        calc (b : ℝ) < 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self
          _ ≤ (x.q : ℝ) ^ b := pow_le_pow_left₀ (by norm_num) hq2 b
      linarith
    · rw [conj_sub_one]
      refine (conj_entry_le ht _ i j).trans ?_
      exact mul_le_mul_of_nonneg_left (hg.2.2 i j) (by linarith [one_le_diagonalRatio t])

theorem isCompact_congruent_zero : IsCompact {M : Matrix (Fin N) (Fin N) x.K | IsPrincipalCongruent M 0} := by
  have hbox : IsCompact {M : Matrix (Fin N) (Fin N) x.K | ∀ i j, ‖M i j‖ ≤ 1} := by
    have : {M : Matrix (Fin N) (Fin N) x.K | ∀ i j, ‖M i j‖ ≤ 1} =
        Set.pi Set.univ (fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : x.K) 1) := by
      ext M; constructor
      · intro h i _ j _; simpa [Metric.mem_closedBall, dist_zero_right] using h i j
      · intro h i j; have := h i (Set.mem_univ i) j (Set.mem_univ j); simpa [Metric.mem_closedBall, dist_zero_right] using this
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hcl : IsClosed {M : Matrix (Fin N) (Fin N) x.K | ‖M.det‖ = 1} :=
    isClosed_eq (continuous_norm.comp (continuous_id.matrix_det)) continuous_const
  have e : {M : Matrix (Fin N) (Fin N) x.K | IsPrincipalCongruent M 0} =
      {M : Matrix (Fin N) (Fin N) x.K | ∀ i j, ‖M i j‖ ≤ 1} ∩ {M | ‖M.det‖ = 1} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun i j => ?_⟩⟩
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    have key : ‖M i j - (1 : Matrix (Fin N) (Fin N) x.K) i j‖ ≤ max ‖M i j‖ ‖(1 : Matrix (Fin N) (Fin N) x.K) i j‖ := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg])
    rw [Matrix.sub_apply]
    refine key.trans (max_le (h.1 i j) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [e]; exact hbox.inter_right hcl
end gen

section paths
variable {k : Type} [Field k] [NumberField k] {N : ℕ} {w : RamanujanSelberg.Pl k}

def G1 (m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)) : List (Bool × GL (Fin N) (w.adicCompletion k)) → ℝ
  | [] => 1
  | p :: l => (if p.1 then 1 else gain m p.2) * G1 m l

def G2 (m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)) : List (Bool × GL (Fin N) (w.adicCompletion k)) → ℝ
  | [] => 1
  | p :: l => (if p.1 then gain m p.2 else 1) * G2 m l

theorem G_mul (m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)) :
    ∀ l : List (Bool × GL (Fin N) (w.adicCompletion k)), G1 m l * G2 m l = (l.map fun p => gain m p.2).prod
  | [] => by simp [G1, G2]
  | p :: l => by
    simp only [G1, G2, List.map_cons, List.prod_cons, ← G_mul m l]
    split_ifs <;> ring

theorem gain_ge {m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)} {g : GL (Fin N) (w.adicCompletion k)}
    (h : ∀ i, 0 ≤ m g i) : 1 ≤ gain m g := by
  have hq1 : (1 : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) := by
    have : 1 ≤ (LocalCorrespondence.lf w).q := Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
  exact one_le_zpow₀ hq1 (Finset.sum_nonneg fun i _ => h i)

theorem G_ge {m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)} :
    ∀ l : List (Bool × GL (Fin N) (w.adicCompletion k)), (∀ p ∈ l, ∀ i, 0 ≤ m p.2 i) → 1 ≤ G1 m l ∧ 1 ≤ G2 m l
  | [], _ => by simp [G1, G2]
  | p :: l, h => by
    obtain ⟨h1, h2⟩ := G_ge l fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    have hg := gain_ge (m := m) (g := p.2) (h p List.mem_cons_self)
    simp only [G1, G2]
    split_ifs
    · exact ⟨by linarith, one_le_mul_of_one_le_of_one_le hg h2⟩
    · exact ⟨one_le_mul_of_one_le_of_one_le hg h1, by linarith⟩

theorem scalesMinorBoundLeft_of_mem_paths {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ))
    (r : ℕ) : ∀ (l : List (Bool × GL (Fin N) (w.adicCompletion k))),
    (∀ p ∈ l, (∀ i, 0 ≤ m p.2 i) ∧ dpow w ϖ (m p.2) p.2) → ∀ a ∈ Paths (w := w) l,
    ScalesMinorBoundLeft (x := LocalCorrespondence.lf w) r a.1.val 1 ∧ ScalesMinorBoundLeft (x := LocalCorrespondence.lf w) r (a.1⁻¹).val (G1 m l) ∧
    ScalesMinorBoundLeft (x := LocalCorrespondence.lf w) r a.2.val 1 ∧ ScalesMinorBoundLeft (x := LocalCorrespondence.lf w) r (a.2⁻¹).val (G2 m l)
  | [], _, a, ha => by
    rw [Paths, Finset.mem_singleton] at ha
    subst ha
    have h1 : ScalesMinorBoundLeft (x := LocalCorrespondence.lf w) r (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) 1 :=
      scalesMinorBoundLeft_of_integral (x := LocalCorrespondence.lf w) fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
    simp only [inv_one, Units.val_one, G1, G2]
    exact ⟨h1, h1, h1, h1⟩
  | p :: l, hl, a, ha => by
    have hl' : ∀ p' ∈ l, (∀ i, 0 ≤ m p'.2 i) ∧ dpow w ϖ (m p'.2) p'.2 := fun p' hp' => hl p' (List.mem_cons_of_mem _ hp')
    obtain ⟨hm0, hdp⟩ := hl p List.mem_cons_self
    have hG := G_ge (m := m) l fun p' hp' => (hl' p' hp').1
    have h0₁ : (0 : ℝ) ≤ G1 m l := by linarith [hG.1]
    have h0₂ : (0 : ℝ) ≤ G2 m l := by linarith [hG.2]
    unfold Paths at ha
    split_ifs at ha with hp
    · obtain ⟨⟨j, a'⟩, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hj, ha'⟩ := Finset.mem_product.1 hq
      obtain ⟨i1, i2, i3, i4⟩ := scalesMinorBoundLeft_of_mem_paths hϖ m r l hl' a' ha'
      obtain ⟨r1, r2⟩ := scalesMinorBoundLeft_heckeRep hϖ hdp hm0 hj r
      simp only [G1, G2, hp, if_true, one_mul]
      refine ⟨i1, i2, ?_, ?_⟩
      · rw [Units.val_mul]; simpa using scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) zero_le_one r1 i3
      · rw [_root_.mul_inv_rev, Units.val_mul]
        have := scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) (by positivity) i4 r2
        rw [mul_comm] at this; exact this
    · obtain ⟨⟨j, a'⟩, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hj, ha'⟩ := Finset.mem_product.1 hq
      obtain ⟨i1, i2, i3, i4⟩ := scalesMinorBoundLeft_of_mem_paths hϖ m r l hl' a' ha'
      obtain ⟨r1, r2⟩ := scalesMinorBoundLeft_heckeRep hϖ hdp hm0 hj r
      simp only [G1, G2, hp, Bool.false_eq_true, if_false, ↓reduceIte, one_mul]
      refine ⟨?_, ?_, i3, i4⟩
      · rw [Units.val_mul]; simpa using scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) zero_le_one r1 i1
      · rw [_root_.mul_inv_rev, Units.val_mul]
        have := scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) (by positivity) i2 r2
        rw [mul_comm] at this; exact this
end paths
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
