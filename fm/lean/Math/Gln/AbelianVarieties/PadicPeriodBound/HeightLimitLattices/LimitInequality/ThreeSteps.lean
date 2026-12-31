import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.FixedPoints

open Filter Topology Matrix Fintype
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.LC
open AbcFoundations HCone Tower Tower.Sight

variable {A : Arith} {T : Tower} {W : LimitConeOverField A T} {S : T.Sight} (V : View W S)

theorem upper {Gen : Type} (k : Gen → ∀ j, S.P j → T.G j) (u : W.X) (F : ℕ → A.M.F) (hF : T.Par F)
    (h : ∀ x, V.act (fun j p => rightTranslationMatrix₂ ℂ (k x j p)) (V.red u) = V.red u) (w : ℕ → FreeGroup Gen) {J : ℕ} (hJ : 0 < J)
    {d : ℕ → ℝ} {D : ℝ} (hd : Tendsto d T.U (𝓝 D))
    (hb : ∀ j p, nrm (boxSum (fun i => A.mv (T.π j (FreeGroup.lift (fun x => k x j p) (w i))) (F j)) J) ≤ J * d j)
    (hu : nrm u ^ 2 ≤ ip u (W.par F)) : nrm u ≤ D := by
  have hL := low_const V hF
  have hy := fun i => V.act_perm₂ (fun j p => FreeGroup.lift (fun x => k x j p) (w i)) _ hL
  have hs := low_boxSum V (fun i => (hy i).1) J
  have hn := nrm_fam_le V hs.1 (hd.const_mul (J : ℝ)) hb
  rw [hs.2] at hn
  have hi : ∀ i, nrm u ^ 2 ≤ ip (V.red u) (V.fam fun j p =>
      A.mv (T.π j (FreeGroup.lift (fun x => k x j p) (w i))) (F j)) := fun i => by
    have t := tame_translationMatrix (S := S) fun j p => FreeGroup.lift (fun x => k x j p) (w i)
    have e := map_coneInner (V.act_iso _ t).1 (act_zero V t) (V.red u) (V.fam fun j _ => F j)
    rw [fix_word V k _ h, (hy i).2, V.fam_const F hF] at e
    rw [e]
    exact hu.trans (inner_le_inner_reduction₂ V _ _)
  have h₁ := (Finset.sum_le_sum fun i (_ : i ∈ Finset.range J) => hi i).trans (sum_ip_le_ip_boxSum₂ (V.red u) _ J)
  have h₂ := h₁.trans ((le_abs_self _).trans (abs_coneInner_le _ _))
  rw [V.red_nrm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₂
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right ((nrm_nonneg _).trans hn) hJ'
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hn (nrm_nonneg u))
  rcases (nrm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; exact hD
  · have : (J * nrm u) * nrm u ≤ (J * nrm u) * D := by linarith
    exact le_of_mul_le_mul_left this (by positivity)

theorem red_box (iso : ∀ x ∈ W.K, ∀ y ∈ W.K, dist (V.red x) (V.red y) = dist x y) {x y : W.X} (hx : x ∈ W.K)
    (hy : y ∈ W.K) : V.red (x ⊞₂ y) = V.red x ⊞₂ V.red y := map_box V.red_lip V.red_smul (iso x hx y hy)

theorem deep (iso : ∀ x ∈ W.K, ∀ y ∈ W.K, dist (V.red x) (V.red y) = dist x y) {ι : Type} (φ : ι → W.X → W.X)
    (F u : W.X) (hF : F ∈ W.K) (hK : ∀ i, ∀ x ∈ W.K, φ i x ∈ W.K)
    (hu : ∀ K : Set W.X, IsClosed K → Hadamard.GConvex K → F ∈ K → (∀ i, ∀ x ∈ K, φ i x ∈ K) → u ∈ K)
    (b : V.Y) (hb : ip (V.red F) b = nrm b ^ 2)
    (h : ∀ i, ∃ ψ : V.Y → V.Y, Isometry ψ ∧ ψ 0 = 0 ∧ ψ b = b ∧ ∀ x, ψ (V.red x) = V.red (φ i x)) :
    u ∈ W.K ∧ dist (V.red u) b ^ 2 ≤ nrm u ^ 2 - nrm b ^ 2 := by
  have key := hu (W.K ∩ {x | nrm b ^ 2 ≤ ip b (V.red x)}) (W.K_closed.inter (isClosed_le continuous_const
    (continuous_coneInner.comp (continuous_const.prodMk V.red_lip.continuous)))) ?_ ⟨hF, ?_⟩ ?_
  · refine ⟨key.1, ?_⟩
    have := key.2
    simp only [Set.mem_setOf_eq] at this
    rw [dist_sq_eq, V.red_nrm, coneInner_comm]; linarith
  · intro x hx y hy t ht
    have h₁ := W.K_smul (1 - t).toNNReal x hx.1
    have h₂ := W.K_smul t.toNNReal y hy.1
    rw [geo_eq_box x y ht]
    refine ⟨W.K_box _ h₁ _ h₂, ?_⟩
    have a := hx.2
    have a' := hy.2
    simp only [Set.mem_setOf_eq] at a a' ⊢
    rw [red_box V iso h₁ h₂, V.red_smul, V.red_smul]
    refine le_trans ?_ (coneInner_box_superadditive _ _ _)
    rw [coneInner_smul_right, coneInner_smul_right, Real.coe_toNNReal _ (sub_nonneg.2 ht.2), Real.coe_toNNReal _ ht.1]
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left a' ht.1]
  · simp only [Set.mem_setOf_eq]; rw [coneInner_comm, hb]
  · intro i x hx
    obtain ⟨ψ, h₁, h₂, h₃, h₄⟩ := h i
    refine ⟨hK i x hx.1, ?_⟩
    have e := map_coneInner h₁ h₂ b (V.red x)
    rw [h₃, h₄] at e
    simp only [Set.mem_setOf_eq]
    rw [e]; exact hx.2

theorem red_boxSum (iso : ∀ x ∈ W.K, ∀ y ∈ W.K, dist (V.red x) (V.red y) = dist x y) {x : ℕ → W.X}
    (hx : ∀ i, x i ∈ W.K) (I : ℕ) : boxSum x I ∈ W.K ∧ V.red (boxSum x I) = boxSum (fun i => V.red (x i)) I := by
  induction I with
  | zero =>
    refine ⟨by simpa [boxSum] using W.K_smul 0 _ (hx 0), ?_⟩
    simpa [boxSum] using V.red_smul 0 0
  | succ I ih => exact ⟨W.K_box _ ih.1 _ (hx I), by rw [boxSum, red_box V iso ih.1 (hx I), ih.2]; rfl⟩

theorem last (iso : ∀ x ∈ W.K, ∀ y ∈ W.K, dist (V.red x) (V.red y) = dist x y) {u : W.X} (hu : u ∈ W.K)
    (ς : ∀ j, T.G j) (hς : Tower.Inv fun j => rightTranslationMatrix₂ (T.L j) (ς j)) (hu' : W.op (fun j => rightTranslationMatrix₂ (T.L j) (ς j)) u ∈ W.K)
    (Pi : ℕ → ℕ → A.M.F) (hPi : ∀ i, T.Par (Pi i)) (I : ℕ) {y : S.Fam A} (hy : V.Low y) :
    V.Low (fun j p => y j p ⊞₂ boxSum (fun i => Pi i j) I) ∧
    V.Low (fun j p => A.mv (T.π j (ς j)) (y j p) ⊞₂ boxSum (fun i => Pi i j) I) ∧
    |dist (u ⊞₂ boxSum (fun i => W.par (Pi i)) I)
        (W.op (fun j => rightTranslationMatrix₂ (T.L j) (ς j)) u ⊞₂ boxSum (fun i => W.par (Pi i)) I) -
      dist (V.fam fun j p => y j p ⊞₂ boxSum (fun i => Pi i j) I)
        (V.fam fun j p => A.mv (T.π j (ς j)) (y j p) ⊞₂ boxSum (fun i => Pi i j) I)| ≤
      2 * dist (V.red u) (V.fam y) := by
  have hP := low_boxSum V (y := fun i j _ => Pi i j) (fun i => low_const V (hPi i)) I
  have hR := red_boxSum V iso (fun i => W.par_mem _ (hPi i)) I
  have hz := V.act_perm₂ (fun j _ => ς j) y hy
  have b₁ := V.low_box _ _ hy hP.1
  have b₂ := V.low_box _ _ hz.1 hP.1
  refine ⟨b₁.1, b₂.1, ?_⟩
  have e : (V.fam fun j _ => boxSum (fun i => Pi i j) I) = V.red (boxSum (fun i => W.par (Pi i)) I) := by
    rw [hP.2, hR.2]; congr 1; funext i; exact V.fam_const _ (hPi i)
  rw [b₁.2, b₂.2, e, ← iso _ (W.K_box _ hu _ hR.1) _ (W.K_box _ hu' _ hR.1), red_box V iso hu hR.1,
    red_box V iso hu' hR.1, ← act_translationMatrix_reduction V ς hς, ← hz.2]
  generalize V.red (boxSum _ I) = q
  have hi := (V.act_iso _ (tame_translationMatrix (S := S) fun j _ => ς j)).1.dist_eq (V.red u) (V.fam y)
  have d₁ := dist_box (V.red u) q (V.fam y) q
  have d₂ := dist_box (V.act (fun j _ => rightTranslationMatrix₂ ℂ (ς j)) (V.red u)) q (V.act (fun j _ => rightTranslationMatrix₂ ℂ (ς j)) (V.fam y)) q
  rw [dist_self, add_zero] at d₁ d₂
  rw [hi] at d₂
  have := dist_dist_dist_le (V.red u ⊞₂ q) (V.act (fun j _ => rightTranslationMatrix₂ ℂ (ς j)) (V.red u) ⊞₂ q) (V.fam y ⊞₂ q)
    (V.act (fun j _ => rightTranslationMatrix₂ ℂ (ς j)) (V.fam y) ⊞₂ q)
  rw [Real.dist_eq] at this
  linarith

end HeightLimitLattices.LC
