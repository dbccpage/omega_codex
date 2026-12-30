import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.PolynomialOrthonormality

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC] {p : ℕ} [Fact p.Prime]

theorem norm_rootMonomial_eq_one (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    (n : ℕ) (b : Fin S.g → ℕ) : ‖rootMonomial r n b‖ = 1 := by
  unfold rootMonomial
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [norm_pow, norm_gaussVariableRoot_eq_one S hr i n, one_pow]

theorem exists_div_eval_of_mem_root_field (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (m : ℕ) {x : CC}
    (hx : x ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i m))) :
    ∃ A D : MvPolynomial (Fin S.g) S.C',
      MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) D ≠ 0 ∧
      x = MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) A /
        MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) D := by
  classical
  set φ := MvPolynomial.eval₂Hom S.C'.subtype (fun i => r i m) with hφ
  have hsub : Subring.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i m)) ≤ φ.range := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨y, hy⟩, by simp [φ]⟩
    · exact ⟨MvPolynomial.X i, by simp [φ]⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  obtain ⟨A, rfl⟩ := hsub hy
  obtain ⟨D, rfl⟩ := hsub hz
  by_cases h0 : MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) D = 0
  · refine ⟨0, 1, by simp, ?_⟩
    have h0' : φ D = 0 := h0
    rw [h0', div_zero]
    simp
  · exact ⟨A, D, h0, rfl⟩

theorem rootMonomial_orthonormal_over_root_field (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    (m k : ℕ) (v : (Fin S.g → Fin (p ^ k)) → CC)
    (hv : ∀ b, v b ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i m))) :
    ‖∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * v b‖ =
      ((Finset.univ.sup fun b => ‖v b‖₊ : NNReal) : ℝ) := by
  classical
  choose A D hD hAD using fun b => exists_div_eval_of_mem_root_field S r m (hv b)
  set ev := MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) with hev
  set DD := ∏ b, D b with hDD
  set A' := fun b => A b * ∏ b' ∈ Finset.univ.erase b, D b' with hA'
  have hDD0 : ev DD ≠ 0 := by
    rw [hDD, hev, MvPolynomial.eval₂_prod]
    exact Finset.prod_ne_zero_iff.2 (fun b _ => hD b)
  have hv' : ∀ b, v b = ev (A' b) / ev DD := by
    intro b
    have hE : ev (∏ b' ∈ Finset.univ.erase b, D b') ≠ 0 := by
      rw [hev, MvPolynomial.eval₂_prod]
      exact Finset.prod_ne_zero_iff.2 (fun b' _ => hD b')
    rw [hAD b, hA', hDD, ← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ b)]
    simp only [hev, MvPolynomial.eval₂_mul]
    rw [mul_div_mul_right _ _ hE]
  have hsum : ∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * v b =
      (∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * ev (A' b)) / ev DD := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [hv' b, mul_div_assoc]
  have key : ‖∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * v b‖₊ =
      Finset.univ.sup fun b => ‖v b‖₊ := by
    rw [hsum, nnnorm_div]
    have h1 : ‖∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * ev (A' b)‖₊ =
        Finset.univ.sup fun b => (A' b).support.sup fun e => ‖(((A' b).coeff e : S.C') : CC)‖₊ :=
      NNReal.eq (rootMonomialOrthonormalPolyAt_thm S r hr m k A')
    rw [h1, NNReal.finset_sup_div]
    congr 1
    funext b
    rw [hv' b, nnnorm_div]
    congr 1
    have hg := gaussPropertyAllLevelsAt_thm S r hr m (A' b)
    unfold mvPolynomialGaussNorm at hg
    exact (NNReal.eq (n := ‖ev (A' b)‖₊) hg).symm
  rw [← coe_nnnorm, key]

theorem rootMonomialOrthonormalAt_thm (S : gaussFieldSetting p CC) : rootMonomialOrthonormalAt S := by
  classical
  have hp := (Fact.out : p.Prime)
  intro r hr m k v hv
  set T := Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i m)) with hT
  have hw : ∀ b, ∃ w ∈ T, ‖w‖ = ‖v b‖ ∧ (v b = 0 → w = 0) ∧
      (v b ≠ 0 → ‖v b - w‖ < ‖v b‖) := by
    intro b
    by_cases h0 : v b = 0
    · exact ⟨0, T.zero_mem, by simp [h0], fun _ => rfl, fun h => absurd h0 h⟩
    · have hpos : 0 < ‖v b‖ := norm_pos_iff.2 h0
      obtain ⟨w, hwT, hd⟩ := Metric.mem_closure_iff.1 (hv b) _ hpos
      rw [dist_eq_norm] at hd
      refine ⟨w, hwT, ?_, fun h => absurd h h0, fun _ => hd⟩
      have e : w = v b + (-(v b - w)) := by ring
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact hd.ne'), norm_neg, max_eq_left hd.le]
  choose w hwT hwn hw0 hwlt using hw
  have hTw := rootMonomial_orthonormal_over_root_field S hr m k w hwT
  have hR : (Finset.univ.sup fun b => ‖w b‖₊) = Finset.univ.sup fun b => ‖v b‖₊ := by
    congr 1
    funext b
    exact NNReal.eq (hwn b)
  rw [hR] at hTw
  set M : ℝ := ((Finset.univ.sup fun b => ‖v b‖₊ : NNReal) : ℝ) with hM
  have hvM : ∀ b, ‖v b‖ ≤ M := fun b => by
    rw [hM]
    exact_mod_cast Finset.le_sup (f := fun b => ‖v b‖₊) (Finset.mem_univ b)
  have hM0 : 0 ≤ M := NNReal.coe_nonneg _
  rcases hM0.lt_or_eq with hMpos | hMz
  · have hne : (Finset.univ : Finset (Fin S.g → Fin (p ^ k))).Nonempty :=
      ⟨fun _ => ⟨0, pow_pos hp.pos k⟩, Finset.mem_univ _⟩
    obtain ⟨bs, -, hbs⟩ := Finset.exists_max_image Finset.univ (fun b => ‖v b - w b‖) hne
    have hds : ‖v bs - w bs‖ < M := by
      by_cases h0 : v bs = 0
      · rw [h0, hw0 bs h0, sub_zero, norm_zero]
        exact hMpos
      · exact (hwlt bs h0).trans_le (hvM bs)
    have hdiff : ‖∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * (v b - w b)‖ <
        M := by
      refine lt_of_le_of_lt ?_ hds
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      intro b _
      rw [norm_mul, norm_rootMonomial_eq_one S hr, one_mul]
      exact hbs b (Finset.mem_univ b)
    have esum : ∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * v b =
        ∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * w b +
          ∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) * (v b - w b) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [esum, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hTw]; exact hdiff.ne'),
      hTw, max_eq_left hdiff.le]
  · have hv0 : ∀ b, v b = 0 := fun b => norm_le_zero_iff.1 (by rw [hMz]; exact hvM b)
    simp only [hv0, mul_zero, Finset.sum_const_zero, norm_zero]
    exact hMz

theorem rootMonomialOrthonormal_thm : rootMonomialOrthonormal.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact rootMonomialOrthonormalAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
