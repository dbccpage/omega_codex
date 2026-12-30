import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.HeckeMinorBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section count
variable {k : Type} [Field k] [NumberField k] {N : ℕ} {w : RamanujanSelberg.Pl k}

theorem q_pos' : (0 : ℝ) < ((LocalCorrespondence.lf w).q : ℝ) := by
  have : 1 ≤ (LocalCorrespondence.lf w).q := Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast this

theorem res_reps : ∃ R : Finset (w.adicCompletion k), (R.card : ℝ) = ((LocalCorrespondence.lf w).q : ℝ) ∧
    ∀ y : w.adicCompletion k, ‖y‖ ≤ 1 → ∃ r ∈ R, ‖y - r‖ ≤ ((LocalCorrespondence.lf w).q : ℝ)⁻¹ := by
  obtain ⟨R, hc, -, -, h3⟩ := SymplecticTransfer.exists_reps (F := k) w
  refine ⟨R, hc, fun y hy => ?_⟩
  obtain ⟨r, hr, h⟩ := h3 y hy
  exact ⟨r, hr, (SymplecticTransfer.norm_lt_one_iff _).1 h⟩

theorem digits {R : Finset (w.adicCompletion k)}
    (hR : ∀ y : w.adicCompletion k, ‖y‖ ≤ 1 → ∃ r ∈ R, ‖y - r‖ ≤ ((LocalCorrespondence.lf w).q : ℝ)⁻¹)
    {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) :
    ∀ (M : ℕ) (y : w.adicCompletion k), ‖y‖ ≤ 1 → ∃ d : Fin M → R,
      ‖y - ∑ i, ((d i : w.adicCompletion k)) * (ϖ : w.adicCompletion k) ^ (i : ℕ)‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ))
  | 0, y, hy => ⟨Fin.elim0, by simpa using hy⟩
  | M + 1, y, hy => by
    obtain ⟨d, hd⟩ := digits hR hϖ M y hy
    set S := ∑ i, ((d i : w.adicCompletion k)) * (ϖ : w.adicCompletion k) ^ (i : ℕ)
    have hq := q_pos' (w := w)
    have hn : ‖(ϖ : w.adicCompletion k)‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-1 : ℤ) := norm_unif' (x := LocalCorrespondence.lf w) ϖ hϖ
    have hϖ0 : (ϖ : w.adicCompletion k) ≠ 0 := ϖ.ne_zero
    have hpow : ‖(ϖ : w.adicCompletion k) ^ M‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) := by
      rw [norm_pow, hn, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
    set e' := (y - S) / (ϖ : w.adicCompletion k) ^ M
    have he' : ‖e'‖ ≤ 1 := by
      rw [norm_div, hpow, div_le_one (by positivity)]; exact hd
    obtain ⟨r, hr, hr2⟩ := hR e' he'
    refine ⟨Fin.snoc d ⟨r, hr⟩, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
    have e1 : y - (S + r * (ϖ : w.adicCompletion k) ^ M) = (ϖ : w.adicCompletion k) ^ M * (e' - r) := by
      simp only [e']; field_simp; ring
    rw [e1, norm_mul, hpow]
    calc ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) * ‖e' - r‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) * ((LocalCorrespondence.lf w).q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
          rw [← _root_.zpow_neg_one, ← zpow_add₀ hq.ne']; congr 1; push_cast; ring

theorem card_reps_le {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {g : GL (Fin N) (w.adicCompletion k)}
    {μ : Fin N → ℤ} (hg : dpow w ϖ μ g) (hμ : ∀ i, 0 ≤ μ i) {J : Finset (GL (Fin N) (w.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) g J) : (J.card : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (N * N * (∑ i, μ i).toNat) := by
  obtain ⟨R, hRc, hR⟩ := res_reps (w := w)
  have hq := q_pos' (w := w)
  have hq1 : (1 : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) := by
    have : 1 ≤ (LocalCorrespondence.lf w).q := Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
  set M := (∑ i, μ i).toNat with hMdef
  have hsum0 : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ => hμ i
  have hM : ∀ a, μ a ≤ (M : ℤ) := fun a => by
    have : μ a ≤ ∑ i, μ i := Finset.single_le_sum (fun i _ => hμ i) (Finset.mem_univ a)
    rw [hMdef, Int.toNat_of_nonneg hsum0]; exact this
  have hU : ∀ j ∈ J, ∃ u ∈ RamanujanSelberg.KO w N, ∃ v ∈ RamanujanSelberg.KO w N, j = u * g * v := hJ.1
  let U : GL (Fin N) (w.adicCompletion k) → GL (Fin N) (w.adicCompletion k) :=
    fun j => if h : j ∈ J then (hU j h).choose else 1
  have hUK : ∀ j ∈ J, U j ∈ RamanujanSelberg.KO w N ∧ ∃ v ∈ RamanujanSelberg.KO w N, j = U j * g * v := by
    intro j hj; simp only [U, dif_pos hj]; exact (hU j hj).choose_spec
  have hdig : ∀ (u : GL (Fin N) (w.adicCompletion k)) (a b : Fin N), ∃ d : Fin M → R, u ∈ RamanujanSelberg.KO w N →
      ‖u.val a b - ∑ i, ((d i : w.adicCompletion k)) * (ϖ : w.adicCompletion k) ^ (i : ℕ)‖ ≤
        ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) := by
    intro u a b
    by_cases hu : u ∈ RamanujanSelberg.KO w N
    · obtain ⟨d, hd⟩ := digits hR hϖ M (u.val a b) (norm_entry_le_one_of_mem_integralGL₄ hu a b)
      exact ⟨d, fun _ => hd⟩
    · obtain ⟨d, -⟩ := digits hR hϖ M 0 (by simp)
      exact ⟨d, fun h => absurd h hu⟩
  choose Dg hDg using hdig
  let Φ : GL (Fin N) (w.adicCompletion k) → (Fin N → Fin N → Fin M → R) := fun j a b => Dg (U j) a b
  have hgd : g.val = diagonal fun i => ((ϖ ^ μ i : (w.adicCompletion k)ˣ) : w.adicCompletion k) := hg
  have hgdiag : g.val.IsDiag := by rw [hgd]; exact Matrix.isDiag_diagonal _
  have hinj : Set.InjOn Φ J := by
    intro j hj j' hj' he
    obtain ⟨hu, v, hv, ej⟩ := hUK j hj
    obtain ⟨hu', v', hv', ej'⟩ := hUK j' hj'
    have hclose : ∀ a b, ‖(U j').val a b - (U j).val a b‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) := by
      intro a b
      have h1 := hDg (U j) a b hu
      have h2 := hDg (U j') a b hu'
      have e : Dg (U j) a b = Dg (U j') a b := congrFun (congrFun he a) b
      rw [e] at h1
      have e2 : (U j').val a b - (U j).val a b =
          ((U j').val a b - ∑ i, ((Dg (U j') a b i : w.adicCompletion k)) * (ϖ : w.adicCompletion k) ^ (i : ℕ)) -
          ((U j).val a b - ∑ i, ((Dg (U j') a b i : w.adicCompletion k)) * (ϖ : w.adicCompletion k) ^ (i : ℕ)) := by ring
      rw [e2]
      have key : ∀ X Y : w.adicCompletion k, ‖X - Y‖ ≤ max ‖X‖ ‖Y‖ := fun X Y => by
        rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max X (-Y)).trans_eq (by rw [norm_neg])
      exact (key _ _).trans (max_le h2 h1)
    set E : Matrix (Fin N) (Fin N) (w.adicCompletion k) := ((U j)⁻¹).val * ((U j').val - (U j).val)
    have hE : ∀ a b, ‖E a b‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) := by
      intro a b
      simp only [E, Matrix.mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => ?_
      rw [norm_mul]
      have h1 := norm_entry_le_one_of_mem_integralGL₄ (inv_mem hu) a c
      have h2 : ‖((U j').val - (U j).val) c b‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) := by
        rw [Matrix.sub_apply]; exact hclose c b
      calc ‖((U j)⁻¹).val a c‖ * ‖((U j').val - (U j).val) c b‖ ≤ 1 * ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    set κ := g⁻¹ * (U j)⁻¹ * U j' * g
    have hκ1 : κ.val - 1 = (g⁻¹).val * E * g.val := by
      have e1 : ((U j)⁻¹).val * (U j').val = E + 1 := by
        simp only [E, Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, sub_add_cancel]
      have e0 : κ.val = (g⁻¹).val * (((U j)⁻¹).val * (U j').val) * g.val := by
        simp only [κ, Units.val_mul, Matrix.mul_assoc]
      rw [e0, e1, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, ← Units.val_mul g⁻¹ g, inv_mul_cancel, Units.val_one,
        add_sub_cancel_right]
    have hκe : ∀ a b, ‖(κ.val - 1) a b‖ ≤ 1 := by
      intro a b
      rw [hκ1, conj_entry (x := LocalCorrespondence.lf w) hgdiag E a b, norm_mul, norm_mul, hgd, diagonal_apply_eq, diagonal_apply_eq,
        norm_inv, norm_zpow_unif hϖ, norm_zpow_unif hϖ]
      have h1 := hE a b
      have h2 : ((LocalCorrespondence.lf w).q : ℝ) ^ (-μ b) ≤ 1 := zpow_le_one_of_nonpos₀ hq1 (by linarith [hμ b])
      calc (((LocalCorrespondence.lf w).q : ℝ) ^ (-μ a))⁻¹ * ‖E a b‖ * ((LocalCorrespondence.lf w).q : ℝ) ^ (-μ b)
          ≤ (((LocalCorrespondence.lf w).q : ℝ) ^ (-μ a))⁻¹ * ((LocalCorrespondence.lf w).q : ℝ) ^ (-(M : ℤ)) * 1 := by
            gcongr
        _ = ((LocalCorrespondence.lf w).q : ℝ) ^ (μ a - M) := by
            rw [mul_one, ← _root_.zpow_neg, neg_neg, ← zpow_add₀ hq.ne', sub_eq_add_neg]
        _ ≤ 1 := zpow_le_one_of_nonpos₀ hq1 (by linarith [hM a])
    have hdet : ‖κ.val.det‖ = 1 := by
      have d1 := (congruent_zero_of_mem_integralGL (x := LocalCorrespondence.lf w) (inv_mem hu)).2.1
      have d2 := (congruent_zero_of_mem_integralGL (x := LocalCorrespondence.lf w) hu').2.1
      have d3 : ‖(g⁻¹).val.det‖ * ‖g.val.det‖ = 1 := by
        rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, norm_one]
      simp only [κ, Units.val_mul, Matrix.det_mul, norm_mul]
      rw [d1, d2]; linarith [d3]
    have hκK : κ ∈ RamanujanSelberg.KO w N := by
      have hc : IsPrincipalCongruent (x := LocalCorrespondence.lf w) κ.val 0 :=
        ⟨norm_entry_le_of_sub (x := LocalCorrespondence.lf w) le_rfl hκe, hdet, fun a b => by
          simp only [Nat.cast_zero, neg_zero, zpow_zero]; exact hκe a b⟩
      obtain ⟨g', hg', e'⟩ := exists_mem_KO_val_eq_of_CongO_zero hc
      have : g' = κ := Units.ext e'
      rw [← this]; exact hg'
    obtain ⟨j₀, -, huniq⟩ := hJ.2 (U j') hu' v' hv'
    have a1 : j = j₀ := huniq j ⟨hj, by
      have : j⁻¹ * (U j' * g * v') = v⁻¹ * κ * v' := by rw [ej]; simp only [κ]; group
      rw [this]; exact mul_mem (mul_mem (inv_mem hv) hκK) hv'⟩
    have a2 : j' = j₀ := huniq j' ⟨hj', by rw [← ej', inv_mul_cancel]; exact one_mem _⟩
    rw [a1, a2]
  have hcard := Finset.card_le_card_of_injOn Φ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe] at hcard
  simp only [Fintype.card_fin] at hcard
  calc (J.card : ℝ) ≤ (((R.card ^ M) ^ N) ^ N : ℕ) := by exact_mod_cast hcard
    _ = ((LocalCorrespondence.lf w).q : ℝ) ^ (N * N * M) := by push_cast; rw [hRc]; ring
end count
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
