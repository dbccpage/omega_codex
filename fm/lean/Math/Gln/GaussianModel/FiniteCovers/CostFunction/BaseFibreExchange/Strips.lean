import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.ShortStrip

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set Real Probes Probes.Layers

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {N : ℕ} {η : ℝ}

theorem exists_pieces (p : 0 < η) (h ξ) : ∃ V : Fin N → Set Z, IsPartition (strip h ξ (N * η)) .univ V ∧
    ∀ j, (V j).indicator (strip h ξ (N * η)) = strip h (ξ + j * η) η := by
  have le {i j : ℕ} (l : i < j) : i * η + η ≤ j * η := by rw [← add_one_mul]; gcongr; exact_mod_cast l
  refine ⟨fun j => Z.pos ⁻¹' Ioo (ξ + j * η) (ξ + j * η + η), ⟨fun _ => isOpen_Ioo.preimage Z.continuous_pos,
    fun i _ j _ ne => disjoint_left.2 fun z a b => ?_, (ae_all_iff.2 fun j : ℕ => ae_pos_ne Z (ξ + j * η)).mono fun z ne e => ?_⟩, fun j => ?_⟩
  · obtain l | l := ne.lt_or_gt <;> linarith [le l, a.1, a.2, b.1, b.2]
  · obtain ⟨a, b⟩ := mem_of_strip e
    have n : 0 ≤ (Z.pos z - ξ) / η := div_nonneg (by linarith) p.le
    refine ⟨⟨⌊(Z.pos z - ξ) / η⌋₊, (Nat.floor_lt n).2 ((div_lt_iff₀ p).2 (by linarith))⟩, by simp, lt_of_le_of_ne ?_ (ne _).symm, ?_⟩
    · linarith [(le_div_iff₀ p).1 (Nat.floor_le n)]
    · linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one ((Z.pos z - ξ) / η))]
  · refine (indicator_indicator ..).trans (congrArg (indicator · _) (inter_eq_left.2 (preimage_mono (Ioo_subset_Ioo ?_ ?_))))
    exacts [le_add_of_nonneg_right (by positivity), by linarith [le j.2]]

theorem exists_steps : ∃ C ≥ (1 : ℝ), ∀ ⦃N w : ℕ⦄ ⦃η ℓ h : ℝ⦄ (ξ), 0 < N → 0 < η → N * η = ℓ → ℓ ≤ 1 / 2 → 0 < h → h ≤ η ^ 2 * w →
    ∃ Good : ℕ → L.Sub Unit → Prop, Good 1 (P.K w (strip h ξ ℓ)) ∧ (∀ m n X Y, Good m X → Good n Y → Good (m + n) (X ⊔ Y)) ∧
      (∀ m X, Good m X → Bdl X ∧ P.K w (strip h ξ ℓ) ≤ X ∧ ht X ≤ exp (ξ + ℓ) * (w * cork X + m * (C * η) * (h * ℓ))) ∧
      ∀ ⦃ι : Type⦄ [Fintype ι] ⦃U : ι → Set Z⦄ ⦃A : ι → L.Sub Unit⦄ ⦃b⦄ ⦃w₁ : ℕ⦄ ⦃R : ℝ⦄, IsPartition 1 .univ U → (∀ i, Value P true (1 / 2) (A i)) →
        0 < w₁ → 1 ≤ R → w₁ * R * h ≤ η ^ 2 * w → NearBoundedHeightSubbundle R (η ^ 5 / w₁) (cellwiseSubspace P b w₁ U A (strip 1 0 ℓ)) → ∃ X, Good 1 X ∧
          w * dist X (cellwiseSubspace P (!b) w (mirror (ξ + ℓ) ⁻¹' U ·) (fun i => turned P b h (ξ + ℓ) (A i)) (strip h ξ ℓ)) ≤ C * η * (h * ℓ) := by
  obtain ⟨B, pB, energy⟩ := exists_energy P
  obtain ⟨C₀, p₀, slopes⟩ := exists_slopes P
  obtain ⟨C₁, p₁, short⟩ := exists_short P
  obtain ⟨C, eC⟩ : ∃ C, C = 3 * (C₁ + B + 2) + C₀ := ⟨_, rfl⟩
  have pC : 1 ≤ C := by linarith
  refine ⟨C, pC, fun N w η ℓ h ξ pN pη eℓ l p big => ?_⟩
  have uη : η ≤ 1 / 2 := (le_mul_of_one_le_left pη.le (Nat.one_le_cast.2 pN)).trans (eℓ ▸ l)
  have pℓ : 0 ≤ ℓ := eℓ ▸ by positivity
  have hw : h ≤ w := big.trans (mul_le_of_le_one_left w.cast_nonneg (pow_le_one₀ pη.le (by linarith)))
  have pw := p.trans_le hw
  have μ : h * η < w := by nlinarith
  have m : mass (strip h ξ ℓ : Z → ℝ) + h * (1 / 2) ≤ w := by rw [mass_strip pℓ]; nlinarith
  have m' t : mass (strip h t η : Z → ℝ) + h * (1 / 2) ≤ w := by rw [mass_strip pη.le]; nlinarith
  have o := open_strip (Z := Z) p.le
  have co t : w * cork (P.K w (strip h t η)) = h * η := by
    rw [(P.fibred (o t η) (by linarith [m' t])).jetCorank_eq_mass_div₂, mass_strip pη.le, mul_div_cancel₀ _ pw.ne']
  have top (j : Fin N) : j * η + η ≤ ℓ := by rw [← add_one_mul, ← eℓ]; gcongr; exact_mod_cast j.2
  obtain ⟨V, pieces, eV⟩ := exists_pieces (Z := Z) (N := N) pη h ξ
  rw [eℓ] at pieces eV
  have sp := (P.fibred (w := w) (o ξ ℓ) (by linarith)).splits pieces
  simp only [eV] at sp
  have gl {Y : Fin N → L.Sub Unit} (k : ∀ j : Fin N, P.K w (strip h (ξ + j * η) η) ≤ Y j) :
      glue .univ (fun j : Fin N => P.K w (strip h (ξ + j * η) η)) Y = Finset.univ.inf Y := by simp only [glue, sup_eq_left.2 (k _)]
  have sum {Y : Fin N → L.Sub Unit} (k : ∀ j : Fin N, P.K w (strip h (ξ + j * η) η) ≤ Y j) : cork (Finset.univ.inf Y) = ∑ j, cork (Y j) := by
    simp only [← gl k, sp.corank_glue₂, sup_eq_left.2 (k _)]
  let Tight (m : ℕ) (t : ℝ) (Y : L.Sub Unit) := Bdl Y ∧ P.K w (strip h t η) ≤ Y ∧ ht Y ≤ exp t * ((w - C₀ * h) * cork Y + m * (C * (h * η ^ 2)))
  have tight {t Y S} (b : Bdl Y) (k : P.K w (strip h t η) ≤ Y) (e : w * exc Y S ≤ (C₁ + B + 2) * (h * η ^ 2))
      (u : ht Y ≤ exp t * (w * cork S + (C₁ + B + 2) * (h * η ^ 2))) : Tight 1 t Y ∧ w * dist Y S ≤ C * (h * η ^ 2) := by
    have s : cork Y ≤ η ^ 2 := (jetCorank_anti k).trans (le_of_mul_le_mul_left (by rw [co]; linarith [mul_le_mul_of_nonneg_left uη p.le]) pw)
    have s := mul_le_mul_of_nonneg_left s (mul_nonneg p₀ p.le)
    have low := le_of_mul_le_mul_left ((slopes p.le ⟨pη.le, uη⟩ μ b k).trans u) (exp_pos t)
    simp only [jetCorank_unit_eq_one_sub_rk] at s low
    refine ⟨⟨b, k, u.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos t).le)⟩, by rw [dist_eq_two_mul_excess, eC]; linarith⟩
    simp only [jetCorank_unit_eq_one_sub_rk, eC, Nat.cast_one]; linarith [mul_le_mul_of_nonneg_left (rk_le_rk_add_excess Y S) pw.le, mul_nonneg pw.le (exc_nonneg Y S)]
  refine ⟨fun m X => ∃ Y : Fin N → L.Sub Unit, Finset.univ.inf Y = X ∧ ∀ j : Fin N, Tight m (ξ + j * η) (Y j), ⟨_, sp.inf_eq, fun j => ?_⟩, ?_, ?_, ?_⟩
  · generalize ξ + j * η = t
    have f := fin_strip P p.le t η
    refine (tight (S := P.K w (strip h t η)) (P.isBundle_K w f) le_rfl (by rw [excess_self₃, mul_zero]; positivity) ?_).1
    have k := ht_sup_K (w := w) f (by linarith [m' t]) Bdl.bot
    have c := comass_strip_le (Z := Z) (ξ := t) p.le pη.le
    have e : P.E (strip h t η) / w ≤ h * (B * exp t) * η ^ 2 := (div_le_iff₀ pw).2 (by
      linarith [energy h p.le t η ⟨pη.le, uη⟩, mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ h * (B * exp t))])
    rw [bot_sup_eq, jetCorank_unit_eq_one_sub_rk, ht_bot, rk_bot] at k; rw [exp_add] at c; rw [co]
    linarith [mul_le_mul_of_nonneg_left (exp_le_two_mul pη.le uη) (by positivity : 0 ≤ exp t * (h * η)), (by positivity : 0 ≤ exp t * (C₁ * (h * η ^ 2)))]
  · rintro m n _ _ ⟨X, rfl, x⟩ ⟨Y, rfl, y⟩
    have k j := (x j).2.1.trans (le_sup_left (b := Y j))
    refine ⟨fun j => X j ⊔ Y j, by rw [← gl k, ← gl (x · |>.2.1), ← gl (y · |>.2.1), sp.glue_sup], fun j => ⟨Bdl.sup (x j).1 (y j).1, k j, ?_⟩⟩
    push_cast
    linarith [(x j).2.2, (y j).2.2, ht_sup_add_inf (x j).1 (y j).1, slopes p.le ⟨pη.le, uη⟩ μ (Bdl.inf (x j).1 (y j).1) (le_inf (x j).2.1 (y j).2.1),
      congr(exp (ξ + j * η) * (w - C₀ * h) * $(corank_inf_add_sup (X j) (Y j)))]
  · rintro m _ ⟨X, rfl, x⟩
    refine ⟨Bdl.finsetInf fun j _ => (x j).1, gl (x · |>.2.1) ▸ sp.le_glue _, (ht_finsetInf_le fun j _ => (x j).1).trans ?_⟩
    calc
      _ ≤ ∑ j, exp (ξ + ℓ) * (w * cork (X j) + m * (C * (h * η ^ 2))) := Finset.sum_le_sum fun j _ => (x j).2.2.trans <| by
        have := jetCorank_nonneg (X j)
        trans exp (ξ + j * η) * (w * cork (X j) + m * (C * (h * η ^ 2))) <;> gcongr
        exacts [sub_le_self _ (by positivity), by linarith [top j]]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum (x · |>.2.1), ← eℓ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · intro ι _ U A b w₁ R c val n₁ lR big near
    let S ψ := cellwiseSubspace P (!b) w (mirror (ξ + ℓ) ⁻¹' U ·) (fun i => turned P b h (ξ + ℓ) (A i)) ψ
    have ex (j : Fin N) : ∃ Y, Tight 1 (ξ + j * η) Y ∧ w * dist Y (S (strip h (ξ + j * η) η)) ≤ C * (h * η ^ 2) := by
      obtain ⟨Y, y⟩ := short (a := j * η - ℓ) c val n₁ l pη (by linarith [(by positivity : 0 ≤ j * η)]) (by linarith [top j]) p lR big near (ξ + ℓ) _ rfl
      rw [show ξ + ℓ + (j * η - ℓ) = ξ + j * η by ring] at y
      exact ⟨Y, tight y.1 y.2.1 (y.2.2.1.trans (by gcongr; linarith)) (y.2.2.2.trans (by gcongr _ * (_ + ?_ * _); linarith))⟩
    choose Y y d using ex
    have c' := part_preimage c (continuous_mirror (ξ + ℓ)) (preserving_mirror _)
    have val i : Value P (!b) (h * (1 / 2)) (turned P b h (ξ + ℓ) (A i)) := ((val i).turned p b).moved _
    have eq : S (strip h ξ ℓ) = Finset.univ.inf fun j : Fin N => S (strip h (ξ + j * η) η) := by
      refine eq_of_le_of_rk_le (Finset.le_inf fun j _ => le_sup_left.trans_eq
        (cellwiseSubspace_sup c' (o ξ ℓ) (by linarith) (o _ _) (eV j ▸ indicator_le_self' fun z _ => (o ξ ℓ).nonneg z))) (sub_right_inj.1 (?_ : cork _ = cork _)).le
      rw [sum fun j => le_cellwiseSubspace c' (o _ _) (by linarith [m' (ξ + j * η)]), ← mul_right_inj' pw.ne', mul_corank_tiled_eq_deficit c' (o ξ ℓ) (by linarith) val m, Finset.mul_sum,
        Finset.sum_congr rfl fun (j : Fin N) _ => mul_corank_tiled_eq_deficit c' (o (ξ + j * η) η) (by linarith [m' (ξ + j * η)]) val (m' _)]
      unfold deficit; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← (pieces.mono fun z e => (indicator_apply_ne_zero.1 e).2).sum_mass (open_cell (o ξ ℓ) (c'.isOpen i)).profile.integrable]
      simp only [← eV, indicator_indicator, inter_comm]
    refine ⟨_, ⟨Y, rfl, y⟩, ?_⟩
    calc
      _ ≤ w * ∑ j : Fin N, dist (Y j) (S (strip h (ξ + j * η) η)) := by
        change _ * dist _ (S _) ≤ _
        rw [eq]; gcongr; simp only [dist_eq_excess_add_excess, Finset.sum_add_distrib]
        exact add_le_add (excess_finsetInf_le_sum₆ ..) (excess_finsetInf_le_sum₆ ..)
      _ ≤ ∑ _ : Fin N, C * (h * η ^ 2) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => d j
      _ = _ := by simp only [← eℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FiniteCoverTheory.Cost.Exchange
