import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.OperatorsAtPlaces

open Filter Topology Matrix Fintype
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Tower Tower.Sight Wb

variable {A : Arith} {dg : Degree A} {T : Tower}

theorem Wb.card_pos (T : Tower) (j) : (0 : ℝ) < card (T.G j) ∧ (0 : ℝ) < card (B (T.L j)) := by
  have : Nonempty (B (T.L j)) := (NumberField.integralBasis (T.L j)).index_nonempty
  exact ⟨by exact_mod_cast Fintype.card_pos, by exact_mod_cast Fintype.card_pos⟩

theorem Wb.stable (W : LatW dg T) (j) (x : W.Tj j) : Stable (W.e j x) := (W.range_e j).le ⟨x, rfl⟩

theorem Wb.mass_N (W : LatW dg T) : mass W.N = 1 := by
  refine tendsto_nhds_unique W.U.tendsto_mass (tendsto_const_nhds.congr fun j => ?_)
  rw [AbcFoundations.mass, ← W.io_top, W.io_val]
  exact A.mass.symm

theorem nonempty_limitLatticeAtPlaces (h : Head) (X : LimitLatticeCrossStatement) (W : LatW dg T) (S : T.Sight) : Nonempty (LatV W S) := by
  obtain ⟨-, ⟨C₀, HL, FL⟩, hs⟩ := h.2.2.2 A dg
  obtain ⟨hΛ, LL⟩ := hs S.s
  obtain ⟨Λ⟩ := hΛ S.amb
  have m1 : mass Λ.W = 1 := tendsto_nhds_unique (LL.mass Λ) (tendsto_const_nhds.congr fun j => by
    rw [eq_div_iff (S.s.w_pos j).ne', one_mul]
    exact S.w_eq j)
  let U' : RkLat.IsUltra S.s.U W.Tj W.N :=
    ⟨W.U.cls, W.U.surj, by rw [S.U_eq]; exact W.U.val_cls, by rw [S.U_eq]; exact W.U.bdd⟩
  let D : ∀ j, Sublattice (W.Tj j) := fun j => ⟨{x | A.Word (W.e j x)},
    fun a ha b hb => by
      change A.Word (W.e j (a ⊔ b))
      rw [SupHomClass.map_sup]; exact Arith.word_sup ha hb,
    fun a ha b hb => by
      change A.Word (W.e j (a ⊓ b))
      rw [InfHomClass.map_inf]; exact Arith.word_inf ha hb⟩
  obtain ⟨red, rv, rc, rl⟩ := LL.red Λ (fun j => redL (S.σ j) ⊤) W.Tj W.N U' (fun j => (W.e j).toLatticeHom) D
    (fun j => C₀ * mu (card (T.G j × B (T.L j)))) (adm_redL S (.of_forall fun _ => Arith.word_top))
    (Scale.HasNegligibleMargin.mu S.adm C₀) (.of_forall fun j => ⟨W.dense j, fun x hx => ⟨hx, by
      have e := (FL (T.L j)).even _ (S.σ j) (W.e j x) _ (S.places j) (S.s.r_pos j).le hx (stable W j x)
      have e' : S.s.r j * S.s.w j * val x = S.s.r j * (2 * card (S.P j) / card (B (T.L j))) * lg (W.e j x) := by
        obtain ⟨a, b⟩ := Wb.card_pos T j
        rw [W.val_e, S.w_eq]
        simp only [card_prod, card_bool]
        push_cast
        field_simp
      rw [e']
      exact e⟩⟩)
  have rc' : ∀ x : ∀ j, W.Tj j, (∀ᶠ j in (T.U : Filter ℕ), A.Word (W.e j (x j))) →
      red (W.U.cls x) = Λ.cls fun j => redL (S.σ j) (W.e j (x j)) := fun x hx => rc x ((ev_iff S).2 hx)
  choose act av ae using exists_act LL Λ
  refine ⟨⟨Λ, m1, red, rv, RkLat.eq_top_of_val (by rw [rv, m1]; exact (mass_N W).ge),
    fun x hx => ⟨adm_redL S hx, rc' x hx⟩, fun hH x kx y ky => ?_, act, av, fun t ht => ⟨tame_real ht, ae t ht⟩,
    fun t t' t'' ht ht' e y => ?_, fun t θ ht hθ ho z => ?_⟩⟩
  · obtain ⟨x, c, rfl, hx⟩ := (W.mem_K x).1 kx
    obtain ⟨y, c', rfl, hy⟩ := (W.mem_K y).1 ky
    obtain ⟨c₁, hc⟩ := T.small
    refine (rl x y ((ev_iff S).2 ((hx.and hy).mono fun _ e => ⟨e.1.1, e.2.1⟩)) fun ε hε => ?_).2
    filter_upwards [(hH.mul₀ (c + c' + 4 * C₀ * c₁)).eventually_le hε, (ev_iff S).2 hx, (ev_iff S).2 hy,
      (ev_iff S).2 hc] with j e a b d
    have l₁ := (FL (T.L j)).lower _ (W.e j (x j ⊔ y j)) _ d.1 ((D j).sup_mem a.1 b.1)
    have l₂ := (FL (T.L j)).lower _ (W.e j (x j ⊓ y j)) _ d.1 ((D j).inf_mem a.1 b.1)
    have l₃ : er (c₁ * T.H j) (card (T.G j × B (T.L j))) ≤ 2 * c₁ * (T.H j * card (T.G j × B (T.L j))) := by
      have := mul_le_mul_of_nonneg_left d.2 (Nat.cast_nonneg (α := ℝ) (card (T.G j × B (T.L j))))
      simp only [er, mu]
      linarith
    have l₄ := mul_le_mul_of_nonneg_left l₃ (zero_le_one.trans HL.one_le)
    change HeightForForm dg (W.e j (x j)) (EmbeddingNormSqForm _ _) + HeightForForm dg (W.e j (y j)) (EmbeddingNormSqForm _ _) - HeightForForm dg (W.e j (x j ⊔ y j)) (EmbeddingNormSqForm _ _) -
      HeightForForm dg (W.e j (x j ⊓ y j)) (EmbeddingNormSqForm _ _) ≤ _
    linarith [a.2, b.2]
  · rw [ae _ (tame_mul ht ht' e), ae _ ht, ae _ ht', map_mul_real LL Λ ht ht' e]
  · obtain ⟨x, rfl, hx⟩ := rep_word W z
    choose y hy using fun j => (W.range_e j).ge
      (((FL (T.L j)).stable_map (θ j) (W.e j (x j)) ⊤).1 (stable W j (x j)))
    have wy : ∀ j, A.Word (W.e j (y j)) := fun j => hy j ▸ Arith.word_map _ (hx j)
    refine ValLat.eq_of_le_of_val_le ?_ (by rw [av, rv, rv, W.op_val])
    rw [W.op_cls θ hθ x y (.of_forall hy), rc' x (.of_forall hx), rc' y (.of_forall wy), ae t ht]
    exact off_le X (fun j => FL _) LL Λ ht ho hx wy (fun j => stable W j _) fun j => (hy j).ge

end HeightLimitLattices
