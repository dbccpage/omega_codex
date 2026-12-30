import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.UltraproductIsomorphisms

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Wa

open Classical in
theorem nonempty_limitLatticeOverField (h : Head) (X : LimitLatticeCrossStatement) {A : Arith} (dg : Degree A) (T : Tower) : Nonempty (LatW dg T) := by
  obtain ⟨-, -, K, h⟩ := h
  obtain ⟨Ta, ⟨C, H, F⟩, -⟩ := h A dg
  have hC : 0 ≤ C := zero_le_one.trans H.one_le
  have hm : ∀ j, (0 : ℝ) < card (T.G j × B (T.L j)) := fun j => by
    have : 0 < card (T.G j × B (T.L j)) := by rw [card_prod]; exact Nat.mul_pos card_pos card_B_pos
    exact_mod_cast this
  choose Tj rk e hv hr hd using fun j => (F (T.L j)).lat (T.G j) _ (inv_pos.2 (hm j))
  have hle : ∀ j x y, e j x ≤ e j y → x ≤ y := fun j x y l => inf_eq_left.1
    (ValLat.eq_of_le_of_val_le inf_le_left (by rw [hv, hv, InfHomClass.map_inf, inf_eq_left.2 l]))
  have hinj : ∀ j x y, e j x = e j y → x = y := fun j x y l => le_antisymm (hle j x y l.le) (hle j y x l.ge)
  have hst : ∀ j x, Stable (e j x) := fun j x => (hr j).le ⟨x, rfl⟩
  obtain ⟨N, rkN, ⟨U⟩⟩ := RkLat.exists_ultra T.U Tj 1 fun j => by
    rw [AbcFoundations.mass, hv]
    exact (inv_mul_le_one₀ (hm j)).2 (subobject_length_le_card₂ _)
  choose io hio using fun j (S : A.M.Sub Unit) =>
    (show ext (T.L j) (ioG (T.π j) S) ∈ Set.range (e j) from (hr j).ge ((F (T.L j)).ext_stable _ _))
  choose f hf using fun j (θ : Matrix (T.G j) (T.G j) (T.L j)) (x : Tj j) =>
    (show (e j x).map (ratM θ) ∈ Set.range (e j) from (hr j).ge (((F (T.L j)).stable_map θ _ ⊥).1 (hst j x)))
  have fm : ∀ j θ, Monotone (f j θ) := fun j θ x y l => hle j _ _ (by
    rw [hf, hf]; exact PP.Sub.map_mono _ (OrderHomClass.mono (e j) l))
  have ff : ∀ j θ θ', θ * θ' = 1 → ∀ x, f j θ (f j θ' x) = x := fun j θ θ' l x => hinj j _ _ (by
    rw [hf, hf, PP.Sub.map_map, ← (K _).rat_mul, l, (K _).rat_one, PP.Sub.map_one])
  have fv : ∀ j θ x, val (f j θ x) ≤ val x := fun j θ x => by
    rw [hv, hv, hf]; exact mul_le_mul_of_nonneg_left (length_map_le₆ _ _) (inv_pos.2 (hm j)).le
  have hop : ∀ θ : T.Mat, ∃ o : N ≃o N, (∀ x, val (o x) = val x) ∧
      (Tower.Inv θ → ∀ x, o (U.cls x) = U.cls fun j => f j (θ j) (x j)) := fun θ => by
    by_cases hθ : Tower.Inv θ
    · obtain ⟨o, h1, h2⟩ := exists_iso U (fun j => f j (θ j)) (fun j => f j (Ring.inverse (θ j))) (fun j => fm j _)
        (fun j => fm j _) (Eventually.mono hθ fun j u x => by
          have a := ff j _ _ (Ring.inverse_mul_cancel _ u) x
          exact ⟨ff j _ _ (Ring.mul_inverse_cancel _ u) x, a,
            le_antisymm (fv j _ x) ((congrArg val a).ge.trans (fv j _ _))⟩)
      exact ⟨o, h1, fun _ => h2⟩
    · exact ⟨OrderIso.refl _, fun _ => rfl, fun a => absurd a hθ⟩
  choose op hop1 hop2 using hop
  obtain ⟨c, hc⟩ := T.small
  have hb : ∀ᶠ j in (T.U : Filter ℕ), Bud (T.L j) (T.G j) c (T.H j) := hc.mono fun j a => ⟨T.H_ge j, a.1, a.2⟩
  have iot : ∀ j, ioG (T.π j) (⊤ : A.M.Sub Unit) = ⊤ := fun j => by
    obtain ⟨g, hg⟩ := (X dg (T.π j)).hom
    rw [← hg, TopHomClass.map_top]
  refine ⟨{
    Tj := Tj, e := e, val_e := hv, range_e := hr, dense := hd, N := N, U := U
    io := fun j => ⟨io j, fun S S' l => hle j _ _ ?_⟩
    embed_inclusion := hio
    io_val := fun j S => ?_
    io_top := fun j => hinj j _ _ ?_
    op := op, op_val := hop1
    op_cls := fun θ hθ x y l => (hop2 θ hθ x).trans
      (U.cls_congr (l.mono fun j l => hinj j _ _ ((hf j _ _).trans l.symm)))
    K := ⟨{z | ∃ (x : ∀ j, Tj j) (C : ℝ), U.cls x = z ∧ ∀ᶠ j in (T.U : Filter ℕ), A.Word (e j (x j)) ∧
      HeightForForm dg (e j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ C * (T.H j * card (T.G j × B (T.L j)))}, ?_, ?_⟩
    mem_K := fun _ => Iff.rfl
    io_mem := fun S hS => ⟨_, 1 + C * (2 * c), rfl, ?_⟩
    op_mem := ?_ }⟩
  · obtain ⟨g, hg⟩ := (X dg (T.π j)).hom
    rw [hio, hio, ← hg, ← hg]
    exact PP.Sub.pi_mono fun _ => OrderHomClass.mono g l
  · change val (io j S) = lg S
    rw [hv, hio, ext, length_pi₂, (X dg (T.π j)).lg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (hm j).ne', card_prod]
    push_cast; ring
  · change e j (io j ⊤) = _
    rw [hio, iot, ext, PP.Sub.pi_top, TopHomClass.map_top]
  · rintro _ ⟨x, a, rfl, hx⟩ _ ⟨y, a', rfl, hy⟩
    refine ⟨x ⊔ y, a + a' + 3 * C * c, SupHomClass.map_sup _ _ _, ?_⟩
    filter_upwards [hb, hx, hy] with j b hx hy
    rw [Pi.sup_apply, SupHomClass.map_sup]
    exact ⟨Arith.word_sup hx.1 hy.1, (b.sup_inf H (F _) (K _) hx.1 hy.1 hx.2 hy.2).1⟩
  · rintro _ ⟨x, a, rfl, hx⟩ _ ⟨y, a', rfl, hy⟩
    refine ⟨x ⊓ y, a + a' + 3 * C * c, InfHomClass.map_inf _ _ _, ?_⟩
    filter_upwards [hb, hx, hy] with j b hx hy
    rw [Pi.inf_apply, InfHomClass.map_inf]
    exact ⟨Arith.word_inf hx.1 hy.1, (b.sup_inf H (F _) (K _) hx.1 hy.1 hx.2 hy.2).2⟩
  · filter_upwards [hb, hS] with j b hS
    have w := (X dg (T.π j)).word _ (Arith.word_step hS)
    change A.Word (e j (io j (S j))) ∧ HeightForForm dg (e j (io j (S j))) _ ≤ _
    rw [hio]
    exact ⟨Arith.word_pi fun _ => w, b.upper hC (F _) _ w ((X dg (T.π j)).deg _ hS)⟩
  · rintro θ q₁ q₂ hθ h₂ ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ l _ ⟨x, a, rfl, hx⟩
    refine ⟨_, a + 2 + 2 * c + |c₁| + |c₂| + 70 * C * c, (hop2 θ hθ x).symm, ?_⟩
    filter_upwards [hb, h₂, i₁, i₂, l, hx] with j b h₂ i₁ i₂ l hx
    rw [hf]
    exact ⟨Arith.word_map _ hx.1, b.op Ta H (F _) (K _)
      (iot j ▸ (X dg (T.π j)).deg _ A.top_mem_steps) h₂ l i₁ i₂ hx.1 hx.2⟩

end HeightLimitLattices
