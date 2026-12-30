import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.LimitLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.Sequences
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.Morphisms
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.PositiveForms

open Filter Topology Matrix Fintype
noncomputable section
namespace HeightLimitLattices.Wb
open AbcFoundations FiniteLengthSystem Tower Tower.Sight

theorem ev_choice {l : Filter ℕ} {β : ℕ → Type} [∀ j, Nonempty (β j)] {r : ∀ j, β j → Prop}
    (h : ∀ᶠ j in l, ∃ y, r j y) : ∃ f : ∀ j, β j, ∀ᶠ j in l, r j (f j) :=
  ⟨fun j => Classical.epsilon (r j), h.mono fun _ => Classical.epsilon_spec⟩

variable {A : Arith} {dg : Degree A} {T : Tower} {S : T.Sight}

theorem ev_iff (S : T.Sight) {p : ℕ → Prop} :
    (∀ᶠ j in (S.s.U : Filter ℕ), p j) ↔ ∀ᶠ j in (T.U : Filter ℕ), p j := by rw [S.U_eq]

theorem rep_word (W : LatW dg T) (z : W.N) : ∃ x, W.U.cls x = z ∧ ∀ j, A.Word (W.e j (x j)) := by
  obtain ⟨y, rfl⟩ := W.U.surj z
  choose x hx hd using fun j => ((W.dense j).ge (Set.mem_univ (y j))) (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨x, (ValLat.eq_of_d1 (tendsto_nhds_unique (W.U.tendsto_d1 y x) ?_)).symm, hx⟩
  exact squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun j => (hd j).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left T.le)

theorem bd_real {G P : Type} [Fintype G] [Fintype P] {t : P → Matrix G G ℂ} {h : ℝ} (ht : ∀ p, CBdOn h (t p) 0) :
    Bd h (realMatrixOfComplexFamily t) := (chartLaws ℚ).real_bd t h fun p v => ht p v (zero_mulVec v)

theorem close_of_eq {s : Scale} {k k' : s.Amb} {t t' : Scale.AmbientOperator k' k} (h : ∀ᶠ j in (s.U : Filter ℕ), t j = t' j) :
    Scale.Close t t' := ⟨0, le_rfl, h.mono fun j e v => by
  rw [e, sub_self, zero_mulVec, map_zero]
  exact mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)⟩

theorem tame_real {t : S.Mat} (h : Tame t) : Scale.Tame (k := S.amb) (k' := S.amb) fun j => realMatrixOfComplexFamily (t j) :=
  let ⟨C, hC, h⟩ := h
  ⟨C, hC, (ev_iff S).2 (h.mono fun _ e => bd_real fun p => (e p).1)⟩

theorem complex_matrix_bound_mul {G : Type} [Fintype G] {t t' : Matrix G G ℂ} {h h' : ℝ} (a : CBdOn h t 0) (b : CBdOn h' t' 0) :
    CBdOn (h + h') (t * t') 0 := fun v hv => by
  rw [← mulVec_mulVec, mul_add, Real.exp_add, mul_assoc]
  exact (a _ (zero_mulVec _)).trans (mul_le_mul_of_nonneg_left (b v hv) (Real.exp_pos _).le)

theorem tame_mul {t t' t'' : S.Mat} (h : Tame t) (h' : Tame t')
    (e : ∀ᶠ j in (T.U : Filter ℕ), ∀ p, t'' j p = t j p * t' j p) : Tame t'' := by
  classical
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', add_nonneg hC hC', ?_⟩
  filter_upwards [h, h', e] with j a b c p
  obtain ⟨a, u, hu, a'⟩ := a p
  obtain ⟨b, u', hu', b'⟩ := b p
  rw [c, add_mul]
  refine ⟨complex_matrix_bound_mul a b, u' * u, ?_, add_comm (C' * _) _ ▸ complex_matrix_bound_mul b' a'⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc u, hu, Matrix.one_mul, hu']

theorem one_congr {ι : Type} (a b : DecidableEq ι) :
    (letI := a; (1 : Matrix ι ι ℝ)) = (letI := b; (1 : Matrix ι ι ℝ)) := by rw [Subsingleton.elim a b]

theorem exists_act (LL : LimLaws dg S.s) (Λ : Lim dg S.amb) (t : S.Mat) : ∃ e : Λ.W ≃o Λ.W,
    (∀ x, val (e x) = val x) ∧ (Tame t → ∀ x, e x = Λ.map Λ (fun j => realMatrixOfComplexFamily (t j)) x) := by
  classical
  by_cases h : Tame t
  swap
  · exact ⟨.refl _, fun _ => rfl, fun h' => absurd h' h⟩
  have ht := tame_real h
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨u, hu⟩ := ev_choice (β := fun j => S.P j → Matrix (T.G j) (T.G j) ℂ)
    (r := fun j u => ∀ p, u p * t j p = 1 ∧ CBdOn (C * S.s.et j) (u p) 0)
    (h.mono fun j e => Classical.skolem.1 fun p => (e p).2)
  have K := chartLaws ℚ
  obtain ⟨e, h1, -, h3⟩ := LL.iso Λ Λ (fun j => realMatrixOfComplexFamily (t j)) (fun j => realMatrixOfComplexFamily (u j)) ht
    ⟨C, hC, (ev_iff S).2 (hu.mono fun _ e => bd_real fun p => (e p).2)⟩
    (close_of_eq ((ev_iff S).2 (hu.mono fun j e => by
      have := K.real_mul (u j) (t j)
      simp only [(e _).1] at this
      rw [K.real_one] at this
      exact this.symm.trans (one_congr _ _))))
    (close_of_eq ((ev_iff S).2 (hu.mono fun j e => by
      have := K.real_mul (t j) (u j)
      simp only [mul_eq_one_comm.1 (e _).1] at this
      rw [K.real_one] at this
      exact this.symm.trans (one_congr _ _))))
  exact ⟨e, h3, fun _ => h1⟩

theorem map_mul_real (LL : LimLaws dg S.s) (Λ : Lim dg S.amb) {t t' t'' : S.Mat} (h : Tame t) (h' : Tame t')
    (e : ∀ᶠ j in (T.U : Filter ℕ), ∀ p, t'' j p = t j p * t' j p) (y) :
    Λ.map Λ (fun j => realMatrixOfComplexFamily (t'' j)) y = Λ.map Λ (fun j => realMatrixOfComplexFamily (t j)) (Λ.map Λ (fun j => realMatrixOfComplexFamily (t' j)) y) := by
  rw [← LL.map_mul Λ Λ Λ _ _ y (tame_real h') (tame_real h)]
  refine LL.map_close Λ Λ _ _ y (tame_real (tame_mul h h' e)) (close_of_eq ((ev_iff S).2 (e.mono fun j e => ?_)))
  rw [show t'' j = fun p => t j p * t' j p from funext e]
  exact (chartLaws ℚ).real_mul _ _

theorem morOn_mono {κ ρ : Type} [Fintype κ] [Fintype ρ] {X Y : Obj A κ} {r h h' : ℝ} {b : Matrix ρ X.ι ℝ}
    (hX : X.IsAdmissibleObject) (l : h ≤ h') : Obj.MorOn r h X Y b → Obj.MorOn r h' X Y b
  | ⟨φ, a, c⟩ => ⟨φ, a, fun x hx =>
    have : Real.exp (2 * h) * X.Q x ≤ Real.exp (2 * h') * X.Q x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (hX.pos.nonneg x)
    ⟨(c x hx).1.trans this, (c x hx).2.trans this⟩⟩

theorem adm_redL (S : T.Sight) {x : ∀ j, A.M.Sub (T.G j × B (T.L j))} (h : ∀ᶠ j in (T.U : Filter ℕ), A.Word (x j)) :
    Scale.Adm (k := S.amb) fun j => redL (S.σ j) (x j) :=
  ⟨(ev_iff S).2 (h.mono fun j e => ⟨e, embeddingForm_posDef, fun v => by
    have a := two_mul_euclideanForm_embedding_le (G := T.G j) (S.places j) v
    have b := euclideanForm_nonneg (embM (S.σ j) (T.G j) *ᵥ v)
    exact (le_mul_of_one_le_left b one_le_two).trans a⟩), S.adm⟩

theorem off_le {C₀ : ℝ} (X : LimitLatticeCrossStatement) (FL : ∀ j, FieldLaws dg C₀ (T.L j)) (LL : LimLaws dg S.s) (Λ : Lim dg S.amb)
    {t : S.Mat} {θ : T.Mat} (ht : Tame t) (h : Off t fun j p => (θ j).map (S.σ j p))
    {x y : ∀ j, A.M.Sub (T.G j × B (T.L j))} (hx : ∀ j, A.Word (x j)) (hy : ∀ j, A.Word (y j))
    (hs : ∀ j, Stable (y j)) (hxy : ∀ j, (x j).map (ratM (θ j)) ≤ y j) :
    Λ.map Λ (fun j => realMatrixOfComplexFamily (t j)) (Λ.cls fun j => redL (S.σ j) (x j)) ≤ Λ.cls fun j => redL (S.σ j) (y j) := by
  have ax := adm_redL S (.of_forall hx)
  have ax' := ax.map (k' := S.amb) (morLaws formLaws A) fun j => realMatrixOfComplexFamily (t j)
  rw [LL.map_cls Λ Λ _ _ (tame_real ht) ax]
  obtain ⟨C, hC, h⟩ := h
  refine ValLat.le_of_rel (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨b, hb⟩ := ev_choice (β := fun j => S.P j → Matrix (T.G j) (T.G j) ℂ)
    (r := fun j b => ∀ p, ((b p).rank : ℝ) ≤ ε * card (T.G j) ∧
      CBdOn (C * S.s.et j - S.s.r j) (t j p - (θ j).map (S.σ j p)) (b p))
    ((h ε hε).mono fun j e => Classical.skolem.1 e)
  choose m b' hm hb' using fun j => (X dg (T.π j)).rows (b j)
  rw [zero_add]
  refine LL.off Λ _ _ (fun j => Fin (m j)) (fun j => b' j * embM (S.σ j) (T.G j)) (C + 2) ε ax'
    (adm_redL S (.of_forall hy)) (by linarith) ?_ fun c hc => (ev_iff S).2 (hb.mono fun j e => ?_)
  · filter_upwards [(ev_iff S).2 hb, ax'.1] with j e ok
    refine morOn_mono ok (h := C * S.s.et j + 2) (by linarith [S.s.et_ge j]) ?_
    refine (FL j).off (S.σ j) (θ j) (x j) (y j) (realMatrixOfComplexFamily (t j)) (b' j) _ _ (S.places j) (S.s.r_pos j).le
      (mul_nonneg hC (S.s.et_pos j).le) (hs j) (hxy j) fun v hv => ?_
    rw [← (chartLaws ℚ).real_sub]
    exact hb' j _ _ (fun p => (e p).2) v hv
  · have h1 : (m j : ℝ) ≤ 2 * ∑ p, ((b j p).rank : ℝ) := by exact_mod_cast hm j
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun p _ => (e p).1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : ε * S.s.w j ≤ c * S.s.w j := mul_le_mul_of_nonneg_right hc.le (S.s.w_pos j).le
    have h4 : S.s.w j = card (T.G j) * (card (S.P j) * 2) := by rw [S.w_eq]; simp
    rw [card_fin]
    nlinarith

end HeightLimitLattices.Wb
