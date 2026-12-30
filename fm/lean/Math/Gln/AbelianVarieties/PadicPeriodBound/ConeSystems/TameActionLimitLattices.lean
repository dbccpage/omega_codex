import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.TameMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open PeriodBoundConeSystems.Sight Scale
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {S : Sight b F} {ι κ μ : ExponentialSizeIndexSets b} {fit : S.Fit}

theorem to_tr (l : Cmp ι κ) {f c} (h : (sc fit ι).NormalizedTendsto f c) : (sc fit κ).NormalizedTendsto f c := by
  have := Tendsto.mul h l.symm
  rw [mul_one] at this
  refine this.congr fun j => ?_
  have := cpos ι j
  have : (0 : ℝ) < card (S.P j) := Nat.cast_pos.2 card_pos
  simp only [card_prod]; push_cast; field_simp
abbrev ambientElement (fit : S.Fit) (l : Cmp ι κ) : (sc fit ι).Amb :=
  { k := fun j => κ.ι j × S.P j × Bool, bdd := ⟨2, l.le.mono fun j a => by
      simp only [card_prod (κ.ι j), card_prod (ι.ι j)]; push_cast
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)⟩ }
theorem adm_iff (l : Cmp ι κ) {X : ∀ j, Obj A (κ.ι j × S.P j × Bool)} : Adm (k := ambientElement fit l) X ↔ Adm (k := amb fit κ) X :=
  and_congr_right fun _ => ⟨to_tr l, to_tr l.symm⟩
abbrev tr (l : Cmp ι κ) (Λ : Lim dg (amb fit κ)) : Lim dg (ambientElement fit l) :=
  { W := Λ.W, cls := Λ.cls, rep := Λ.rep, rep_adm := fun x => (adm_iff l).2 (Λ.rep_adm x), cls_rep := Λ.cls_rep
    val_cls := fun X a => to_tr l.symm (Λ.val_cls X ((adm_iff l).1 a))
    le_of_mor := fun X Y a c => Λ.le_of_mor X Y ((adm_iff l).1 a) ((adm_iff l).1 c)
    cls_add := fun X Y a c => Λ.cls_add X Y ((adm_iff l).1 a) ((adm_iff l).1 c)
    cls_meet := fun X Y a c => Λ.cls_meet X Y ((adm_iff l).1 a) ((adm_iff l).1 c)
    cls_top := Λ.cls_top, cls_bot := Λ.cls_bot }
theorem adm_map (l : Cmp ι κ) {X} (h : Adm (A := A) (k := amb fit ι) X) (t : S.Mat κ ι) :
    Adm (k := amb fit κ) fun j => (X j).map (realMatrixOfComplexFamily (t j)) :=
  (adm_iff l).1 (h.map (k' := ambientElement fit l) (morLaws formLaws A) fun j => realMatrixOfComplexFamily (t j))
theorem morOn_map {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ] {X : Obj A ι} (ok : X.IsAdmissibleObject) {a a' : Matrix κ ι ℝ} {β : Matrix ρ ι ℝ}
    {r h : ℝ} (r0 : 0 ≤ r) (h0 : 0 ≤ h) (k : ∀ v, β *ᵥ v = 0 → euc _ ((a - a') *ᵥ v) ≤ Real.exp (2 * (h - r)) * euc _ v) :
    Obj.MorOn r (h + 2) (X.map a) (X.map a') (β * X.a) := by
  classical
  refine ⟨(1 : Matrix X.ι X.ι ℚ), (PP.Sub.map_one _).le, fun (v : X.ι → ℝ) hv => ?_⟩
  replace k := (k (X.a *ᵥ v) ((mulVec_mulVec _ _ _).trans hv)).trans (mul_le_mul_of_nonneg_left (ok.le v) (Real.exp_pos _).le)
  rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  change X.Q (re (1 : Matrix X.ι X.ι ℚ) *ᵥ v) + euc _ ((a' * X.a) *ᵥ (re (1 : Matrix X.ι X.ι ℚ) *ᵥ v)) ≤
    _ * (X.Q v + euc _ ((a * X.a) *ᵥ v)) ∧ _ * euc _ ((a * X.a) *ᵥ v -
      (a' * X.a) *ᵥ (re (1 : Matrix X.ι X.ι ℚ) *ᵥ v)) ≤ _ * (X.Q v + euc _ ((a * X.a) *ᵥ v))
  rw [re_one, one_mulVec]
  generalize (a * X.a) *ᵥ v = u at *
  generalize (a' * X.a) *ᵥ v = u' at *
  have q := ok.pos.nonneg v
  have e := euclideanForm_nonneg u
  have s := sub_le_two euclideanForm_nonneg u (u - u')
  rw [sub_sub_cancel] at s
  have e₁ : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
  have e₂ : 5 * Real.exp (2 * h) ≤ Real.exp (2 * (h + 2)) := by
    rw [mul_add, Real.exp_add]; nlinarith [Real.add_one_le_exp (2 * 2 : ℝ)]
  have e₃ : Real.exp (2 * r) * Real.exp (2 * (h - r)) = Real.exp (2 * h) := by rw [← Real.exp_add]; congr 1; ring
  have e₄ := mul_le_mul_of_nonneg_left k (Real.exp_pos (2 * r)).le
  rw [← mul_assoc, e₃] at e₄
  have e₅ := le_mul_of_one_le_left (euclideanForm_nonneg (u - u')) (Real.one_le_exp (x := 2 * r) (by linarith))
  have e₆ := mul_le_mul_of_nonneg_right e₂ (add_nonneg q e)
  constructor <;> nlinarith
theorem real_one {G P : Type} (d : DecidableEq G) (d' : DecidableEq (G × P × Bool)) :
    realMatrixOfComplexFamily (fun _ : P => (1 : Matrix G G ℂ)) = (letI := d'; 1) := by convert (chartLaws ℚ).real_one G P

variable (LL : ∀ s, LimLaws dg s) (Λ : ∀ ι, Lim dg (amb fit ι)) {a a' : S.Mat κ ι}
include LL
theorem mass_one (ι) : mass (Λ ι).W = 1 := tendsto_nhds_unique ((LL _).mass (Λ ι)) (tendsto_const_nhds.congr fun j =>
  (div_self ((sc fit ι).w_pos j).ne').symm)
theorem le_off (o : Off a a') (l : Cmp ι κ) {X Y} (x : Adm (k := amb fit κ) X) (y : Adm (k := amb fit κ) Y)
    (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ (m : ℕ) (β : Matrix (Fin m) _ ℝ) (h : ℝ), 0 ≤ h → (∀ v, β *ᵥ v = 0 →
      euc _ ((realMatrixOfComplexFamily (a j) - realMatrixOfComplexFamily (a' j)) *ᵥ v) ≤ Real.exp (2 * (h - S.r j)) * euc _ v) →
      ∃ β' : Matrix (Fin m) (X j).ι ℝ, Obj.MorOn (S.r j) (h + 2) (X j) (Y j) β') : (Λ κ).cls X ≤ (Λ κ).cls Y := by
  obtain ⟨C, hC, h⟩ := off_rows o l
  refine ValLat.le_of_rel (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨m, β, h⟩ := h ε hε
  obtain ⟨β', h'⟩ := Wb.ev_choice (l := b.U) (β := fun j => Matrix (Fin (m j)) (X j).ι ℝ)
    (r := fun j β' => Obj.MorOn (S.r j) ((C + 2) * S.et j) (X j) (Y j) β') (by
      filter_upwards [h, k, x.1] with j h k ok
      exact (k _ _ _ (mul_nonneg hC (et_pos j).le) h.2).imp fun _ => Wb.morOn_mono ok (by linarith [S.one_le_placeWeight j]))
  rw [zero_add]
  exact (LL _).off (Λ κ) X Y (fun j => Fin (m j)) β' (C + 2) ε x y (by linarith) h' fun c hc => h.mono fun j e =>
    e.1.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
theorem cls_off (o : Off a a') (l : Cmp ι κ) {X} (x : Adm (k := amb fit ι) X) :
    (Λ κ).cls (fun j => (X j).map (realMatrixOfComplexFamily (a j))) = (Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (a' j)) := by
  suffices ∀ {a a' : S.Mat κ ι}, Off a a' → (Λ κ).cls (fun j => (X j).map (realMatrixOfComplexFamily (a j))) ≤
    (Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (a' j)) from le_antisymm (this o) (this (off_symm o))
  intro a a' o
  exact le_off LL Λ o l (adm_map l x _) (adm_map l x _) (x.1.mono fun j ok m β h h0 k => ⟨_, morOn_map ok (r_pos j).le h0 k⟩)
theorem cls_mul (l : Cmp ι κ) (l' : Cmp ι μ) {t : S.Mat μ κ} (h' : Sight.Bd t) (h : Sight.Bd a) {X} (x : Adm (k := amb fit ι) X) :
    (Λ μ).cls (fun j => ((X j).map (realMatrixOfComplexFamily (a j))).map (realMatrixOfComplexFamily (t j))) = (Λ μ).cls fun j => (X j).map (realMatrixOfComplexFamily (mul t a j)) := by
  have e := (LL _).map_mul (Λ ι) (tr l (Λ κ)) (tr l' (Λ μ)) (fun j => realMatrixOfComplexFamily (a j)) (fun j => realMatrixOfComplexFamily (t j)) ((Λ ι).cls X)
    (bd_real h) (bd_real h')
  have r : (fun j => realMatrixOfComplexFamily (t j) * realMatrixOfComplexFamily (a j)) = fun j => realMatrixOfComplexFamily (mul t a j) := funext fun j => ((chartLaws ℚ).real_mul _ _).symm
  rw [(LL _).map_cls (Λ ι) (tr l (Λ κ)) _ _ (bd_real h) x,
    (LL _).map_cls (tr l (Λ κ)) (tr l' (Λ μ)) _ _ (bd_real h') ((adm_iff l).2 (adm_map l x _))] at e
  refine e.symm.trans ((congrArg (fun t => (Λ ι).map (tr l' (Λ μ)) t _) r).trans ?_)
  exact (LL _).map_cls (Λ ι) (tr l' (Λ μ)) _ _ (bd_real (bd_mul h' h)) x
theorem cls_one {X} (x : Adm (k := amb fit ι) X) : (Λ ι).cls (fun j => (X j).map (realMatrixOfComplexFamily (one S ι j))) = (Λ ι).cls X := by
  rw [← (LL _).map_cls (Λ ι) (Λ ι) (fun j => realMatrixOfComplexFamily (one S ι j)) _ (bd_real bd_one) x]
  exact (congrArg (fun t => (Λ ι).map (Λ ι) t _) (funext fun j => real_one _ _)).trans ((LL _).map_one (Λ ι) _)
theorem val_le (l : Cmp ι κ) (h : Sight.Bd a) {X} (x : Adm (k := amb fit ι) X) :
    val ((Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (a j))) ≤ val ((Λ ι).cls X) := by
  have e := (LL _).rank (Λ ι) (tr l (Λ κ)) (fun j => realMatrixOfComplexFamily (a j)) ((Λ ι).cls X) ⊥ (bd_real h)
  rw [(LL _).map_cls (Λ ι) (tr l (Λ κ)) _ _ (bd_real h) x, sup_bot_eq, RkLat.val_bot, add_zero] at e
  exact e ▸ le_add_of_nonneg_right (RkLat.val_nonneg _)
omit LL in
theorem inf_of_sup {L L' : Type*} [RkLat L] [RkLat L'] {e : LengthPreservingMonotoneMap L L'} (h : ∀ x y, e.f (x ⊔ y) = e.f x ⊔ e.f y) : e.Inf := fun x y =>
  ValLat.eq_of_le_of_val_le (e.f.monotone.map_inf_le x y) (by
    have := ValLat.modular (e.f x) (e.f y)
    rw [← h, e.hv, e.hv, e.hv] at this
    rw [e.hv]; linarith [ValLat.modular x y])
theorem exists_ac (h : Sight.Tame a) : ∃ e : LengthPreservingMonotoneMap (Λ ι).W (Λ κ).W, e.Inf ∧ ∀ a', Off a a' → ∀ X, Adm (k := amb fit ι) X →
    e.f ((Λ ι).cls X) = (Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (a' j)) := by
  obtain ⟨t, u, bt, bu, o, o'⟩ := exists_bd h
  have l := (tame_iff.1 h).1
  have g := (LL _).gc (Λ ι) (tr l (Λ κ)) (fun j => realMatrixOfComplexFamily (t j)) (bd_real bt)
  have hv : ∀ x, val ((Λ ι).map (tr l (Λ κ)) (fun j => realMatrixOfComplexFamily (t j)) x) = val x := fun x => by
    have r := (Λ ι).rep_adm x
    refine le_antisymm ((val_le LL Λ l bt r).trans_eq (congrArg val ((Λ ι).cls_rep x))) ?_
    have := val_le LL Λ l.symm bu (adm_map l r t)
    rwa [cls_mul LL Λ l (.refl ι) bu bt r, cls_off LL Λ o' (.refl ι) r, cls_one LL Λ r, (Λ ι).cls_rep] at this
  refine ⟨⟨⟨_, g.monotone_l⟩, hv, RkLat.eq_top_of_val ((mass_one LL Λ κ).trans ((mass_one LL Λ ι).symm.trans (hv ⊤).symm)).le⟩,
    inf_of_sup fun _ _ => g.l_sup, fun a' k X x => ?_⟩
  exact ((LL _).map_cls (Λ ι) (tr l (Λ κ)) _ _ (bd_real bt) x).trans (cls_off LL Λ (off_trans (off_symm o) k) l x)

end PeriodBoundConeSystems.Ga
