import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesExist

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundConeSystems.Ga
namespace Ct
variable {A : Arith} {dg : Degree A}
section
variable {C r h : ℝ} {κ : Type} [Fintype κ] {X Y : Obj A κ}
abbrev expScaledForm (h : ℝ) (X : Obj A κ) : Obj A κ := ⟨X.ι, X.S, Real.exp (2 * h) • X.Q, X.a⟩
theorem expScaledForm_valid (o : X.IsAdmissibleObject) (h0 : 0 ≤ h) : (expScaledForm h X).IsAdmissibleObject := ⟨o.word, o.pos.smul (Real.exp_pos _), fun x =>
  (o.le x).trans (le_mul_of_one_le_left (o.pos.nonneg x) (one_le_exp₂ h0))⟩
theorem sc_near {φ x} (k : Obj.Near r h X Y φ x) : Obj.Near r 0 (expScaledForm h X) Y φ x := by
  unfold Obj.Near; rw [mul_zero, Real.exp_zero, one_mul]; exact k
theorem lemT (T : TauLaws dg) (H : HtLaws dg C) (o : X.IsAdmissibleObject) (h0 : 0 ≤ h) :
    X.len dg r ≤ (expScaledForm h X).len dg r + (h * card κ + 23 * C * mu (X.n + card κ)) := by
  let P := X.Q + Real.exp (2 * (r - h)) • normSqForm X.a
  have p : P.PosDef := posDef_add_smul_normSqForm o.pos (Real.exp_pos _).le _
  have q : ∀ x, euc κ ((Real.exp (r - h) • X.a) *ᵥ x) = Real.exp (2 * (r - h)) * euc κ (X.a *ᵥ x) := fun x => by
    rw [smul_mulVec, QuadraticMap.map_smul, ← Real.exp_add, two_mul, smul_eq_mul]
  have e : Real.exp (2 * h) * Real.exp (2 * (r - h)) = Real.exp (2 * r) := by rw [← Real.exp_add]; congr 1; ring
  have a := len_le_card formLaws T H (morLaws formLaws A) (X := ⟨X.ι, X.S, P, Real.exp (r - h) • X.a⟩) (r := h)
    ⟨o.word, p, fun x => (q x).trans_le (le_add_of_nonneg_left (o.pos.nonneg x))⟩ h0
  have m := H.mono X.S (X.Q + Real.exp (2 * r) • normSqForm X.a) (P + Real.exp (2 * h) • normSqForm (Real.exp (r - h) • X.a)) 0 o.word
    (posDef_add_smul_normSqForm o.pos (Real.exp_pos _).le _) (posDef_add_smul_normSqForm p (Real.exp_pos _).le _) fun x => by
      have := mul_nonneg (Real.exp_pos (2 * (r - h))).le (euclideanForm_nonneg (X.a *ᵥ x))
      simp only [P, QuadraticMap.add_apply, QuadraticMap.smul_apply, normSqForm_apply, smul_eq_mul, q, ← mul_assoc, e, mul_zero, Real.exp_zero]
      linarith
  have s₁ := H.scale X.S P h o.word p
  have s₂ := H.scale X.S X.Q h o.word o.pos
  rw [smul_add, smul_smul, e] at s₁
  simp only [Obj.len, Obj.n] at a ⊢
  linarith
end
section
open Scale
variable {s : Scale} {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') {X Y : Seq A k} {h : ℕ → ℝ}
def Lt (s : Scale) (h : ℕ → ℝ) : Prop := (∀ j, 0 ≤ h j) ∧ Tendsto (fun j => h j / s.r j) s.U (𝓝 0)
theorem sc_adm (l : Lt s h) (x : Adm X) : Adm (k := k) fun j => expScaledForm (h j) (X j) := ⟨x.1.mono fun j o => expScaledForm_valid o (l.1 j), x.2⟩
theorem cls_sc (l : Lt s h) (x : Adm X) : Λ.cls (fun j => expScaledForm (h j) (X j)) = Λ.cls X := by
  obtain ⟨T, ⟨C, H, -⟩, -⟩ := head.2.2.2 A dg
  have M := morLaws formLaws A
  obtain ⟨c, hc⟩ := k.bdd
  refine ValLat.eq_of_le_of_val_le (Λ.le_of_mor _ _ (sc_adm l x) x (Mor.const M (sc_adm l x) le_rfl (x.1.mono fun j o =>
    let ⟨φ, a, n⟩ := M.mono o (l.1 j) (M.refl (s.r j) o); ⟨φ, a, fun v => sc_near (n v)⟩)))
    ((Λ.val_cls _ x).le (Λ.val_cls _ (sc_adm l x)) (NormalizedTendsto.add₀ ?_ ((x.sm.add k.sm).mu (23 * C))) (x.1.mono fun j o => lemT T H o (l.1 j)))
  refine ((to_of_tendsto l.2).mul₀ c).squeeze (hc.mono fun j a => ?_)
  rw [abs_of_nonneg (mul_nonneg (l.1 j) (Nat.cast_nonneg _))]
  refine (mul_le_mul_of_nonneg_left a (l.1 j)).trans_eq ?_
  have := (s.r_pos j).ne'
  field_simp
theorem big_le (l : Lt s h) (x : Adm X) (y : Adm Y) (m : ∀ᶠ j in (s.U : Filter ℕ), Obj.Mor (s.r j) (h j) (X j) (Y j)) : Λ.cls X ≤ Λ.cls Y :=
  (cls_sc Λ l x).ge.trans (Λ.le_of_mor _ _ (sc_adm l x) y (Mor.const (morLaws formLaws A) (sc_adm l x) le_rfl
    (m.mono fun _ ⟨φ, a, n⟩ => ⟨φ, a, fun v => sc_near (n v)⟩)))
theorem big_off (l : Lt s h) (x : Adm X) (y : Adm Y) (ρ : ℕ → Type) [∀ j, Fintype (ρ j)] (β : ∀ j, Matrix (ρ j) (X j).ι ℝ) (c : ℝ)
    (m : ∀ᶠ j in (s.U : Filter ℕ), Obj.MorOn (s.r j) (h j) (X j) (Y j) (β j))
    (n : ∀ c' > c, ∀ᶠ j in (s.U : Filter ℕ), (card (ρ j) : ℝ) ≤ c' * s.w j) : ValLat.rel (Λ.cls X) (Λ.cls Y) ≤ c :=
  cls_sc Λ l x ▸ ((head.2.2.2 A dg).2.2 s).2.off Λ (fun j => expScaledForm (h j) (X j)) Y ρ β 0 c (sc_adm l x) y le_rfl
    (m.mono fun _ ⟨φ, a, n⟩ => ⟨φ, a, fun v z => by rw [zero_mul]; exact sc_near (n v z)⟩) n
theorem Lt.add (l : Lt s h) {c : ℝ} (c0 : 0 ≤ c) : Lt s fun j => h j + c := ⟨fun j => add_nonneg (l.1 j) c0, by
  have := l.2.add (s.small.const_mul c)
  rw [mul_zero, add_zero] at this
  refine squeeze_zero (fun j => div_nonneg (add_nonneg (l.1 j) c0) (s.r_pos j).le) (fun j => ?_) this
  rw [← mul_div_assoc, ← add_div]
  have := Real.log_nonneg (show 1 ≤ 2 * s.w j + 2 by linarith [s.w_ge j])
  exact div_le_div_of_nonneg_right (by nlinarith [s.et_ge j]) (s.r_pos j).le⟩
theorem Lt.zero : Lt s fun _ => 0 := ⟨fun _ => le_rfl, by simpa using tendsto_const_nhds⟩
theorem big_map (l : Lt s h) {t : AmbientOperator k' k} (bd : ∀ᶠ j in (s.U : Filter ℕ), HeightLimitLattices.Bd (h j) (t j)) : ∃ f : Λ.W → Λ'.W,
    (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x, val (f x) ≤ val x) ∧ ∀ X, Adm X → f (Λ.cls X) = Λ'.cls fun j => (X j).map (t j) := by
  have L := ((head.2.2.2 A dg).2.2 s).2
  have M := morLaws formLaws A
  have M' := mapLaws formLaws A
  let u : AmbientOperator k' k := fun j => Real.exp (-h j) • t j
  have tu : Scale.Tame u := ⟨0, le_rfl, bd.mono fun j a v => by
    rw [smul_mulVec, QuadraticMap.map_smul, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (a v) (mul_self_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring⟩
  refine ⟨Λ.map Λ' u, fun _ _ => (L.gc Λ Λ' u tu).l_sup, fun x => ?_, fun X x => (L.map_cls Λ Λ' u X tu x).trans (le_antisymm ?_ ?_)⟩
  · have e := L.rank Λ Λ' u x ⊥ tu
    rw [sup_bot_eq, RkLat.val_bot, add_zero] at e
    exact e ▸ le_add_of_nonneg_right (RkLat.val_nonneg _)
  · exact big_le Λ' (l.add zero_le_one) (x.map M _) (x.map M _) (x.1.mono fun j o => M'.smul _ _ _ o (l.1 j) (by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (by linarith [l.1 j])))
  · refine big_le Λ' (l.add zero_le_one) (x.map M _) (x.map M _) (x.1.mono fun j o => ?_)
    have := M'.smul (u j) (Real.exp (h j)) (s.r j) o (l.1 j) (abs_of_pos (Real.exp_pos _)).le
    rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at this
end
open Sight Scale
variable {b : Base} {F : Fld} {S : Sight b F} {ι κ μ : ExponentialSizeIndexSets b}
abbrev lo (S : Sight b F) : Sight b F :=
  { S with
    et := fun j => b.H₀ j ^ 2, bud := fun _ => le_rfl, le := fun j => (S.bud j).trans (S.le j)
    small := squeeze_zero (fun j => div_nonneg (sq_nonneg _) (r_pos j).le) (fun j => div_le_div_of_nonneg_right (S.bud j) (r_pos j).le) S.small }
variable {fit : (lo S).Fit} (Λ : ∀ ι, Lim dg (amb fit ι)) {a a' : S.Mat κ ι}
theorem lt_et {C : ℝ} (C0 : 0 ≤ C) (ι) : Lt (sc fit ι) fun j => C * S.et j :=
  ⟨fun j => mul_nonneg C0 (et_pos j).le, by simpa [mul_div_assoc] using S.small.const_mul C⟩
theorem adm_lo {fit' : S.Fit} {X} (x : Adm (A := A) (k := amb fit' ι) X) : Adm (k := amb fit ι) X := ⟨x.1, NormalizedTendsto.squeeze (s := sc fit ι) x.2
  (.of_forall fun j => by rw [abs_of_nonneg (errorTerm_nonneg (sq_nonneg _) _)]; exact errorTerm_mono (sq_nonneg _) (S.bud j) le_rfl)⟩
theorem le_off (o : Off a a') (l : Cmp ι κ) {X Y} (x : Adm (k := amb fit κ) X) (y : Adm (k := amb fit κ) Y) {C : ℝ} (C0 : 0 ≤ C)
    (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ (m : ℕ) (β : Matrix (Fin m) _ ℝ) (h : ℝ), 0 ≤ h → (∀ v, β *ᵥ v = 0 →
      euc _ ((realMatrixOfComplexFamily (a j) - realMatrixOfComplexFamily (a' j)) *ᵥ v) ≤ Real.exp (2 * (h - S.r j)) * euc _ v) →
      ∃ β' : Matrix (Fin m) (X j).ι ℝ, Obj.MorOn (S.r j) (h + C * S.et j) (X j) (Y j) β') : (Λ κ).cls X ≤ (Λ κ).cls Y := by
  obtain ⟨C', hC, h⟩ := off_rows o l
  refine ValLat.le_of_rel (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨m, β, h⟩ := h ε hε
  obtain ⟨β', h'⟩ := Wb.ev_choice (l := b.U) (β := fun j => Matrix (Fin (m j)) (X j).ι ℝ)
    (r := fun j β' => Obj.MorOn (S.r j) ((C' + C) * S.et j) (X j) (Y j) β') (by
      filter_upwards [h, k] with j h k
      exact add_mul C' C _ ▸ k _ _ _ (mul_nonneg hC (et_pos j).le) h.2)
  rw [zero_add]
  exact big_off (Λ κ) (lt_et (add_nonneg hC C0) κ) x y (fun j => Fin (m j)) β' ε h' fun c hc => h.mono fun j e =>
    e.1.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
theorem cls_off (o : Off a a') (l : Cmp ι κ) {X} (x : Adm (k := amb fit ι) X) :
    (Λ κ).cls (fun j => (X j).map (realMatrixOfComplexFamily (a j))) = (Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (a' j)) := by
  suffices ∀ {a a' : S.Mat κ ι}, Off a a' → (Λ κ).cls (fun j => (X j).map (realMatrixOfComplexFamily (a j))) ≤
    (Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (a' j)) from le_antisymm (this o) (this (off_symm o))
  intro a a' o
  exact le_off Λ o l (adm_map l x _) (adm_map l x _) zero_le_two (x.1.mono fun j ok m β h h0 k =>
    ⟨_, Wb.morOn_mono ((morLaws formLaws A).ok_map _ ok) (by linarith [S.one_le_placeWeight j]) (morOn_map ok (r_pos j).le h0 k)⟩)
theorem cls_mul (l : Cmp ι κ) (l' : Cmp ι μ) (t : S.Mat μ κ) (h : Sight.Bd a) {X} (x : Adm (k := amb fit ι) X) :
    (Λ μ).cls (fun j => ((X j).map (realMatrixOfComplexFamily (a j))).map (realMatrixOfComplexFamily (t j))) = (Λ μ).cls fun j => (X j).map (realMatrixOfComplexFamily (mul t a j)) := by
  obtain ⟨C, C0, h⟩ := bd_real h
  have u := adm_map (S := lo S) (l.symm.trans l') (adm_map l x a) t
  have v := adm_map (S := lo S) l' x (mul t a)
  have k := (x.1.and h).mono fun j o => (chartLaws ℚ).real_mul (t j) (a j) ▸
    (mapLaws formLaws A).mul (realMatrixOfComplexFamily (t j)) (S.r j) o.1 ((lt_et (fit := fit) C0 ι).1 j) o.2
  exact le_antisymm (big_le _ .zero u v (k.mono fun _ => And.left)) (big_le _ ((lt_et C0 μ).add zero_le_one) v u (k.mono fun _ => And.right))
theorem exists_ac (h : Sight.Tame a) : ∃ e : LengthPreservingMonotoneMap (Λ ι).W (Λ κ).W, e.Inf ∧ ∀ a', Off a a' → ∀ X, Adm (k := amb fit ι) X →
    e.f ((Λ ι).cls X) = (Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (a' j)) := by
  have LL := fun s => ((head.2.2.2 A dg).2.2 s).2
  obtain ⟨t, u, bt, bu, o, o'⟩ := exists_bd h
  have l := (Ga.tame_iff.1 h).1
  obtain ⟨C, C0, ht⟩ := bd_real bt
  obtain ⟨C', C0', hu⟩ := bd_real bu
  obtain ⟨f, f₁, f₂, f₃⟩ := big_map (Λ ι) (tr l (Λ κ)) (lt_et C0 ι) ht
  obtain ⟨g, -, g₂, g₃⟩ := big_map (Λ κ) (tr l.symm (Λ ι)) (lt_et C0' κ) hu
  have hv : ∀ x, val (f x) = val x := fun x => le_antisymm (f₂ x) (by
    have r := (Λ ι).rep_adm x
    have := g₂ (f x)
    rw [← (Λ ι).cls_rep x, f₃ _ r] at this ⊢
    exact (congrArg val (((g₃ _ (adm_map l r t)).trans ((cls_mul Λ l (.refl ι) u bt r).trans (cls_off Λ o' (.refl ι) r))).trans
      (cls_one LL Λ r))).ge.trans this)
  exact ⟨⟨⟨f, fun x y e => by rw [← sup_eq_right.2 e, f₁]; exact le_sup_left⟩, hv,
    RkLat.eq_top_of_val ((mass_one LL Λ κ).trans ((mass_one LL Λ ι).symm.trans (hv ⊤).symm)).le⟩, Ga.inf_of_sup f₁,
    fun a' k X x => (f₃ X x).trans (cls_off Λ (off_trans (off_symm o) k) l x)⟩
end Ct

end JetModuleSystems
