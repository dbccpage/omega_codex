import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Kernel
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

theorem yy_sd_eq_dn_mul_up (n : ℕ) : ∀ j, yy (sd n) j = T.dn n 0 j * T.up n 0 j := by
  intro j
  induction j with
  | zero => simp [yy, T.dn, T.up]
  | succ j ih =>
    rw [yy, ih]
    simp only [T.dn, T.up, Nat.zero_add]
    show sd n j * (T.dn n 0 j * T.up n 0 j) * sd n j = sd n j * T.dn n 0 j * (T.up n 0 j * sd n j)
    simp only [mul_assoc]

theorem om_zero_eq_om_sd_succ (hW : W1) (n : ℕ) : ∀ d, d ≤ n → T.om n 0 d = om (sd n) (d + 1) := by
  have hc := (hW (Br n) n (sd n) (BT_sd n)).2.2.1
  intro d
  induction d with
  | zero => intro _; simp [T.om, om, yy]
  | succ d ih =>
    intro hd
    have hk : ∀ k, k ≤ d + 1 → Commute (yy (sd n) (d + 1)) (om (sd n) k) := by
      intro k
      induction k with
      | zero => intro _; exact Commute.one_right _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).mul_right (hc _ _ hd (by omega))
    rw [T.om, ih (by omega), ← yy_sd_eq_dn_mul_up, (hk (d + 1) le_rfl).eq]
    rfl

theorem exists_equiv_mem_iff_lt_ncard {m : ℕ} (A : Set (Fin m)) :
    A.ncard ≤ m ∧ ∃ f : Fin m ≃ Fin m, ∀ i, i ∈ A ↔ (f i).1 < A.ncard := by
  classical
  have h1 : Fintype.card {i // i ∈ A} = A.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h2 : Fintype.card {i // ¬ i ∈ A} = m - A.ncard := by
    rw [Fintype.card_subtype_compl, h1, Fintype.card_fin]
  have h3 : A.ncard ≤ m := by
    rw [← h1]; exact (Fintype.card_subtype_le _).trans (Fintype.card_fin m).le
  let f : Fin m ≃ Fin m := (Equiv.sumCompl (· ∈ A)).symm.trans
    ((Equiv.sumCongr (Fintype.equivFinOfCardEq h1) (Fintype.equivFinOfCardEq h2)).trans
      (finSumFinEquiv.trans (finCongr (by omega))))
  refine ⟨h3, f, fun i => ?_⟩
  by_cases hi : i ∈ A
  · simp only [f, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ A)) hi,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
    exact ⟨fun _ => Fin.is_lt _, fun _ => hi⟩
  · simp only [f, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ A)) hi,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd]
    exact ⟨fun h => absurd h hi, fun h => by omega⟩

theorem bh_cls_eq_hat_of_br {n : ℕ} {x : PlaneConfiguration (Fin (n + 1))} (p : Path x x) :
    bh n (cls p) = Hat.of (T.br (Equiv.refl _) (discretePathClass p)) := by
  rw [bh, Hat.map, cls, Hat.lift_of]; rfl

theorem br_turn_eq_om (hRk : T.BraidGroupFact1) (braidSixthLemma : T.BrT) {n k d : ℕ} (a : PlaneConfiguration (Fin (n + 1)))
    (r : Fin (n + 1) ≃ Fin (n + 1)) (hr : T.IsRk a r) (him : ∀ i, (a.1 i).im = 0)
    (hkd : k + d ≤ n) (γ : Path a a) (hT : Turn {i | k ≤ (r i).1 ∧ (r i).1 ≤ k + d} γ) :
    T.br (Equiv.refl _) (discretePathClass γ) = T.om n k d := by
  have h := (hRk _ _ (Equiv.refl (Fin (n + 1))) a).2 r hr
  rw [h] at hT
  exact braidSixthLemma _ n k d (Equiv.refl _) a γ hkd him hT


theorem isConj_om_bh_of_turn (hW : W1) (hRk : T.BraidGroupFact1) (braidSixthLemma : T.BrT) (hTC : T.ClusterTurnsExistAndConjugate) (n : ℕ)
    (A : Set (Fin (n + 1))) (b : PlaneConfiguration (Fin (n + 1))) (γ : Path b b) (hγ : Turn A γ) :
    IsConj (om (sb n) A.ncard) (bh n (cls γ)) := by
  obtain ⟨hle, f, hf⟩ := exists_equiv_mem_iff_lt_ncard A
  cases hk : A.ncard with
  | zero =>
    have hA : A = ∅ := (Set.ncard_eq_zero (s := A)).1 hk
    obtain ⟨z, r, -, -, hs⟩ := hγ
    have e1 : cls γ = cls (Path.refl b) := cls_congr γ (Path.refl b) fun s => by
      rw [Path.refl_apply]
      exact Subtype.ext (funext fun i => (hs s).2 i (by simp [hA]))
    rw [e1, cls_refl, map_one]
    exact IsConj.refl _
  | succ d =>
    rw [hk] at hf hle
    let a : PlaneConfiguration (Fin (n + 1)) := ⟨fun i => (((f i : ℕ) : ℝ) : ℂ), fun i j h =>
      f.injective (Fin.ext (by simpa using h))⟩
    have hr : T.IsRk a f := fun i j => by
      simp only [a, T.lx, Prod.Lex.toLex_lt_toLex, Complex.ofReal_re, Complex.ofReal_im,
        lt_self_iff_false, and_false, or_false, Nat.cast_lt, Fin.lt_def]
    have him : ∀ i, (a.1 i).im = 0 := fun i => Complex.ofReal_im _
    have hin : ∀ i ∈ A, ‖a.1 i - (((d : ℝ) / 2 : ℝ) : ℂ)‖ < (d : ℝ) / 2 + 1 / 2 := by
      intro i hi
      have h1 : ((f i : ℕ) : ℝ) ≤ d := by exact_mod_cast (by have := (hf i).1 hi; omega : (f i : ℕ) ≤ d)
      have h0 : (0 : ℝ) ≤ ((f i : ℕ) : ℝ) := Nat.cast_nonneg _
      show ‖(((f i : ℕ) : ℝ) : ℂ) - (((d : ℝ) / 2 : ℝ) : ℂ)‖ < _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
      constructor <;> linarith
    have hout : ∀ i ∉ A, (d : ℝ) / 2 + 1 / 2 < ‖a.1 i - (((d : ℝ) / 2 : ℝ) : ℂ)‖ := by
      intro i hi
      have h1 : (d : ℝ) + 1 ≤ ((f i : ℕ) : ℝ) := by
        exact_mod_cast (by have := mt (hf i).2 hi; omega : d + 1 ≤ (f i : ℕ))
      show _ < ‖(((f i : ℕ) : ℝ) : ℂ) - (((d : ℝ) / 2 : ℝ) : ℂ)‖
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact lt_abs.2 (Or.inl (by linarith))
    obtain ⟨δ, hδ⟩ := (hTC (Fin (n + 1)) A).1 a _ _ hin hout
    have hTδ : Turn A δ := ⟨_, _, hin, hout, hδ⟩
    have hset : {i | 0 ≤ (f i).1 ∧ (f i).1 ≤ 0 + d} = A := by
      ext i; simp only [Set.mem_ofPred_eq, hf i]; omega
    have hbr := br_turn_eq_om hRk braidSixthLemma a f hr him (k := 0) (d := d) (by omega) δ (hset ▸ hTδ)
    obtain ⟨t, -, ht⟩ := (hTC (Fin (n + 1)) A).2 b a γ δ hγ hTδ
    have h2 := congrArg (T.br (Equiv.refl (Fin (n + 1)))) ht
    rw [map_mul, map_mul, hbr] at h2
    have hc : IsConj (T.om n 0 d) (T.br (Equiv.refl (Fin (n + 1))) (discretePathClass γ)) :=
      isConj_iff.2 ⟨(T.br (Equiv.refl (Fin (n + 1))) t)⁻¹, by rw [eq_inv_mul_of_mul_eq h2]; group⟩
    have ho : om (sb n) (d + 1) = Hat.of (T.om n 0 d) := by
      rw [om_zero_eq_om_sd_succ hW n d (by omega), monoidHom_map_om]; rfl
    rw [ho, bh_cls_eq_hat_of_br]
    exact Hat.of.map_isConj hc


def halfZeroOneRank : Option (Fin 2) ≃ Fin 3 where
  toFun o := o.elim 1 (fun i => if i = 0 then 0 else 2)
  invFun j := if j = 0 then some 0 else if j = 1 then none else some 1
  left_inv := by intro o; cases o with | none => rfl | some i => fin_cases i <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

theorem halfZeroOneRank_lt_iff (w : ℂ) (hw : w = 1 / 2) : ∀ o o' : Option (Fin 2),
    halfZeroOneRank o < halfZeroOneRank o' ↔ T.lx (o.elim w a01.1) < T.lx (o'.elim w a01.1) := by
  subst hw
  intro o o'
  rcases o with _ | i <;> rcases o' with _ | j
  all_goals (try fin_cases i) <;> (try fin_cases j) <;>
    simp [halfZeroOneRank, a01, T.lx, Prod.Lex.toLex_lt_toLex] <;> norm_num

theorem artinStatement2_pt (k : ℕ) (hk : k ≤ 1) (o : Option (Fin 2)) :
    let P := k ≤ (halfZeroOneRank o).1 ∧ (halfZeroOneRank o).1 ≤ k + 1
    (o = none → P) ∧ (∀ j, o = some j → P → a01.1 j = k) ∧
    (P → ‖o.elim (1 / 2 : ℂ) a01.1 - k‖ < 3 / 4) ∧ (¬ P → 3 / 4 < ‖o.elim (1 / 2 : ℂ) a01.1 - k‖) := by
  interval_cases k <;> intro P <;> rcases o with _ | j
  all_goals (try fin_cases j) <;> simp [P, halfZeroOneRank, a01] <;> norm_num

theorem braid_image_circle_loop_two_points (hRk : T.BraidGroupFact1) (braidSixthLemma : T.BrT) (b : PuncturedLine a01) (hb : b.1 = 1 / 2)
    (e : Fin 3 ≃ Option (Fin 2)) (k : ℕ) (hk : k ≤ 1) (γ : Path b b)
    (hγ : ∀ s : unitInterval, (γ s).1 =
      (k : ℂ) + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (1 / 2 - (k : ℂ))) :
    bh 2 (profinitePathMap ((forgetConfiguration e.toEmbedding).comp (lineToConf a01)) (cls γ)) = Hat.of (T.om 2 k 1) := by
  set F := (forgetConfiguration e.toEmbedding).comp (lineToConf a01) with hF
  have hcv : ∀ i, (F b).1 i = (e i).elim (1 / 2 : ℂ) a01.1 := fun i => by
    show (e i).elim b.1 a01.1 = _; rw [hb]
  have hr : T.IsRk (F b) (e.trans halfZeroOneRank) := fun i j => by
    rw [Equiv.trans_apply, Equiv.trans_apply, hcv i, hcv j]
    exact halfZeroOneRank_lt_iff _ rfl _ _
  have him : ∀ i, ((F b).1 i).im = 0 := fun i => by
    rw [hcv]
    rcases e i with _ | j
    · simp
    · fin_cases j <;> simp [a01]
  have hT : Turn {i | k ≤ ((e.trans halfZeroOneRank) i).1 ∧ ((e.trans halfZeroOneRank) i).1 ≤ k + 1}
      (γ.map F.continuous) := by
    refine ⟨(k : ℂ), 3 / 4, fun i hi => ?_, fun i hi => ?_, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · rw [hcv]; exact (artinStatement2_pt k hk (e i)).2.2.1 hi
    · rw [hcv]; exact (artinStatement2_pt k hk (e i)).2.2.2 hi
    · have hp := artinStatement2_pt k hk (e i)
      show (e i).elim (γ s).1 a01.1 = _
      rw [hcv]
      simp only [Set.mem_ofPred_eq, Equiv.trans_apply] at hi
      revert hp hi
      rcases e i with _ | j
      · intro _ _; simp only [Option.elim]; rw [hγ s]
      · intro hi hp; simp only [Option.elim]; rw [hp.2.1 j rfl hi]; ring
    · have hp := artinStatement2_pt k hk (e i)
      show (e i).elim (γ s).1 a01.1 = (F b).1 i
      rw [hcv]
      simp only [Set.mem_ofPred_eq, Equiv.trans_apply] at hi
      revert hp hi
      rcases e i with _ | j
      · intro hi hp; exact absurd (hp.1 rfl) hi
      · intro _ _; rfl
  rw [gmap_cls_eq_cls_map, bh_cls_eq_hat_of_br]
  exact congrArg Hat.of (br_turn_eq_om hRk braidSixthLemma (F b) _ hr him (by omega) _ hT)

theorem secondProfiniteImplication_holds : ArtinSecondOf := by
  intro hW hRk braidSixthLemma hTC
  refine ⟨fun n A b γ hγ => isConj_om_bh_of_turn hW hRk braidSixthLemma hTC n A b γ hγ, fun b γ δ hS e => ⟨?_, ?_⟩⟩
  · rw [braid_image_circle_loop_two_points hRk braidSixthLemma b hS.1 e 0 (by norm_num) γ
      (fun s => by rw [(hS.2 s).1]; push_cast; ring)]
    show Hat.of (T.om 2 0 1) = Hat.of (sd 2 0) ^ 2
    rw [← map_pow]
    congr 1
  · rw [braid_image_circle_loop_two_points hRk braidSixthLemma b hS.1 e 1 le_rfl δ
      (fun s => by rw [(hS.2 s).2]; push_cast; ring)]
    show Hat.of (T.om 2 1 1) = Hat.of (sd 2 1) ^ 2
    rw [← map_pow]
    congr 1
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
